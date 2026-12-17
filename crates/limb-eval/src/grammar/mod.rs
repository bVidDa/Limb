//! Normalization into acyclic tree grammars with neutral parameters.
//!
//! Uses a DAG probe first for small terms and argument erasures, then compiles surviving
//! closures or passive/symbolic iteration towers without unfolding normal forms.

use crate::dag::{Graph, Id, Term};
use crate::{Engine, Node, Rank};
use num_bigint::BigUint;
use std::collections::HashMap;

mod canonical;
mod classify;
mod even_blocks;
mod metrics;
pub mod nat;
mod neutral;
mod passive;
mod query;
mod self_iter;
mod symbol;
mod symbolic;
mod visit;

pub use classify::{classify, first_compact, Class};
pub use even_blocks::EvenBlockKind;
pub use self_iter::SizeRank;
pub use symbol::Symbol;

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Rule {
    Var(u32),
    Param(u32),
    Lam(Id),
    App(Id, Id),
    Rep(u128, Id, Id),
    Call(Id, Box<[Id]>),
}

#[derive(Clone, Copy, Debug)]
pub struct Budget {
    pub work: usize,
    pub bits: u64,
}

impl Default for Budget {
    fn default() -> Self {
        Self {
            work: 320_000,
            bits: 65_536,
        }
    }
}

#[derive(Debug)]
pub struct Normal {
    rules: Vec<Rule>,
    pub nodes: BigUint,
    pub binders: BigUint,
    pub height: BigUint,
    pub steps: Option<BigUint>,
    pub work: usize,
    pub method: &'static str,
    pub context: u64,
}

impl Normal {
    pub fn rules(&self) -> &[Rule] {
        &self.rules
    }
}

#[derive(Clone, Copy)]
struct Scope {
    free: u32,
    arity: u32,
    neutral: bool,
}

impl Scope {
    fn combine(self, other: Self) -> Self {
        Self {
            free: self.free.max(other.free),
            arity: self.arity.max(other.arity),
            neutral: self.neutral,
        }
    }
}

// Indivisible fuel charge; on exhaustion, offers remaining budget to the DAG before growing.
struct Fuel<'a> {
    limit: usize,
    remaining: usize,
    refill: Option<&'a mut dyn FnMut(usize) -> Option<usize>>,
}

impl Fuel<'_> {
    fn new(limit: usize) -> Self {
        Self {
            limit,
            remaining: limit,
            refill: None,
        }
    }

    fn used(&self) -> usize {
        self.limit - self.remaining
    }

    fn extend(&mut self) -> Option<()> {
        let used = self.used();
        let refill = self.refill.take()?;
        let next = refill(used)?;
        self.refill = Some(refill);
        self.remaining = next - used;
        self.limit = next;
        Some(())
    }

    #[inline]
    fn spend(&mut self, n: usize) -> Option<()> {
        while self.remaining < n {
            self.extend()?;
        }
        self.remaining -= n;
        Some(())
    }
}

struct Builder<'a> {
    rules: Vec<Rule>,
    ids: HashMap<Rule, Id>,
    scope: Vec<Scope>,
    context: usize,
    fuel: Fuel<'a>,
    max_bits: u64,
}

impl Builder<'_> {
    fn new(max_work: usize, max_bits: u64) -> Self {
        Self {
            rules: Vec::new(),
            ids: HashMap::new(),
            scope: Vec::new(),
            context: 0,
            fuel: Fuel::new(max_work),
            max_bits,
        }
    }

    fn spend(&mut self, n: usize) -> Option<()> {
        self.fuel.spend(n)
    }

    fn intern(&mut self, rule: Rule, scope: Scope) -> Option<Id> {
        self.spend(1)?;
        if let Some(id) = self.ids.get(&rule) {
            return Some(*id);
        }
        let id = Id::try_from(self.rules.len()).ok()?;
        self.ids.insert(rule.clone(), id);
        self.rules.push(rule);
        self.scope.push(scope);
        Some(id)
    }

    fn var(&mut self, i: u32) -> Option<Id> {
        self.intern(
            Rule::Var(i),
            Scope {
                free: i.checked_add(1)?,
                arity: 0,
                neutral: true,
            },
        )
    }

    fn param(&mut self, i: u32) -> Option<Id> {
        if i >= 4096 {
            return None;
        }
        self.intern(
            Rule::Param(i),
            Scope {
                free: 0,
                arity: i + 1,
                neutral: true,
            },
        )
    }

    fn lam(&mut self, b: Id) -> Option<Id> {
        let s = self.scope[b as usize];
        self.intern(
            Rule::Lam(b),
            Scope {
                free: s.free.saturating_sub(1),
                arity: s.arity,
                neutral: false,
            },
        )
    }

    fn app(&mut self, f: Id, x: Id) -> Option<Id> {
        self.rep(1, f, x)
    }

    fn rep(&mut self, k: u128, f: Id, x: Id) -> Option<Id> {
        if k == 0 {
            return Some(x);
        }
        let s = self.scope[f as usize];
        if !s.neutral {
            return None;
        }
        self.intern(
            if k == 1 {
                Rule::App(f, x)
            } else {
                Rule::Rep(k, f, x)
            },
            s.combine(self.scope[x as usize]),
        )
    }

    fn call(&mut self, body: Id, args: &[Id]) -> Option<Id> {
        let s = self.scope[body as usize];
        if s.free != 0 {
            return None;
        }
        if s.arity == 0 {
            return Some(body);
        }
        let args = args.get(..s.arity as usize)?;
        if let Rule::Param(i) = self.rules[body as usize] {
            let a = args[i as usize];
            return self.scope[a as usize].neutral.then_some(a);
        }
        self.spend(args.len())?;
        let mut identity = true;
        let mut result = Scope { arity: 0, ..s };
        for (i, &id) in args.iter().enumerate() {
            let a = self.scope[id as usize];
            if !a.neutral {
                return None;
            }
            identity &= self.rules[id as usize] == Rule::Param(i as u32);
            result = result.combine(a);
        }
        if identity {
            return Some(body);
        }
        self.intern(Rule::Call(body, args.into()), result)
    }

    fn compact(&mut self, root: Id) -> Option<Vec<Rule>> {
        let scope = self.scope[root as usize];
        if scope.free as usize > self.context || scope.arity != 0 {
            return None;
        }
        let mut map = vec![Id::MAX; root as usize + 1];
        map[root as usize] = 0;
        for i in (0..map.len()).rev() {
            if map[i] == Id::MAX {
                continue;
            }
            let mut mark = |x: Id| map[x as usize] = 0;
            match &self.rules[i] {
                Rule::Lam(b) => mark(*b),
                Rule::App(f, x) | Rule::Rep(_, f, x) => {
                    mark(*f);
                    mark(*x);
                }
                Rule::Call(b, args) => {
                    mark(*b);
                    for &x in args {
                        mark(x);
                    }
                }
                _ => (),
            }
        }
        let mut out = Vec::new();
        for i in 0..map.len() {
            if map[i] == Id::MAX {
                continue;
            }
            map[i] = out.len() as Id;
            let at = |x: Id| map[x as usize];
            out.push(match std::mem::replace(&mut self.rules[i], Rule::Var(0)) {
                Rule::Lam(b) => Rule::Lam(at(b)),
                Rule::App(f, x) => Rule::App(at(f), at(x)),
                Rule::Rep(k, f, x) => Rule::Rep(k, at(f), at(x)),
                Rule::Call(b, mut args) => {
                    for a in &mut args {
                        *a = at(*a);
                    }
                    Rule::Call(at(b), args)
                }
                r => r,
            });
        }
        Some(out)
    }
}

fn from_dag(g: crate::dag::NormalForm, bits: u64, context: u64) -> Option<Normal> {
    let mut shape: Vec<(u128, u64)> = Vec::with_capacity(g.terms.len());
    let mut rules = Vec::with_capacity(g.terms.len());
    for term in g.terms {
        let (rule, l, h) = match term {
            Term::Var(i) => (Rule::Var(i), 0, 1),
            Term::Lam(b) => {
                let (l, h) = shape[b as usize];
                (Rule::Lam(b), l + 1, h + 1)
            }
            Term::App(f, x) => {
                let (l, h) = shape[f as usize];
                let (a, b) = shape[x as usize];
                (Rule::App(f, x), l + a, 1 + h.max(b))
            }
        };
        shape.push((l, h));
        rules.push(rule);
    }
    let &(l, h) = shape.last()?;
    let (nodes, binders, height, steps) = (
        BigUint::from(g.nodes),
        BigUint::from(l),
        BigUint::from(h),
        BigUint::from(g.steps),
    );
    if nodes.bits().max(binders.bits()).max(height.bits()) > bits {
        return None;
    }
    Some(Normal {
        rules,
        nodes,
        binders,
        height,
        steps: Some(steps),
        work: g.work,
        method: "dag",
        context,
    })
}

fn run(
    graph: &mut Graph,
    input: Id,
    context: u64,
    bits: u64,
    quotas: &[usize],
    skipped: usize,
) -> Option<(usize, Normal)> {
    let len = graph.terms().len();
    let probe = (*quotas.last()? - skipped).min(graph.spent().saturating_add(512));
    if let Some(g) = graph.prepared(input, probe) {
        let quota = *quotas.iter().find(|&&q| q >= skipped + g.work)?;
        return Some((quota, from_dag(g, bits, context)?));
    }
    let paused = graph.paused();
    let spent = graph.spent().checked_add(usize::from(paused))?;
    let start = skipped.checked_add(spent)?;
    let quotas = &quotas[quotas.partition_point(|&q| q < start)..];
    if quotas.len() > 1 && !passive::matches(&graph.terms()[..len], input) {
        let terms = smallvec::SmallVec::<[Term; 32]>::from_slice(&graph.terms()[..len]);
        let mut quota = quotas[0];
        let mut next = quotas[1..].iter();
        let capacity = |q: usize| {
            let left = q - start;
            if paused {
                left.div_ceil(2)
            } else {
                left
            }
        };
        let mut b = Builder::new(capacity(quota), bits);
        b.context = usize::try_from(context).ok()?;
        let mut answer = None;
        let mut final_used = None;
        let resume = |graph: &mut Graph, q: usize, used: usize| {
            let retry = q - start - used;
            if !paused || retry <= probe {
                return None;
            }
            let mut form = from_dag(graph.resume(retry)?, bits, context)?;
            form.work += spent + used;
            Some(form)
        };
        let mut advance = |used| {
            if next.len() == 0 {
                final_used = Some(used);
                return None;
            }
            if let Some(form) = resume(graph, quota, used) {
                answer = Some(form);
                return None;
            }
            quota = *next.next()?;
            Some(capacity(quota))
        };
        b.fuel.refill = Some(&mut advance);
        if let Some(form) = compile(&terms, input, context, spent, &mut b) {
            return Some((quota, form));
        }
        if paused {
            let mut fuel = b.fuel;
            drop((b.rules, b.ids, b.scope));
            while fuel.extend().is_some() {}
            if let Some(used) = final_used {
                answer = resume(graph, quota, used);
            }
        }
        return Some((quota, answer?));
    }
    for &quota in quotas {
        let Some(work) = quota.checked_sub(skipped) else {
            continue;
        };
        let Some(left) = work.checked_sub(spent) else {
            continue;
        };
        let reserve = if paused { left / 2 } else { 0 };
        let mut b = Builder::new(left - reserve, bits);
        b.context = usize::try_from(context).ok()?;
        let terms = &graph.terms()[..len];
        if let Some(form) = compile(terms, input, context, spent, &mut b) {
            return Some((quota, form));
        }
        let retry = b.fuel.remaining + reserve;
        drop(b);
        if paused && retry > probe {
            if let Some(g) = graph.resume(retry) {
                if let Some(mut f) = from_dag(g, bits, context) {
                    f.work += work - retry;
                    return Some((quota, f));
                }
            }
        }
    }
    None
}

fn compile(
    terms: &[Term],
    input: Id,
    context: u64,
    spent: usize,
    b: &mut Builder,
) -> Option<Normal> {
    let (id, steps, method) = passive::compile(terms, input, b)
        .map(|id| (id, None, "passive"))
        .or_else(|| neutral::compile(terms, input, b).map(|(id, k)| (id, k, "closure")))?;
    let rules = b.compact(id)?;
    let (nodes, binders, height) = metrics::measure_with(&rules, b.max_bits, &mut b.fuel)?;
    Some(Normal {
        rules,
        nodes,
        binders,
        height,
        steps,
        work: spent + b.fuel.used(),
        method,
        context,
    })
}

impl Engine {
    /// Normalize into a compact tree grammar without unfolding or encoding a normal LID.
    pub fn normalize_compact(&mut self, n: &Rank, context: u64, budget: Budget) -> Option<Normal> {
        self.compact_sequence(n, context, budget.bits, &[budget.work], None)
            .map(|(_, form)| form)
    }

    /// Normalize a preorder `Node` slice into a compact tree grammar directly without LID encoding.
    pub fn normalize_compact_tree(
        &mut self,
        tree: &[Node],
        context: u64,
        budget: Budget,
    ) -> Option<Normal> {
        if budget.work == 0 || budget.bits == 0 {
            return None;
        }
        let quotas = [budget.work];
        let graph = self.graph.get_or_insert_with(Box::default);
        let root = graph.prepare(tree, context, budget.work);
        let result = root.and_then(|id| run(graph, id, context, budget.bits, &quotas, 0));
        if graph.large() {
            self.graph = None;
        }
        result.map(|(_, form)| form)
    }

    fn compact_sequence(
        &mut self,
        n: &Rank,
        context: u64,
        bits: u64,
        quotas: &[usize],
        prepared: Option<Id>,
    ) -> Option<(usize, Normal)> {
        let limit = *quotas.last()?;
        let mut current = n;
        let mut next;
        let mut skipped = 0;
        if context == 0 {
            while skipped < limit {
                let (r, k) = match current {
                    Rank::Small(x) => (
                        Rank::Small(match limb_arith::shortcut(*x) {
                            Some(y) => y,
                            None => break,
                        }),
                        1,
                    ),
                    Rank::Big(x) => match limb_arith::big_shortcut(x, true) {
                        Some((r, k)) => (r, usize::try_from(k).ok()?),
                        None => break,
                    },
                };
                skipped = skipped.checked_add(k)?;
                next = r;
                current = &next;
            }
        }
        let work = limit.checked_sub(skipped)?;
        if work == 0 || bits == 0 {
            return None;
        }
        let graph = self.graph.get_or_insert_with(Box::default);
        let root = if let Some(id) = prepared.filter(|_| skipped == 0) {
            Some(id)
        } else {
            current.decode(context, &mut self.tree)?;
            graph.prepare(&self.tree, context, work)
        };
        let result = root.and_then(|id| run(graph, id, context, bits, quotas, skipped));
        if graph.large() {
            self.graph = None;
        }
        let (quota, mut result) = result?;
        result.work += skipped;
        result.steps = result
            .steps
            .map(|k| k + skipped)
            .filter(|k| k.bits() <= bits);
        Some((quota, result))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn charges_cross_several_quotas_without_partial_debits() {
        let mut limits = [7, 7, 8, 11].into_iter();
        let mut seen = Vec::new();
        let mut extend = |used| {
            seen.push(used);
            limits.next()
        };
        let mut fuel = Fuel::new(4);
        fuel.refill = Some(&mut extend);
        fuel.spend(2).unwrap();
        fuel.spend(7).unwrap();
        assert_eq!(fuel.used(), 9);
        assert!(fuel.spend(3).is_none());
        assert_eq!(fuel.remaining, 2);
        assert!(fuel.extend().is_none());
        assert_eq!(seen, [2, 2, 2, 2, 9]);
    }

    fn contrast(
        n: u64,
        context: u64,
        bits: u64,
        quotas: &[usize],
    ) -> Option<(usize, &'static str)> {
        let rank = Rank::Small(n);
        let expected = quotas.iter().find_map(|&work| {
            Engine::default()
                .normalize_compact(&rank, context, Budget { work, bits })
                .map(|form| (work, form))
        });
        let got = Engine::default().compact_sequence(&rank, context, bits, quotas, None);
        assert_eq!(got.is_some(), expected.is_some(), "LID {n}");
        let (q, actual) = got?;
        let (target, form) = expected.unwrap();
        assert_eq!(
            (q, actual.method, actual.work),
            (target, form.method, form.work),
            "LID {n}"
        );
        assert_eq!(actual.rules(), form.rules(), "LID {n}");
        assert_eq!(
            (actual.nodes, actual.binders, actual.height, actual.steps),
            (form.nodes, form.binders, form.height, form.steps),
            "LID {n}"
        );
        Some((q, actual.method))
    }

    #[test]
    fn quota_sequence_matches_isolated_compilations() {
        let quotas = [16_384, 65_536, 320_000];
        for (n, quota, method) in [
            (500_389_929, 65_536, "closure"),
            (511_752_201, 65_536, "dag"),
            (504_236_697, 320_000, "closure"),
            (501_468_489, 320_000, "dag"),
            (50_118_297, 16_384, "passive"),
        ] {
            assert_eq!(contrast(n, 0, 65_536, &quotas), Some((quota, method)));
        }
        let limits = [0, 1, 128, 527, 535, 536, 537, 591, 603, 1024, 4096, 16384];
        for n in [
            441,
            500_002_893,
            500_005_459,
            500_191_857,
            50_149_401,
            23_587_641,
            70_129_833,
        ] {
            for bits in [1, 128, 65_536] {
                contrast(n, 0, bits, &limits);
                contrast(1 + 12 * n, 0, bits, &limits);
            }
            contrast(n, 2, 512, &limits);
        }
    }
}
