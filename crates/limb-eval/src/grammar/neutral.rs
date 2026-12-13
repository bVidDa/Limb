//! Abstract neutral-parameterized closures for compiling huge normal forms into tree grammars.
//!
//! Tracks exact symbolic linear step polynomials alongside grammar rule construction.

use super::{Builder, Id, Term};
use num_bigint::BigUint;
use num_traits::{One, Zero};
use smallvec::{smallvec, SmallVec};
use std::collections::{BTreeMap, HashMap};

type Slots = SmallVec<[Id; 2]>;
type Codes = SmallVec<[u32; 4]>;

const POLY: u32 = 1 << 31;
const ZERO: u32 = POLY;
const CONSTANT: u32 = u32::MAX;
const MAX_WIDTH: usize = 4096;
const MAX_QUERIES: usize = 65536;
const MAX_SLOT_IDS: usize = 1 << 19;
const MAX_COST_IDS: usize = 1 << 21;

type Coefficients = Vec<(u32, BigUint)>;

struct Costs {
    forms: Vec<Coefficients>,
    enabled: bool,
    bits: u64,
    remaining: usize,
    ids: usize,
}

#[derive(Clone, Copy, PartialEq)]
enum Action {
    Substitute,
    Beta,
    Bind,
}

type Inputs<'a> = (&'a [u32], &'a [u32]);

#[inline]
fn lookup((a, b): Inputs, i: u32) -> u32 {
    let j = i as usize;
    if j < a.len() {
        a[j]
    } else {
        b[j - a.len()]
    }
}

impl Costs {
    fn new(max_bits: u64) -> Self {
        Self {
            forms: vec![Vec::new()],
            enabled: max_bits > 0,
            bits: max_bits.min(1 << 20),
            remaining: 1 << 18,
            ids: MAX_COST_IDS,
        }
    }

    fn reserve(&mut self, n: usize, b: &mut Builder) -> Option<bool> {
        if n > self.ids {
            self.enabled = false;
        }
        if self.enabled {
            self.ids -= n;
            b.spend(n.div_ceil(16))?;
        }
        Some(self.enabled)
    }

    fn width(&mut self, n: usize) -> usize {
        if n > MAX_WIDTH {
            self.enabled = false;
        }
        if self.enabled {
            n
        } else {
            0
        }
    }

    fn compose(&mut self, expr: u32, inputs: Inputs, extra: u32, action: Action) -> u32 {
        if !self.enabled {
            return ZERO;
        }
        if action == Action::Substitute && extra == ZERO {
            if expr < POLY {
                return lookup(inputs, expr);
            }
            if expr == ZERO {
                return ZERO;
            }
        }
        if let Some(i) = self.combine(expr, inputs, extra, action) {
            i
        } else {
            self.enabled = false;
            ZERO
        }
    }

    fn combine(&mut self, expr: u32, inputs: Inputs, extra: u32, action: Action) -> Option<u32> {
        let mut sum = BTreeMap::<u32, BigUint>::new();
        let one = BigUint::one();
        let mut add = |code: u32, weight: &BigUint| -> Option<()> {
            if code < POLY {
                self.remaining = self
                    .remaining
                    .checked_sub(1 + (weight.bits() as usize / 512))?;
                *sum.entry(code).or_default() += weight;
            } else if code == ZERO {
                self.remaining = self.remaining.checked_sub(1)?;
            } else {
                for (j, value) in &self.forms[(code - POLY) as usize] {
                    let cost = (1 + weight.bits() / 512) * (1 + value.bits() / 512);
                    self.remaining = self.remaining.checked_sub(usize::try_from(cost).ok()?)?;
                    let target = sum.entry(*j).or_default();
                    if weight.is_one() {
                        *target += value;
                    } else {
                        if weight.bits() + value.bits() > self.bits + 1 {
                            return None;
                        }
                        *target += weight * value;
                    }
                }
            }
            Some(())
        };
        add(extra, &one)?;
        if expr < POLY {
            add(lookup(inputs, expr), &one)?;
        } else {
            for (i, weight) in &self.forms[(expr - POLY) as usize] {
                if *i != CONSTANT {
                    add(lookup(inputs, *i), weight)?;
                }
            }
            if let Some((CONSTANT, value)) = self.forms[(expr - POLY) as usize].last() {
                self.remaining = self
                    .remaining
                    .checked_sub(1 + value.bits() as usize / 512)?;
                *sum.entry(CONSTANT).or_default() += value;
            }
        }
        match action {
            Action::Beta => *sum.entry(CONSTANT).or_default() += 1u32,
            Action::Bind => {
                sum.insert(0, one);
            }
            Action::Substitute => {}
        }
        if sum.is_empty() {
            return Some(ZERO);
        }
        if sum.len() == 1 {
            let (&i, v) = sum.first_key_value()?;
            if i != CONSTANT && v.is_one() {
                return Some(i);
            }
        }
        if sum.values().any(|v| v.bits() > self.bits) {
            return None;
        }
        self.remaining = self.remaining.checked_sub(1)?;
        let code = POLY + self.forms.len() as u32;
        self.forms.push(sum.into_iter().collect());
        Some(code)
    }

    fn finish(&mut self, expr: u32, inputs: &[u32]) -> Option<BigUint> {
        let result = self.compose(expr, (inputs, &[]), ZERO, Action::Substitute);
        if !self.enabled {
            return None;
        }
        if result >= POLY {
            if let Some((CONSTANT, n)) = self.forms[(result - POLY) as usize].last() {
                return Some(n.clone());
            }
        }
        Some(BigUint::zero())
    }
}

#[derive(Clone, Copy, Default)]
struct Width {
    slots: usize,
    costs: usize,
}

#[derive(Default)]
struct Env {
    head: usize,
    tail: usize,
    width: Width,
}

#[derive(Default)]
struct Closure {
    body: Id,
    env: usize,
    width: Width,
}

struct Row {
    shape: usize,
    slots: Slots,
    costs: Codes,
}

type Index = usize;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Query {
    Eval(Id, usize),
    Finish(usize),
}

enum Job {
    Ask(Query),
    Save(Query),
    Argument(Id, usize),
    Function(Index),
    Apply(Index, Index),
    Close(usize),
    Bind(Index, Index),
}

struct State<'a> {
    syntax: &'a [Term],
    envs: Vec<Env>,
    cons: HashMap<(usize, usize), usize>,
    closures: Vec<Closure>,
    cache: HashMap<Query, Option<Index>>,
    rows: Vec<Row>,
    slots_left: usize,
    costs: Costs,
}

impl<'a> State<'a> {
    fn new(syntax: &'a [Term], max_bits: u64) -> Self {
        Self {
            syntax,
            envs: vec![Env::default()],
            cons: HashMap::new(),
            closures: vec![Closure {
                width: Width { slots: 1, costs: 1 },
                ..Closure::default()
            }],
            cache: HashMap::new(),
            rows: Vec::new(),
            slots_left: MAX_SLOT_IDS,
            costs: Costs::new(max_bits),
        }
    }

    fn extend(&mut self, head: usize, tail: usize) -> Option<usize> {
        if let Some(&j) = self.cons.get(&(head, tail)) {
            return Some(j);
        }
        let a = self.closures[head].width;
        let b = self.envs[tail].width;
        let width = Width {
            slots: a.slots.checked_add(b.slots)?,
            costs: self.costs.width(a.costs + b.costs),
        };
        let id = self.envs.len();
        self.envs.push(Env { head, tail, width });
        self.cons.insert((head, tail), id);
        Some(id)
    }

    fn push(&mut self, row: Row) -> Option<Index> {
        let i = self.rows.len();
        self.slots_left = self.slots_left.checked_sub(row.slots.len())?;
        self.rows.push(row);
        Some(i)
    }

    fn var(&mut self, offset: Id, env: usize, b: &mut Builder) -> Option<Index> {
        b.spend(offset as usize)?;
        let mut current = env;
        for _ in 0..offset {
            current = self.envs[current].tail;
        }
        if current == 0 {
            return None;
        }
        let shape = self.envs[current].head;
        let width = self.closures[shape].width;
        let outer = self.envs[env].width;
        let rest = self.envs[current].width;
        let slots = params(b, outer.slots - rest.slots, width.slots)?;
        let mut costs = Codes::new();
        if self.costs.reserve(width.costs, b)? {
            let from = outer.costs - rest.costs;
            costs.extend(from as u32..(from + width.costs) as u32);
        }
        self.push(Row {
            shape,
            slots,
            costs,
        })
    }

    fn lambda(&mut self, body: Id, env: usize, b: &mut Builder) -> Option<Index> {
        let mut width = self.envs[env].width;
        let slots = params(b, 0, width.slots)?;
        let mut costs = Codes::new();
        width.costs = self.costs.width(width.costs + 1);
        if self.costs.reserve(width.costs, b)? {
            costs.push(ZERO);
            costs.extend(0..(width.costs - 1) as u32);
        }
        let shape = self.closures.len();
        self.closures.push(Closure { body, env, width });
        self.push(Row {
            shape,
            slots,
            costs,
        })
    }

    fn apply(&mut self, fun: Index, arg: Index, body: Index, b: &mut Builder) -> Option<Index> {
        let f = &self.rows[fun];
        let a = &self.rows[arg];
        let r = &self.rows[body];
        let mut slots = Slots::new();
        let mut costs = Codes::new();
        if f.shape == 0 {
            let right = b.call(r.slots[0], &a.slots)?;
            slots.push(b.app(f.slots[0], right)?);
            if self.costs.reserve(1, b)? {
                costs.push(self.costs.compose(
                    r.costs[0],
                    (&a.costs, &[]),
                    f.costs[0],
                    Action::Substitute,
                ));
            }
        } else {
            b.spend(a.slots.len() + f.slots.len() + r.slots.len())?;
            let mut args = Slots::with_capacity(a.slots.len() + f.slots.len());
            args.extend_from_slice(&a.slots);
            args.extend_from_slice(&f.slots);
            for &j in &r.slots {
                slots.push(b.call(j, &args)?);
            }
            if self.costs.reserve(r.costs.len(), b)? {
                let inputs = (&a.costs[..], &f.costs[1..]);
                costs.reserve(r.costs.len());
                costs.push(
                    self.costs
                        .compose(r.costs[0], inputs, f.costs[0], Action::Beta),
                );
                for &j in &r.costs[1..] {
                    costs.push(self.costs.compose(j, inputs, ZERO, Action::Substitute));
                }
            }
        }
        self.push(Row {
            shape: r.shape,
            slots,
            costs,
        })
    }

    fn bind(&mut self, cl: usize, eval: Index, fin: Index, b: &mut Builder) -> Option<Index> {
        let x = &self.rows[eval];
        let y = &self.rows[fin];
        let width = self.closures[cl].width;
        b.spend(width.slots.checked_add(x.slots.len())?)?;
        let mut env = Slots::new();
        env.push(b.var(0)?);
        for i in 0..u32::try_from(width.slots).ok()? {
            env.push(b.param(i)?);
        }
        let mut args = Slots::new();
        for &i in &x.slots {
            args.push(b.call(i, &env)?);
        }
        let body = b.call(y.slots[0], &args)?;
        let slots = smallvec![b.lam(body)?];
        let costs = if self.costs.reserve(1, b)? {
            smallvec![self
                .costs
                .compose(y.costs[0], (&x.costs, &[]), ZERO, Action::Bind)]
        } else {
            Codes::new()
        };
        self.push(Row {
            shape: 0,
            slots,
            costs,
        })
    }

    fn run(&mut self, query: Query, b: &mut Builder) -> Option<Index> {
        use Job::*;
        use Query::*;
        let mut stack = vec![Ask(query)];
        let mut ans = 0;
        while let Some(job) = stack.pop() {
            match job {
                Ask(key) => {
                    b.spend(1)?;
                    if let Some(&saved) = self.cache.get(&key) {
                        ans = saved?;
                        continue;
                    }
                    if self.cache.len() >= MAX_QUERIES {
                        return None;
                    }
                    self.cache.insert(key, None);
                    stack.push(Save(key));
                    match key {
                        Eval(t, env) => match self.syntax[t as usize] {
                            Term::Var(i) => ans = self.var(i, env, b)?,
                            Term::Lam(body) => ans = self.lambda(body, env, b)?,
                            Term::App(f, a) => {
                                stack.push(Argument(a, env));
                                stack.push(Ask(Eval(f, env)));
                            }
                        },
                        Finish(0) => {
                            ans = self.push(Row {
                                shape: 0,
                                slots: smallvec![b.param(0)?],
                                costs: smallvec![0],
                            })?;
                        }
                        Finish(i) => {
                            let Closure { body, env, .. } = self.closures[i];
                            let inner = self.extend(0, env)?;
                            stack.push(Close(i));
                            stack.push(Ask(Eval(body, inner)));
                        }
                    }
                }
                Save(key) => {
                    self.cache.insert(key, Some(ans));
                }
                Argument(a, env) => {
                    stack.push(Function(ans));
                    stack.push(Ask(Eval(a, env)));
                }
                Function(f) => {
                    let i = self.rows[f].shape;
                    let j = self.rows[ans].shape;
                    let next = if i == 0 {
                        Finish(j)
                    } else {
                        let Closure { body, env, .. } = self.closures[i];
                        Eval(body, self.extend(j, env)?)
                    };
                    stack.push(Apply(f, ans));
                    stack.push(Ask(next));
                }
                Apply(f, a) => ans = self.apply(f, a, ans, b)?,
                Close(i) => {
                    stack.push(Bind(i, ans));
                    stack.push(Ask(Finish(self.rows[ans].shape)));
                }
                Bind(cl, x) => ans = self.bind(cl, x, ans, b)?,
            }
        }
        Some(ans)
    }
}

fn params(b: &mut Builder, start: usize, count: usize) -> Option<Slots> {
    if count > MAX_WIDTH {
        return None;
    }
    b.spend(count)?;
    let end = u32::try_from(start.checked_add(count)?).ok()?;
    (start as u32..end).map(|i| b.param(i)).collect()
}

pub(super) fn compile(
    terms: &[Term],
    root: Id,
    builder: &mut Builder,
) -> Option<(Id, Option<BigUint>)> {
    let mut state = State::new(terms, builder.max_bits);
    let mut env = 0;
    let context = builder.context;
    if context > MAX_WIDTH {
        return None;
    }
    builder.spend(context)?;
    for _ in 0..context {
        env = state.extend(0, env)?;
    }
    let i = state.run(Query::Eval(root, env), builder)?;
    let j = state.run(Query::Finish(state.rows[i].shape), builder)?;
    let value = &state.rows[i];
    let fin = &state.rows[j];
    let raw = builder.call(fin.slots[0], &value.slots)?;
    let result = if context == 0 {
        raw
    } else {
        let vars = (0..u32::try_from(context).ok()?)
            .map(|i| builder.var(i))
            .collect::<Option<Slots>>()?;
        builder.call(raw, &vars)?
    };
    let steps = if state.costs.enabled {
        state.costs.finish(fin.costs[0], &value.costs)
    } else {
        None
    };
    Some((result, steps))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        grammar::{Budget, Normal},
        Engine, Rank,
    };
    use Term::*;

    fn bare(terms: &[Term], context: usize, work: usize, bits: u64) -> Option<Normal> {
        let mut b = Builder::new(work, bits);
        b.context = context;
        let (root, steps) = compile(terms, terms.len() as Id - 1, &mut b)?;
        let rules = b.compact(root)?;
        let (nodes, binders, height) =
            super::super::metrics::measure_with(&rules, bits, &mut b.fuel)?;
        Some(Normal {
            rules,
            nodes,
            binders,
            height,
            steps,
            work: b.fuel.used(),
            method: "closure",
            context: context as u64,
        })
    }

    #[test]
    fn neutral_open_arguments_and_limits() {
        let terms = [
            Var(0),
            Var(1),
            App(0, 1),
            Lam(2),
            Lam(3),
            Lam(0),
            App(5, 0),
            App(4, 6),
        ];
        let g = bare(&terms, 1, 1000, 64).unwrap();
        assert_eq!(g.steps, Some(2u32.into()));
        assert_eq!(g.prefix(20, 100).unwrap(), [0, 1, 2, 3]);

        let omega = [Var(0), App(0, 0), Lam(1), App(2, 2)];
        assert!(bare(&omega, 0, 100, 64).is_none());
    }

    #[test]
    fn direct_closures_match_dag_without_shortcuts() {
        let mut graph = crate::dag::Graph::default();
        let mut tree = Vec::new();
        let mut count = 0;
        for context in [0, 3] {
            for n in (0..128).chain((1..=128).map(|k| k * 2654435761 % 100_000_000)) {
                Rank::Small(n).decode(context, &mut tree).unwrap();
                let Some(root) = graph.prepare(&tree, context, 4096) else {
                    continue;
                };
                let Some(g) = bare(graph.terms(), context as usize, 4096, 128) else {
                    continue;
                };
                let Some(dag) = graph.prepared(root, 4096) else {
                    continue;
                };
                let d = super::super::from_dag(dag, 128, context).unwrap();
                assert_eq!(
                    (&g.steps, &g.nodes, &g.binders, &g.height),
                    (&d.steps, &d.nodes, &d.binders, &d.height),
                    "LID {n} ctx={context}"
                );
                assert_eq!(g.prefix(1024, 65_536), d.prefix(1024, 65_536));
                count += 1;
            }
        }
        assert!(count >= 450);
    }

    #[test]
    fn large_neutral_measurements() {
        let mut engine = Engine::default();
        for (n, height, nodes, binders, steps, nb, sb) in [
            (
                23_587_641,
                1678u32,
                397_214_089u32,
                134_803_353u32,
                884_299_215u32,
                148,
                144,
            ),
            (
                90_432_969,
                142_717,
                730_067_754,
                537_230_366,
                870_684_778,
                34_290,
                34_285,
            ),
            (
                97_260_945,
                236_070,
                520_103_279,
                277_420_605,
                564_525_394,
                17_556,
                17_552,
            ),
        ] {
            let g = engine
                .normalize_compact(&Rank::Small(n), 0, Budget::default())
                .unwrap_or_else(|| panic!("LID {n}"));
            let p = g.steps.unwrap_or_else(|| panic!("cost {n}"));
            let m = 1_000_000_007u32;
            assert_eq!(g.height, height.into());
            assert_eq!((g.nodes.bits(), p.bits()), (nb, sb));
            assert_eq!(g.nodes % m, nodes.into());
            assert_eq!(g.binders % m, binders.into());
            assert_eq!(p % m, steps.into());
        }
    }
}
