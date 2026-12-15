//! Exact equivalence-class partitioning across compact grammars and symbolic iteration towers.

use super::{symbolic, Budget, Engine, Normal, Rank, Rule, Symbol};
use num_bigint::BigUint;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use std::collections::HashMap;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Atom {
    Var(u32),
    Slot(u32, u32),
}

#[derive(Clone, Copy)]
struct Chain {
    head: Option<Atom>,
    tail: Atom,
}

impl Chain {
    fn leaf(tail: Atom) -> Self {
        Self { head: None, tail }
    }

    fn prepend(mut self, f: Atom) -> Option<Self> {
        if self.head.is_some_and(|h| h != f) {
            return None;
        }
        self.head = Some(f);
        Some(self)
    }

    fn map(self, f: impl Fn(Atom) -> Atom) -> Self {
        Self {
            head: self.head.map(&f),
            tail: f(self.tail),
        }
    }
}

fn church(f: &Normal) -> bool {
    use Atom::*;
    if f.binders < BigUint::from(2u8) {
        return false;
    }
    let mut rows: Vec<Option<Chain>> = Vec::new();
    for r in f.rules() {
        let at = |i: u32| rows[i as usize];
        let value = (|| {
            Some(match r {
                Rule::Var(i) => Chain::leaf(Var(*i)),
                Rule::Param(i) => Chain::leaf(Slot(*i, 0)),
                Rule::Lam(b) => at(*b)?.map(|x| match x {
                    Slot(i, d) => Slot(i, d + 1),
                    v => v,
                }),
                Rule::App(a, b) | Rule::Rep(_, a, b) => {
                    if at(*a)?.head.is_some() || !neutral(f.rules(), *b) {
                        return None;
                    }
                    at(*b)?.prepend(at(*a)?.tail)?
                }
                Rule::Call(b, args) => {
                    let c = at(*b)?;
                    let sub = |x: Atom| match x {
                        Var(i) => Some(Chain::leaf(Var(i))),
                        Slot(i, d) => Some(at(args[i as usize])?.map(|v| match v {
                            Var(k) => Var(k.saturating_add(d)),
                            Slot(j, k) => Slot(j, k.saturating_add(d)),
                        })),
                    };
                    let tail = sub(c.tail)?;
                    if let Some(h) = c.head {
                        let head = sub(h)?;
                        if head.head.is_some() {
                            return None;
                        }
                        tail.prepend(head.tail)?
                    } else {
                        tail
                    }
                }
            })
        })();
        rows.push(value);
    }
    matches!(
        rows.last(),
        Some(Some(Chain {
            head: Some(Var(1)),
            tail: Var(0)
        }))
    )
}

fn neutral(rules: &[Rule], mut id: u32) -> bool {
    loop {
        match rules[id as usize] {
            Rule::Lam(_) => return false,
            Rule::Call(b, _) => id = b,
            _ => return true,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Class {
    pub representative: usize,
    pub ambiguous: bool,
    pub method: &'static str,
    pub steps: Option<BigUint>,
    pub nodes: Option<BigUint>,
    pub binders: Option<BigUint>,
    pub height: Option<BigUint>,
    pub symbol: Option<Symbol>,
    pub rules: usize,
    pub work: usize,
}

impl Class {
    fn new(index: usize, f: &Normal) -> Self {
        Self {
            representative: index,
            ambiguous: false,
            method: f.method,
            steps: f.steps.clone(),
            nodes: Some(f.nodes.clone()),
            binders: Some(f.binders.clone()),
            height: Some(f.height.clone()),
            symbol: None,
            rules: f.rules.len(),
            work: f.work,
        }
    }
}

enum Candidate {
    Form(Normal),
    Symbolic(Symbol, usize),
}

impl Engine {
    fn candidate(
        &mut self,
        n: &Rank,
        context: u64,
        bits: u64,
        quotas: &[usize],
    ) -> Option<(usize, Candidate)> {
        let work = *quotas.first()?;
        let (root, symbol) = if context == 0 {
            self.prepare_symbol(n, Budget { work, bits })
                .map_or((None, None), |(id, s)| (Some(id), s))
        } else {
            (None, None)
        };
        if let Some((s, cost)) = symbol {
            let size = s
                .count()
                .bits_lower_bound()
                .max(s.dead_lams().bits_lower_bound());
            if size <= 8192 && (s.template().is_none() || size <= 64) {
                if let Some((_, f)) = self.compact_sequence(n, context, bits, &[work], root) {
                    return Some((work, Candidate::Form(f)));
                }
            }
            return Some((work, Candidate::Symbolic(s, cost)));
        }
        let (quota, f) = self.compact_sequence(n, context, bits, quotas, root)?;
        Some((quota, Candidate::Form(f)))
    }

    /// Find the smallest sufficient work quota for a single closed input rank,
    /// reusing this [`Engine`]'s internal buffers across calls.
    /// `quotas` must be sorted in strictly ascending order.
    pub fn first_compact_one(
        &mut self,
        n: &Rank,
        quotas: &[usize],
        bits: u64,
    ) -> Option<(usize, &'static str)> {
        quotas
            .chunk_by(|x, y| (*x).min(symbolic::CAP) == (*y).min(symbolic::CAP))
            .find_map(|q| {
                let (work, answer) = self.candidate(n, 0, bits, q)?;
                let method = match answer {
                    Candidate::Form(f) => f.method,
                    Candidate::Symbolic(..) => "symbolic",
                };
                Some((work, method))
            })
    }
}

/// Find the smallest sufficient work quota for each closed input rank.
pub fn first_compact(
    inputs: &[Rank],
    mut quotas: Vec<usize>,
    bits: u64,
    parallel: bool,
) -> Vec<Option<(usize, &'static str)>> {
    quotas.sort_unstable();
    quotas.dedup();
    let reduce = |e: &mut Engine, n: &Rank| e.first_compact_one(n, &quotas, bits);
    #[cfg(not(target_arch = "wasm32"))]
    if parallel && inputs.len() > 1 {
        return inputs
            .par_iter()
            .with_min_len(if inputs.len() >= 256 { 8 } else { 1 })
            .map_init(Engine::default, reduce)
            .collect();
    }
    let _ = parallel;
    let mut engine = Engine::default();
    inputs.iter().map(|n| reduce(&mut engine, n)).collect()
}

/// Partition input ranks into exact normal-form equivalence classes.
/// Only verified structural equality merges two candidates; unresolved ties set `ambiguous = true`.
pub fn classify(
    inputs: &[Rank],
    context: u64,
    budget: Budget,
    length: usize,
    parallel: bool,
) -> Vec<Option<Class>> {
    let mut ids = HashMap::new();
    let mut unique = Vec::new();
    let indices: Vec<_> = inputs
        .iter()
        .enumerate()
        .map(|(i, x)| {
            *ids.entry(x).or_insert_with(|| {
                unique.push(i);
                unique.len() - 1
            })
        })
        .collect();
    let reduce = |e: &mut Engine, i: &usize| match e.candidate(
        &inputs[*i],
        context,
        budget.bits,
        &[budget.work],
    ) {
        Some((_, Candidate::Form(f))) => (Some(f), None),
        Some((_, Candidate::Symbolic(s, cost))) => (None, Some((s, cost))),
        None => (None, None),
    };
    #[cfg(not(target_arch = "wasm32"))]
    let answers: Vec<_> = if parallel && unique.len() > 1 {
        unique
            .par_iter()
            .map_init(Engine::default, reduce)
            .collect()
    } else {
        let mut engine = Engine::default();
        unique.iter().map(|i| reduce(&mut engine, i)).collect()
    };
    #[cfg(target_arch = "wasm32")]
    let answers: Vec<_> = {
        let _ = parallel;
        let mut engine = Engine::default();
        unique.iter().map(|i| reduce(&mut engine, i)).collect()
    };
    let (forms, symbols): (Vec<_>, Vec<_>) = answers.into_iter().unzip();
    let mut measures = HashMap::new();
    let mut symbolic = HashMap::new();
    let mut result: Vec<_> = forms
        .iter()
        .enumerate()
        .map(|(i, x)| {
            if let Some((s, work)) = &symbols[i] {
                return Some(Class {
                    representative: *symbolic.entry(s).or_insert(unique[i]),
                    ambiguous: false,
                    method: "symbolic",
                    steps: None,
                    nodes: None,
                    binders: None,
                    height: None,
                    rules: 0,
                    work: *work,
                    symbol: Some(s.clone()),
                });
            }
            let f = x.as_ref()?;
            measures
                .entry((&f.nodes, &f.binders, &f.height))
                .or_insert_with(Vec::new)
                .push(i);
            Some(Class::new(unique[i], f))
        })
        .collect();

    for group in measures.values().filter(|v| v.len() > 1) {
        let mut by_rules: HashMap<&[Rule], usize> = HashMap::new();
        let mut candidates = Vec::new();
        for &i in group {
            let f = forms[i].as_ref().unwrap();
            let first = *by_rules.entry(f.rules()).or_insert(i);
            if first == i {
                candidates.push(i);
            } else {
                result[i].as_mut().unwrap().representative = unique[first];
            }
        }
        if candidates.len() == 1 {
            continue;
        }
        let mut seen: HashMap<Vec<u64>, Vec<usize>> = HashMap::new();
        let mut failed = false;
        for i in candidates {
            let f = forms[i].as_ref().unwrap();
            let Some(tape) = f.prefix(length, budget.work) else {
                failed = true;
                continue;
            };
            seen.entry(tape).or_default().push(i);
        }
        for (tape, batch) in seen.into_iter().filter(|(_, v)| v.len() > 1) {
            let candidates: Vec<_> = batch.iter().map(|&i| forms[i].as_ref().unwrap()).collect();
            let f = candidates[0];
            if &f.nodes + &f.binders == BigUint::from(tape.len())
                || candidates.iter().all(|f| church(f))
            {
                for &i in &batch[1..] {
                    result[i].as_mut().unwrap().representative = unique[batch[0]];
                }
            } else if let Some(roots) = super::canonical::roots(&candidates, budget.work) {
                let mut first = HashMap::new();
                for (id, i) in roots.into_iter().zip(batch) {
                    result[i].as_mut().unwrap().representative =
                        *first.entry(id).or_insert(unique[i]);
                }
            } else {
                for i in batch {
                    result[i].as_mut().unwrap().ambiguous = true;
                }
            }
        }
        for &i in group {
            let j = by_rules[forms[i].as_ref().unwrap().rules()];
            let row = result[j].as_ref().unwrap();
            let (rep, ambiguous) = (row.representative, row.ambiguous);
            let dest = result[i].as_mut().unwrap();
            dest.representative = rep;
            dest.ambiguous = failed || ambiguous;
        }
    }
    if !symbolic.is_empty() {
        separate(&mut result, &symbolic, &forms, &unique);
    }
    indices.into_iter().map(|j| result[j].clone()).collect()
}

fn separate(
    rows: &mut [Option<Class>],
    symbols: &HashMap<&Symbol, usize>,
    forms: &[Option<Normal>],
    unique: &[usize],
) {
    use std::collections::HashSet;
    let mut ambiguous = HashSet::new();
    let mut groups = HashMap::new();
    let mut possible_church: HashMap<BigUint, Vec<usize>> = HashMap::new();
    let mut possible_other: HashMap<BigUint, Vec<(usize, &Symbol)>> = HashMap::new();
    let max_height = forms
        .iter()
        .flatten()
        .map(|f| f.height.bits())
        .max()
        .unwrap_or(0);
    for (&s, &i) in symbols {
        let n = s.count();
        let dl = s.dead_lams();
        let fingerprint = (
            s.core_tag(),
            dl.modulo(65521),
            dl.modulo(65519),
            s.measures_mod(65521),
            s.measures_mod(65519),
            s.measures_mod(65537),
            s.spine_mod(65521),
            s.spine_mod(65519),
        );
        groups
            .entry(fingerprint)
            .or_insert_with(Vec::new)
            .push((i, s));
        if n.bits_lower_bound().max(dl.bits_lower_bound()) <= max_height {
            if let Some(h) = s.height(max_height) {
                if s.is_church() {
                    possible_church.entry(h).or_default().push(i);
                } else {
                    possible_other.entry(h).or_default().push((i, s));
                }
            } else if max_height > 1 << 20 {
                ambiguous.insert(i);
                for row in rows.iter_mut().flatten().filter(|x| x.symbol.is_none()) {
                    row.ambiguous = true;
                }
            }
        }
    }

    let mut alias = HashMap::new();
    for mut group in groups.into_values().filter(|v| v.len() > 1) {
        if group[0].1.core_tag() == 3 {
            ambiguous.extend(group.iter().map(|e| e.0));
            continue;
        }
        group.sort_unstable_by_key(|x| x.0);
        let mut exact = HashMap::new();
        let mut structural = HashMap::new();
        let mut unavailable = Vec::new();
        let mut first = None;
        let mut uncertain = false;
        for &(i, s) in &group {
            let (body, k) = s.template().map(|t| t.primitive()).unwrap_or((&[], 1));
            if first.get_or_insert(body) != &body {
                uncertain = true;
            }
            let Some(count) = s.count().mul(&super::nat::Nat::new(k)) else {
                uncertain = true;
                continue;
            };
            if let (Some(dv), Some(cv)) = (s.dead_lams().value(65_536), count.value(65_536)) {
                alias.insert(i, *exact.entry((dv, body, cv)).or_insert(i));
            } else {
                let key = (s.dead_lams().clone(), body, count);
                let r = *structural.entry(key).or_insert(i);
                alias.insert(i, r);
                unavailable.push(i);
            }
        }
        if uncertain {
            ambiguous.extend(group.iter().map(|e| e.0));
        } else if structural.len() > 1 {
            ambiguous.extend(unavailable);
        }
    }

    if !possible_church.is_empty() || !possible_other.is_empty() {
        let rem65521 = |x: &BigUint| u32::try_from(x % 65521u32).unwrap();
        for (i, f) in forms.iter().enumerate() {
            let Some(f) = f else { continue };
            let row = rows[i].as_mut().unwrap();
            if let Some(entries) = possible_other.get(&f.height) {
                let fm = (
                    rem65521(&f.nodes),
                    rem65521(&f.binders),
                    rem65521(&f.height),
                );
                for &(id, s) in entries {
                    if s.measures_mod(65521) != Some(fm) {
                        continue;
                    }
                    if s.template().is_some()
                        && s.dead_lams().small() == Some(0)
                        && !matches!(f.token("0", 1_000_000), None | Some(1))
                    {
                        continue;
                    }
                    ambiguous.insert(id);
                    row.ambiguous = true;
                }
            }
            if f.binders == BigUint::from(2u8) {
                if let Some(ids) = possible_church.get(&f.height) {
                    if church(f) {
                        let rep = ids
                            .iter()
                            .copied()
                            .chain([row.representative])
                            .min()
                            .unwrap();
                        let rep = ids
                            .iter()
                            .filter_map(|k| alias.get(k))
                            .copied()
                            .fold(rep, usize::min);
                        for &id in ids {
                            alias.insert(id, rep);
                        }
                        alias.insert(row.representative, rep);
                    } else {
                        ambiguous.extend(ids);
                        row.ambiguous = true;
                    }
                }
            }
            debug_assert!(row.representative <= unique[i]);
        }
    }
    for row in rows.iter_mut().flatten() {
        row.ambiguous |= ambiguous.contains(&row.representative);
        while let Some(&next) = alias.get(&row.representative) {
            if next >= row.representative {
                break;
            }
            row.representative = next;
        }
    }
}
