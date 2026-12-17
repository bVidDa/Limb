//! Symbolic partial evaluation of closed Church-numeral, neutral-template, and
//! self-applied iterator towers.
//!
//! Strictly pure beta-calculus (zero eta); unrecognized operations yield to the general evaluator.

use super::{
    even_blocks::detect_even_block,
    nat::{Linear, Nat},
    self_iter::{HyperExpr, SizeRank, StepExpr},
    symbol::{const_literal, literal, SymbolCore, Template},
    Budget, Engine, Id, Rank, Symbol, Term,
};
use crate::Node;
use num_bigint::BigUint;
use std::collections::{HashMap, HashSet};
use std::{rc::Rc, sync::Arc};
use Term::*;

fn has_free(ts: &[Term], root: Id, target: u32, fuel: &mut usize) -> Option<bool> {
    let mut seen: HashSet<(Id, u32)> = HashSet::new();
    let mut stack = vec![(root, target)];
    while let Some((id, depth)) = stack.pop() {
        *fuel = fuel.checked_sub(1)?;
        if !seen.insert((id, depth)) {
            continue;
        }
        match ts[id as usize] {
            Var(i) if i == depth => return Some(true),
            Var(_) => {}
            Lam(b) => stack.push((b, depth.checked_add(1)?)),
            App(f, x) => {
                stack.push((x, depth));
                stack.push((f, depth));
            }
        }
    }
    Some(false)
}

#[derive(Clone)]
enum Value {
    Num(Linear),
    Const(Linear),
    Wrap(Linear, Rc<Value>),
    Closure(Id, Rc<Vec<Value>>),
    Repeat(Linear, Rc<Value>),
    Step(Arc<StepExpr>),
    StepRepeat(Arc<StepExpr>, Rc<Value>),
    F,
    X(Linear),
    Dead,
}
use Value::*;

enum Probe {
    Church(Linear),
    Const(Linear),
}

fn closed_closure_id(v: &Value) -> Option<Id> {
    match v {
        Closure(id, env) if env.iter().all(|e| matches!(e, Dead)) => Some(*id),
        _ => None,
    }
}

struct Eval<'a> {
    ts: &'a [Term],
    left: usize,
    probing: bool,
    parameter: bool,
    step_depth: u8,
    dead_cache: HashMap<Id, bool>,
}

impl Eval<'_> {
    fn spend(&mut self, cost: usize, depth: usize) -> Option<()> {
        self.left = self.left.checked_sub(cost)?;
        (depth <= 64).then_some(())
    }

    fn is_dead_lam(&mut self, body: Id) -> bool {
        if let Some(&res) = self.dead_cache.get(&body) {
            return res;
        }
        let budget = self.left.min(2048);
        let mut fuel = budget;
        let dead = matches!(has_free(self.ts, body, 0, &mut fuel), Some(false));
        self.left = self.left.saturating_sub(budget - fuel);
        self.dead_cache.insert(body, dead);
        dead
    }

    fn peel_dead(&mut self, mut v: Value, d: usize) -> Option<(Linear, Value)> {
        let mut dead = Linear::new(0);
        let mut steps = 0usize;
        loop {
            match v {
                Wrap(w, inner) => {
                    dead = dead.add(&w)?;
                    v = (*inner).clone();
                }
                Closure(body, ref env) if self.is_dead_lam(body) => {
                    steps += 1;
                    if steps > 64 {
                        return None;
                    }
                    dead = dead.add(&Linear::new(1))?;
                    let mut args = Vec::with_capacity(env.len() + 1);
                    args.extend(env.iter().cloned());
                    args.push(Dead);
                    v = self.eval(body, &Rc::new(args), d + 1)?;
                }
                _ => return Some((dead, v)),
            }
        }
    }

    fn eval(&mut self, id: Id, env: &Rc<Vec<Value>>, d: usize) -> Option<Value> {
        self.spend(1, d)?;
        match self.ts[id as usize] {
            Var(i) => {
                let v = env.get(env.len().checked_sub(i as usize + 1)?).cloned()?;
                (!matches!(v, Dead)).then_some(v)
            }
            Lam(b) => {
                if let Some(n) = literal(self.ts, id) {
                    Some(Num(Linear::new(n)))
                } else if let Some(m) = const_literal(self.ts, id) {
                    Some(Const(Linear::new(m)))
                } else {
                    Some(Closure(b, env.clone()))
                }
            }
            App(f, x) => {
                let a = self.eval(f, env, d + 1)?;
                let b = self.eval(x, env, d + 1)?;
                let result = self.apply(&a, b, d + 1)?;
                if matches!(result, Closure(..))
                    && !self.probing
                    && !self.parameter
                    && self.step_depth == 0
                {
                    match self.probe_value(&result, d + 1) {
                        Some(Probe::Church(n)) => return Some(Num(n)),
                        Some(Probe::Const(m)) => return Some(Const(m)),
                        None => {}
                    }
                }
                Some(result)
            }
        }
    }

    fn probe_value(&mut self, v: &Value, d: usize) -> Option<Probe> {
        if self.probing {
            return None;
        }
        self.probing = true;
        let result = (|| {
            let mid = self.apply(v, F, d + 1)?;
            match mid {
                F => return Some(Probe::Const(Linear::new(0))),
                Wrap(ref m, ref inner) if matches!(&**inner, F) => {
                    return Some(Probe::Const(m.clone()));
                }
                X(_) | Dead | Step(_) | StepRepeat(..) => return None,
                Closure(body, _) if self.is_dead_lam(body) => {
                    let (dl, inner) = self.peel_dead(mid, d + 1)?;
                    return matches!(inner, F).then_some(Probe::Const(dl));
                }
                _ => {}
            }
            match self.apply(&mid, X(Linear::new(0)), d + 1)? {
                X(n) => Some(Probe::Church(n)),
                _ => None,
            }
        })();
        self.probing = false;
        result
    }

    fn probe(&mut self, v: &Value, d: usize) -> Option<Linear> {
        match self.probe_value(v, d)? {
            Probe::Church(n) => Some(n),
            Probe::Const(_) => None,
        }
    }

    /// Pure-beta symbolic probe of a closure `g` on a positive Church numeral `Var` (`n >= 1`).
    fn probe_step(&mut self, g: &Value, d: usize) -> Option<Arc<StepExpr>> {
        if self.probing || self.step_depth >= 2 {
            return None;
        }
        self.step_depth += 1;
        let res = match self.apply(g, Step(StepExpr::var()), d + 1) {
            Some(Step(expr)) if expr.is_positive() => Some(expr),
            Some(Num(lin)) => {
                let c = lin.exact()?;
                (c.small() != Some(0)).then(|| StepExpr::constant(c.clone()))
            }
            _ => None,
        };
        self.step_depth -= 1;
        res
    }

    fn iterate(&mut self, g: &Value, k: &Linear, x: &Value, d: usize) -> Option<Value> {
        if self.probing || self.parameter || self.step_depth > 0 {
            return None;
        }
        let k = k.exact()?;
        let Num(start) = x else { return None };
        let start = start.exact()?;
        self.parameter = true;
        let result = (|| {
            let variable = Linear {
                a: Nat::new(1),
                b: Nat::new(0),
            };
            let u = self.apply(g, Num(variable), d + 1)?;
            let transform = if let Num(v) = u {
                v
            } else {
                self.probe(&u, d + 1)?
            };
            Some(Num(transform.iterate(k, start)?))
        })();
        self.parameter = false;
        result
    }

    /// Super-linear pure-beta iteration `Repeat(k, g) c_start -> c_{f^k(start)}` (`start >= 1`).
    fn iterate_step(&mut self, g: &Value, k: &Linear, x: &Value, d: usize) -> Option<Value> {
        if self.probing || self.parameter || self.step_depth > 0 {
            return None;
        }
        let k = k.exact()?;
        if k.small() == Some(0) {
            return None;
        }
        let Num(start) = x else { return None };
        let start = start.exact()?;
        if start.small() == Some(0) {
            return None;
        }
        let step = self.probe_step(g, d)?;
        if step.tower_delta() == 0 {
            return None;
        }
        let hyper = HyperExpr::Iter {
            step,
            count: k.clone(),
            seed: start.clone(),
        };
        if hyper.size_rank() <= SizeRank::Exact(BigUint::from(u64::MAX)) {
            return None;
        }
        Some(Num(Linear::constant(Nat::hyper(hyper))))
    }

    /// Pure-beta self-iteration `Repeat(k, g) g` or `Repeat(k, g) (Repeat(m, g))`.
    fn self_iterate(&mut self, g: &Value, k: &Linear, x: &Value, d: usize) -> Option<Value> {
        if self.probing || self.parameter || self.step_depth > 0 {
            return None;
        }
        let gid = closed_closure_id(g)?;
        let k_nat = k.exact()?;
        if k_nat.small() == Some(0) {
            return None;
        }
        let (steps, steps_minus, start) = if closed_closure_id(x) == Some(gid) {
            // Pure beta: unfold 1 concrete step `g g` first (never assume `g = Repeat(1, g)`).
            let y1 = self.apply(g, x.clone(), d + 1)?;
            if k_nat.small() == Some(1) {
                return Some(y1);
            }
            let Repeat(m1, g1) = y1 else { return None };
            if closed_closure_id(&g1) != Some(gid) {
                return None;
            }
            let start = m1.exact()?.clone();
            if start.small() == Some(0) {
                return None;
            }
            (k_nat.clone(), 1u64, start)
        } else if let Repeat(m1, g1) = x {
            if closed_closure_id(g1) != Some(gid) {
                return None;
            }
            let start = m1.exact()?.clone();
            if start.small() == Some(0) {
                return None;
            }
            (k_nat.clone(), 0u64, start)
        } else {
            return None;
        };

        self.step_depth += 1;
        let probed = self.apply(g, StepRepeat(StepExpr::var(), Rc::new(g.clone())), d + 1);
        self.step_depth -= 1;
        let Some(StepRepeat(next_m, g_out)) = probed else {
            return None;
        };
        if closed_closure_id(&g_out) != Some(gid) || !next_m.is_positive() {
            return None;
        }
        let hyper = HyperExpr::SelfIter {
            next_m,
            steps,
            steps_minus,
            start,
        };
        if hyper.size_rank() <= SizeRank::Exact(BigUint::from(u64::MAX)) {
            return None;
        }
        Some(Repeat(
            Linear::constant(Nat::hyper(hyper)),
            Rc::new(g.clone()),
        ))
    }

    fn apply(&mut self, f: &Value, x: Value, d: usize) -> Option<Value> {
        self.spend(1, d)?;
        match f {
            Closure(body, env) => {
                self.spend(env.len(), d)?;
                let mut args = Vec::with_capacity(env.len() + 1);
                args.extend(env.iter().cloned());
                args.push(x);
                self.eval(*body, &Rc::new(args), d + 1)
            }
            F => match x {
                X(n) => Some(X(n.add(&Linear::new(1))?)),
                _ => None,
            },
            X(_) | Dead => None,
            Const(m) => {
                if m.small() == Some(0) {
                    Some(x)
                } else if m.positive() {
                    Some(Wrap(m.clone(), Rc::new(x)))
                } else {
                    None
                }
            }
            Wrap(w, v) => {
                if w.small() == Some(1) {
                    Some((**v).clone())
                } else if w.exact().is_some() || w.b.small().is_none_or(|b| b >= 2) {
                    Some(Wrap(w.sub_one()?, v.clone()))
                } else {
                    None
                }
            }
            Step(a) => {
                // Pure beta: `c_0 x -> I` (NEVER `c_1`!). `c_a c_b ->* c_{b^a}` ONLY when `a >= 1`!
                if matches!(**a, StepExpr::Const(ref c) if c.small() == Some(0)) {
                    return Some(Const(Linear::new(0)));
                }
                if !a.is_positive() {
                    return None;
                }
                match x {
                    Num(n) => Some(Step(StepExpr::pow(
                        StepExpr::constant(n.exact()?.clone()),
                        a.clone(),
                    ))),
                    Step(b) => Some(Step(StepExpr::pow(b, a.clone()))),
                    Repeat(m, g) => Some(StepRepeat(
                        StepExpr::mul(StepExpr::constant(m.exact()?.clone()), a.clone()),
                        g,
                    )),
                    StepRepeat(m, g) => Some(StepRepeat(StepExpr::mul(m, a.clone()), g)),
                    Closure(..) if !self.probing => {
                        if let Some(Probe::Church(n)) = self.probe_value(&x, d) {
                            return Some(Step(StepExpr::pow(
                                StepExpr::constant(n.exact()?.clone()),
                                a.clone(),
                            )));
                        }
                        Some(StepRepeat(a.clone(), Rc::new(x)))
                    }
                    _ => None,
                }
            }
            StepRepeat(k, g) => {
                if !k.is_positive() {
                    return None;
                }
                let Num(seed) = x else { return None };
                let seed = seed.exact()?;
                if seed.small() == Some(0) {
                    return None;
                }
                let step = self.probe_step(g, d)?;
                Some(Step(Arc::new(StepExpr::Iter {
                    step,
                    count: k.clone(),
                    seed: seed.clone(),
                })))
            }
            Num(k) => {
                if k.small() == Some(0) {
                    return Some(Const(Linear::new(0)));
                }
                match x {
                    Num(n) => Some(Num(n.pow(k)?)),
                    Step(b) if k.positive() => Some(Step(StepExpr::pow(
                        b,
                        StepExpr::constant(k.exact()?.clone()),
                    ))),
                    StepRepeat(m, g) if k.positive() => Some(StepRepeat(
                        StepExpr::mul(m, StepExpr::constant(k.exact()?.clone())),
                        g,
                    )),
                    Const(m) => Some(Const(m.mul(k)?)),
                    Repeat(m, g) => Some(Repeat(m.mul(k)?, g)),
                    Wrap(w, v) if k.positive() => Some(Wrap(w, v)),
                    Closure(body, _) if k.positive() && self.is_dead_lam(body) => Some(x),
                    Closure(..) if !self.probing && k.positive() => {
                        if let Some(p) = self.probe_value(&x, d) {
                            return match p {
                                Probe::Church(n) => Some(Num(n.pow(k)?)),
                                Probe::Const(m) => Some(Const(m.mul(k)?)),
                            };
                        }
                        Some(Repeat(k.clone(), Rc::new(x)))
                    }
                    _ => Some(Repeat(k.clone(), Rc::new(x))),
                }
            }
            Repeat(k, g) => {
                if k.small() == Some(0) {
                    return Some(x);
                }
                if let (F, X(n)) = (&**g, &x) {
                    return Some(X(k.add(n)?));
                }
                if let Const(m) = &**g {
                    let km = m.mul(k)?;
                    return self.apply(&Const(km), x, d + 1);
                }
                if k.positive() {
                    match &**g {
                        Wrap(..) => return self.apply(g, x, d + 1),
                        Closure(body, env) if self.is_dead_lam(*body) => {
                            self.spend(env.len(), d)?;
                            let mut args = Vec::with_capacity(env.len() + 1);
                            args.extend(env.iter().cloned());
                            args.push(Dead);
                            return self.eval(*body, &Rc::new(args), d + 1);
                        }
                        _ => {}
                    }
                }
                if k.small().is_none_or(|n| n > 4) {
                    if let Some(y) = self.iterate(g, k, &x, d) {
                        return Some(y);
                    }
                    if let Some(y) = self.iterate_step(g, k, &x, d) {
                        return Some(y);
                    }
                }
                if k.small().is_none_or(|n| n >= 2) {
                    if let Some(y) = self.self_iterate(g, k, &x, d) {
                        return Some(y);
                    }
                }
                let count = k.small()?;
                if count > 128 {
                    return None;
                }
                let mut y = x;
                for _ in 0..count {
                    y = self.apply(g, y, d + 1)?;
                }
                Some(y)
            }
        }
    }

    fn finish(&mut self, v: Value, depth: u8) -> Option<Symbol> {
        let (dead, cur) = self.peel_dead(v, 0)?;
        let dl = dead.exact()?.clone();
        match cur {
            Num(n) => Symbol::wrapped(dl, SymbolCore::Church(n.exact()?.clone())),
            Const(m) => Symbol::wrapped(dl, SymbolCore::Const(m.exact()?.clone())),
            Repeat(ref n, ref g) => {
                if let Closure(id, env) = &**g {
                    if env.iter().all(|e| matches!(e, Dead)) && n.small() != Some(0) {
                        if let Some(t) = Template::read(self.ts, *id) {
                            return Symbol::wrapped(
                                dl,
                                SymbolCore::Iterate(Arc::new(t), n.exact()?.clone()),
                            );
                        }
                    }
                }
                match self.probe_value(&cur, 0)? {
                    Probe::Church(k) => Symbol::wrapped(dl, SymbolCore::Church(k.exact()?.clone())),
                    Probe::Const(m) => Symbol::wrapped(dl, SymbolCore::Const(m.exact()?.clone())),
                }
            }
            other => {
                if let Some(p) = self.probe_value(&other, 0) {
                    return match p {
                        Probe::Church(k) => {
                            Symbol::wrapped(dl, SymbolCore::Church(k.exact()?.clone()))
                        }
                        Probe::Const(m) => {
                            Symbol::wrapped(dl, SymbolCore::Const(m.exact()?.clone()))
                        }
                    };
                }
                if depth < 8 {
                    if let Closure(body, env) = other {
                        if let App(f, m) = self.ts[body as usize] {
                            if self.ts[f as usize] == Var(0) && self.is_dead_lam(m) {
                                let mut args = Vec::with_capacity(env.len() + 1);
                                args.extend(env.iter().cloned());
                                args.push(Dead);
                                let mv = self.eval(m, &Rc::new(args), depth as usize + 1)?;
                                let inner = self.finish(mv, depth + 1)?;
                                return Symbol::wrapped(
                                    dl,
                                    SymbolCore::NeutralWrap(Arc::new(inner)),
                                );
                            }
                        }
                    }
                }
                None
            }
        }
    }
}

pub(super) const CAP: usize = 8192;

impl Engine {
    /// Analyze a closed rank into a symbolic Church numeral or iteration tower if recognizable.
    pub fn symbolic(&mut self, n: &Rank, budget: Budget) -> Option<(Symbol, usize)> {
        self.prepare_symbol(n, budget)?.1
    }

    /// Analyze a closed preorder `Node` slice into a symbolic Church numeral or iteration tower
    /// directly without LID encoding.
    pub fn symbolic_tree(&mut self, tree: &[Node], budget: Budget) -> Option<(Symbol, usize)> {
        if budget.work == 0 || budget.bits == 0 {
            return None;
        }
        let graph = self.graph.get_or_insert_with(Box::default);
        let cap = budget.work.min(CAP);
        let root = graph.prepare(tree, 0, cap)?;
        let mut ev = Eval {
            ts: graph.terms(),
            left: cap.checked_sub(graph.spent())?,
            probing: false,
            parameter: false,
            step_depth: 0,
            dead_cache: HashMap::new(),
        };
        let symbol = ev
            .eval(root, &Rc::default(), 0)
            .and_then(|v| ev.finish(v, 0))
            .or_else(|| detect_even_block(graph.terms(), root));
        let spent = cap - ev.left;
        if graph.large() {
            self.graph = None;
        }
        symbol.map(|s| (s, spent))
    }

    pub(super) fn prepare_symbol(
        &mut self,
        n: &Rank,
        budget: Budget,
    ) -> Option<(Id, Option<(Symbol, usize)>)> {
        if budget.work == 0 || budget.bits == 0 {
            return None;
        }
        n.decode(0, &mut self.tree)?;
        let graph = self.graph.get_or_insert_with(Box::default);
        let cap = budget.work.min(CAP);
        let root = graph.prepare(&self.tree, 0, cap)?;
        let mut ev = Eval {
            ts: graph.terms(),
            left: cap.checked_sub(graph.spent())?,
            probing: false,
            parameter: false,
            step_depth: 0,
            dead_cache: HashMap::new(),
        };
        let symbol = ev
            .eval(root, &Rc::default(), 0)
            .and_then(|v| ev.finish(v, 0))
            .or_else(|| detect_even_block(graph.terms(), root));
        Some((root, symbol.map(|s| (s, cap - ev.left))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use limb_codec::blc;

    #[test]
    fn golden_symbolic_tower() {
        let mut engine = Engine::default();
        let (sym, _) = engine
            .symbolic(&Rank::Small(49_893_849), Budget::default())
            .unwrap();
        assert_eq!(sym.label(), "N(2^(2^50331648))");
        assert_eq!(sym.count().modulo(7), Some(2));
        assert_eq!(sym.variable_mod(0, 7), Some(2));
        assert_eq!(sym.variable_mod(1, 7), Some(1));
        assert_eq!(sym.blc_bits(), None);
        assert_eq!(
            sym.size_rank(),
            SizeRank::ExpTower {
                height: 2,
                top: 50_331_648,
                dead_lams: 0
            }
        );
    }

    #[test]
    fn symbolic_blc_bits_church_3_pow_27_and_iterators() {
        let bb35_blc = "01000101101010000001110011100111010";
        assert_eq!(bb35_blc.len(), 35);
        let tree = blc::parse_blc(bb35_blc).unwrap();
        let mut engine = Engine::default();
        let (sym, _) = engine.symbolic_tree(&tree, Budget::default()).unwrap();
        assert_eq!(sym.blc_bits(), Some(BigUint::from(38_127_987_424_941u64)));
        assert_eq!(
            sym.size_rank(),
            SizeRank::Exact(BigUint::from(38_127_987_424_941u64))
        );

        let b2_blc = "01000001110011101000011001100000011100111010";
        let b2_tree = blc::parse_blc(b2_blc).unwrap();
        let (b2_sym, _) = engine.symbolic_tree(&b2_tree, Budget::default()).unwrap();
        let (_, _, nf) = engine
            .normalize_blc(
                b2_blc,
                crate::Limits {
                    context: 0,
                    steps: 1000,
                    nodes: 4096,
                },
            )
            .unwrap();
        assert_eq!(b2_sym.blc_bits(), Some(BigUint::from(nf.len())));
        assert_eq!(nf.len(), 70);
    }

    #[test]
    fn pure_beta_const_wrap_and_golden_lids() {
        let mut engine = Engine::default();
        let b = Budget::default();

        let (s1, _) = engine.symbolic(&Rank::Small(216_732_188), b).unwrap();
        assert_eq!(s1.label(), "L(1,N(2^256))");
        assert!(!s1.is_church());
        let expected_s1_bits = (BigUint::from(1u8) << 256usize) * 5u8 + 8u8;
        assert_eq!(s1.blc_bits(), Some(expected_s1_bits));

        let (s2, _) = engine.symbolic(&Rank::Small(575_275_769), b).unwrap();
        assert_eq!(s2.label(), "L(1,N(3^7625597484987))");
        assert!(!s2.is_church());
        assert_eq!(s2.blc_bits(), None);
        assert!(s2.blc_bits_lower_bound() >= 7_625_597_484_987);
        assert_eq!(
            s2.size_rank(),
            SizeRank::ExpTower {
                height: 1,
                top: 12_086_286_059_297,
                dead_lams: 1
            }
        );

        let (s3, _) = engine.symbolic(&Rank::Small(515_992_243), b).unwrap();
        assert_eq!(s3.label(), "C(0)");
        assert!(!s3.is_church());
        assert_eq!(s3.blc_bits(), Some(BigUint::from(4u8)));

        let (s4, _) = engine.symbolic(&Rank::Small(439_538_467), b).unwrap();
        assert_eq!(s4.label(), "C(7625597484987)");
        assert!(!s4.is_church());
        assert_eq!(
            s4.blc_bits(),
            Some(BigUint::from(3 * 7_625_597_484_987u64 + 4))
        );

        let c0 = Symbol::wrapped(Nat::new(1), SymbolCore::Const(Nat::new(0))).unwrap();
        let ch0 = Symbol::wrapped(Nat::new(0), SymbolCore::Church(Nat::new(0))).unwrap();
        assert_eq!(c0, ch0);
        assert!(c0.is_church());

        // Differential pure-beta check against Machine + compact grammar on LIDs 0..2048.
        let mut tree = Vec::new();
        let mut nf = Vec::new();
        let lim = crate::Limits {
            context: 0,
            steps: 2048,
            nodes: 8192,
        };
        for lid in 0..2048u64 {
            limb_codec::lid::decode(lid, 0, &mut tree).unwrap();
            let Some((sym, _)) = engine.symbolic_tree(&tree, b) else {
                continue;
            };
            let (st, _) = engine.normalize_tree(&tree, lim, &mut nf).unwrap();
            assert_eq!(
                st,
                crate::Status::Normal,
                "symbolic non-normal at LID {lid}"
            );
            let nf_blc = blc::format_blc(&nf).unwrap();
            assert_eq!(sym.blc_bits(), Some(BigUint::from(nf_blc.len())));
            let compact = engine.normalize_compact_tree(&tree, 0, b).unwrap();
            for p in ["", "0", "00", "000", "001", "0010", "0011"] {
                assert_eq!(sym.token(p), compact.token(p, 100_000));
            }
            let m = 65521u32;
            let rem = |x: &BigUint| u32::try_from(x % m).unwrap();
            assert_eq!(
                sym.measures_mod(m),
                Some((
                    rem(&compact.nodes),
                    rem(&compact.binders),
                    rem(&compact.height)
                ))
            );
        }
    }

    #[test]
    fn self_applied_church_iterators_40b_and_42b_and_zero_eta_guard() {
        let mut engine = Engine::default();
        let b = Budget::default();

        // 40b #2: F (F F) = (\a. a (a a)) (\a. a c_2 a) (LID 623394225)
        let (s_fff_right, _) = engine.symbolic(&Rank::Small(623_394_225), b).unwrap();
        assert!(s_fff_right.template().is_some());
        assert_eq!(s_fff_right.blc_bits(), None);
        let n2_rank = s_fff_right.count().size_rank();
        assert_eq!(n2_rank.tetration_floor(), Some(33));
        assert_eq!(n2_rank.format_short(), ">2^^33");
        let r2 = s_fff_right.size_rank();
        assert!(matches!(r2, SizeRank::ExpTower { height, .. } if height >= 30));
        assert_eq!(r2.tetration_floor(), Some(34));

        // 40b #1: F F F = (\a. a a a) (\a. a c_2 a) (LID 623394177) -> TRUE BB_lambda(40)!
        let (s_fff, _) = engine.symbolic(&Rank::Small(623_394_177), b).unwrap();
        assert!(s_fff.template().is_some());
        assert_eq!(s_fff.blc_bits(), None);
        assert_eq!(
            s_fff.size_rank(),
            SizeRank::Hyper {
                arrows: 3,
                count: 17,
                dead_lams: 0
            }
        );
        assert_eq!(s_fff.size_rank().format_short(), ">2^^^17");
        assert!(s_fff.size_rank() > s_fff_right.size_rank());

        // Stretch: F F F F = (\a. a a a a) (\a. a c_2 a) (44b) -> >2^^^^4 in < 10ms!
        let f4_blc = "01000101011010101000010110000001110011101010";
        assert_eq!(f4_blc.len(), 44);
        let f4_tree = blc::parse_blc(f4_blc).unwrap();
        let t0 = std::time::Instant::now();
        let (s_f4, _) = engine.symbolic_tree(&f4_tree, b).unwrap();
        assert!(t0.elapsed().as_millis() < 10);
        assert_eq!(
            s_f4.size_rank(),
            SizeRank::Hyper {
                arrows: 4,
                count: 4,
                dead_lams: 0
            }
        );
        assert_eq!(s_f4.size_rank().format_short(), ">2^^^^4");
        assert!(s_f4.size_rank() > s_fff.size_rank());

        // Negative test (strict pure beta, ZERO eta): c_0 exponent MUST NOT trigger Pow!
        // (\a. a c_0 a) c_2 -> c_2 c_0 c_2 -> c_0 c_2 -> I = C(0) (4 bits, NOT c_1 = 9 bits!).
        let zero_exp_blc = "0100010110000010100000011100111010";
        let z_tree = blc::parse_blc(zero_exp_blc).unwrap();
        let (sz, _) = engine.symbolic_tree(&z_tree, b).unwrap();
        assert_eq!(sz.label(), "C(0)");
        assert!(!sz.is_church());
        assert_eq!(sz.blc_bits(), Some(BigUint::from(4u8)));

        // Direct c_0 c_2 = I = C(0) (4 bits, NOT N(1)).
        let c0_c2 = blc::parse_blc("010000100000011100111010").unwrap();
        let (sc0, _) = engine.symbolic_tree(&c0_c2, b).unwrap();
        assert_eq!(sc0.label(), "C(0)");
        assert_eq!(sc0.blc_bits(), Some(BigUint::from(4u8)));
    }
}
