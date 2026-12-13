//! Symbolic partial evaluation of closed Church-numeral and neutral-template iteration towers.
//!
//! Never uses η-conversion; unrecognized operations yield to the general evaluator.

use super::{nat::Nat, Budget, Engine, Id, Rank, Term};
use crate::Node;
use num_bigint::BigUint;
use std::{rc::Rc, sync::Arc};
use Term::*;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Template {
    tape: Vec<u32>,
    right: Vec<usize>,
    holes: u32,
    nodes: u64,
    binders: u64,
    height: u64,
    deepest: u64,
    blc_base: u64,
    hole_lam_depth_sum: u64,
    seed: Option<u64>,
}

impl Template {
    fn spine(&self) -> usize {
        self.tape.iter().take_while(|&&v| v == 1).count()
    }

    pub(super) fn primitive(&self) -> (&[u32], u64) {
        let d = self.spine();
        for r in 1..=d / 2 {
            if !d.is_multiple_of(r) {
                continue;
            }
            let root = d - r;
            let k = d / r;
            let mut work = vec![(root, 0u32, 0u32, k)];
            let mut actual = self.tape.iter();
            let mut valid = true;
            while let Some((i, local, depth, remaining)) = work.pop() {
                let mut v = self.tape[i];
                if v == local + 2 {
                    if remaining > 1 {
                        work.push((root, 0, depth, remaining - 1));
                        continue;
                    }
                    v = depth + 2;
                }
                if actual.next() != Some(&v) {
                    valid = false;
                    break;
                }
                if v == 0 {
                    work.push((i + 1, local + 1, depth + 1, remaining));
                }
                if v == 1 {
                    work.push((self.right[i], local, depth, remaining));
                    work.push((i + 1, local, depth, remaining));
                }
            }
            if valid && actual.next().is_none() {
                return (&self.tape[root..self.right[root - 1]], k as u64);
            }
        }
        (&self.tape, 1)
    }

    fn read(ts: &[Term], id: Id) -> Option<Self> {
        let App(a, b) = ts[id as usize] else {
            return None;
        };
        let seed = match ts[b as usize] {
            App(c, t) if ts[a as usize] == Var(0) && ts[c as usize] == Var(0) => literal(ts, t),
            _ => None,
        };
        let mut t = Self {
            tape: vec![],
            right: vec![],
            holes: 0,
            nodes: 0,
            binders: 0,
            height: 0,
            deepest: 0,
            blc_base: 0,
            hole_lam_depth_sum: 0,
            seed,
        };
        let mut stack = vec![(id, 0u32, 0u64, None::<usize>)];
        while let Some((cur, local, d, owner)) = stack.pop() {
            let i = t.tape.len();
            if i >= 8192 {
                return None;
            }
            if let Some(parent) = owner {
                t.right[parent] = i;
            }
            t.right.push(0);
            t.height = t.height.max(d + 1);
            match ts[cur as usize] {
                Var(j) => {
                    if j > local {
                        return None;
                    }
                    if j == local {
                        t.holes += 1;
                        t.deepest = t.deepest.max(d);
                        t.hole_lam_depth_sum += u64::from(local);
                    } else {
                        t.blc_base += u64::from(j) + 2;
                    }
                    t.nodes += 1;
                    t.tape.push(j + 2);
                }
                Lam(b) => {
                    t.binders += 1;
                    t.blc_base += 2;
                    t.tape.push(0);
                    stack.push((b, local + 1, d + 1, None));
                }
                App(f, x) => {
                    if matches!(ts[f as usize], Lam(_)) {
                        return None;
                    }
                    t.nodes += 1;
                    t.blc_base += 2;
                    t.tape.push(1);
                    stack.push((x, local, d + 1, Some(i)));
                    stack.push((f, local, d + 1, None));
                }
            }
        }
        (t.holes > 0).then_some(t)
    }

    fn token(&self, n: &Nat, path: &[u8]) -> Option<u64> {
        let mut i = 0;
        let mut local = 0;
        let mut depth = 0u64;
        let mut remaining = n.capped(path.len() as u64 + 1);
        for j in 0..=path.len() {
            let mut symbol = self.tape[i];
            if symbol == local + 2 {
                remaining -= 1;
                if remaining == 0 {
                    return (j == path.len()).then_some(depth + 2);
                }
                i = 0;
                local = 0;
                symbol = self.tape[0];
            }
            if j == path.len() {
                return Some(u64::from(symbol));
            }
            match (symbol, path[j]) {
                (0, b'0') => {
                    i += 1;
                    local += 1;
                    depth += 1;
                }
                (1, b'0') => i += 1,
                (1, b'1') => i = self.right[i],
                _ => return None,
            }
        }
        None
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Symbol {
    Church(Nat),
    Iterate(Arc<Template>, Nat),
}

impl Symbol {
    pub fn label(&self) -> String {
        match self {
            Self::Church(n) => format!("N({})", n.label()),
            Self::Iterate(g, n) => match g.seed {
                Some(2) => format!("B({})", n.label()),
                Some(p) => format!("B_{p}({})", n.label()),
                None => format!("R({:?},{})", g.tape, n.label()),
            },
        }
    }

    pub fn count(&self) -> &Nat {
        match self {
            Self::Church(n) | Self::Iterate(_, n) => n,
        }
    }

    pub fn template(&self) -> Option<&Template> {
        match self {
            Self::Church(_) => None,
            Self::Iterate(g, _) => Some(g),
        }
    }

    pub fn seed(&self) -> Option<u64> {
        self.template()?.seed
    }

    pub(super) fn spine_mod(&self, m: u32) -> Option<u32> {
        let d = self.template()?.spine() as u64;
        Some((d * u64::from(self.count().modulo(m)?) % u64::from(m)) as u32)
    }

    pub fn token(&self, path: &str) -> Option<u64> {
        if path.is_empty() {
            return Some(0);
        }
        let rest = path.strip_prefix('0')?;
        match self {
            Self::Church(n) => {
                if rest.is_empty() {
                    return Some(0);
                }
                let rest = rest.strip_prefix('0')?;
                let right = rest.bytes().take_while(|b| *b == b'1').count();
                let k = n.capped(right as u64 + 1);
                match &rest[right..] {
                    "" if right as u64 == k => Some(2),
                    "" if (right as u64) < k => Some(1),
                    "0" if (right as u64) < k => Some(3),
                    _ => None,
                }
            }
            Self::Iterate(g, n) => g.token(n, rest.as_bytes()),
        }
    }

    pub fn variable_mod(&self, level: u64, m: u32) -> Option<u32> {
        match (self, level) {
            (Self::Church(n), 0) => n.modulo(m),
            (Self::Church(_), 1) => 1u32.checked_rem(m),
            (Self::Iterate(g, n), 0) => n.pow_mod(u64::from(g.holes), m),
            _ => None,
        }
    }

    pub fn measures_mod(&self, m: u32) -> Option<(u32, u32, u32)> {
        let n = u64::from(self.count().modulo(m)?);
        let d = u64::from(m);
        let r = |x: u64| (x % d) as u32;
        Some(match self {
            Self::Church(_) => (r(2 * n + 1), r(2), r(n + 3)),
            Self::Iterate(g, k) => {
                let series = u64::from(k.geometric_mod(g.holes, m)?);
                (
                    r(1 + (g.nodes - 1) * series),
                    r(1 + g.binders * series),
                    r(1 + g.height - g.deepest + n * g.deepest),
                )
            }
        })
    }

    pub(super) fn height(&self, bits: u64) -> Option<BigUint> {
        let n = self.count().value(bits)?;
        Some(match self {
            Self::Church(_) => n + 3u8,
            Self::Iterate(g, _) => n * g.deepest + (1 + g.height - g.deepest),
        })
    }

    /// Exact unfolded Binary Lambda Calculus (BLC) bit-length of this symbolic normal form,
    /// bounded to `max_bits` binary digits (returns `None` on astronomical towers exceeding `max_bits`).
    pub fn blc_bits_bounded(&self, max_bits: u64) -> Option<BigUint> {
        if max_bits == 0 {
            return None;
        }
        match self {
            Self::Church(n) => {
                let k = n.value(max_bits)?;
                let bits = k * 5u8 + 6u8;
                (bits.bits() <= max_bits).then_some(bits)
            }
            Self::Iterate(g, n) => {
                let h = u64::from(g.holes);
                if h == 1 {
                    let k = n.value(max_bits)?;
                    let step = g.blc_base.checked_add(g.hole_lam_depth_sum)?;
                    let bits = k * step + 4u8;
                    return (bits.bits() <= max_bits).then_some(bits);
                }
                let k = n.small()?;
                if k == 0 {
                    return Some(BigUint::from(4u8));
                }
                let h_km1 = bounded_pow(h, k - 1, max_bits)?;
                let h_k = &h_km1 * h;
                if h_k.bits() > max_bits {
                    return None;
                }
                let geom = (&h_k - 1u8) / (h - 1);
                let mut bits = BigUint::from(2u8) + (&h_k << 1usize) + geom * g.blc_base;
                if g.hole_lam_depth_sum > 0 {
                    bits += &h_km1 * BigUint::from(k) * g.hole_lam_depth_sum;
                }
                (bits.bits() <= max_bits).then_some(bits)
            }
        }
    }

    /// Exact unfolded Binary Lambda Calculus (BLC) bit-length (up to `2^20` binary digits).
    pub fn blc_bits(&self) -> Option<BigUint> {
        self.blc_bits_bounded(1 << 20)
    }
}

fn bounded_pow(base: u64, mut exp: u64, max_bits: u64) -> Option<BigUint> {
    let mut out = BigUint::from(1u8);
    let mut cur = BigUint::from(base);
    while exp != 0 {
        if exp & 1 == 1 {
            if out.bits() + cur.bits() > max_bits + 1 {
                return None;
            }
            out *= &cur;
            if out.bits() > max_bits {
                return None;
            }
        }
        exp >>= 1;
        if exp != 0 {
            if cur.bits().saturating_mul(2) > max_bits + 1 {
                return None;
            }
            cur = &cur * &cur;
            if cur.bits() > max_bits {
                return None;
            }
        }
    }
    Some(out)
}

fn literal(ts: &[Term], mut id: Id) -> Option<u64> {
    for _ in 0..2 {
        let Lam(b) = ts[id as usize] else { return None };
        id = b;
    }
    let mut n = 0;
    while let App(f, x) = ts[id as usize] {
        if ts[f as usize] != Var(1) {
            return None;
        }
        n += 1;
        id = x;
    }
    (ts[id as usize] == Var(0)).then_some(n)
}

#[derive(Clone)]
struct Linear {
    a: Nat,
    b: Nat,
}

impl Linear {
    fn new(n: u64) -> Self {
        Self::constant(Nat::new(n))
    }
    fn constant(b: Nat) -> Self {
        Self { a: Nat::new(0), b }
    }
    fn exact(&self) -> Option<&Nat> {
        (self.a.small() == Some(0)).then_some(&self.b)
    }
    fn small(&self) -> Option<u64> {
        self.exact()?.small()
    }
    fn add(&self, x: &Self) -> Option<Self> {
        Some(Self {
            a: self.a.add(&x.a)?,
            b: self.b.add(&x.b)?,
        })
    }
    fn mul(&self, x: &Self) -> Option<Self> {
        if self.exact().is_none() && x.exact().is_none() {
            return None;
        }
        Some(Self {
            a: self.a.mul(&x.b)?.add(&self.b.mul(&x.a)?)?,
            b: self.b.mul(&x.b)?,
        })
    }
    fn pow(&self, x: &Self) -> Option<Self> {
        Some(Self::constant(self.exact()?.pow(x.exact()?)?))
    }
    fn iterate(&self, k: &Nat, start: &Nat) -> Option<Self> {
        let result = if k.small() == Some(0) {
            start.clone()
        } else if self.a.small() == Some(0) {
            self.b.clone()
        } else if self.a.small() == Some(1) {
            start.add(&k.mul(&self.b)?)?
        } else if self.b.small() == Some(0) {
            start.mul(&self.a.pow(k)?)?
        } else {
            let mut k = k.small()?;
            let (mut a, mut b, mut x) = (self.a.clone(), self.b.clone(), start.clone());
            while k > 0 {
                if k & 1 != 0 {
                    x = a.mul(&x)?.add(&b)?;
                }
                k >>= 1;
                if k != 0 {
                    b = a.mul(&b)?.add(&b)?;
                    a = a.mul(&a)?;
                }
            }
            x
        };
        Some(Self::constant(result))
    }
}

#[derive(Clone)]
enum Value {
    Num(Linear),
    Closure(Id, Rc<Vec<Value>>),
    Repeat(Linear, Rc<Value>),
    F,
    X(Linear),
}
use Value::*;

struct Eval<'a> {
    ts: &'a [Term],
    left: usize,
    probing: bool,
    parameter: bool,
}

impl Eval<'_> {
    fn spend(&mut self, cost: usize, depth: usize) -> Option<()> {
        self.left = self.left.checked_sub(cost)?;
        (depth <= 64).then_some(())
    }

    fn eval(&mut self, id: Id, env: &Rc<Vec<Value>>, d: usize) -> Option<Value> {
        self.spend(1, d)?;
        match self.ts[id as usize] {
            Var(i) => env.get(env.len().checked_sub(i as usize + 1)?).cloned(),
            Lam(b) => {
                if let Some(n) = literal(self.ts, id) {
                    Some(Num(Linear::new(n)))
                } else {
                    Some(Closure(b, env.clone()))
                }
            }
            App(f, x) => {
                let a = self.eval(f, env, d + 1)?;
                let b = self.eval(x, env, d + 1)?;
                let result = self.apply(&a, b, d + 1)?;
                if matches!(result, Closure(..)) && !self.probing && !self.parameter {
                    if let Some(n) = self.probe(&result, d + 1) {
                        return Some(Num(n));
                    }
                }
                Some(result)
            }
        }
    }

    fn probe(&mut self, v: &Value, d: usize) -> Option<Linear> {
        if self.probing {
            return None;
        }
        self.probing = true;
        let result = (|| {
            let mid = self.apply(v, F, d + 1)?;
            if matches!(mid, F | X(_)) {
                return None;
            }
            match self.apply(&mid, X(Linear::new(0)), d + 1)? {
                X(n) => Some(n),
                _ => None,
            }
        })();
        self.probing = false;
        result
    }

    fn iterate(&mut self, g: &Value, k: &Linear, x: &Value, d: usize) -> Option<Value> {
        if self.probing || self.parameter {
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
            X(_) => None,
            Num(k) => {
                if k.small() == Some(0) {
                    return Some(Repeat(k.clone(), Rc::new(x)));
                }
                match x {
                    Num(n) => Some(Num(n.pow(k)?)),
                    Repeat(m, g) => Some(Repeat(m.mul(k)?, g)),
                    Closure(..) if !self.probing => {
                        if let Some(n) = self.probe(&x, d) {
                            return Some(Num(n.pow(k)?));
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
                if k.small().is_none_or(|n| n > 4) {
                    if let Some(y) = self.iterate(g, k, &x, d) {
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

    fn finish(&mut self, v: Value) -> Option<Symbol> {
        if let Num(n) = v {
            return Some(Symbol::Church(n.exact()?.clone()));
        }
        if let Repeat(n, g) = &v {
            if let Closure(id, _) = &**g {
                if n.small() != Some(0) {
                    if let Some(t) = Template::read(self.ts, *id) {
                        return Some(Symbol::Iterate(Arc::new(t), n.exact()?.clone()));
                    }
                }
            }
        }
        Some(Symbol::Church(self.probe(&v, 0)?.exact()?.clone()))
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
        };
        let symbol = ev.eval(root, &Rc::default(), 0).and_then(|v| ev.finish(v));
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
        };
        let symbol = ev.eval(root, &Rc::default(), 0).and_then(|v| ev.finish(v));
        Some((root, symbol.map(|s| (s, cap - ev.left))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
    }

    #[test]
    fn symbolic_blc_bits_church_3_pow_27_and_iterators() {
        use limb_codec::blc;

        // BBλ(35) witness: (λa. a a a) 3 = 3^27 = 7,625,597,484,987 -> 5 * 3^27 + 6 bits.
        let bb35_blc = "01000101101010000001110011100111010";
        assert_eq!(bb35_blc.len(), 35);
        let tree = blc::parse_blc(bb35_blc).unwrap();
        let mut engine = Engine::default();
        let (sym, _) = engine.symbolic_tree(&tree, Budget::default()).unwrap();
        assert_eq!(sym.blc_bits(), Some(BigUint::from(38_127_987_424_941u64)));

        // Branching iterator: 2 (λx. x (x 2)) = B(2) -> exact 70 bits.
        // 2 = 0000011100111010 (16 bits), (λx. x (x 2)) = 00 01 10 01 10 <2> (26 bits)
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
}
