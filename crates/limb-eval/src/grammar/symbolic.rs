//! Symbolic partial evaluation of closed Church-numeral and neutral-template iteration towers.
//!
//! Never uses η-conversion; unrecognized operations yield to the general evaluator.

use super::{
    nat::{Linear, Nat},
    Budget, Engine, Id, Rank, Term,
};
use crate::Node;
use num_bigint::BigUint;
use std::collections::{HashMap, HashSet};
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
enum SymbolCore {
    Church(Nat),
    Iterate(Arc<Template>, Nat),
    Const(Nat),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Symbol {
    dead_lams: Nat,
    core: SymbolCore,
}

impl Symbol {
    fn wrapped(dead_lams: Nat, core: SymbolCore) -> Option<Self> {
        if dead_lams.small() != Some(0) {
            if let SymbolCore::Const(ref m) = core {
                if m.small() == Some(0) {
                    return Some(Self {
                        dead_lams: dead_lams.sub_one()?,
                        core: SymbolCore::Church(Nat::new(0)),
                    });
                }
            }
        }
        Some(Self { dead_lams, core })
    }

    pub fn is_church(&self) -> bool {
        self.dead_lams.small() == Some(0) && matches!(self.core, SymbolCore::Church(_))
    }

    pub fn dead_lams(&self) -> &Nat {
        &self.dead_lams
    }

    pub(super) fn core_tag(&self) -> u8 {
        match self.core {
            SymbolCore::Church(_) => 0,
            SymbolCore::Iterate(_, _) => 1,
            SymbolCore::Const(_) => 2,
        }
    }

    pub fn label(&self) -> String {
        let core = match &self.core {
            SymbolCore::Church(n) => format!("N({})", n.label()),
            SymbolCore::Iterate(g, n) => match g.seed {
                Some(2) => format!("B({})", n.label()),
                Some(p) => format!("B_{p}({})", n.label()),
                None => format!("R({:?},{})", g.tape, n.label()),
            },
            SymbolCore::Const(m) => format!("C({})", m.label()),
        };
        if self.dead_lams.small() == Some(0) {
            core
        } else {
            format!("L({},{})", self.dead_lams.label(), core)
        }
    }

    pub fn count(&self) -> &Nat {
        match &self.core {
            SymbolCore::Church(n) | SymbolCore::Iterate(_, n) | SymbolCore::Const(n) => n,
        }
    }

    pub fn template(&self) -> Option<&Template> {
        match &self.core {
            SymbolCore::Iterate(g, _) => Some(g),
            SymbolCore::Church(_) | SymbolCore::Const(_) => None,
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
        let zeros = path.bytes().take_while(|&b| b == b'0').count();
        let d_cap = self.dead_lams.capped(path.len() as u64 + 1);
        if (zeros as u64) < d_cap {
            return (zeros == path.len()).then_some(0);
        }
        let rest = &path[d_cap as usize..];
        match &self.core {
            SymbolCore::Church(n) => {
                if rest.is_empty() {
                    return Some(0);
                }
                let rest = rest.strip_prefix('0')?;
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
            SymbolCore::Iterate(g, n) => {
                if rest.is_empty() {
                    return Some(0);
                }
                let rest = rest.strip_prefix('0')?;
                g.token(n, rest.as_bytes())
            }
            SymbolCore::Const(m) => {
                if rest.bytes().any(|b| b != b'0') {
                    return None;
                }
                let len = rest.len() as u64;
                if len == 0 {
                    return Some(0);
                }
                let k = m.capped(len);
                match (len - 1).cmp(&k) {
                    std::cmp::Ordering::Less => Some(0),
                    std::cmp::Ordering::Equal => Some(len + 1),
                    std::cmp::Ordering::Greater => None,
                }
            }
        }
    }

    pub fn variable_mod(&self, level: u64, m: u32) -> Option<u32> {
        if m == 0 {
            return None;
        }
        let Some(dl) = self.dead_lams.small() else {
            return Some(0);
        };
        if level < dl {
            return Some(0);
        }
        let inner = level - dl;
        match (&self.core, inner) {
            (SymbolCore::Church(n), 0) => n.modulo(m),
            (SymbolCore::Church(_), 1) => Some(1 % m),
            (SymbolCore::Iterate(g, n), 0) => n.pow_mod(u64::from(g.holes), m),
            (SymbolCore::Const(_), 0) => Some(1 % m),
            (SymbolCore::Const(k), j) if k.capped(j) == j => Some(0),
            _ => None,
        }
    }

    pub fn measures_mod(&self, m: u32) -> Option<(u32, u32, u32)> {
        let dl = u64::from(self.dead_lams.modulo(m)?);
        let n = u64::from(self.count().modulo(m)?);
        let d = u64::from(m);
        let r = |x: u64| (x % d) as u32;
        Some(match &self.core {
            SymbolCore::Church(_) => (r(2 * n + 1), r(dl + 2), r(dl + n + 3)),
            SymbolCore::Iterate(g, k) => {
                let series = u64::from(k.geometric_mod(g.holes, m)?);
                (
                    r(1 + (g.nodes - 1) * series),
                    r(dl + 1 + g.binders * series),
                    r(dl + 1 + g.height - g.deepest + n * g.deepest),
                )
            }
            SymbolCore::Const(_) => (r(1), r(dl + n + 1), r(dl + n + 2)),
        })
    }

    pub(super) fn height(&self, bits: u64) -> Option<BigUint> {
        let dl = self.dead_lams.value(bits)?;
        let n = self.count().value(bits)?;
        Some(match &self.core {
            SymbolCore::Church(_) => dl + n + 3u8,
            SymbolCore::Iterate(g, _) => dl + n * g.deepest + (1 + g.height - g.deepest),
            SymbolCore::Const(_) => dl + n + 2u8,
        })
    }

    /// Lower bound on the binary bit-length (`.bits()`) of the unfolded BLC size,
    /// always available even for astronomical towers where `blc_bits()` returns `None`.
    pub fn blc_bits_lower_bound(&self) -> u64 {
        let core_lb = match &self.core {
            SymbolCore::Church(n) => n.bits_lower_bound().saturating_add(2),
            SymbolCore::Const(m) => m.bits_lower_bound().saturating_add(1),
            SymbolCore::Iterate(g, n) => {
                if g.holes <= 1 {
                    n.bits_lower_bound()
                } else {
                    n.capped(u64::MAX)
                }
            }
        };
        core_lb.max(self.dead_lams.bits_lower_bound().saturating_add(1))
    }

    /// Exact unfolded Binary Lambda Calculus (BLC) bit-length of this symbolic normal form,
    /// bounded to `max_bits` binary digits (returns `None` on astronomical towers exceeding `max_bits`).
    pub fn blc_bits_bounded(&self, max_bits: u64) -> Option<BigUint> {
        if max_bits == 0 {
            return None;
        }
        let dead_bits = self.dead_lams.value(max_bits)? << 1usize;
        if dead_bits.bits() > max_bits {
            return None;
        }
        let core_bits = match &self.core {
            SymbolCore::Church(n) => {
                let k = n.value(max_bits)?;
                k * 5u8 + 6u8
            }
            SymbolCore::Const(m) => {
                let k = m.value(max_bits)?;
                k * 3u8 + 4u8
            }
            SymbolCore::Iterate(g, n) => {
                let h = u64::from(g.holes);
                if h == 1 {
                    let k = n.value(max_bits)?;
                    let step = g.blc_base.checked_add(g.hole_lam_depth_sum)?;
                    k * step + 4u8
                } else {
                    let k = n.small()?;
                    if k == 0 {
                        BigUint::from(4u8)
                    } else {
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
                        bits
                    }
                }
            }
        };
        let total = dead_bits + core_bits;
        (total.bits() <= max_bits).then_some(total)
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

fn const_literal(ts: &[Term], mut id: Id) -> Option<u64> {
    let mut lams = 0u64;
    while let Lam(b) = ts[id as usize] {
        lams = lams.checked_add(1)?;
        id = b;
    }
    let idx = u32::try_from(lams.checked_sub(1)?).ok()?;
    (ts[id as usize] == Var(idx)).then_some(u64::from(idx))
}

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
    F,
    X(Linear),
    Dead,
}
use Value::*;

enum Probe {
    Church(Linear),
    Const(Linear),
}

struct Eval<'a> {
    ts: &'a [Term],
    left: usize,
    probing: bool,
    parameter: bool,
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
                if matches!(result, Closure(..)) && !self.probing && !self.parameter {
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
                X(_) | Dead => return None,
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
            Num(k) => {
                if k.small() == Some(0) {
                    return Some(Const(Linear::new(0)));
                }
                match x {
                    Num(n) => Some(Num(n.pow(k)?)),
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
        let (dead, cur) = self.peel_dead(v, 0)?;
        let dl = dead.exact()?.clone();
        match cur {
            Num(n) => Symbol::wrapped(dl, SymbolCore::Church(n.exact()?.clone())),
            Const(m) => Symbol::wrapped(dl, SymbolCore::Const(m.exact()?.clone())),
            Repeat(ref n, ref g) => {
                if let Closure(id, _) = &**g {
                    if n.small() != Some(0) {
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
            other => match self.probe_value(&other, 0)? {
                Probe::Church(k) => Symbol::wrapped(dl, SymbolCore::Church(k.exact()?.clone())),
                Probe::Const(m) => Symbol::wrapped(dl, SymbolCore::Const(m.exact()?.clone())),
            },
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
            dead_cache: HashMap::new(),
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
            dead_cache: HashMap::new(),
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

    #[test]
    fn pure_beta_const_wrap_and_golden_lids() {
        let mut engine = Engine::default();
        let b = Budget::default();

        // LID 216732188 (38b): \a. (\b. b b) (\b. b (b 2)) -> \a. 2^256
        let (s1, _) = engine.symbolic(&Rank::Small(216_732_188), b).unwrap();
        assert_eq!(s1.label(), "L(1,N(2^256))");
        assert!(!s1.is_church());
        let expected_s1_bits = (BigUint::from(1u8) << 256usize) * 5u8 + 8u8;
        assert_eq!(s1.blc_bits(), Some(expected_s1_bits));

        // LID 575275769 (45b): (\a b. a a a a) 3 -> \b. 3^(3^27) = \b. 3^7625597484987
        let (s2, _) = engine.symbolic(&Rank::Small(575_275_769), b).unwrap();
        assert_eq!(s2.label(), "L(1,N(3^7625597484987))");
        assert!(!s2.is_church());
        assert_eq!(s2.blc_bits(), None);
        assert!(s2.blc_bits_lower_bound() >= 7_625_597_484_987);

        // LID 515992243 (45b): (\a. a a a a) 3 I -> I (4 bits, NOT Church(1))
        let (s3, _) = engine.symbolic(&Rank::Small(515_992_243), b).unwrap();
        assert_eq!(s3.label(), "C(0)");
        assert!(!s3.is_church());
        assert_eq!(s3.blc_bits(), Some(BigUint::from(4u8)));
        assert_eq!(s3.token(""), Some(0));
        assert_eq!(s3.token("0"), Some(2));
        assert_eq!(s3.token("00"), None);

        // LID 439538467 (44b): (\a. a a a) 3 K -> Const(3^27) (3*3^27 + 4 bits)
        let (s4, _) = engine.symbolic(&Rank::Small(439_538_467), b).unwrap();
        assert_eq!(s4.label(), "C(7625597484987)");
        assert!(!s4.is_church());
        assert_eq!(
            s4.blc_bits(),
            Some(BigUint::from(3 * 7_625_597_484_987u64 + 4))
        );
        assert_eq!(s4.variable_mod(0, 7), Some(1));
        assert_eq!(s4.variable_mod(1, 7), Some(0));

        // Canonicalization: Wrap(1, Const(0)) == Church(0) (\a b. b, 6 bits)
        let c0 = Symbol::wrapped(Nat::new(1), SymbolCore::Const(Nat::new(0))).unwrap();
        let ch0 = Symbol::wrapped(Nat::new(0), SymbolCore::Church(Nat::new(0))).unwrap();
        assert_eq!(c0, ch0);
        assert!(c0.is_church());
        assert_eq!(c0.label(), "N(0)");
        assert_eq!(c0.blc_bits(), Some(BigUint::from(6u8)));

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
            let nf_blc = limb_codec::blc::format_blc(&nf).unwrap();
            assert_eq!(
                sym.blc_bits(),
                Some(BigUint::from(nf_blc.len())),
                "blc_bits mismatch at LID {lid} ({})",
                sym.label()
            );
            let compact = engine.normalize_compact_tree(&tree, 0, b).unwrap();
            for p in ["", "0", "00", "000", "001", "0010", "0011"] {
                assert_eq!(
                    sym.token(p),
                    compact.token(p, 100_000),
                    "token({p}) mismatch at LID {lid} ({})",
                    sym.label()
                );
            }
            let m = 65521u32;
            let rem = |x: &BigUint| u32::try_from(x % m).unwrap();
            assert_eq!(
                sym.measures_mod(m),
                Some((
                    rem(&compact.nodes),
                    rem(&compact.binders),
                    rem(&compact.height)
                )),
                "measures_mod mismatch at LID {lid} ({})",
                sym.label()
            );
        }
    }
}
