//! Symbolic normal-form representations (`Template`, `Symbol`) and exact/ranked BLC bit-lengths.

use super::{
    even_blocks::EvenBlockKind,
    nat::Nat,
    self_iter::{rank_pow, SizeRank},
    Id, Term,
};
use num_bigint::BigUint;
use std::sync::Arc;
use Term::*;

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Template {
    pub(super) tape: Vec<u32>,
    right: Vec<usize>,
    pub(super) holes: u32,
    nodes: u64,
    binders: u64,
    height: u64,
    deepest: u64,
    blc_base: u64,
    hole_lam_depth_sum: u64,
    pub(super) seed: Option<u64>,
}

impl Template {
    pub(super) fn spine(&self) -> usize {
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

    pub(super) fn read(ts: &[Term], id: Id) -> Option<Self> {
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
pub(super) enum SymbolCore {
    Church(Nat),
    Iterate(Arc<Template>, Nat),
    Const(Nat),
    NeutralWrap(Arc<Symbol>),
    EvenBlock(EvenBlockKind, Nat),
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Symbol {
    dead_lams: Nat,
    core: SymbolCore,
}

impl Symbol {
    pub(super) fn wrapped(dead_lams: Nat, core: SymbolCore) -> Option<Self> {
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

    /// Wrap `extra` dead outer λ-abstractions around this symbolic normal form.
    pub fn add_dead_lams(self, extra: u64) -> Option<Self> {
        if extra == 0 {
            return Some(self);
        }
        let dl = self.dead_lams.add(&Nat::new(extra))?;
        Self::wrapped(dl, self.core)
    }

    pub fn even_block(&self) -> Option<EvenBlockKind> {
        match self.core {
            SymbolCore::EvenBlock(kind, _) => Some(kind),
            _ => None,
        }
    }

    pub(super) fn core_tag(&self) -> u8 {
        match self.core {
            SymbolCore::Church(_) => 0,
            SymbolCore::Iterate(_, _) => 1,
            SymbolCore::Const(_) => 2,
            SymbolCore::NeutralWrap(_) => 3,
            SymbolCore::EvenBlock(_, _) => 4,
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
            SymbolCore::NeutralWrap(inner) => format!("A({})", inner.label()),
            SymbolCore::EvenBlock(kind, _) => kind.label(),
        };
        if self.dead_lams.small() == Some(0) {
            core
        } else {
            format!("L({},{})", self.dead_lams.label(), core)
        }
    }

    pub fn count(&self) -> &Nat {
        match &self.core {
            SymbolCore::Church(n)
            | SymbolCore::Iterate(_, n)
            | SymbolCore::Const(n)
            | SymbolCore::EvenBlock(_, n) => n,
            SymbolCore::NeutralWrap(inner) => inner.count(),
        }
    }

    pub fn template(&self) -> Option<&Template> {
        match &self.core {
            SymbolCore::Iterate(g, _) => Some(g),
            SymbolCore::Church(_)
            | SymbolCore::Const(_)
            | SymbolCore::NeutralWrap(_)
            | SymbolCore::EvenBlock(_, _) => None,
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
            SymbolCore::NeutralWrap(inner) => match rest {
                "" => Some(0),
                "0" => Some(1),
                "00" => Some(2),
                _ => rest.strip_prefix("01").and_then(|sub| inner.token(sub)),
            },
            SymbolCore::EvenBlock(kind, _) => kind.token(rest),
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
            (SymbolCore::NeutralWrap(_), 0) => Some(1 % m),
            _ => None,
        }
    }

    pub fn measures_mod(&self, m: u32) -> Option<(u32, u32, u32)> {
        let dl = u64::from(self.dead_lams.modulo(m)?);
        let d = u64::from(m);
        let r = |x: u64| (x % d) as u32;
        Some(match &self.core {
            SymbolCore::Church(k) => {
                let n = u64::from(k.modulo(m)?);
                (r(2 * n + 1), r(dl + 2), r(dl + n + 3))
            }
            SymbolCore::Iterate(g, k) => {
                let n = u64::from(k.modulo(m)?);
                let series = u64::from(k.geometric_mod(g.holes, m)?);
                (
                    r(1 + (g.nodes - 1) * series),
                    r(dl + 1 + g.binders * series),
                    r(dl + 1 + g.height - g.deepest + n * g.deepest),
                )
            }
            SymbolCore::Const(k) => {
                let n = u64::from(k.modulo(m)?);
                (r(1), r(dl + n + 1), r(dl + n + 2))
            }
            SymbolCore::NeutralWrap(inner) => {
                let (in_n, in_b, in_h) = inner.measures_mod(m)?;
                (
                    r(u64::from(in_n) + 2),
                    r(dl + 1 + u64::from(in_b)),
                    r(dl + 2 + u64::from(in_h)),
                )
            }
            SymbolCore::EvenBlock(_, _) => return None,
        })
    }

    pub(super) fn height(&self, bits: u64) -> Option<BigUint> {
        let dl = self.dead_lams.value(bits)?;
        Some(match &self.core {
            SymbolCore::Church(k) => dl + k.value(bits)? + 3u8,
            SymbolCore::Iterate(g, k) => {
                dl + k.value(bits)? * g.deepest + (1 + g.height - g.deepest)
            }
            SymbolCore::Const(k) => dl + k.value(bits)? + 2u8,
            SymbolCore::NeutralWrap(inner) => dl + inner.height(bits)? + 2u8,
            SymbolCore::EvenBlock(_, _) => return None,
        })
    }

    /// Total-order BLC bit-length ranking (`Exact`, `ExpTower`, or `Hyper`), zero floats.
    pub fn size_rank(&self) -> SizeRank {
        if let Some(exact) = self.blc_bits() {
            return SizeRank::Exact(exact);
        }
        let core_rank = match &self.core {
            SymbolCore::Church(n) => match n.size_rank() {
                SizeRank::Exact(b) => SizeRank::from_exact(b * 5u8 + 6u8),
                other => other,
            },
            SymbolCore::Const(m) => match m.size_rank() {
                SizeRank::Exact(b) => SizeRank::from_exact(b * 3u8 + 4u8),
                other => other,
            },
            SymbolCore::Iterate(g, n) => {
                let h = u64::from(g.holes);
                if h <= 1 {
                    match n.size_rank() {
                        SizeRank::Exact(b) => {
                            let step = g.blc_base.saturating_add(g.hole_lam_depth_sum);
                            SizeRank::from_exact(b * step + 4u8)
                        }
                        other => other,
                    }
                } else {
                    rank_pow(&SizeRank::Exact(BigUint::from(h)), &n.size_rank())
                }
            }
            SymbolCore::NeutralWrap(inner) => match inner.size_rank() {
                SizeRank::Exact(b) => SizeRank::from_exact(b + 6u8),
                other => other.add_neutral_wrap(),
            },
            SymbolCore::EvenBlock(kind, _) => kind.size_rank(),
        };
        let dl_rank = match self.dead_lams.size_rank() {
            SizeRank::Exact(b) => SizeRank::from_exact(b << 1usize),
            other => other,
        };
        if dl_rank > core_rank {
            dl_rank
        } else {
            core_rank.with_dead_lams(self.dead_lams.capped(u64::MAX))
        }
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
            SymbolCore::NeutralWrap(inner) => inner.blc_bits_lower_bound(),
            SymbolCore::EvenBlock(_, _) => u64::MAX,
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
            SymbolCore::NeutralWrap(inner) => inner.blc_bits_bounded(max_bits)? + 6u8,
            SymbolCore::EvenBlock(_, _) => return None,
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

pub(super) fn literal(ts: &[Term], mut id: Id) -> Option<u64> {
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

pub(super) fn const_literal(ts: &[Term], mut id: Id) -> Option<u64> {
    let mut lams = 0u64;
    while let Lam(b) = ts[id as usize] {
        lams = lams.checked_add(1)?;
        id = b;
    }
    let idx = u32::try_from(lams.checked_sub(1)?).ok()?;
    (ts[id as usize] == Var(idx)).then_some(u64::from(idx))
}
