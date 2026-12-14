//! Exact symbolic closed naturals (`+`, `*`, `^`) with Euler-chain modular reduction.
//!
//! Never truncates values; non-literal expressions strictly exceed `u64::MAX`.

use super::self_iter::{rank_add, rank_mul, rank_pow, HyperExpr, SizeRank};
use num_bigint::BigUint;
use std::cell::RefCell;
use std::cmp::Ordering;
use std::sync::Arc;

const MAX_SIZE: usize = 4095;
const MAX_DEPTH: usize = 128;
const MAX_BITS: u64 = 1 << 20;

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
enum Value {
    Small(u64),
    Expr(Arc<Expr>),
    Hyper(Arc<HyperExpr>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
enum Op {
    Add,
    Mul,
    Pow,
}

#[derive(Debug, Eq, PartialEq, Hash)]
struct Expr {
    op: Op,
    size: usize,
    depth: usize,
    bits: u64,
    a: Nat,
    b: Nat,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct Nat(Value);

type Chain = [u64; 33];
type WideChain = [(u32, u32); 46];
thread_local! {
    static MODULI: RefCell<[Chain; 8]> = const { RefCell::new([[0; 33]; 8]) };
    static WIDE_MODULI: RefCell<[WideChain; 4]> = const { RefCell::new([[(0, 0); 46]; 4]) };
}
type Cached<'a, T> = Option<(&'a Expr, T, T)>;

trait Modulus: Copy {
    type Word: Copy + Into<u64>;
    fn pack(n: u64) -> Self::Word;
    fn value(self) -> u64;
    fn next(self) -> Self;
    fn product(a: u64, b: u64, m: u64) -> u64;
}

impl Modulus for u64 {
    type Word = u32;
    fn pack(n: u64) -> u32 {
        n as u32
    }
    fn value(self) -> u64 {
        self
    }
    fn next(self) -> Self {
        phi(self)
    }
    fn product(a: u64, b: u64, m: u64) -> u64 {
        a * b % m
    }
}

impl Modulus for (u32, u32) {
    type Word = u64;
    fn pack(n: u64) -> u64 {
        n
    }
    fn value(self) -> u64 {
        u64::from(self.0) * u64::from(self.1)
    }
    fn next(self) -> Self {
        let (u, v) = (u64::from(self.0), u64::from(self.1));
        let d = num_integer::gcd(u, v);
        (phi(u) as u32, (phi(v) * d / phi(d)) as u32)
    }
    fn product(a: u64, b: u64, m: u64) -> u64 {
        (u128::from(a) * u128::from(b) % u128::from(m)) as u64
    }
}

fn primitive(n: u64) -> (u64, u64) {
    if n.is_power_of_two() {
        return (2, n.ilog2().into());
    }
    let bits = n.ilog2() + 1;
    for k in [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
    ] {
        if k >= bits {
            break;
        }
        let (mut lo, mut hi) = (2, 1u64 << bits.div_ceil(k));
        while lo < hi {
            let b = (lo + hi) / 2;
            match b.checked_pow(k) {
                Some(x) if x == n => {
                    let (p, j) = primitive(b);
                    return (p, j * u64::from(k));
                }
                Some(x) if x < n => lo = b + 1,
                _ => hi = b,
            }
        }
    }
    (n, 1)
}

impl Nat {
    pub fn new(n: u64) -> Self {
        Self(Value::Small(n))
    }

    pub(super) fn hyper(h: HyperExpr) -> Self {
        Self(Value::Hyper(Arc::new(h)))
    }

    pub fn small(&self) -> Option<u64> {
        match self.0 {
            Value::Small(n) => Some(n),
            _ => None,
        }
    }

    pub fn capped(&self, limit: u64) -> u64 {
        self.small().unwrap_or(limit).min(limit)
    }

    pub fn size(&self) -> usize {
        match &self.0 {
            Value::Small(_) | Value::Hyper(_) => 1,
            Value::Expr(x) => x.size,
        }
    }

    fn depth(&self) -> usize {
        match &self.0 {
            Value::Small(_) | Value::Hyper(_) => 1,
            Value::Expr(x) => x.depth,
        }
    }

    pub fn bits_lower_bound(&self) -> u64 {
        match &self.0 {
            Value::Small(n) => u64::from(u64::BITS - n.leading_zeros()),
            Value::Expr(x) => x.bits,
            Value::Hyper(h) => h.bits_lower_bound(),
        }
    }

    /// Sound total-order size ranking (`Exact`, `ExpTower`, or `Hyper`), zero floats.
    pub fn size_rank(&self) -> SizeRank {
        match &self.0 {
            Value::Small(n) => SizeRank::Exact(BigUint::from(*n)),
            Value::Hyper(h) => h.size_rank(),
            Value::Expr(x) => {
                if let Some(exact) = self.value(MAX_BITS) {
                    return SizeRank::Exact(exact);
                }
                let a = x.a.size_rank();
                let b = x.b.size_rank();
                match x.op {
                    Op::Add => rank_add(&a, &b),
                    Op::Mul => rank_mul(&a, &b),
                    Op::Pow => rank_pow(&a, &b),
                }
            }
        }
    }

    fn order(&self, other: &Self) -> Ordering {
        match (&self.0, &other.0) {
            (Value::Small(a), Value::Small(b)) => a.cmp(b),
            (Value::Small(_), _) => Ordering::Less,
            (_, Value::Small(_)) => Ordering::Greater,
            (Value::Expr(a), Value::Expr(b)) => (a.op, a.size, a.bits)
                .cmp(&(b.op, b.size, b.bits))
                .then_with(|| a.a.order(&b.a))
                .then_with(|| a.b.order(&b.b)),
            (Value::Expr(_), Value::Hyper(_)) => Ordering::Less,
            (Value::Hyper(_), Value::Expr(_)) => Ordering::Greater,
            (Value::Hyper(a), Value::Hyper(b)) => a
                .size_rank()
                .cmp(&b.size_rank())
                .then_with(|| a.label().cmp(&b.label())),
        }
    }

    fn expr(&self, op: Op, other: &Self) -> Option<Self> {
        let size = self.size() + other.size() + 1;
        let depth = self.depth().max(other.depth()) + 1;
        if size > MAX_SIZE || depth > MAX_DEPTH {
            return None;
        }
        let (a, b) = if op != Op::Pow && self.order(other).is_gt() {
            (other, self)
        } else {
            (self, other)
        };
        let l = a.bits_lower_bound();
        let r = b.bits_lower_bound();
        let bits = match op {
            Op::Add => l.max(r),
            Op::Mul => (l - 1).saturating_add(r),
            Op::Pow => (l - 1).saturating_mul(b.capped(u64::MAX)).saturating_add(1),
        }
        .max(65);
        Some(Self(Value::Expr(Arc::new(Expr {
            op,
            size,
            depth,
            bits,
            a: a.clone(),
            b: b.clone(),
        }))))
    }

    pub fn add(&self, b: &Self) -> Option<Self> {
        match (self.small(), b.small()) {
            (Some(0), _) => return Some(b.clone()),
            (_, Some(0)) => return Some(self.clone()),
            (Some(x), Some(y)) => {
                if let Some(z) = x.checked_add(y) {
                    return Some(Self::new(z));
                }
            }
            _ => {}
        }
        if self == b {
            return self.mul(&Self::new(2));
        }
        self.expr(Op::Add, b)
    }

    pub fn sub_one(&self) -> Option<Self> {
        match &self.0 {
            Value::Small(0) | Value::Hyper(_) => None,
            Value::Small(n) => Some(Self::new(n - 1)),
            Value::Expr(x) => match x.op {
                Op::Add => {
                    x.a.sub_one()
                        .and_then(|a1| a1.add(&x.b))
                        .or_else(|| x.b.sub_one().and_then(|b1| x.a.add(&b1)))
                }
                Op::Mul => {
                    let a1 = x.a.sub_one()?;
                    let b1 = x.b.sub_one()?;
                    a1.mul(&x.b)?.add(&b1)
                }
                Op::Pow => {
                    let k = x.b.small()?;
                    if k == 0 {
                        return None;
                    }
                    if k == 1 {
                        return x.a.sub_one();
                    }
                    if k.is_multiple_of(2) {
                        let half = x.a.pow(&Self::new(k / 2))?;
                        let lo = half.sub_one()?;
                        let hi = half.add(&Self::new(1))?;
                        lo.mul(&hi)
                    } else {
                        let even = x.a.pow(&Self::new(k - 1))?;
                        let even_m1 = even.sub_one()?;
                        let a1 = x.a.sub_one()?;
                        x.a.mul(&even_m1)?.add(&a1)
                    }
                }
            },
        }
    }

    fn factor(&self) -> (Self, Self) {
        match &self.0 {
            Value::Small(n) => {
                let (p, k) = primitive(*n);
                (Self::new(p), Self::new(k))
            }
            Value::Expr(x) if x.op == Op::Pow => (x.a.clone(), x.b.clone()),
            _ => (self.clone(), Self::new(1)),
        }
    }

    pub fn mul(&self, b: &Self) -> Option<Self> {
        match (self.small(), b.small()) {
            (Some(0), _) | (_, Some(0)) => return Some(Self::new(0)),
            (Some(1), _) => return Some(b.clone()),
            (_, Some(1)) => return Some(self.clone()),
            (Some(x), Some(y)) => {
                if let Some(z) = x.checked_mul(y) {
                    return Some(Self::new(z));
                }
            }
            _ => {}
        }
        let (a, i) = self.factor();
        let (c, j) = b.factor();
        if a == c {
            return a.pow(&i.add(&j)?);
        }
        self.expr(Op::Mul, b)
    }

    pub fn pow(&self, exponent: &Self) -> Option<Self> {
        match (self.small(), exponent.small()) {
            (_, Some(0)) | (Some(1), _) => return Some(Self::new(1)),
            (Some(0), _) => return Some(Self::new(0)),
            (_, Some(1)) => return Some(self.clone()),
            (Some(n), Some(k)) if k < 64 => {
                if let Some(z) = n.checked_pow(k as u32) {
                    return Some(Self::new(z));
                }
            }
            _ => {}
        }
        let (base, k) = self.factor();
        base.expr(Op::Pow, &k.mul(exponent)?)
    }

    pub fn value(&self, max_bits: u64) -> Option<BigUint> {
        let limit = max_bits.min(MAX_BITS);
        if self.bits_lower_bound() > limit {
            return None;
        }
        let Value::Expr(x) = &self.0 else {
            return self.small().map(BigUint::from);
        };
        let a = x.a.value(limit)?;
        match x.op {
            Op::Add => {
                let sum = a + x.b.value(limit)?;
                (sum.bits() <= limit).then_some(sum)
            }
            Op::Mul => limited_mul(&a, &x.b.value(limit)?, limit),
            Op::Pow => {
                let mut k = x.b.small()?;
                let mut base = a;
                let mut out = BigUint::from(1u8);
                while k != 0 {
                    if k & 1 == 1 {
                        out = limited_mul(&out, &base, limit)?;
                    }
                    k >>= 1;
                    if k != 0 {
                        base = limited_mul(&base, &base, limit)?;
                    }
                }
                Some(out)
            }
        }
    }

    pub fn modulo(&self, m: u32) -> Option<u32> {
        self.evaluate_mod(m, None)
    }

    pub fn pow_mod(&self, base: u64, m: u32) -> Option<u32> {
        self.evaluate_mod(m, Some(base))
    }

    pub fn geometric_mod(&self, base: u32, m: u32) -> Option<u32> {
        if m == 0 || !(1..=8192).contains(&base) {
            return None;
        }
        if m == 1 {
            return Some(0);
        }
        if base == 1 {
            return self.modulo(m);
        }
        let factors = (m, base - 1);
        let modulus = factors.value();
        let a = u64::from(base);
        let residue = if let Ok(small) = u32::try_from(modulus) {
            u64::from(self.pow_mod(a, small)?)
        } else if let Some(k) = self.small() {
            mod_pow::<(u32, u32)>(a, k, modulus)
        } else {
            WIDE_MODULI.with_borrow_mut(|chains| {
                let slot = chains
                    .iter()
                    .position(|v| v[0] == factors)
                    .unwrap_or_else(|| {
                        chains.rotate_right(1);
                        chains[0] = [(0, 0); 46];
                        chains[0][0] = factors;
                        0
                    });
                self.evaluate_chain(&mut chains[slot], Some(a))
            })?
        };
        Some((((residue + modulus - 1) % modulus) / (a - 1)) as u32)
    }

    fn evaluate_mod(&self, m: u32, base: Option<u64>) -> Option<u32> {
        if m == 0 {
            return None;
        }
        if m == 1 {
            return Some(0);
        }
        let m = u64::from(m);
        if let Some(n) = self.small() {
            return Some(base.map_or(n % m, |a| mod_pow::<u64>(a % m, n, m)) as u32);
        }
        MODULI
            .with_borrow_mut(|chains| {
                let slot = chains.iter().position(|v| v[0] == m).unwrap_or_else(|| {
                    chains.rotate_right(1);
                    chains[0] = [0; 33];
                    chains[0][0] = m;
                    0
                });
                self.evaluate_chain(&mut chains[slot], base)
            })
            .map(|r| r as u32)
    }

    fn evaluate_chain<'a, M: Modulus>(&'a self, chain: &mut [M], base: Option<u64>) -> Option<u64> {
        let m = chain[0].value();
        let mut compute = |cache: &mut [Cached<'a, M::Word>]| match base {
            Some(a) => Some(mod_pow::<M>(a % m, self.exponent(0, chain, cache)?, m)),
            None => self.residue(0, chain, cache),
        };
        if self.size() < 32 {
            compute(&mut [])
        } else {
            compute(&mut [None; MAX_DEPTH])
        }
    }

    fn exponent<'a, M: Modulus>(
        &'a self,
        i: usize,
        chain: &mut [M],
        cache: &mut [Cached<'a, M::Word>],
    ) -> Option<u64> {
        if let Some(k) = self.small() {
            return Some(k);
        }
        if chain[i + 1].value() == 0 {
            chain[i + 1] = chain[i].next();
        }
        Some(chain[i + 1].value() + self.residue(i + 1, chain, cache)?)
    }

    fn residue<'a, M: Modulus>(
        &'a self,
        i: usize,
        chain: &mut [M],
        cache: &mut [Cached<'a, M::Word>],
    ) -> Option<u64> {
        let m = chain[i].value();
        if m == 1 {
            return Some(0);
        }
        let x = match &self.0 {
            Value::Small(n) => return Some(n % m),
            Value::Hyper(_) => return None,
            Value::Expr(x) => x,
        };
        if let Some(Some((prev, modulus, r))) = cache.get(x.depth - 1) {
            if (*modulus).into() == m && std::ptr::eq(*prev, x.as_ref()) {
                return Some((*r).into());
            }
        }
        let a = x.a.residue(i, chain, cache)?;
        let out = match x.op {
            Op::Add => (a + x.b.residue(i, chain, cache)?) % m,
            Op::Mul => M::product(a, x.b.residue(i, chain, cache)?, m),
            Op::Pow => mod_pow::<M>(a, x.b.exponent(i, chain, cache)?, m),
        };
        if let Some(slot) = cache.get_mut(x.depth - 1) {
            *slot = Some((x.as_ref(), M::pack(m), M::pack(out)));
        }
        Some(out)
    }

    pub fn label(&self) -> String {
        let mut out = String::new();
        self.print(&mut out, Op::Add);
        out
    }

    fn print(&self, out: &mut String, min: Op) {
        let x = match &self.0 {
            Value::Small(n) => {
                out.push_str(&n.to_string());
                return;
            }
            Value::Hyper(h) => {
                out.push_str(&h.label());
                return;
            }
            Value::Expr(x) => x,
        };
        let parens = x.op < min || min == Op::Pow;
        if parens {
            out.push('(');
        }
        x.a.print(out, x.op);
        out.push(match x.op {
            Op::Add => '+',
            Op::Mul => '*',
            Op::Pow => '^',
        });
        x.b.print(out, x.op);
        if parens {
            out.push(')');
        }
    }
}

/// Exact affine symbolic natural `a * n + b` used by symbolic partial evaluation.
#[derive(Clone)]
pub(super) struct Linear {
    pub(super) a: Nat,
    pub(super) b: Nat,
}

impl Linear {
    pub(super) fn new(n: u64) -> Self {
        Self::constant(Nat::new(n))
    }
    pub(super) fn constant(b: Nat) -> Self {
        Self { a: Nat::new(0), b }
    }
    pub(super) fn exact(&self) -> Option<&Nat> {
        (self.a.small() == Some(0)).then_some(&self.b)
    }
    pub(super) fn small(&self) -> Option<u64> {
        self.exact()?.small()
    }
    pub(super) fn positive(&self) -> bool {
        self.b.small() != Some(0)
    }
    pub(super) fn sub_one(&self) -> Option<Self> {
        Some(Self {
            a: self.a.clone(),
            b: self.b.sub_one()?,
        })
    }
    pub(super) fn add(&self, x: &Self) -> Option<Self> {
        Some(Self {
            a: self.a.add(&x.a)?,
            b: self.b.add(&x.b)?,
        })
    }
    pub(super) fn mul(&self, x: &Self) -> Option<Self> {
        if self.exact().is_none() && x.exact().is_none() {
            return None;
        }
        Some(Self {
            a: self.a.mul(&x.b)?.add(&self.b.mul(&x.a)?)?,
            b: self.b.mul(&x.b)?,
        })
    }
    pub(super) fn pow(&self, x: &Self) -> Option<Self> {
        Some(Self::constant(self.exact()?.pow(x.exact()?)?))
    }
    pub(super) fn iterate(&self, k: &Nat, start: &Nat) -> Option<Self> {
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

fn limited_mul(a: &BigUint, b: &BigUint, limit: u64) -> Option<BigUint> {
    if a.bits() + b.bits() > limit + 1 {
        return None;
    }
    let c = a * b;
    (c.bits() <= limit).then_some(c)
}

fn phi(m: u64) -> u64 {
    let (mut n, mut tot, mut p) = (m, m, 2);
    while p * p <= n {
        if n.is_multiple_of(p) {
            tot -= tot / p;
            while n.is_multiple_of(p) {
                n /= p;
            }
        }
        p += if p == 2 { 1 } else { 2 };
    }
    if n > 1 {
        tot -= tot / n;
    }
    tot
}

fn mod_pow<M: Modulus>(mut a: u64, mut k: u64, m: u64) -> u64 {
    let mut r = 1;
    while k > 0 {
        if k & 1 != 0 {
            r = M::product(r, a, m);
        }
        a = M::product(a, a, m);
        k >>= 1;
    }
    r
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_traits::ToPrimitive;

    fn n(x: u64) -> Nat {
        Nat::new(x)
    }

    #[test]
    fn constants_and_boundary() {
        assert_eq!(n(0).pow(&n(0)), Some(n(1)));
        assert_eq!(n(0).value(0), Some(0u32.into()));
        assert_eq!(n(1).value(0), None);
        assert_eq!(n(2).pow(&n(63)).unwrap().small(), Some(1u64 << 63));
        let large = n(2).pow(&n(64)).unwrap();
        assert_eq!(large.small(), None);
        assert_eq!(large.value(64), None);
        assert_eq!(large.value(65), Some(BigUint::from(1u8) << 64));
        assert_eq!(large.capped(91), 91);
        assert_eq!(n(7).capped(99), 7);
        assert_eq!(n(1 << 63).add(&n(1 << 63)), Some(large.clone()));
        assert_eq!(n(4).pow(&n(32)), Some(large.clone()));
        assert_eq!(large.pow(&n(0)), Some(n(1)));
        assert_eq!(n(1).pow(&large), Some(n(1)));
        assert_eq!(n(0).pow(&large), Some(n(0)));
        assert_eq!(n(0).mul(&large), Some(n(0)));
        assert_eq!(large.modulo(0), None);
        assert_eq!(large.modulo(1), Some(0));
        assert_eq!(n(0).pow_mod(0, 1), Some(0));
        assert_eq!(n(0).pow_mod(0, 9), Some(1));
        assert_eq!(n(1).pow_mod(u64::MAX, 0), None);
        assert_eq!(n(2).pow_mod(u64::MAX, 10), Some(5));
        assert_eq!(n(2).pow(&n(u64::MAX)).unwrap().value(u64::MAX), None);
        assert_eq!(n(0).sub_one(), None);
        assert_eq!(n(1).sub_one(), Some(n(0)));
        assert_eq!(large.sub_one(), Some(n(u64::MAX)));
        let p256 = n(2).pow(&n(256)).unwrap();
        let p256_m1 = p256.sub_one().unwrap();
        assert_eq!(
            p256_m1.value(256),
            Some((BigUint::from(1u8) << 256usize) - 1u8)
        );
    }

    #[test]
    fn census_tower_and_modular_crosscheck() {
        let two = n(2);
        let exponent = two.pow(&n(50_331_648)).unwrap();
        let t = two.pow(&exponent).unwrap();
        assert_eq!(t.label(), "2^(2^50331648)");
        assert_eq!(t.size(), 5);
        assert_eq!(t.bits_lower_bound(), u64::MAX);
        assert_eq!(t.modulo(3), Some(1));
        assert_eq!(t.modulo(7), Some(2));
        assert_eq!(t.modulo(10), Some(6));
        assert_eq!(t.modulo(1 << 31), Some(0));
        for b in [2, 3, 6, 9, 12, 17, 72, 256, 625, u64::MAX] {
            let e = n(2).pow(&n(512)).unwrap();
            let huge = e.value(513).unwrap();
            let p = n(b).pow(&e).unwrap();
            for m in [2, 3, 8, 9, 10, 24, 64, 385, 65537, u32::MAX - 4, u32::MAX] {
                let expected = BigUint::from(b).modpow(&huge, &BigUint::from(m));
                assert_eq!(p.modulo(m), expected.to_u32());
                assert_eq!(e.pow_mod(b, m), expected.to_u32());
            }
        }
    }

    #[test]
    fn geometric_series_invariants() {
        let two = n(2);
        let mut tower = two.clone();
        while let Some(next) = two.pow(&tower) {
            if next == tower {
                break;
            }
            tower = next;
        }
        for m in [3, 67, 1 << 31, u32::MAX, u32::MAX - 4] {
            for base in [2, 3, 4, 73, 1025, 8191, 8192] {
                let expected = u64::from(tower.pow_mod(u64::from(base), m).unwrap());
                let sum = u64::from(tower.geometric_mod(base, m).unwrap());
                assert_eq!((sum * u64::from(base - 1) + 1) % u64::from(m), expected);
            }
        }
    }
}
