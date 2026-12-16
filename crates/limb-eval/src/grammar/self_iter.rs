//! Total-order astronomical size ranking (`SizeRank`) and pure-beta super-linear /
//! self-applied Church-iterator algebra (`StepExpr`, `HyperExpr`).
//!
//! Strictly pure beta-calculus (zero eta), zero floating-point operations.

use super::nat::Nat;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use std::cmp::Ordering;
use std::fmt;
use std::sync::Arc;

/// Limit for materializing *new* powers. An existing BigUint retains every bit.
pub const MAX_EXACT_BITS: u64 = 1 << 20;

/// Order of the represented sizes or lower bounds, not a proof of the order
/// of two unknown normal forms. Use the constructors to normalize towers:
/// height 1 has top > MAX_EXACT_BITS, higher towers have top >= 64.
/// A height-1 tower can overlap an already materialized exact value.
/// Higher towers exceed every BigUint addressable by a u64 bit count.
#[derive(Clone, Debug)]
pub enum SizeRank {
    /// Unmeasured normal form (e.g. closure-interned demand proof); never beats any known size.
    Unknown,
    /// Materialized BLC bit-length.
    Exact(BigUint),
    /// Power-of-two tower `2^(2^(... height twos ... ^ top))`, plus `dead_lams` outer lambdas.
    ExpTower {
        height: u64,
        top: u64,
        dead_lams: u64,
    },
    /// Knuth up-arrow lower bound `2 ↑^arrows count`, plus `dead_lams` outer lambdas.
    Hyper {
        arrows: u32,
        count: u64,
        dead_lams: u64,
    },
}

impl SizeRank {
    /// Construct a canonical `SizeRank` from an exact `BigUint`.
    pub fn from_exact(b: BigUint) -> Self {
        Self::Exact(b)
    }

    /// Construct a canonical `SizeRank` for `2^(2^(... height twos ... ^ top)) + 2 * dead_lams`.
    pub fn from_exp_tower(mut height: u64, mut top: u64, dead_lams: u64) -> Self {
        while height >= 2 && top < 64 {
            height -= 1;
            top = 1u64 << top;
        }
        if height == 0 {
            let val = BigUint::from(top) + (BigUint::from(dead_lams) << 1usize);
            return Self::from_exact(val);
        }
        if height == 1 && top <= MAX_EXACT_BITS {
            let val = (BigUint::from(1u8) << (top as usize)) + (BigUint::from(dead_lams) << 1usize);
            return Self::from_exact(val);
        }
        Self::ExpTower {
            height,
            top,
            dead_lams,
        }
    }

    /// Construct a canonical `SizeRank` for `2 ↑^arrows count + 2 * dead_lams`.
    pub fn from_hyper(arrows: u32, count: u64, dead_lams: u64) -> Self {
        let dead = BigUint::from(dead_lams) << 1usize;
        if count == 0 {
            return Self::from_exact(BigUint::from(1u8) + dead);
        }
        if count == 1 {
            return Self::from_exact(BigUint::from(2u8) + dead);
        }
        match arrows {
            0 => Self::from_exact((BigUint::from(count) << 1usize) + dead),
            1 => Self::from_exp_tower(1, count, dead_lams),
            2 => match count {
                2 => Self::from_exact(BigUint::from(4u8) + dead),
                3 => Self::from_exact(BigUint::from(16u8) + dead),
                4 => Self::from_exact(BigUint::from(65_536u32) + dead),
                5 => Self::from_exp_tower(1, 65_536, dead_lams),
                c => Self::from_exp_tower(c - 4, 65_536, dead_lams),
            },
            3 => match count {
                2 => Self::from_exact(BigUint::from(4u8) + dead),
                3 => Self::from_exact(BigUint::from(65_536u32) + dead),
                4 => Self::from_exp_tower(65_532, 65_536, dead_lams),
                c => Self::Hyper {
                    arrows: 3,
                    count: c,
                    dead_lams,
                },
            },
            a => match count {
                2 => Self::from_exact(BigUint::from(4u8) + dead),
                3 => Self::from_hyper(a - 1, 4, dead_lams),
                c => Self::Hyper {
                    arrows: a,
                    count: c,
                    dead_lams,
                },
            },
        }
    }

    /// Lift across one dead outer lambda (`00<M>`, adding +2 BLC bits).
    pub fn add_dead_lam(&self) -> Self {
        self.with_dead_lams(1)
    }

    /// Lift across one neutral wrapper (`\a. a M`, adding +6 BLC bits).
    pub(crate) fn add_neutral_wrap(&self) -> Self {
        self.with_dead_lams(3)
    }

    /// Attach `dl` dead outer lambdas to an inner rank.
    pub fn with_dead_lams(&self, dl: u64) -> Self {
        if dl == 0 {
            return self.clone();
        }
        match self {
            Self::Unknown => Self::Unknown,
            Self::Exact(b) => Self::from_exact(b + (BigUint::from(dl) << 1usize)),
            Self::ExpTower {
                height,
                top,
                dead_lams,
            } => Self::ExpTower {
                height: *height,
                top: *top,
                dead_lams: dead_lams.saturating_add(dl),
            },
            Self::Hyper {
                arrows,
                count,
                dead_lams,
            } => Self::Hyper {
                arrows: *arrows,
                count: *count,
                dead_lams: dead_lams.saturating_add(dl),
            },
        }
    }

    /// True if this rank exceeds exact materialization (`ExpTower` or `Hyper`).
    pub fn is_astronomical(&self) -> bool {
        matches!(self, Self::ExpTower { .. } | Self::Hyper { .. })
    }

    /// Backwards-compatible `u64` lower bound on binary bit-length (`.bits()`).
    pub fn bits_lower_bound(&self) -> u64 {
        match self {
            Self::Unknown => 0,
            Self::Exact(b) => b.bits(),
            Self::ExpTower { height: 1, top, .. } => top.saturating_add(1),
            Self::ExpTower { .. } | Self::Hyper { .. } => u64::MAX,
        }
    }

    /// Exact integer tetration floor `k` such that this rank `>= 2^^k` (for `ExpTower { height >= 3 }`).
    pub fn tetration_floor(&self) -> Option<u64> {
        match self {
            Self::ExpTower { height, top, .. } if *height >= 2 => {
                Some(height.saturating_add(if *top >= 65_536 { 4 } else { 3 }))
            }
            _ => None,
        }
    }

    /// Sound lower bound for `2^self`.
    pub fn pow2(&self) -> Self {
        match self {
            Self::Unknown => Self::Unknown,
            Self::Exact(b) => {
                if let Some(e) = b.to_u64() {
                    Self::from_exp_tower(1, e, 0)
                } else {
                    // `b >= 2^(b.bits() - 1)` with `b.bits() - 1 >= 64`.
                    Self::from_exp_tower(2, b.bits().saturating_sub(1), 0)
                }
            }
            Self::ExpTower { height, top, .. } => {
                Self::from_exp_tower(height.saturating_add(1), *top, 0)
            }
            Self::Hyper { arrows, count, .. } => Self::Hyper {
                arrows: *arrows,
                count: *count,
                dead_lams: 0,
            },
        }
    }

    /// Human-readable short notation (`1234`, `>2^12086286978762`, `>2^(2^2059)`, `>2^^33`, `>2^^^17`).
    pub fn format_short(&self) -> String {
        match self {
            Self::Unknown => "?".to_owned(),
            Self::Exact(b) => b.to_string(),
            Self::ExpTower { height: 1, top, .. } => format!(">2^{top}"),
            Self::ExpTower { height: 2, top, .. } => format!(">2^(2^{top})"),
            Self::ExpTower { height, top, .. } => {
                let tet = height.saturating_add(if *top >= 65_536 { 4 } else { 3 });
                format!(">2^^{tet}")
            }
            Self::Hyper { arrows, count, .. } => {
                if *arrows <= 6 {
                    format!(">2{}{count}", "^".repeat(*arrows as usize))
                } else {
                    format!(">2↑^{arrows}({count})")
                }
            }
        }
    }
}

impl fmt::Display for SizeRank {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.format_short())
    }
}

// For k >= 128, compute b - 2^k without allocating, where k is
// the leading bit index. None means the residual exceeds u128.
fn tower_tail(b: &BigUint, k: u64) -> Option<u128> {
    let mut words = b.iter_u64_digits();
    let lo = u128::from(words.next()?);
    let hi = u128::from(words.next()?);
    if words.next_back()? != 1 << (k % 64) || words.any(|w| w != 0) {
        return None;
    }
    Some(lo | (hi << 64))
}

#[inline]
fn cmp_tower(b: &BigUint, top: u64, dead: u64) -> Ordering {
    let tail = u128::from(dead) << 1;
    if top < 128 {
        // Only possible for a directly constructed, non-canonical variant.
        return b
            .to_u128()
            .map_or(Ordering::Greater, |v| v.cmp(&small_tower(top, dead)));
    }
    match b.bits().saturating_sub(1).cmp(&top) {
        Ordering::Equal => tower_tail(b, top).map_or(Ordering::Greater, |t| t.cmp(&tail)),
        ord => ord,
    }
}

impl PartialEq for SizeRank {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for SizeRank {}

impl std::hash::Hash for SizeRank {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        use SizeRank::*;
        // Equal exact and symbolic values share the same hash key.
        match self {
            Unknown => 0u8.hash(state),
            ExpTower {
                height: 0,
                top,
                dead_lams,
            } => Self::from_exp_tower(0, *top, *dead_lams).hash(state),
            Exact(b) => {
                let k = b.bits().saturating_sub(1);
                if k >= 128 {
                    if let Some(tail) = tower_tail(b, k) {
                        return (2u8, 1u64, k, tail).hash(state);
                    }
                }
                (1u8, b).hash(state);
            }
            ExpTower {
                height: 1,
                top,
                dead_lams,
            } if *top < 128 => {
                (1u8, BigUint::from(small_tower(*top, *dead_lams))).hash(state);
            }
            ExpTower {
                height,
                top,
                dead_lams,
            } => (2u8, height, top, u128::from(*dead_lams) << 1).hash(state),
            Hyper {
                arrows,
                count,
                dead_lams,
            } => (3u8, arrows, count, dead_lams).hash(state),
        }
    }
}

fn small_tower(top: u64, dead: u64) -> u128 {
    (1u128 << top) + (u128::from(dead) << 1)
}

impl PartialOrd for SizeRank {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SizeRank {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        use SizeRank::*;
        match (self, other) {
            (Exact(a), Exact(b)) => a.cmp(b),
            // The common mixed pair needs only the length of the existing integer.
            (Exact(b), ExpTower { height: 1, top, .. })
                if *top >= 128 && b.iter_u64_digits().len() as u64 <= *top / 64 =>
            {
                Ordering::Less
            }
            (ExpTower { height: 1, top, .. }, Exact(b))
                if *top >= 128 && b.iter_u64_digits().len() as u64 <= *top / 64 =>
            {
                Ordering::Greater
            }
            _ => self.cmp_symbolic(other),
        }
    }
}

impl SizeRank {
    fn cmp_symbolic(&self, other: &Self) -> Ordering {
        use SizeRank::*;
        match (self, other) {
            (Unknown, Unknown) => Ordering::Equal,
            (Unknown, _) => Ordering::Less,
            (_, Unknown) => Ordering::Greater,
            (Exact(_), Exact(_)) => unreachable!(),
            // Raw zero-height variants denote top + 2 * dead_lams.
            (
                ExpTower {
                    height: 0,
                    top,
                    dead_lams,
                },
                rhs,
            ) => SizeRank::from_exp_tower(0, *top, *dead_lams).cmp(rhs),
            (
                lhs,
                ExpTower {
                    height: 0,
                    top,
                    dead_lams,
                },
            ) => lhs.cmp(&SizeRank::from_exp_tower(0, *top, *dead_lams)),
            (
                Exact(b),
                ExpTower {
                    height: 1,
                    top,
                    dead_lams,
                },
            ) => cmp_tower(b, *top, *dead_lams),
            (
                ExpTower {
                    height: 1,
                    top,
                    dead_lams,
                },
                Exact(b),
            ) => cmp_tower(b, *top, *dead_lams).reverse(),
            (Exact(_), _) => Ordering::Less,
            (_, Exact(_)) => Ordering::Greater,
            (
                ExpTower {
                    height: h1,
                    top: t1,
                    dead_lams: d1,
                },
                ExpTower {
                    height: h2,
                    top: t2,
                    dead_lams: d2,
                },
            ) => {
                if *h1 == 1 && *h2 == 1 && *t1 < 128 && *t2 < 128 {
                    small_tower(*t1, *d1).cmp(&small_tower(*t2, *d2))
                } else {
                    (*h1, *t1, *d1).cmp(&(*h2, *t2, *d2))
                }
            }
            (ExpTower { .. }, Hyper { .. }) => Ordering::Less,
            (Hyper { .. }, ExpTower { .. }) => Ordering::Greater,
            (
                Hyper {
                    arrows: a1,
                    count: c1,
                    dead_lams: d1,
                },
                Hyper {
                    arrows: a2,
                    count: c2,
                    dead_lams: d2,
                },
            ) => (*a1, *c1, *d1).cmp(&(*a2, *c2, *d2)),
        }
    }
}

/// Pure-integer lower bound on `floor(e * log2(b))` for `b >= 2`, zero floats.
/// Uses 48 fractional bits via exact 120-bit fixed-point squaring in `u128`.
pub(super) fn mul_log2_floor(e: u64, b: u64) -> u64 {
    if b < 2 || e == 0 {
        return 0;
    }
    let k = u64::from(b.ilog2());
    if b.is_power_of_two() {
        return e.saturating_mul(k);
    }
    let mut v: u128 = u128::from(b) << (120 - k);
    let mask: u128 = (1u128 << 60) - 1;
    let mut frac: u64 = 0;
    for bit in (0..48u32).rev() {
        let hi = v >> 60;
        let lo = v & mask;
        v = hi * hi + ((2 * hi * lo + ((lo * lo) >> 60)) >> 60);
        if v >= (2u128 << 120) {
            frac |= 1u64 << bit;
            v >>= 1;
        }
    }
    let int_part = u128::from(e) * u128::from(k);
    let frac_part = (u128::from(e) * u128::from(frac)) >> 48;
    u64::try_from(int_part + frac_part).unwrap_or(u64::MAX)
}

/// Sound lower bound for `a + b` on `SizeRank`.
pub(super) fn rank_add(a: &SizeRank, b: &SizeRank) -> SizeRank {
    match (a, b) {
        (SizeRank::Exact(x), SizeRank::Exact(y)) => SizeRank::from_exact(x + y),
        _ => a.max(b).clone(),
    }
}

/// Sound lower bound for `a * b` on `SizeRank`.
pub(super) fn rank_mul(a: &SizeRank, b: &SizeRank) -> SizeRank {
    match (a, b) {
        (SizeRank::Exact(x), SizeRank::Exact(y)) => {
            if *x == BigUint::ZERO || *y == BigUint::ZERO {
                return SizeRank::Exact(BigUint::ZERO);
            }
            let sum_bits = x.bits().saturating_add(y.bits());
            if sum_bits <= MAX_EXACT_BITS + 1 {
                SizeRank::from_exact(x * y)
            } else {
                SizeRank::from_exp_tower(1, sum_bits.saturating_sub(2), 0)
            }
        }
        (SizeRank::Exact(x), other) | (other, SizeRank::Exact(x)) => {
            if *x == BigUint::ZERO {
                SizeRank::Exact(BigUint::ZERO)
            } else {
                other.clone()
            }
        }
        (
            SizeRank::ExpTower {
                height: 1, top: t1, ..
            },
            SizeRank::ExpTower {
                height: 1, top: t2, ..
            },
        ) => SizeRank::from_exp_tower(1, t1.saturating_add(*t2), 0),
        _ => a.max(b).clone(),
    }
}

/// Sound lower bound for `base ^ exp` on `SizeRank`.
pub(super) fn rank_pow(base: &SizeRank, exp: &SizeRank) -> SizeRank {
    if matches!(exp, SizeRank::Exact(e) if *e == BigUint::ZERO) {
        return SizeRank::Exact(BigUint::from(1u8));
    }
    if let SizeRank::Exact(b) = base {
        if *b == BigUint::ZERO {
            return SizeRank::Exact(BigUint::ZERO);
        }
        if *b == BigUint::from(1u8) {
            return SizeRank::Exact(BigUint::from(1u8));
        }
        if let SizeRank::Exact(e) = exp {
            if let (Some(bu), Some(eu)) = (b.to_u64(), e.to_u64()) {
                let lb = mul_log2_floor(eu, bu);
                if lb <= 4096 {
                    if let Ok(eu32) = u32::try_from(eu) {
                        return SizeRank::from_exact(b.pow(eu32));
                    }
                }
                return SizeRank::from_exp_tower(1, lb, 0);
            }
            if let Some(eu) = e.to_u64() {
                let b_log2 = b.bits().saturating_sub(1);
                let lb = eu.saturating_mul(b_log2);
                return SizeRank::from_exp_tower(1, lb, 0);
            }
            // `b >= 2`, `e >= 2^64`: `b^e >= 2^e >= 2^(2^(e.bits() - 1))`.
            return SizeRank::from_exp_tower(2, e.bits().saturating_sub(1), 0);
        }
        return exp.pow2();
    }
    // `base` is `ExpTower` or `Hyper` (so `base >= 2^(2^20)`).
    match (base, exp) {
        (SizeRank::ExpTower { height: 1, top, .. }, SizeRank::Exact(e)) => {
            if let Some(eu) = e.to_u64() {
                let prod = u128::from(*top) * u128::from(eu);
                if let Ok(p64) = u64::try_from(prod) {
                    SizeRank::from_exp_tower(1, p64, 0)
                } else {
                    let bits = u64::from(u128::BITS - prod.leading_zeros());
                    SizeRank::from_exp_tower(2, bits.saturating_sub(1), 0)
                }
            } else {
                SizeRank::from_exp_tower(2, e.bits().saturating_sub(1), 0)
            }
        }
        (_, SizeRank::Exact(_)) => base.clone(),
        _ => base.max(&exp.pow2()).clone(),
    }
}

/// Symbolic positive-domain arithmetic expression over `Var` (`n >= 1`),
/// discovered by pure-beta symbolic probing of closures.
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum StepExpr {
    /// Positive iteration variable `n >= 1`.
    Var,
    /// Exact constant natural `c`.
    Const(Nat),
    /// `a * b`
    Mul(Arc<StepExpr>, Arc<StepExpr>),
    /// `base ^ exp`
    Pow(Arc<StepExpr>, Arc<StepExpr>),
    /// `step^{count}(seed)` — iterated application of an inner positive `StepExpr`.
    Iter {
        step: Arc<StepExpr>,
        count: Arc<StepExpr>,
        seed: Nat,
    },
}

impl StepExpr {
    pub fn var() -> Arc<Self> {
        Arc::new(Self::Var)
    }

    pub fn constant(n: Nat) -> Arc<Self> {
        Arc::new(Self::Const(n))
    }

    pub fn mul(a: Arc<Self>, b: Arc<Self>) -> Arc<Self> {
        if let (Self::Const(x), Self::Const(y)) = (&*a, &*b) {
            if let Some(z) = x.mul(y) {
                return Arc::new(Self::Const(z));
            }
        }
        Arc::new(Self::Mul(a, b))
    }

    pub fn pow(base: Arc<Self>, exp: Arc<Self>) -> Arc<Self> {
        if let (Self::Const(x), Self::Const(y)) = (&*base, &*exp) {
            if let Some(z) = x.pow(y) {
                return Arc::new(Self::Const(z));
            }
        }
        Arc::new(Self::Pow(base, exp))
    }

    /// True if guaranteed `>= 1` for every `Var >= 1` (pure-beta precondition for `c_a c_b = c_{b^a}`).
    pub fn is_positive(&self) -> bool {
        match self {
            Self::Var => true,
            Self::Const(c) => c.small() != Some(0),
            Self::Mul(a, b) => a.is_positive() && b.is_positive(),
            Self::Pow(a, _) => a.is_positive(),
            Self::Iter { step, seed, .. } => seed.small() != Some(0) && step.is_positive(),
        }
    }

    /// True if guaranteed `>= 2` for every `Var >= 2`.
    fn ge_two(&self) -> bool {
        match self {
            Self::Var => true,
            Self::Const(c) => c.small().is_none_or(|v| v >= 2),
            Self::Mul(a, b) => (a.ge_two() && b.is_positive()) || (b.ge_two() && a.is_positive()),
            Self::Pow(a, b) => a.ge_two() && b.is_positive(),
            Self::Iter { step, seed, .. } => seed.small().is_none_or(|v| v >= 2) && step.ge_two(),
        }
    }

    /// True if guaranteed `>= Var` for every `Var >= 2`.
    fn ge_var(&self) -> bool {
        match self {
            Self::Var => true,
            Self::Const(_) => false,
            Self::Mul(a, b) => (a.ge_var() && b.is_positive()) || (b.ge_var() && a.is_positive()),
            Self::Pow(a, b) => (a.ge_two() && b.ge_var()) || (a.ge_var() && b.is_positive()),
            Self::Iter {
                step, count, seed, ..
            } => count.ge_var() && step.ge_pow2() && seed.small().is_none_or(|v| v >= 2),
        }
    }

    /// Structurally proves `∀ n >= 2, self(n) >= 2^n`.
    pub fn ge_pow2(&self) -> bool {
        match self {
            Self::Pow(a, b) => a.ge_two() && b.ge_var(),
            Self::Mul(a, b) => (a.ge_pow2() && b.is_positive()) || (b.ge_pow2() && a.is_positive()),
            Self::Iter {
                step, count, seed, ..
            } => count.ge_var() && step.ge_pow2() && seed.small().is_none_or(|v| v >= 2),
            Self::Var | Self::Const(_) => false,
        }
    }

    /// Structurally proves `∀ m >= 1, self(m) > 2 ↑↑ m` (tetration growth per self-iteration step).
    pub fn gt_tetration(&self) -> bool {
        match self {
            Self::Iter {
                step, count, seed, ..
            } => count.ge_var() && step.ge_pow2() && seed.small().is_none_or(|v| v >= 2),
            Self::Mul(a, b) => {
                (a.gt_tetration() && b.is_positive()) || (b.gt_tetration() && a.is_positive())
            }
            _ => false,
        }
    }

    /// Sound `SizeRank` evaluation of `self` on a lower bound `x`.
    pub fn eval_rank(&self, x: &SizeRank) -> SizeRank {
        match self {
            Self::Var => x.clone(),
            Self::Const(c) => c.size_rank(),
            Self::Mul(a, b) => rank_mul(&a.eval_rank(x), &b.eval_rank(x)),
            Self::Pow(a, b) => rank_pow(&a.eval_rank(x), &b.eval_rank(x)),
            Self::Iter { step, count, seed } => {
                iter_size_rank(step, &count.eval_rank(x), &seed.size_rank())
            }
        }
    }

    /// Number of exponential-tower levels added per application on large `ExpTower` inputs.
    pub fn tower_delta(&self) -> u64 {
        let probe = SizeRank::ExpTower {
            height: 100,
            top: 64,
            dead_lams: 0,
        };
        match self.eval_rank(&probe) {
            SizeRank::ExpTower { height, .. } => height.saturating_sub(100),
            _ => 0,
        }
    }

    pub fn label(&self) -> String {
        match self {
            Self::Var => "n".to_owned(),
            Self::Const(c) => c.label(),
            Self::Mul(a, b) => format!("({}*{})", a.label(), b.label()),
            Self::Pow(a, b) => format!("({}^{})", a.label(), b.label()),
            Self::Iter { step, count, seed } => {
                format!(
                    "iter(n->{},{},{})",
                    step.label(),
                    count.label(),
                    seed.label()
                )
            }
        }
    }
}

/// Compact O(1)-size symbolic hyper-operator natural (`Value::Hyper` in `nat.rs`).
#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum HyperExpr {
    /// `step^{count}(seed)` for a positive `StepExpr` and `seed >= 1`.
    Iter {
        step: Arc<StepExpr>,
        count: Nat,
        seed: Nat,
    },
    /// Self-iteration recurrence `r_{steps - steps_minus}` where `r_0 = start` and
    /// `r_{j+1} = next_m(r_j)`.
    SelfIter {
        next_m: Arc<StepExpr>,
        steps: Nat,
        steps_minus: u64,
        start: Nat,
    },
}

/// Lightweight zero-allocation accumulator for exact low-iteration warmup inside `iter_size_rank`.
#[derive(Clone, Copy)]
enum Acc {
    Small(u64),
    Tower(u64, u64),
}

impl Acc {
    fn from_rank(r: &SizeRank) -> Option<Self> {
        match r {
            SizeRank::Exact(b) => Some(match b.to_u64() {
                Some(u) => Self::Small(u),
                None => Self::Tower(1, b.bits().saturating_sub(1)),
            }),
            SizeRank::ExpTower { height, top, .. } => Some(Self::Tower(*height, *top)),
            _ => None,
        }
    }

    fn to_rank(self) -> SizeRank {
        match self {
            Self::Small(u) => SizeRank::Exact(BigUint::from(u)),
            Self::Tower(h, t) => SizeRank::from_exp_tower(h, t, 0),
        }
    }
}

fn eval_acc(e: &StepExpr, x: Acc) -> Option<Acc> {
    match e {
        StepExpr::Var => Some(x),
        StepExpr::Const(c) => Acc::from_rank(&c.size_rank()),
        StepExpr::Mul(a, b) => match (eval_acc(a, x)?, eval_acc(b, x)?) {
            (Acc::Small(u), Acc::Small(v)) => Some(match u.checked_mul(v) {
                Some(p) => Acc::Small(p),
                None => {
                    let p = u128::from(u) * u128::from(v);
                    Acc::Tower(
                        1,
                        u64::from(u128::BITS - p.leading_zeros()).saturating_sub(1),
                    )
                }
            }),
            (Acc::Tower(1, t1), Acc::Tower(1, t2)) => Some(Acc::Tower(1, t1.saturating_add(t2))),
            (Acc::Tower(h1, t1), Acc::Tower(h2, t2)) => {
                let (h, t) = (h1, t1).max((h2, t2));
                Some(Acc::Tower(h, t))
            }
            (Acc::Tower(h, t), Acc::Small(s)) | (Acc::Small(s), Acc::Tower(h, t)) => {
                Some(if s == 0 {
                    Acc::Small(0)
                } else {
                    Acc::Tower(h, t)
                })
            }
        },
        StepExpr::Pow(a, b) => match (eval_acc(a, x)?, eval_acc(b, x)?) {
            (Acc::Small(base), Acc::Small(exp)) => {
                if exp == 0 || base == 1 {
                    return Some(Acc::Small(1));
                }
                if base == 0 {
                    return Some(Acc::Small(0));
                }
                if let Some(p) = u32::try_from(exp)
                    .ok()
                    .and_then(|e32| base.checked_pow(e32))
                {
                    return Some(Acc::Small(p));
                }
                Some(Acc::Tower(1, mul_log2_floor(exp, base)))
            }
            (Acc::Small(base), Acc::Tower(h, t)) => Some(if base < 2 {
                Acc::Small(base)
            } else {
                Acc::Tower(h.saturating_add(1), t)
            }),
            (Acc::Tower(1, top), Acc::Small(exp)) => {
                let prod = u128::from(top) * u128::from(exp);
                Some(match u64::try_from(prod) {
                    Ok(p64) => Acc::Tower(1, p64),
                    Err(_) => {
                        let bits = u64::from(u128::BITS - prod.leading_zeros());
                        Acc::Tower(2, bits.saturating_sub(1))
                    }
                })
            }
            (Acc::Tower(h, t), Acc::Small(_)) => Some(Acc::Tower(h, t)),
            (Acc::Tower(h1, t1), Acc::Tower(h2, t2)) => {
                let (h, t) = (h1, t1).max((h2.saturating_add(1), t2));
                Some(Acc::Tower(h, t))
            }
        },
        StepExpr::Iter { .. } => None,
    }
}

/// Sound `SizeRank` lower bound for `step^{count}(seed)`.
pub(super) fn iter_size_rank(step: &StepExpr, count: &SizeRank, seed: &SizeRank) -> SizeRank {
    match count {
        SizeRank::Unknown => return seed.clone(),
        SizeRank::Exact(c) if *c == BigUint::ZERO => return seed.clone(),
        SizeRank::Hyper {
            arrows: 3,
            count: c,
            ..
        } if step.ge_pow2() => {
            return SizeRank::from_hyper(3, c.saturating_add(1), 0);
        }
        SizeRank::Hyper {
            arrows, count: c, ..
        } if *arrows >= 4 && step.ge_pow2() => {
            return SizeRank::from_hyper(*arrows, *c, 0);
        }
        SizeRank::ExpTower { height, top, .. } if step.ge_pow2() => {
            if *height > 65_532 || (*height == 65_532 && *top >= 65_536) {
                return SizeRank::from_hyper(3, 5, 0);
            }
            return SizeRank::from_exp_tower(u64::MAX, 64, 0);
        }
        _ => {}
    }

    let delta = step.tower_delta();
    if let SizeRank::Exact(c) = count {
        let Some(c_u64) = c.to_u64() else {
            return if delta >= 1 {
                SizeRank::from_exp_tower(u64::MAX, 64, 0)
            } else {
                seed.clone()
            };
        };
        if let Some(mut cur) = Acc::from_rank(seed) {
            let mut done = 0u64;
            while done < c_u64 && done < 8 {
                let Some(next) = eval_acc(step, cur) else {
                    break;
                };
                cur = next;
                done += 1;
                if let Acc::Tower(height, top) = cur {
                    if height >= 2 && top >= 64 && delta >= 1 {
                        let h = height.saturating_add(delta.saturating_mul(c_u64 - done));
                        return SizeRank::from_exp_tower(h, top, 0);
                    }
                }
            }
            if done < c_u64 {
                if let Acc::Tower(height, top) = cur {
                    if delta >= 1 {
                        let h = height.saturating_add(delta.saturating_mul(c_u64 - done));
                        return SizeRank::from_exp_tower(h, top, 0);
                    }
                }
            }
            return cur.to_rank();
        }
    }
    seed.clone()
}

impl HyperExpr {
    /// Sound `SizeRank` lower bound for this hyper-operator natural.
    pub fn size_rank(&self) -> SizeRank {
        match self {
            Self::Iter { step, count, seed } => {
                iter_size_rank(step, &count.size_rank(), &seed.size_rank())
            }
            Self::SelfIter {
                next_m,
                steps,
                steps_minus,
                start,
            } => {
                let start_rank = start.size_rank();
                let steps_rank = steps.size_rank();
                if let SizeRank::Exact(s) = &steps_rank {
                    if let Some(su) = s.to_u64() {
                        let eff = su.saturating_sub(*steps_minus);
                        if eff == 0 {
                            return start_rank;
                        }
                        if eff == 1 {
                            return next_m.eval_rank(&start_rank);
                        }
                        if next_m.gt_tetration() {
                            let c0 = match &start_rank {
                                SizeRank::Hyper {
                                    arrows: 3, count, ..
                                } => *count,
                                SizeRank::Exact(b) if *b > BigUint::from(4u8) => 2,
                                SizeRank::ExpTower { .. } => 3,
                                _ => 1,
                            };
                            return SizeRank::from_hyper(3, c0.saturating_add(eff), 0);
                        }
                    }
                }
                if next_m.gt_tetration() {
                    match &steps_rank {
                        SizeRank::Hyper {
                            arrows: 3, count, ..
                        } if *count >= 5 => {
                            // `S = steps - steps_minus > 2^^^4 = 2^^^^3`, so `r_S > 2^^^(2^^^^3) = 2^^^^4`.
                            return SizeRank::from_hyper(4, 4, 0);
                        }
                        SizeRank::Hyper { arrows, count, .. } if *arrows >= 4 => {
                            // `2 ↑^{a-1} (2 ↑^a count) = 2 ↑^a (count + 1)` for `a == 4`,
                            // and `> 2 ↑^a count` for `a > 4`.
                            let next_c = if *arrows == 4 {
                                count.saturating_add(1)
                            } else {
                                *count
                            };
                            return SizeRank::from_hyper(*arrows, next_c, 0);
                        }
                        SizeRank::ExpTower { .. } => {
                            return SizeRank::from_hyper(3, u64::MAX, 0);
                        }
                        _ => {}
                    }
                }
                next_m.eval_rank(&start_rank)
            }
        }
    }

    pub fn bits_lower_bound(&self) -> u64 {
        self.size_rank().bits_lower_bound()
    }

    pub fn label(&self) -> String {
        match self {
            Self::Iter { step, count, seed } => {
                format!(
                    "iter(n->{},{},{})",
                    step.label(),
                    count.label(),
                    seed.label()
                )
            }
            Self::SelfIter {
                next_m,
                steps,
                steps_minus,
                start,
            } => {
                if *steps_minus == 0 {
                    format!(
                        "self(n->{},{},{})",
                        next_m.label(),
                        steps.label(),
                        start.label()
                    )
                } else {
                    format!(
                        "self(n->{},{}-{},{})",
                        next_m.label(),
                        steps.label(),
                        steps_minus,
                        start.label()
                    )
                }
            }
        }
    }
}
