//! Exact affine arithmetic rules (`a + bq -> c + eq`) for normal-order beta contractions
//! on closed natural ranks.
//!
//! Domains are derived structurally by cutting a rightmost continuation, never extrapolated
//! from sample evaluations. Pure Rust, `wasm32-unknown-unknown` compatible.

mod compiler;
pub use compiler::{Compiler, Family, Jump};

use limb_codec::{edges, lid, Node, Rank, APP};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::ToPrimitive;
use std::sync::OnceLock;

/// Exact affine reduction rule `(a, b, c, e)` meaning `a + b*q -> c + e*q` for all `q >= 0`.
pub type Rule = (u64, u64, u64, u64);

/// Index of the leftmost-outermost beta-redex in preorder.
#[inline]
pub fn first(tree: &[Node]) -> Option<usize> {
    edges::first_redex(tree)
}

pub(crate) fn derive(
    n: u64,
    t: &[Node],
    out: &mut Vec<Node>,
    overflow: &mut bool,
) -> Option<(Rule, usize, usize)> {
    let i = first(t)?;
    let mut end = t.len();
    let mut d = 0;
    let mut p = 0;
    while p < i {
        d += t[p].k;
        if i < t[p].right {
            end = t[p].right;
            p += 1;
        } else {
            p = t[p].right;
        }
    }
    let x = d + t[i].k;
    let arg = t[i].right;
    let uses = t[i + 1..arg].iter().filter(|v| v.v == x).count();
    let discard = uses == 0 && end == t.len();
    let mut cut = end;
    if discard {
        cut = arg;
    } else if uses == 1 && t[arg - 1].v == x {
        // The last leaf of the body can be replaced by the intact tail if its
        // right-spine crosses only the eliminated binder.
        let mut h = 0;
        p = i + 1;
        loop {
            h += t[p].k;
            if t[p].v != APP {
                break;
            }
            p = t[p].right;
        }
        if h == 1 {
            cut = arg + usize::from(p == i + 1 && t[i].k != 0);
        }
    }
    if cut >= t.len() {
        return None;
    }
    let Some((a, b)) = lid::prefix(t, cut) else {
        *overflow = true;
        return None;
    };
    if a != n || b == 0 {
        return None;
    }
    edges::contract(t, 0, i, out)?;
    let tail = if discard { 0 } else { t.len() - cut };
    let dest_cut = out.len().checked_sub(tail)?;
    let Some((c, e)) = lid::prefix(out, dest_cut) else {
        *overflow = true;
        return None;
    };
    Some(((a, b, c, e), cut, dest_cut))
}

/// Static catalog of 2,705 disjoint 1-step affine rules derived from closed ranks `0..10_000`.
pub fn catalog() -> &'static [Rule] {
    static RULES: OnceLock<Vec<Rule>> = OnceLock::new();
    RULES.get_or_init(|| {
        let mut t = Vec::new();
        let mut out = Vec::new();
        (0..10_000)
            .filter_map(|n| {
                lid::decode(n, 0, &mut t)?;
                Some(derive(n, &t, &mut out, &mut false)?.0)
            })
            .collect()
    })
}

/// Project the static 1-step catalog onto `[start, start + len)`.
/// `u64::MAX` marks positions that fall back to structural evaluation.
pub fn project(start: u64, len: usize) -> Vec<u64> {
    project_into(start, len, u64::MAX)
}

/// Project the static 1-step catalog onto `[start, start + len)` with a custom sentinel/type.
pub fn project_into<T: Copy + TryFrom<u64>>(start: u64, len: usize, none: T) -> Vec<T> {
    let mut targets = vec![none; len];
    for &(a, b, c, e) in catalog() {
        let q = start.saturating_sub(a).div_ceil(b);
        let mut i = (a as u128 + b as u128 * q as u128 - start as u128) as usize;
        let mut y = c.saturating_add(e.saturating_mul(q));
        while i < len {
            targets[i] = T::try_from(y).unwrap_or(none);
            y = y.saturating_add(e);
            i = i.saturating_add(b as usize);
        }
    }
    targets
}

/// Fast O(1) closed-form 1-step beta shortcut on 64-bit closed ranks.
#[inline]
pub fn shortcut(n: u64) -> Option<u64> {
    match n % 48 {
        1 | 13 | 25 | 37 => Some(n / 12),
        8 | 17 => Some(0),
        11 if n % 576 == 11 => Some(48 * (n / 576) + 17),
        r if r & 3 == 3 => {
            let s = n.trailing_ones();
            let m = if s == 64 { 1 } else { (n + 1) >> s };
            (m % 6 == 1).then(|| ((m / 6 + 1) << (s - 1)) - 1)
        }
        _ => None,
    }
}

fn strip(mut z: BigUint, base: u32) -> (u64, BigUint) {
    let mut powers = vec![BigUint::from(base)];
    while z.is_multiple_of(powers.last().unwrap()) {
        powers.push(powers.last().unwrap().pow(2));
    }
    let mut count = 0;
    for (i, p) in powers.iter().enumerate().rev().skip(1) {
        let (q, r) = z.div_rem(p);
        if r == BigUint::ZERO {
            count += 1 << i;
            z = q;
        }
    }
    (count, z)
}

/// Fast 1-step or multi-step chain shortcut on arbitrary-precision closed ranks.
pub fn big_shortcut(n: &BigUint, chain: bool) -> Option<(Rank, u64)> {
    let rem = (n % 576u32).to_u32()?;
    if matches!(rem % 48, 8 | 17) {
        return Some((Rank::Small(0), 1));
    }
    if rem == 11 {
        return Some((Rank::from((n / 576u32) * 48u32 + 17u32), 1));
    }
    if rem % 12 == 1 {
        if chain && rem % 144 == 13 {
            let (m, z) = strip(n * 11u32 + 1u32, 12);
            return Some((Rank::from((z - 1u32) / 11u32), m));
        }
        return Some((Rank::from(n / 12u32), 1));
    }
    if rem % 4 == 3 {
        let s = n.trailing_ones();
        if chain && s == n.bits() {
            return Some((Rank::Small(0), s));
        }
        let m = (n >> s) + 1u32;
        if (&m % 6u32).to_u32() == Some(1) {
            return Some((Rank::from((((m / 6u32) + 1u32) << (s - 1)) - 1u32), 1));
        }
    }
    None
}

/// Self-application family `F_k Q`: decodes `Q` once and composes the power of its
/// affine signature for the `k - 1` non-terminal copies.
pub fn repeat(n: &BigUint, tree: &mut Vec<Node>) -> Option<Rank> {
    let (j, q) = if (n % 108u32).to_u32()? == 9 {
        (1, n / 108u32)
    } else if (n % 36u32).to_u32()? == 33 {
        let (j, m) = strip((n + 3u32) >> 2usize, 3);
        let (q, r) = (m - 1u32).div_rem(&BigUint::from(3u32).pow(u32::try_from(j + 1).ok()?));
        if r != BigUint::ZERO {
            return None;
        }
        (j, q)
    } else {
        return None;
    };
    lid::decode_big(&q, 0, tree)?;
    let (a, b) = lid::signature(tree)?;
    if j == 1 {
        return Some(Rank::from(1u32 + 2u32 * (a + b * q)));
    }
    let scale = b.pow(u32::try_from(j).ok()?);
    let sum = (&scale - 1u32) / (b - 1u32);
    Some(Rank::from(((1u32 + a * sum + scale * q) << j) - 1u32))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn catalog_and_shortcuts_match_structural_step() {
        assert_eq!(catalog().len(), 2705);
        let proj = project(0, 4096);
        let (mut tree, mut out) = (Vec::new(), Vec::new());
        for (i, &target) in proj.iter().enumerate() {
            let n = i as u64;
            lid::decode(n, 0, &mut tree).unwrap();
            let structural = first(&tree).map(|idx| {
                edges::contract(&tree, 0, idx, &mut out).unwrap();
                lid::encode(&out, 0).unwrap()
            });
            if target != u64::MAX {
                assert_eq!(structural, Some(Rank::Small(target)), "project at {n}");
            }
            if let Some(y) = shortcut(n) {
                assert_eq!(structural, Some(Rank::Small(y)), "shortcut at {n}");
            }
            if let Some((y, steps)) = big_shortcut(&BigUint::from(n), false) {
                assert_eq!(steps, 1);
                assert_eq!(structural, Some(y), "big_shortcut at {n}");
            }
            if let Some(y) = repeat(&BigUint::from(n), &mut tree) {
                assert_eq!(structural, Some(y), "repeat at {n}");
            }
        }
    }
}
