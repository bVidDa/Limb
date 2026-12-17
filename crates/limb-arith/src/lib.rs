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

fn redex_path_at(tree: &[Node], pos: usize) -> Option<&'static str> {
    if pos == 0 {
        return Some("r");
    }
    let mut path = String::new();
    let mut i = 0;
    while i < pos {
        let n = *tree.get(i)?;
        if n.v != APP || n.right <= i {
            return None;
        }
        if pos < n.right {
            path.push('0');
            i += 1;
        } else {
            path.push('1');
            i = n.right;
        }
    }
    if path == "0" {
        return Some("0");
    }
    Some(Box::leak(path.into_boxed_str()))
}

/// Static catalog of 2,705 disjoint 1-step affine rules paired with their exact compressed-binder
/// redex paths (`"r"` for root, or `"[01]+"`), derived once from closed ranks `0..10_000`.
pub fn catalog_with_paths() -> &'static [(Rule, &'static str)] {
    static RULES_WITH_PATHS: OnceLock<Vec<(Rule, &'static str)>> = OnceLock::new();
    RULES_WITH_PATHS.get_or_init(|| {
        let mut t = Vec::new();
        let mut out = Vec::new();
        (0..10_000)
            .filter_map(|n| {
                lid::decode(n, 0, &mut t)?;
                let (rule, _, _) = derive(n, &t, &mut out, &mut false)?;
                let pos = first(&t)?;
                let path = redex_path_at(&t, pos)?;
                Some((rule, path))
            })
            .collect()
    })
}

/// Static catalog of 2,705 disjoint 1-step affine rules derived from closed ranks `0..10_000`.
pub fn catalog() -> &'static [Rule] {
    static RULES: OnceLock<Vec<Rule>> = OnceLock::new();
    RULES.get_or_init(|| catalog_with_paths().iter().map(|&(rule, _)| rule).collect())
}

/// Project the static 1-step catalog onto `[start, start + len)`.
/// `u64::MAX` marks positions that fall back to structural evaluation.
pub fn project(start: u64, len: usize) -> Vec<u64> {
    project_into(start, len, u64::MAX)
}

/// Project the static 1-step catalog onto `[start, start + len)`, reusing caller buffer `targets`.
pub fn project_into_buf<T: Copy + TryFrom<u64>>(
    start: u64,
    len: usize,
    none: T,
    targets: &mut Vec<T>,
) {
    targets.clear();
    targets.resize(len, none);
    if len == 0 {
        return;
    }
    let small_range = start
        .checked_add(len as u64)
        .is_some_and(|end| end <= u64::from(u32::MAX));
    let out = targets.as_mut_slice();
    for &(a, b, c, e) in catalog() {
        let q = start.saturating_sub(a).div_ceil(b);
        let mut i = if small_range {
            let Some(pos) = b.checked_mul(q).and_then(|bq| a.checked_add(bq)) else {
                continue;
            };
            let diff = pos - start;
            if diff >= len as u64 {
                continue;
            }
            diff as usize
        } else {
            let Ok(idx) = usize::try_from(a as u128 + b as u128 * q as u128 - start as u128) else {
                continue;
            };
            if idx >= len {
                continue;
            }
            idx
        };
        let step = usize::try_from(b).unwrap_or(usize::MAX);
        if small_range {
            let hits = ((len - 1 - i) as u64) / b;
            let fits_u64 = q
                .checked_add(hits)
                .and_then(|q_max| e.checked_mul(q_max))
                .and_then(|eq| c.checked_add(eq))
                .is_some();
            if fits_u64 {
                let mut y = c + e * q;
                if step >= len {
                    out[i] = T::try_from(y).unwrap_or(none);
                } else {
                    while i < len {
                        out[i] = T::try_from(y).unwrap_or(none);
                        y = y.wrapping_add(e);
                        i += step;
                    }
                }
                continue;
            }
        }
        let mut y = u128::from(c) + u128::from(e) * u128::from(q);
        while i < len {
            out[i] = u64::try_from(y)
                .ok()
                .and_then(|v| T::try_from(v).ok())
                .unwrap_or(none);
            y += u128::from(e);
            i = i.saturating_add(step);
        }
    }
}

/// Project the static 1-step catalog onto `[start, start + len)`, recording both targets and
/// matching [`catalog_with_paths`] rule indices into reusable caller buffers.
pub fn project_with_rules_into_buf<T: Copy + TryFrom<u64>>(
    start: u64,
    len: usize,
    none: T,
    targets: &mut Vec<T>,
    rule_ids: &mut Vec<u16>,
) {
    targets.clear();
    targets.resize(len, none);
    rule_ids.clear();
    rule_ids.resize(len, u16::MAX);
    for (idx, &(a, b, c, e)) in catalog().iter().enumerate() {
        let q = start.saturating_sub(a).div_ceil(b);
        let Ok(mut i) = usize::try_from(a as u128 + b as u128 * q as u128 - start as u128) else {
            continue;
        };
        let step = usize::try_from(b).unwrap_or(usize::MAX);
        let mut y = u128::from(c) + u128::from(e) * u128::from(q);
        let tag = idx as u16;
        while i < len {
            if let Some(val) = u64::try_from(y).ok().and_then(|v| T::try_from(v).ok()) {
                targets[i] = val;
                rule_ids[i] = tag;
            }
            y += u128::from(e);
            i = i.saturating_add(step);
        }
    }
}

/// Project the static 1-step catalog onto `[start, start + len)` with a custom sentinel/type.
pub fn project_into<T: Copy + TryFrom<u64>>(start: u64, len: usize, none: T) -> Vec<T> {
    let mut targets = Vec::with_capacity(len);
    project_into_buf(start, len, none, &mut targets);
    targets
}

const ZERO_SPINE: &str = "000000000000000000000000000000000000000000000000000000000000000";

/// Fast O(1) closed-form 1-step beta shortcut on 64-bit closed ranks returning `(target, path)`,
/// where `path` is the exact compressed-binder path (`"r"` for root, or `"[01]+"`) to the
/// leftmost-outermost beta-redex.
#[inline]
pub fn shortcut_with_path(n: u64) -> Option<(u64, &'static str)> {
    match n % 48 {
        1 | 13 | 25 | 37 => Some((n / 12, "r")),
        8 | 17 => Some((0, "r")),
        11 if n % 576 == 11 => Some((48 * (n / 576) + 17, "0")),
        r if r & 3 == 3 => {
            let s = n.trailing_ones();
            let m = if s == 64 { 1 } else { (n + 1) >> s };
            (m % 6 == 1).then(|| {
                (
                    ((m / 6 + 1) << (s - 1)) - 1,
                    &ZERO_SPINE[..(s as usize - 1)],
                )
            })
        }
        _ => None,
    }
}

/// Fast O(1) closed-form 1-step beta shortcut on 64-bit closed ranks.
#[inline]
pub fn shortcut(n: u64) -> Option<u64> {
    shortcut_with_path(n).map(|(y, _)| y)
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

    #[test]
    fn project_does_not_saturate_on_u64_overflow() {
        let mut targets = Vec::new();
        let mut rule_ids = Vec::new();
        project_with_rules_into_buf(u64::MAX - 1024, 1024, u64::MAX, &mut targets, &mut rule_ids);
        for (&t, &r) in targets.iter().zip(rule_ids.iter()) {
            if r != u16::MAX {
                assert_ne!(
                    t,
                    u64::MAX,
                    "overflowing rule must not write sentinel u64::MAX"
                );
            }
        }
    }

    #[test]
    fn project_u64_fast_path_matches_u128_reference_across_boundaries() {
        let mut fast_u64 = Vec::new();
        let mut ref_u64 = Vec::new();
        let mut fast_u32 = Vec::new();
        let mut ref_u32 = Vec::new();
        let mut rules = Vec::new();

        for (start, len) in [
            (0u64, 100_000usize),
            (u64::from(u32::MAX) - 4096, 4096),
            (u64::from(u32::MAX) - 2048, 4096),
            (u64::from(u32::MAX) + 1, 4096),
            (10_000_000_000, 4096),
            (u64::MAX - 2048, 2048),
        ] {
            project_into_buf(start, len, u64::MAX, &mut fast_u64);
            project_with_rules_into_buf(start, len, u64::MAX, &mut ref_u64, &mut rules);
            assert_eq!(fast_u64, ref_u64, "u64 mismatch at {start}..+{len}");

            project_into_buf(start, len, u32::MAX, &mut fast_u32);
            project_with_rules_into_buf(start, len, u32::MAX, &mut ref_u32, &mut rules);
            assert_eq!(fast_u32, ref_u32, "u32 mismatch at {start}..+{len}");
        }
    }
}
