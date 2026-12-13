//! Multi-step normal-order beta family compiler.
//!
//! Leaves are extracted structurally from the codec; deeper layers are exact modular
//! intersections of affine progressions solved via extended GCD (Bezout) and independently
//! verifiable without sampling.

use crate::{derive, Rule};
use limb_codec::{edges, lid, Node, APP};
use num_integer::Integer;
use std::collections::{BTreeMap, BinaryHeap};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Family {
    pub rule: Rule,
    pub steps: usize,
    /// Compressed binary redex path (empty string for root redex) on leaf families.
    pub path: Option<String>,
    /// Composition parent indices `(prev_layer_id, leaf_id)` in application order.
    pub parents: Option<(usize, usize)>,
}

/// Result of a compiled jump query: `(target_rank, steps, family_id)`.
pub type Jump = (u64, usize, usize);

// Pending hole depths in stack order. Two prefixes with identical pending stacks
// induce identical tail decoding.
fn pending(t: &[Node]) -> Option<Vec<u64>> {
    let mut stack = vec![0u64];
    for node in t {
        let d = stack.pop()?.checked_add(node.k)?;
        if node.v == APP {
            stack.push(d);
            stack.push(d);
        }
    }
    Some(stack)
}

fn leaf(n: u64, tree: &mut Vec<Node>, out: &mut Vec<Node>, overflow: &mut bool) -> Option<Family> {
    lid::decode(n, 0, tree)?;
    let (rule, cut, dest) = derive(n, tree, out, overflow)?;
    let (path, i) = edges::positions(tree).into_iter().next()?;
    if cut < tree[i].right {
        return None;
    }
    if rule.3 == 0 {
        if dest != out.len() || cut != tree[i].right {
            return None;
        }
    } else if pending(&tree[..cut])? != pending(&out[..dest])? {
        return None;
    }
    Some(Family {
        rule,
        steps: 1,
        path: Some(path),
        parents: None,
    })
}

fn apply((a, b, c, e): Rule, x: u64) -> Option<u64> {
    let t = x.checked_sub(a)?;
    if !t.is_multiple_of(b) {
        return None;
    }
    c.checked_add(e.checked_mul(t / b)?)
}

fn compatible(a: u64, b: u64, c: u64, e: u64) -> bool {
    a.abs_diff(c).is_multiple_of(b.gcd(&e))
}

/// Solve `c + e*q = u + v*t` with `q, t >= 0` for compatible residues.
/// Returns `None` on `u64` coefficient overflow.
fn compose((a, b, c, e): Rule, (u, v, w, f): Rule) -> Option<Rule> {
    if e == 0 {
        return Some((a, b, apply((u, v, w, f), c)?, 0));
    }
    let g = e.gcd(&v);
    let m = v / g;
    let base = b.checked_mul(m)?;
    let factor = f.checked_mul(e / g)?;
    let k = if m == 1 {
        0
    } else {
        let m = i128::from(m);
        let inv = i128::from(e / g).extended_gcd(&m).x.rem_euclid(m);
        let rhs = ((i128::from(u) - i128::from(c)) / i128::from(g)).rem_euclid(m);
        ((rhs as u128 * inv as u128) % (m as u128)) as u64
    };
    let min = u.saturating_sub(c).div_ceil(e);
    let q = if k >= min {
        k
    } else {
        k.checked_add((min - k).div_ceil(m).checked_mul(m)?)?
    };
    let src = a.checked_add(b.checked_mul(q)?)?;
    let t = (c as u128 + (e as u128) * (q as u128) - u as u128) / (v as u128);
    let dst = (w as u128).checked_add(t.checked_mul(f as u128)?)?;
    Some((src, base, dst.try_into().ok()?, factor))
}

/// Independent Diophantine check of a composed rule without modular inversion.
fn valid_join((a, b, c, e): Rule, (u, v, w, f): Rule, (src, base, dst, factor): Rule) -> bool {
    let g = e.gcd(&v);
    if src < a
        || !(src - a).is_multiple_of(b)
        || b.checked_mul(v / g) != Some(base)
        || f.checked_mul(e / g) != Some(factor)
    {
        return false;
    }
    let q = (src - a) / b;
    let mid = c as u128 + (e as u128) * (q as u128);
    if mid < u as u128 || !(mid - u as u128).is_multiple_of(v as u128) {
        return false;
    }
    let t = (mid - u as u128) / v as u128;
    (q < v / g || t < (e / g) as u128)
        && dst >= w
        && t.checked_mul(f as u128) == Some((dst - w) as u128)
}

/// Residue decision tree partitioning disjoint modular domains by subtree base GCD.
enum Index {
    Leaf(Vec<usize>),
    Split(u64, Vec<(u64, Index)>),
}

impl Index {
    fn build(rows: &[Family], ids: Vec<usize>, parent: u64) -> Result<Self, &'static str> {
        let modulus = ids.iter().fold(0u64, |m, &i| m.gcd(&rows[i].rule.1));
        if ids.len() <= 4 || modulus == parent {
            for (p, &i) in ids.iter().enumerate() {
                let (a, b, _, _) = rows[i].rule;
                for &j in &ids[..p] {
                    let (u, v, _, _) = rows[j].rule;
                    if compatible(a, b, u, v) {
                        return Err("overlapping rule domains");
                    }
                }
            }
            return Ok(Self::Leaf(ids));
        }
        let mut groups: BTreeMap<u64, Vec<usize>> = BTreeMap::new();
        for i in ids {
            groups.entry(rows[i].rule.0 % modulus).or_default().push(i);
        }
        let mut branches = Vec::with_capacity(groups.len());
        for (residue, group) in groups {
            branches.push((residue, Self::build(rows, group, modulus)?));
        }
        Ok(Self::Split(modulus, branches))
    }

    fn lookup(&self, rows: &[Family], n: u64) -> Option<Jump> {
        let mut current = self;
        loop {
            match current {
                Self::Split(m, branches) => {
                    let r = n % m;
                    let j = branches.binary_search_by_key(&r, |(x, _)| *x).ok()?;
                    current = &branches[j].1;
                }
                Self::Leaf(ids) => {
                    return ids.iter().find_map(|&id| {
                        let row = &rows[id];
                        Some((apply(row.rule, n)?, row.steps, id))
                    });
                }
            }
        }
    }

    fn matches(
        &self,
        rows: &[Family],
        c: u64,
        e: u64,
        max_ratio: u64,
        emit: &mut impl FnMut(usize),
    ) {
        match self {
            Self::Leaf(ids) => {
                for &j in ids {
                    let (u, v, _, _) = rows[j].rule;
                    let g = v.gcd(&e);
                    if (e > 0 || c >= u) && u.abs_diff(c).is_multiple_of(g) && v / g <= max_ratio {
                        emit(j);
                    }
                }
            }
            Self::Split(m, branches) => {
                let g = m.gcd(&e);
                if g == *m {
                    if let Ok(j) = branches.binary_search_by_key(&(c % m), |(x, _)| *x) {
                        branches[j].1.matches(rows, c, e, max_ratio, emit);
                    }
                } else if m / g <= max_ratio {
                    for (r, sub) in branches {
                        if r.abs_diff(c).is_multiple_of(g) {
                            sub.matches(rows, c, e, max_ratio, emit);
                        }
                    }
                }
            }
        }
    }
}

pub struct Compiler {
    rows: Vec<Family>,
    levels: Vec<(usize, Index)>,
    truncated: bool,
}

impl Compiler {
    /// Discover leaf rules in `[0, limit)` and compose up to `depth` layers,
    /// retaining at most `max_rules` total families (prioritizing smallest stride `b`).
    pub fn new(limit: u64, depth: usize, max_rules: usize) -> Result<Self, &'static str> {
        if depth == 0 || max_rules == 0 {
            return Err("depth and max_rules must be positive");
        }
        let mut rows = Vec::new();
        let mut levels = Vec::new();
        let mut truncated = false;
        let (mut tree, mut out) = (Vec::new(), Vec::new());
        for n in 0..limit {
            if let Some(row) = leaf(n, &mut tree, &mut out, &mut truncated) {
                if rows.len() == max_rules {
                    truncated = true;
                    break;
                }
                rows.push(row);
            }
        }
        if !rows.is_empty() {
            levels.push((0, Index::build(&rows, (0..rows.len()).collect(), 1)?));
        }
        for steps in 2..=depth {
            let Some(&(start, _)) = levels.last() else {
                break;
            };
            let cap = (max_rules - rows.len()).div_ceil(depth - steps + 1);
            if cap == 0 {
                truncated = true;
                break;
            }
            let mut best = BinaryHeap::<(u64, u64, usize, usize, Rule)>::new();
            for (i, family) in rows.iter().enumerate().skip(start) {
                let (_, b, c, e) = family.rule;
                let max_ratio = if best.len() == cap {
                    truncated = true;
                    best.peek().unwrap().0 / b
                } else {
                    u64::MAX
                };
                if max_ratio == 0 {
                    continue;
                }
                levels[0].1.matches(&rows, c, e, max_ratio, &mut |j| {
                    let Some(rule) = compose(family.rule, rows[j].rule) else {
                        truncated = true;
                        return;
                    };
                    let key = (rule.1, rule.0, i, j, rule);
                    if best.len() == cap {
                        truncated = true;
                        if best.peek().is_some_and(|x| *x <= key) {
                            return;
                        }
                        best.pop();
                    }
                    best.push(key);
                });
            }
            if best.is_empty() {
                break;
            }
            let begin = rows.len();
            for (_, _, i, j, rule) in best.into_sorted_vec() {
                rows.push(Family {
                    rule,
                    steps,
                    path: None,
                    parents: Some((i, j)),
                });
            }
            levels.push((
                begin,
                Index::build(&rows, (begin..rows.len()).collect(), 1)?,
            ));
        }
        Ok(Self {
            rows,
            levels,
            truncated,
        })
    }

    pub fn families(&self) -> &[Family] {
        &self.rows
    }

    /// True if the search hit `max_rules` or encountered `u64` coefficient overflow.
    /// Already emitted families remain exact.
    pub fn truncated(&self) -> bool {
        self.truncated
    }

    /// Deepest compiled jump up to `max_steps` with source and target fitting in `u64`.
    pub fn jump(&self, n: u64, max_steps: usize) -> Option<Jump> {
        self.levels[..max_steps.min(self.levels.len())]
            .iter()
            .rev()
            .find_map(|(_, index)| index.lookup(&self.rows, n))
    }

    pub fn layer(&self, steps: usize) -> Option<&[Family]> {
        let i = steps.checked_sub(1)?;
        let start = self.levels.get(i)?.0;
        let end = self.levels.get(steps).map_or(self.rows.len(), |x| x.0);
        Some(&self.rows[start..end])
    }

    /// Exact count of inputs in `[start, start + len)` covered by layer `steps`,
    /// computed arithmetically without scanning the interval.
    pub fn coverage(&self, start: u64, len: usize, steps: usize) -> Option<usize> {
        let Some(end) = last(start, len)? else {
            return Some(0);
        };
        let Some(layer) = self.layer(steps) else {
            return Some(0);
        };
        let mut total = 0;
        for row in layer {
            if let Some((lo, hi)) = bounds(row.rule, start, end) {
                total += usize::try_from(hi - lo + 1).ok()?;
            }
        }
        Some(total)
    }

    /// Batch-project compiled jumps across `[start, start + len)`.
    pub fn project(&self, start: u64, len: usize, max_steps: usize) -> Option<Vec<Option<Jump>>> {
        let Some(end) = last(start, len)? else {
            return Some(vec![]);
        };
        let mut out = Vec::new();
        out.try_reserve_exact(len).ok()?;
        let limit = self.levels.get(max_steps).map_or(self.rows.len(), |x| x.0);
        if len <= limit / 32 {
            out.extend((start..=end).map(|n| self.jump(n, max_steps)));
        } else {
            out.resize(len, None);
            for (id, row) in self.rows[..limit].iter().enumerate() {
                if let Some((lo, hi)) = bounds(row.rule, start, end) {
                    let (a, b, c, e) = row.rule;
                    let mut i = (a + b * lo - start) as usize;
                    let mut y = c + e * lo;
                    out[i] = Some((y, row.steps, id));
                    for _ in lo..hi {
                        i += b as usize;
                        y += e;
                        out[i] = Some((y, row.steps, id));
                    }
                }
            }
        }
        Some(out)
    }

    /// Independently re-derive every leaf and verify the Diophantine join identity
    /// of every composed family without sampling.
    pub fn verify(&self) -> bool {
        let (mut tree, mut out) = (Vec::new(), Vec::new());
        self.rows
            .iter()
            .enumerate()
            .all(|(id, row)| match row.parents {
                None => leaf(row.rule.0, &mut tree, &mut out, &mut false).as_ref() == Some(row),
                Some((i, j)) if i < id && j < id => {
                    let x = &self.rows[i];
                    let y = &self.rows[j];
                    row.path.is_none()
                        && row.steps == x.steps + 1
                        && y.steps == 1
                        && valid_join(x.rule, y.rule, row.rule)
                }
                _ => false,
            })
    }
}

fn last(start: u64, len: usize) -> Option<Option<u64>> {
    if len == 0 {
        Some(None)
    } else {
        Some(Some(start.checked_add((len - 1) as u64)?))
    }
}

fn bounds((a, b, c, e): Rule, start: u64, end: u64) -> Option<(u64, u64)> {
    let lo = start.saturating_sub(a).div_ceil(b);
    let mut hi = end.checked_sub(a)? / b;
    if let Some(max_q) = (u64::MAX - c).checked_div(e) {
        hi = hi.min(max_q);
    }
    (lo <= hi).then_some((lo, hi))
}

#[cfg(test)]
mod tests {
    use super::*;
    use limb_codec::Rank;
    use num_bigint::BigUint;

    #[test]
    fn exact_domains_and_depth() {
        let c = Compiler::new(1_000, 2, 10_000).unwrap();
        assert_eq!(c.layer(1).unwrap().len(), 310);
        assert_eq!(c.layer(2).unwrap().len(), 1580);
        assert_eq!(c.coverage(0, 1_000_000, 1), Some(347_671));
        assert_eq!(c.coverage(0, 1_000_000, 2), Some(97_642));
        assert!(c.verify());
        assert!(!c.truncated());
        let (y, k, id) = c.jump(11 + 576 * 173, 2).unwrap();
        assert_eq!((y, k), (0, 2));
        assert_eq!(c.rows[id].rule, (11, 576, 0, 0));
        assert_eq!(c.jump(11 + 576 * 173, 1).unwrap().0, 17 + 48 * 173);
        assert_eq!(c.jump(11, 0), None);
        assert_eq!(c.jump(0, 1), None);

        let full = Compiler::new(10_000, 2, 40_000).unwrap();
        assert_eq!(
            full.layer(1)
                .unwrap()
                .iter()
                .map(|f| f.rule)
                .collect::<Vec<_>>(),
            crate::catalog()
        );
        assert_eq!(full.layer(2).unwrap().len(), 28_827);
        assert_eq!(full.coverage(0, 1_000_000, 1), Some(413_469));
        assert!(!full.truncated());
    }

    #[test]
    fn dispatch_and_batches() {
        let c = Compiler::new(1000, 5, 5000).unwrap();
        assert!(c.truncated());
        assert!(c.verify());
        assert_eq!(c.rows.len(), 5000);
        for len in [0, 7, 5000] {
            for start in [0, 999, 1 << 40, u64::MAX - 4999] {
                for steps in 0..=6 {
                    let jumps = c.project(start, len, steps).unwrap();
                    let mut count = 0;
                    for (i, &j) in jumps.iter().enumerate() {
                        assert_eq!(j, c.jump(start + i as u64, steps));
                        if j.is_some_and(|(_, s, _)| s == steps) {
                            count += 1;
                        }
                    }
                    assert_eq!(c.coverage(start, len, steps), Some(count));
                }
            }
        }
        assert!(c.project(u64::MAX, 2, 1).is_none());
        assert!(c.coverage(u64::MAX, 2, 1).is_none());
        assert!(Compiler::new(10, 0, 1).is_err());
        assert!(Compiler::new(10, 1, 0).is_err());
        assert_eq!(Compiler::new(0, 4, 10).unwrap().jump(0, 42), None);
        assert!(Compiler::new(10000, 1, 100).unwrap().truncated());
        let large = Compiler::new(100_000, 1, 100_000).unwrap();
        assert!(large.truncated());
        assert_eq!(large.rows.len(), 23_737);
    }

    #[test]
    fn replay_all_paths_structurally() {
        let c = Compiler::new(1000, 5, 6000).unwrap();
        let (mut tree, mut out) = (Vec::new(), Vec::new());
        for (id, row) in c.rows.iter().enumerate() {
            let mut ids = Vec::new();
            let mut i = id;
            while let Some((a, b)) = c.rows[i].parents {
                ids.push(b);
                i = a;
            }
            ids.push(i);
            assert_eq!(ids.len(), row.steps);
            let (a, b, u, v) = row.rule;
            for k in [
                BigUint::from(0u32),
                BigUint::from(1u32),
                BigUint::from(u64::MAX) + 7u32,
            ] {
                let mut n = Rank::from(a + b * &k);
                for i in ids.iter().rev() {
                    let path = c.rows[*i].path.as_deref().unwrap();
                    n.decode(0, &mut tree).unwrap();
                    let (first_path, idx) = edges::positions(&tree).into_iter().next().unwrap();
                    assert_eq!(first_path, path);
                    edges::contract(&tree, 0, idx, &mut out).unwrap();
                    n = lid::encode(&out, 0).unwrap();
                }
                assert_eq!(n, Rank::from(u + v * &k));
            }
        }
    }

    #[test]
    fn corrupt_chain_or_leaf_is_rejected() {
        let mut c = Compiler::new(100, 2, 1000).unwrap();
        let id = c.rows.len() - 1;
        let old = c.rows[id].clone();
        c.rows[id].rule.3 ^= 1;
        assert!(!c.verify());
        c.rows[id] = old;
        c.rows[0].path = Some("111".to_owned());
        assert!(!c.verify());
        let rows = vec![c.rows[1].clone(); 2];
        assert!(Index::build(&rows, vec![0, 1], 1).is_err());
    }

    #[test]
    fn congruences() {
        for c in 0..10 {
            for e in 0..10 {
                for u in 0..10 {
                    for v in 1..13 {
                        let lhs = (3, 2, c, e);
                        let rhs = (u, v, 1, 5);
                        let hit = compatible(u, v, c, e) && (e > 0 || c >= u);
                        let joined = hit.then(|| compose(lhs, rhs).unwrap());
                        if let Some((a, b, c, e)) = joined {
                            assert!(valid_join(lhs, rhs, (a, b, c, e)));
                            assert!(!valid_join(lhs, rhs, (a + b, b, c + e, e)));
                        }
                        for q in 0..20 {
                            let n = 3 + q * 2;
                            assert_eq!(
                                joined.and_then(|r| apply(r, n)),
                                apply(rhs, apply(lhs, n).unwrap())
                            );
                        }
                    }
                }
            }
        }
        let m = u64::MAX;
        assert_eq!(compose((0, m, 2, 1), (3, m, 0, 1)), None);
        assert_eq!(compose((0, 1, m, m), (0, 1, 0, 0)), Some((0, 1, 0, 0)));
        assert_eq!(
            compose((0, 1, m, m - 1), (m, m, 0, 1)),
            Some((0, m, 0, m - 1))
        );
        assert_eq!(compose((0, 1, 0, 1), (m, m, 0, 1)), Some((m, m, 0, 1)));
        assert_eq!(compose((0, 1, m - 1, 1), (1, m, 0, 1)), Some((2, m, 1, 1)));
    }
}
