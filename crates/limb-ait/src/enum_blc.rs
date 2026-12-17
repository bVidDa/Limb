//! Zero-allocation closed Binary Lambda Calculus (BLC) enumerator, exact `A114852` count DP,
//! exact-weight prefix splitting, and bit-reversal work-stealing interleave.
//!
//! Handles all closed BLC terms up to `MAX_BLC_BITS = 130` bits on a fixed `[Node; 64]` tape
//! with a flat `[(usize, u64); 32]` pending-argument stack and an O(1) incremental `has_redex`
//! tracker that bypasses `Machine::run` for already-normal terms (~35–40% of closed terms).

use limb_codec::{Node, APP};
use num_bigint::BigUint;
use smallvec::SmallVec;

/// Maximum BLC bit-length supported by the fixed `[Node; 64]` / `[(usize, u64); 32]` enumerator.
/// A closed term with `a` applications requires at least `4a + 4` bits, so `L <= 130` implies
/// `a <= 31`, `nodes = 2a + 1 <= 63 < 64`, and pending stack depth `<= 31 < 32`.
pub const MAX_BLC_BITS: usize = 130;
pub const MAX_NODES: usize = 64;
pub const MAX_PENDING: usize = 32;

/// Compute the exact BLC bit-length of a valid closed preorder `Node` slice.
#[inline]
pub fn blc_width(tree: &[Node]) -> u64 {
    let mut pending = SmallVec::<[u64; 32]>::new();
    let mut depth = 0u64;
    let mut total = 0u64;
    for &node in tree {
        depth += node.k;
        total += 2 * node.k;
        if node.v == APP {
            total += 2;
            pending.push(depth);
        } else {
            total += depth - node.v + 1;
            if let Some(d) = pending.pop() {
                depth = d;
            }
        }
    }
    total
}

/// Compute exact `A114852` closed BLC term counts for every bit length `0..=max_bits`.
pub fn a114852_table(max_bits: usize) -> Vec<BigUint> {
    let max_d = max_bits / 2 + 2;
    let mut dp = vec![vec![BigUint::ZERO; max_d + 1]; max_bits + 1];
    for n in 2..=max_bits {
        let d_lim = max_d.min((max_bits - n) / 2 + 1);
        for d in 0..=d_lim {
            let mut sum = if n - 2 < d {
                BigUint::from(1u8)
            } else {
                BigUint::ZERO
            };
            if d < max_d {
                sum += &dp[n - 2][d + 1];
            }
            if n >= 6 {
                for j in 2..=n - 4 {
                    if dp[j][d] != BigUint::ZERO && dp[n - 2 - j][d] != BigUint::ZERO {
                        sum += &dp[j][d] * &dp[n - 2 - j][d];
                    }
                }
            }
            dp[n][d] = sum;
        }
    }
    (0..=max_bits).map(|n| dp[n][0].clone()).collect()
}

/// Exact DP table `t[len][depth]` (saturating `u128`) counting BLC terms of exact bit-length
/// `len` with all variables `< depth`. Exact for all `max_bits <= 130` at depth 0.
pub fn count_table_u128(max_bits: usize) -> Vec<Vec<u128>> {
    let max_d = max_bits / 2 + 2;
    let mut dp = vec![vec![0u128; max_d + 1]; max_bits + 1];
    for n in 2..=max_bits {
        let d_lim = max_d.min((max_bits - n) / 2 + 1);
        for d in 0..=d_lim {
            let mut sum = u128::from(n - 2 < d);
            if d < max_d {
                sum = sum.saturating_add(dp[n - 2][d + 1]);
            }
            if n >= 6 {
                for j in 2..=n - 4 {
                    let prod = dp[j][d].saturating_mul(dp[n - 2 - j][d]);
                    sum = sum.saturating_add(prod);
                }
            }
            dp[n][d] = sum;
        }
    }
    dp
}

/// Exact closed BLC term count `A114852(bits)` as `u128` for `bits <= 130`.
pub fn a114852(bits: usize) -> u128 {
    if bits < 4 {
        return 0;
    }
    count_table_u128(bits)[bits][0]
}

/// Exact beta-normal DP tables `(N, A_nf)` where `N[len][depth]` counts all beta-normal BLC
/// terms of exact bit-length `len` with free variables `< depth`, and `A_nf[len][depth]` counts
/// neutral (non-lambda) beta-normal terms.
pub fn nf_count_tables_u128(max_bits: usize) -> (Vec<Vec<u128>>, Vec<Vec<u128>>) {
    let max_d = max_bits / 2 + 2;
    let mut nf = vec![vec![0u128; max_d + 1]; max_bits + 1];
    let mut anf = vec![vec![0u128; max_d + 1]; max_bits + 1];
    for n in 2..=max_bits {
        let d_lim = max_d.min((max_bits - n) / 2 + 1);
        for d in 0..=d_lim {
            let mut neutral = u128::from(n - 2 < d);
            if n >= 6 {
                for j in 2..=n - 4 {
                    let a = anf[j][d];
                    let b = nf[n - 2 - j][d];
                    if a != 0 && b != 0 {
                        neutral = neutral.saturating_add(a.saturating_mul(b));
                    }
                }
            }
            anf[n][d] = neutral;
            let mut total = neutral;
            if d < max_d {
                total = total.saturating_add(nf[n - 2][d + 1]);
            }
            nf[n][d] = total;
        }
    }
    (nf, anf)
}

/// Exact closed beta-normal BLC term count `N(bits, 0)` as `u128` for `bits <= 130`.
pub fn a114852_nf(bits: usize) -> u128 {
    if bits < 4 {
        return 0;
    }
    nf_count_tables_u128(bits).0[bits][0]
}

#[inline]
const fn min_subterm_bits(depth: u64) -> u64 {
    if depth == 0 {
        4
    } else {
        2
    }
}

/// Self-contained copyable prefix state for balanced parallel BLC enumeration.
#[derive(Clone, Copy)]
pub struct PrefixState {
    pub tree: [Node; MAX_NODES],
    pub index: usize,
    pub depth: u64,
    pub budget: u64,
    pub pending: [(usize, u64); MAX_PENDING],
    pub pending_len: usize,
    pub is_left: bool,
    pub has_redex: bool,
    pub uses_outer: bool,
    pub weight: u128,
}

impl PrefixState {
    /// Root prefix state for all closed BLC terms of exact bit-length `bits`.
    pub fn root(bits: usize, weight: u128) -> Self {
        Self {
            tree: [Node::default(); MAX_NODES],
            index: 0,
            depth: 0,
            budget: bits as u64,
            pending: [(0, 0); MAX_PENDING],
            pending_len: 0,
            is_left: false,
            has_redex: false,
            uses_outer: false,
            weight,
        }
    }
}

struct SplitTables {
    total: Vec<Vec<u128>>,
    nf: Vec<Vec<u128>>,
    anf: Vec<Vec<u128>>,
    skip_normal: bool,
    skip_dead_outer: bool,
}

/// Compute exact completion count over `first_tbl` (current slot) and `rest_tbl` (pending slots),
/// optionally shifting every slot depth down by `depth_shift` (0 or 1).
fn convolve_weight(
    first_tbl: &[Vec<u128>],
    rest_tbl: &[Vec<u128>],
    depth_shift: usize,
    depth: u64,
    budget: u64,
    pending: &[(usize, u64)],
) -> u128 {
    let mut total_bits = budget as usize;
    for &(_, d) in pending {
        total_bits += min_subterm_bits(d) as usize;
    }
    if total_bits >= first_tbl.len() {
        return 0;
    }
    let Some(d0) = (depth as usize).checked_sub(depth_shift) else {
        return 0;
    };
    if d0 >= first_tbl[0].len() {
        return 0;
    }
    if pending.is_empty() {
        return first_tbl[total_bits][d0];
    }
    let mut cur = vec![0u128; total_bits + 1];
    let mut next = vec![0u128; total_bits + 1];
    for l in 2..=total_bits {
        cur[l] = first_tbl[l][d0];
    }
    for &(_, d) in pending {
        let Some(di) = (d as usize).checked_sub(depth_shift) else {
            return 0;
        };
        if di >= rest_tbl[0].len() {
            return 0;
        }
        next.fill(0);
        for (a, &ca) in cur.iter().enumerate() {
            if ca == 0 {
                continue;
            }
            for b in 2..=(total_bits - a) {
                let tb = rest_tbl[b][di];
                if tb != 0 {
                    next[a + b] = next[a + b].saturating_add(ca.saturating_mul(tb));
                }
            }
        }
        std::mem::swap(&mut cur, &mut next);
    }
    cur[total_bits]
}

fn state_weight(tbl: &SplitTables, st: &PrefixState) -> u128 {
    let pend = &st.pending[..st.pending_len];
    if st.index == 0 {
        let bits = st.budget as usize;
        let all = tbl.total[bits][0];
        let nf = if tbl.skip_normal { tbl.nf[bits][0] } else { 0 };
        let red = all.saturating_sub(nf);
        if tbl.skip_dead_outer && bits >= 6 {
            let dead_all = tbl.total[bits - 2][0];
            let dead_nf = if tbl.skip_normal {
                tbl.nf[bits - 2][0]
            } else {
                0
            };
            return red.saturating_sub(dead_all.saturating_sub(dead_nf));
        }
        return red;
    }
    let c_all = convolve_weight(&tbl.total, &tbl.total, 0, st.depth, st.budget, pend);
    let track_dead = tbl.skip_dead_outer && !st.uses_outer;
    let c_dead = if track_dead {
        convolve_weight(&tbl.total, &tbl.total, 1, st.depth, st.budget, pend)
    } else {
        0
    };
    let live = c_all.saturating_sub(c_dead);
    if !tbl.skip_normal || st.has_redex {
        return live;
    }
    let first_nf = if st.is_left { &tbl.anf } else { &tbl.nf };
    let c_nf = convolve_weight(first_nf, &tbl.nf, 0, st.depth, st.budget, pend);
    let c_nf_dead = if track_dead {
        convolve_weight(first_nf, &tbl.nf, 1, st.depth, st.budget, pend)
    } else {
        0
    };
    live.saturating_sub(c_nf.saturating_sub(c_nf_dead))
}

/// Split the closed BLC enumeration space of exact length `bits` into weight-balanced
/// independent [`PrefixState`] chunks, reordered by bit-reversal permutation for uniform
/// Rayon work-stealing load balance.
pub fn split_prefixes(bits: usize, target_tasks: usize) -> Vec<PrefixState> {
    split_prefixes_filtered(bits, target_tasks, false, false)
}

/// Split the closed BLC enumeration space with optional exact normal-form and dead-outer-lambda
/// filtering. Every returned `PrefixState.weight` equals the exact number of matching completions.
pub fn split_prefixes_filtered(
    bits: usize,
    target_tasks: usize,
    skip_normal: bool,
    skip_dead_outer: bool,
) -> Vec<PrefixState> {
    if !(4..=MAX_BLC_BITS).contains(&bits) {
        return Vec::new();
    }
    let total_tbl = count_table_u128(bits);
    let (nf, anf) = if skip_normal {
        nf_count_tables_u128(bits)
    } else {
        (Vec::new(), Vec::new())
    };
    let tbl = SplitTables {
        total: total_tbl,
        nf,
        anf,
        skip_normal,
        skip_dead_outer,
    };
    let mut root = PrefixState::root(bits, 0);
    root.weight = state_weight(&tbl, &root);
    if root.weight == 0 {
        return Vec::new();
    }
    let tasks = target_tasks.max(1) as u128;
    let threshold = (root.weight / tasks).max(1024);
    if root.weight <= threshold || tasks <= 1 {
        return vec![root];
    }
    let mut out = Vec::with_capacity(target_tasks * 2);
    let max_depth = if bits >= 42 { 18 } else { 14 };
    split_recursive(&tbl, root, threshold, 0, max_depth, &mut out);
    bit_reverse_interleave(&mut out);
    out
}

fn split_recursive(
    tbl: &SplitTables,
    state: PrefixState,
    threshold: u128,
    split_depth: usize,
    max_depth: usize,
    out: &mut Vec<PrefixState>,
) {
    if state.weight == 0 {
        return;
    }
    if state.weight <= threshold || split_depth >= max_depth || state.index + 2 >= MAX_NODES {
        out.push(state);
        return;
    }
    let i = state.index;
    let depth = state.depth;
    let budget = state.budget;
    let mut children = Vec::new();
    for k in 0..budget / 2 {
        let rem = budget - 2 * k;
        let d = depth + k;
        let redex = state.has_redex || (state.is_left && k > 0);
        let outer_ok = state.uses_outer || (i == 0 && k == 0);
        if state.pending_len > 0 {
            let (parent, a_depth) = state.pending[state.pending_len - 1];
            let min_a = min_subterm_bits(a_depth);
            let max_dist = if tbl.skip_normal && !redex {
                d.min(rem.saturating_sub(7))
            } else {
                d.min(rem - 1)
            };
            for distance in 1..=max_dist {
                let mut child = state;
                child.tree[parent].right = i + 1;
                child.tree[i] = Node {
                    k,
                    v: d - distance,
                    right: 0,
                };
                child.index = i + 1;
                child.depth = a_depth;
                child.budget = rem - 1 - distance + min_a;
                child.pending_len -= 1;
                child.is_left = false;
                child.has_redex = redex;
                child.uses_outer = outer_ok || distance == d;
                child.weight = state_weight(tbl, &child);
                if child.weight > 0 {
                    children.push(child);
                }
            }
        } else if rem - 1 <= d {
            let leaf_outer = outer_ok || (rem - 1 == d);
            if (!tbl.skip_normal || redex) && (!tbl.skip_dead_outer || leaf_outer) {
                let mut leaf = state;
                leaf.tree[i] = Node {
                    k,
                    v: d - (rem - 1),
                    right: 0,
                };
                leaf.index = i + 1;
                leaf.budget = 0;
                leaf.has_redex = redex;
                leaf.uses_outer = leaf_outer;
                leaf.weight = 1;
                children.push(leaf);
            }
        }
        let min_d = min_subterm_bits(d);
        if rem >= 2 + 2 * min_d && state.pending_len < MAX_PENDING {
            let mut child = state;
            child.tree[i] = Node {
                k,
                v: APP,
                right: 0,
            };
            child.pending[child.pending_len] = (i, d);
            child.pending_len += 1;
            child.index = i + 1;
            child.depth = d;
            child.budget = rem - 2 - min_d;
            child.is_left = true;
            child.has_redex = redex;
            child.uses_outer = outer_ok;
            child.weight = state_weight(tbl, &child);
            if child.weight > 0 {
                children.push(child);
            }
        }
    }
    for child in children {
        if child.budget == 0 {
            out.push(child);
        } else {
            split_recursive(tbl, child, threshold, split_depth + 1, max_depth, out);
        }
    }
}

/// Bit-reversal permutation to spread adjacent lexicographic prefixes uniformly across workers.
fn bit_reverse_interleave<T>(items: &mut Vec<T>) {
    let n = items.len();
    if n <= 2 {
        return;
    }
    let pow2 = n.next_power_of_two();
    let shift = pow2.trailing_zeros();
    let mut order: Vec<usize> = (0..pow2)
        .map(|i| i.reverse_bits() >> (usize::BITS - shift))
        .filter(|&idx| idx < n)
        .collect();
    debug_assert_eq!(order.len(), n);
    let mut slots: Vec<Option<T>> = items.drain(..).map(Some).collect();
    for idx in order.drain(..) {
        if let Some(item) = slots[idx].take() {
            items.push(item);
        }
    }
}

/// Enumerate every closed BLC term completing `state` with zero heap allocations.
/// Calls `visit(tree_slice, has_redex)` for each completed term.
pub fn enumerate_prefix<F>(state: &PrefixState, visit: &mut F)
where
    F: FnMut(&[Node], bool),
{
    enumerate_prefix_filtered(state, false, false, visit);
}

/// Enumerate closed BLC completions of `state` with optional exact normal-form and
/// dead-outer-lambda pruning (zero heap allocations).
pub fn enumerate_prefix_filtered<F>(
    state: &PrefixState,
    skip_normal: bool,
    skip_dead_outer: bool,
    visit: &mut F,
) where
    F: FnMut(&[Node], bool),
{
    if state.budget == 0 {
        if state.index > 0
            && (!skip_normal || state.has_redex)
            && (!skip_dead_outer || state.uses_outer)
        {
            visit(&state.tree[..state.index], state.has_redex);
        }
        return;
    }
    let mut tree = state.tree;
    let mut pending = state.pending;
    match (skip_normal, skip_dead_outer) {
        (false, false) => generate::<false, false, F>(
            &mut tree,
            &mut pending,
            state.index,
            state.depth,
            state.budget,
            state.pending_len,
            state.is_left,
            state.has_redex,
            state.uses_outer,
            visit,
        ),
        (true, false) => generate::<true, false, F>(
            &mut tree,
            &mut pending,
            state.index,
            state.depth,
            state.budget,
            state.pending_len,
            state.is_left,
            state.has_redex,
            state.uses_outer,
            visit,
        ),
        (false, true) => generate::<false, true, F>(
            &mut tree,
            &mut pending,
            state.index,
            state.depth,
            state.budget,
            state.pending_len,
            state.is_left,
            state.has_redex,
            state.uses_outer,
            visit,
        ),
        (true, true) => generate::<true, true, F>(
            &mut tree,
            &mut pending,
            state.index,
            state.depth,
            state.budget,
            state.pending_len,
            state.is_left,
            state.has_redex,
            state.uses_outer,
            visit,
        ),
    }
}

/// Enumerate every closed BLC term of exact bit-length `bits` (`4 <= bits <= 130`).
pub fn enumerate_closed<F>(bits: usize, visit: &mut F)
where
    F: FnMut(&[Node], bool),
{
    if !(4..=MAX_BLC_BITS).contains(&bits) {
        return;
    }
    let mut tree = [Node::default(); MAX_NODES];
    let mut pending = [(0usize, 0u64); MAX_PENDING];
    generate::<false, false, F>(
        &mut tree,
        &mut pending,
        0,
        0,
        bits as u64,
        0,
        false,
        false,
        false,
        visit,
    );
}

#[allow(clippy::too_many_arguments)]
fn generate<const SKIP_NORMAL: bool, const SKIP_DEAD_OUTER: bool, F>(
    tree: &mut [Node; MAX_NODES],
    pending: &mut [(usize, u64); MAX_PENDING],
    i: usize,
    depth: u64,
    budget: u64,
    pending_len: usize,
    is_left: bool,
    has_redex: bool,
    uses_outer: bool,
    visit: &mut F,
) where
    F: FnMut(&[Node], bool),
{
    if SKIP_NORMAL && !has_redex && !is_left && budget < min_subterm_bits(depth) + 6 {
        return;
    }
    if SKIP_DEAD_OUTER && !uses_outer && i > 0 && pending_len == 0 && budget < depth + 1 {
        return;
    }
    for k in 0..budget / 2 {
        let rem = budget - 2 * k;
        let d = depth + k;
        let redex = has_redex || (is_left && k > 0);
        let outer_ok = uses_outer || (i == 0 && k == 0);
        if pending_len > 0 {
            let saved = pending[pending_len - 1];
            let (parent, a_depth) = saved;
            let min_a = min_subterm_bits(a_depth);
            tree[parent].right = i + 1;
            let max_dist = if SKIP_NORMAL && !redex {
                d.min(rem.saturating_sub(7))
            } else {
                d.min(rem - 1)
            };
            for distance in 1..=max_dist {
                tree[i] = Node {
                    k,
                    v: d - distance,
                    right: 0,
                };
                generate::<SKIP_NORMAL, SKIP_DEAD_OUTER, F>(
                    tree,
                    pending,
                    i + 1,
                    a_depth,
                    rem - 1 - distance + min_a,
                    pending_len - 1,
                    false,
                    redex,
                    outer_ok || distance == d,
                    visit,
                );
            }
            pending[pending_len - 1] = saved;
        } else if rem - 1 <= d {
            let leaf_outer = outer_ok || (rem - 1 == d);
            if (!SKIP_NORMAL || redex) && (!SKIP_DEAD_OUTER || leaf_outer) {
                tree[i] = Node {
                    k,
                    v: d - (rem - 1),
                    right: 0,
                };
                visit(&tree[..=i], redex);
            }
        }
        let min_d = min_subterm_bits(d);
        let mut min_app = if SKIP_NORMAL && !redex && pending_len == 0 {
            6 + min_d
        } else {
            2 + 2 * min_d
        };
        if SKIP_DEAD_OUTER && !outer_ok && pending_len == 0 {
            min_app = min_app.max(d + 5);
        }
        if rem >= min_app {
            tree[i] = Node {
                k,
                v: APP,
                right: 0,
            };
            pending[pending_len] = (i, d);
            generate::<SKIP_NORMAL, SKIP_DEAD_OUTER, F>(
                tree,
                pending,
                i + 1,
                d,
                rem - 2 - min_d,
                pending_len + 1,
                true,
                redex,
                outer_ok,
                visit,
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use limb_codec::{blc, edges};

    #[test]
    fn a114852_matches_census_totals_and_enumeration() {
        let table = a114852_table(32);
        let sum_4_28: BigUint = (4..=28).map(|n| &table[n]).sum();
        assert_eq!(sum_4_28, BigUint::from(197_263u64));
        assert_eq!(table[29], BigUint::from(156_360u64));
        assert_eq!(table[30], BigUint::from(293_840u64));
        assert_eq!(table[31], BigUint::from(522_913u64));
        assert_eq!(table[32], BigUint::from(978_447u64));
        let total_4_32: BigUint = (4..=32).map(|n| &table[n]).sum();
        assert_eq!(total_4_32, BigUint::from(2_148_823u64));

        // Exhaustively verify enumeration, exact bit-length, BLC roundtrip, and O(1) has_redex.
        for (bits, expected) in table.iter().enumerate().take(19).skip(4) {
            let mut count = 0u128;
            enumerate_closed(bits, &mut |tree, has_redex| {
                count += 1;
                assert_eq!(blc_width(tree), bits as u64);
                assert_eq!(
                    has_redex,
                    edges::first_redex(tree).is_some(),
                    "has_redex mismatch at {bits} bits"
                );
                if bits <= 14 {
                    let s = blc::format_blc(tree).unwrap();
                    assert_eq!(s.len(), bits);
                    assert_eq!(blc::parse_blc(&s).as_deref(), Some(tree));
                }
            });
            assert_eq!(BigUint::from(count), *expected, "count mismatch at {bits}");
        }
    }

    #[test]
    fn prefix_splitting_preserves_exact_set_and_count() {
        for bits in [12, 18, 22] {
            let prefixes = split_prefixes(bits, 32);
            let mut split_count = 0u128;
            let mut sum_weights = 0u128;
            for p in &prefixes {
                sum_weights += p.weight;
                let mut local = 0u128;
                enumerate_prefix(p, &mut |tree, has_redex| {
                    local += 1;
                    assert_eq!(blc_width(tree), bits as u64);
                    assert_eq!(has_redex, edges::first_redex(tree).is_some());
                });
                assert_eq!(local, p.weight);
                split_count += local;
            }
            assert_eq!(sum_weights, a114852(bits));
            assert_eq!(split_count, a114852(bits));
        }
    }

    #[test]
    fn nf_dp_and_filtered_enumeration_match_full_set_exact() {
        let total = count_table_u128(22);
        let (nf, _) = nf_count_tables_u128(22);
        for bits in 10..=22 {
            let mut full_reducible = 0u128;
            let mut full_normal = 0u128;
            let mut full_live_red = 0u128;
            let mut full_live_all = 0u128;
            enumerate_closed(bits, &mut |tree, has_redex| {
                let is_dead_outer = tree[0].k > 0 && !tree.iter().any(|n| n.v == 0);
                if has_redex {
                    full_reducible += 1;
                    if !is_dead_outer {
                        full_live_red += 1;
                    }
                } else {
                    full_normal += 1;
                }
                if !is_dead_outer {
                    full_live_all += 1;
                }
            });
            assert_eq!(full_normal, nf[bits][0], "NF DP mismatch at {bits}");
            assert_eq!(
                full_reducible,
                total[bits][0] - nf[bits][0],
                "reducible count mismatch at {bits}"
            );
            assert_eq!(
                full_live_all,
                total[bits][0] - total[bits - 2][0],
                "live count mismatch at {bits}"
            );
            assert_eq!(
                full_live_red,
                (total[bits][0] - nf[bits][0]) - (total[bits - 2][0] - nf[bits - 2][0]),
                "live reducible count mismatch at {bits}"
            );

            for &(skip_n, skip_d, expected) in &[
                (true, false, full_reducible),
                (false, true, full_live_all),
                (true, true, full_live_red),
            ] {
                let prefixes = split_prefixes_filtered(bits, 32, skip_n, skip_d);
                let mut got = 0u128;
                let mut wsum = 0u128;
                for p in &prefixes {
                    wsum += p.weight;
                    let mut local = 0u128;
                    enumerate_prefix_filtered(p, skip_n, skip_d, &mut |tree, has_redex| {
                        local += 1;
                        assert_eq!(blc_width(tree), bits as u64);
                        assert_eq!(has_redex, edges::first_redex(tree).is_some());
                        if skip_n {
                            assert!(has_redex);
                        }
                        if skip_d {
                            let is_dead = tree[0].k > 0 && !tree.iter().any(|n| n.v == 0);
                            assert!(!is_dead);
                        }
                    });
                    assert_eq!(
                        local, p.weight,
                        "weight mismatch at {bits} ({skip_n},{skip_d})"
                    );
                    got += local;
                }
                assert_eq!(
                    wsum, expected,
                    "total weight mismatch at {bits} ({skip_n},{skip_d})"
                );
                assert_eq!(
                    got, expected,
                    "total visited mismatch at {bits} ({skip_n},{skip_d})"
                );
            }
        }
    }
}
