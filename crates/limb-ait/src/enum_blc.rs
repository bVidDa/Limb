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
            weight,
        }
    }
}

/// Compute exact completion weight of a prefix state using `table[len][depth]`.
fn completion_weight(
    table: &[Vec<u128>],
    depth: u64,
    budget: u64,
    pending: &[(usize, u64)],
) -> u128 {
    let mut total_bits = budget as usize;
    for &(_, d) in pending {
        total_bits += min_subterm_bits(d) as usize;
    }
    if total_bits >= table.len() {
        return 0;
    }
    let d0 = depth as usize;
    if d0 >= table[0].len() {
        return 0;
    }
    if pending.is_empty() {
        return table[total_bits][d0];
    }
    let mut cur = vec![0u128; total_bits + 1];
    let mut next = vec![0u128; total_bits + 1];
    for l in 2..=total_bits {
        cur[l] = table[l][d0];
    }
    for &(_, d) in pending {
        let di = d as usize;
        if di >= table[0].len() {
            return 0;
        }
        next.fill(0);
        let min_l = min_subterm_bits(d) as usize;
        for (a, &ca) in cur.iter().enumerate() {
            if ca == 0 {
                continue;
            }
            for b in min_l..=(total_bits - a) {
                let tb = table[b][di];
                if tb != 0 {
                    next[a + b] = next[a + b].saturating_add(ca.saturating_mul(tb));
                }
            }
        }
        std::mem::swap(&mut cur, &mut next);
    }
    cur[total_bits]
}

/// Split the closed BLC enumeration space of exact length `bits` into weight-balanced
/// independent [`PrefixState`] chunks, reordered by bit-reversal permutation for uniform
/// Rayon work-stealing load balance.
pub fn split_prefixes(bits: usize, target_tasks: usize) -> Vec<PrefixState> {
    if !(4..=MAX_BLC_BITS).contains(&bits) {
        return Vec::new();
    }
    let table = count_table_u128(bits);
    let total = table[bits][0];
    if total == 0 {
        return Vec::new();
    }
    let root = PrefixState::root(bits, total);
    let tasks = target_tasks.max(1) as u128;
    let threshold = (total / tasks).max(1024);
    if total <= threshold || tasks <= 1 {
        return vec![root];
    }
    let mut out = Vec::with_capacity(target_tasks * 2);
    split_recursive(&table, root, threshold, 0, &mut out);
    bit_reverse_interleave(&mut out);
    out
}

fn split_recursive(
    table: &[Vec<u128>],
    state: PrefixState,
    threshold: u128,
    split_depth: usize,
    out: &mut Vec<PrefixState>,
) {
    if state.weight == 0 {
        return;
    }
    if state.weight <= threshold || split_depth >= 12 || state.index + 2 >= MAX_NODES {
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
        if state.pending_len > 0 {
            let (parent, a_depth) = state.pending[state.pending_len - 1];
            let min_a = min_subterm_bits(a_depth);
            let max_dist = d.min(rem - 1);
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
                child.weight = completion_weight(
                    table,
                    child.depth,
                    child.budget,
                    &child.pending[..child.pending_len],
                );
                if child.weight > 0 {
                    children.push(child);
                }
            }
        } else if rem - 1 <= d {
            // Single leaf completion right here: keep parent as a leaf task if we can't split cleanly.
            let mut leaf = state;
            leaf.tree[i] = Node {
                k,
                v: d - (rem - 1),
                right: 0,
            };
            leaf.index = i + 1;
            leaf.budget = 0;
            leaf.has_redex = redex;
            leaf.weight = 1;
            children.push(leaf);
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
            child.weight = completion_weight(
                table,
                child.depth,
                child.budget,
                &child.pending[..child.pending_len],
            );
            if child.weight > 0 {
                children.push(child);
            }
        }
    }
    for child in children {
        if child.budget == 0 {
            out.push(child);
        } else {
            split_recursive(table, child, threshold, split_depth + 1, out);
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
    if state.budget == 0 {
        if state.index > 0 {
            visit(&state.tree[..state.index], state.has_redex);
        }
        return;
    }
    let mut tree = state.tree;
    let mut pending = state.pending;
    generate(
        &mut tree,
        &mut pending,
        state.index,
        state.depth,
        state.budget,
        state.pending_len,
        state.is_left,
        state.has_redex,
        visit,
    );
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
    generate(
        &mut tree,
        &mut pending,
        0,
        0,
        bits as u64,
        0,
        false,
        false,
        visit,
    );
}

#[allow(clippy::too_many_arguments)]
fn generate<F>(
    tree: &mut [Node; MAX_NODES],
    pending: &mut [(usize, u64); MAX_PENDING],
    i: usize,
    depth: u64,
    budget: u64,
    pending_len: usize,
    is_left: bool,
    has_redex: bool,
    visit: &mut F,
) where
    F: FnMut(&[Node], bool),
{
    for k in 0..budget / 2 {
        let rem = budget - 2 * k;
        let d = depth + k;
        let redex = has_redex || (is_left && k > 0);
        if pending_len > 0 {
            let saved = pending[pending_len - 1];
            let (parent, a_depth) = saved;
            let min_a = min_subterm_bits(a_depth);
            tree[parent].right = i + 1;
            let max_dist = d.min(rem - 1);
            for distance in 1..=max_dist {
                tree[i] = Node {
                    k,
                    v: d - distance,
                    right: 0,
                };
                generate(
                    tree,
                    pending,
                    i + 1,
                    a_depth,
                    rem - 1 - distance + min_a,
                    pending_len - 1,
                    false,
                    redex,
                    visit,
                );
            }
            pending[pending_len - 1] = saved;
        } else if rem - 1 <= d {
            tree[i] = Node {
                k,
                v: d - (rem - 1),
                right: 0,
            };
            visit(&tree[..=i], redex);
        }
        let min_d = min_subterm_bits(d);
        if rem >= 2 + 2 * min_d {
            tree[i] = Node {
                k,
                v: APP,
                right: 0,
            };
            pending[pending_len] = (i, d);
            generate(
                tree,
                pending,
                i + 1,
                d,
                rem - 2 - min_d,
                pending_len + 1,
                true,
                redex,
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
}
