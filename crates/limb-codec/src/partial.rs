//! Partial root redex contraction on closed BigUint ranks.
//!
//! When a root redex `(λ. body) arg` either discards `arg` or uses it once in terminal
//! position at depth 0, the contractum rank is computed without ever decoding `arg`.

use crate::edges;
use crate::lid::{digits, encode, head_big, read_tree, Composer};
use crate::{Node, Rank, APP};
use num_bigint::BigUint;

/// Attempt a partial root beta contraction without reading the argument tail.
///
/// If `naturals` is `false`, a discarded tail must still fit within `u64` depth bounds
/// (matching bounded full-decode semantics).
pub fn root(n: &BigUint, body: &mut Vec<Node>, naturals: bool, normal_only: bool) -> Option<Rank> {
    if !n.bit(0) || n.bit(1) {
        return None;
    }
    let mut q = n >> 1usize;
    let mut left = 16;
    read_tree(0, body, |depth, _| {
        if left == 0 {
            return None;
        }
        left -= 1;
        head_big(&mut q, depth, true)
    })?;
    if !naturals && q.bits() - q.trailing_ones() > 64 {
        return None;
    }
    let last = body.len() - 1;
    let mut intact = false;
    for (i, t) in body.iter_mut().enumerate() {
        if i == 0 {
            t.k = t.k.checked_sub(1)?;
        }
        if t.v == 0 {
            if i != last || normal_only {
                return None;
            }
            intact = true;
        } else if t.v != APP {
            t.v -= 1;
        }
    }
    if intact {
        // Rightmost spine stays at depth 0: the unique substituted leaf is terminal
        // and the argument tail keeps identical bases and scope.
        let mut p = 0;
        while body[p].k == 0 {
            if p == last {
                let mut c = Composer::default();
                digits(body, 0, false, last, |x, y| c.digit(x, y))?;
                let (a, b) = c.finish(true);
                return Some(Rank::from(a + b * q));
            }
            p = body[p].right;
        }
        None
    } else {
        if normal_only && edges::first_redex(body).is_some() {
            return None;
        }
        encode(body, 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lid;

    #[test]
    fn partial_root_matches_structural_contract() {
        let mut body = Vec::new();
        let mut tree = Vec::new();
        let mut out = Vec::new();
        let mut matches = 0;
        for i in 0..4096u64 {
            let n = (BigUint::from(1u8) << 97usize) + (4 * i + 1);
            if let Some(y) = root(&n, &mut body, true, false) {
                lid::decode_big(&n, 0, &mut tree).unwrap();
                edges::contract(&tree, 0, 0, &mut out).unwrap();
                assert_eq!(lid::encode(&out, 0), Some(y));
                matches += 1;
            }
        }
        assert!(matches > 100);
    }

    #[test]
    fn overflowed_discarded_tail_respects_naturals_flag() {
        let mut body = Vec::new();
        let q = ((BigUint::from(1u8) << 64usize) - 1u8) * 256u32 + 1538u32;
        let n = q * 240u32 + 77u32;
        assert_eq!(root(&n, &mut body, false, false), None);
        assert_eq!(root(&n, &mut body, true, false), Some(Rank::Small(2)));
    }
}
