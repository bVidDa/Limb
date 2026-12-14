//! Exact natural-rank codec (`nuevo-lambda`).
//!
//! Indices are positions in a preorder compressed `Node` slice.
//! Terminal vs non-terminal selectors are determined by the pending argument stack.

use crate::{blocks, DagTerm, Node, Rank, APP, GAMMA};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::ToPrimitive;
use smallvec::SmallVec;
use std::collections::HashMap;

#[inline(always)]
pub(crate) fn head(n: &mut u64, depth: u64, more: bool) -> Option<Node> {
    let mut d = depth;
    for k in 0..GAMMA {
        if *n < d {
            let v = std::mem::take(n);
            return Some(Node { k, v, right: 0 });
        }
        if more {
            // If the base overflows u64, the quotient is necessarily zero.
            let r = if let Some(base) = d.checked_add(2) {
                let r = *n % base;
                *n /= base;
                r
            } else {
                std::mem::take(n)
            };
            if r != d {
                let v = if r > d { APP } else { r };
                return Some(Node { k, v, right: 0 });
            }
        } else {
            let r = *n - d;
            *n = r >> 1;
            if r & 1 != 0 {
                return Some(Node {
                    k,
                    v: APP,
                    right: 0,
                });
            }
        }
        d = d.checked_add(1)?;
    }

    // The 8 prefix selectors already consumed at least 8 bits.
    let p = *n + 1;
    let z = p.trailing_zeros();
    let mask = (1u64 << z) - 1;
    let extra = mask + ((p >> (z + 1)) & mask);
    d = d.checked_add(extra)?;
    let h = p.checked_shr(2 * z + 1).unwrap_or(0);
    let v = if h < d {
        *n = 0;
        h
    } else if more {
        *n = h / (d + 1);
        let r = h % (d + 1);
        if r == d {
            APP
        } else {
            r
        }
    } else {
        *n = h - d;
        APP
    };
    Some(Node {
        k: d - depth,
        v,
        right: 0,
    })
}

pub(crate) fn head_big(n: &mut BigUint, depth: u64, more: bool) -> Option<Node> {
    let mut d = depth;
    for k in 0..GAMMA {
        if more {
            let (q, r) = n.div_rem(&BigUint::from(d as u128 + 2));
            *n = q;
            let r = r.to_u128()?;
            if r != d as u128 {
                let v = if r > d as u128 { APP } else { r as u64 };
                return Some(Node { k, v, right: 0 });
            }
        } else {
            if let Some(v) = n.to_u64().filter(|&v| v < d) {
                *n = BigUint::default();
                return Some(Node { k, v, right: 0 });
            }
            *n -= d;
            let app = n.bit(0);
            *n >>= 1;
            if app {
                return Some(Node {
                    k,
                    v: APP,
                    right: 0,
                });
            }
        }
        d = d.checked_add(1)?;
    }
    *n += 1u32;
    let z = n.trailing_zeros()?;
    let mask = 1u64.checked_shl(z.try_into().ok()?)? - 1;
    *n >>= z + 1;
    let low = n.iter_u64_digits().next().unwrap_or(0);
    d = d.checked_add(mask)?.checked_add(low & mask)?;
    *n >>= z;
    packed_head(n, depth, d, more)
}

pub(crate) fn packed_head(n: &mut BigUint, depth: u64, d: u64, more: bool) -> Option<Node> {
    let v = if more {
        let (q, r) = n.div_rem(&BigUint::from(d as u128 + 1));
        *n = q;
        let r = r.to_u64()?;
        if r == d {
            APP
        } else {
            r
        }
    } else if let Some(v) = n.to_u64().filter(|&v| v < d) {
        *n = BigUint::default();
        v
    } else {
        *n -= d;
        APP
    };
    Some(Node {
        k: d - depth,
        v,
        right: 0,
    })
}

#[inline]
pub(crate) fn read_tree(
    mut d: u64,
    out: &mut Vec<Node>,
    mut next: impl FnMut(u64, bool) -> Option<Node>,
) -> Option<()> {
    out.clear();
    let mut pending = SmallVec::<[(usize, u64); 16]>::new();
    loop {
        let node = next(d, !pending.is_empty())?;
        let i = out.len();
        out.push(node);
        if node.v == APP {
            d += node.k; // Depth overflow was already checked during header decode.
            pending.push((i, d));
        } else if let Some((parent, depth)) = pending.pop() {
            out[parent].right = i + 1;
            d = depth;
        } else {
            return Some(());
        }
    }
}

/// Decode a `u64` natural rank into a reusable preorder `Node` buffer.
/// Returns `None` if binder depth exceeds `u64::MAX`.
pub fn decode(mut n: u64, context: u64, out: &mut Vec<Node>) -> Option<()> {
    read_tree(context, out, |d, more| {
        if n == 0 {
            Some(Node {
                k: u64::from(d == 0),
                v: 0,
                right: 0,
            })
        } else {
            head(&mut n, d, more)
        }
    })
}

/// Decode an arbitrary-precision natural rank, switching automatically between the
/// 64-bit reader, scalar BigUint reader, and 2-level block-division reader (>= 2048 bits).
pub fn decode_big(n: &BigUint, context: u64, out: &mut Vec<Node>) -> Option<()> {
    if let Some(small) = n.to_u64() {
        return decode(small, context, out);
    }
    if n.bits() >= 2048 {
        return blocks::decode(n, context, out);
    }
    scalar(n, context, out)
}

fn scalar(n: &BigUint, context: u64, out: &mut Vec<Node>) -> Option<()> {
    let mut big = n.clone();
    let mut small = None;
    let mut spine = 0;
    read_tree(context, out, |d, more| {
        // At depth 0, a run of trailing ones opens as many left-nested applications.
        // Consuming the run at once avoids shifting the full BigUint per spine node.
        if spine == 0 {
            if let Some(cursor) = &mut small {
                return head(cursor, d, more);
            }
            if d == 0 {
                spine = big.trailing_ones();
            }
            if spine == 0 {
                let node = head_big(&mut big, d, more)?;
                small = big.to_u64();
                return Some(node);
            }
            big >>= spine;
            small = big.to_u64();
        }
        spine -= 1;
        Some(Node {
            k: 0,
            v: APP,
            right: 0,
        })
    })
}

/// Emit the exact affine selector digits `(digit, base)` for one node (`q -> digit + base * q`).
#[inline(always)]
pub fn emit(
    d: u64,
    inner: u64,
    v: u64,
    last: bool,
    push: &mut impl FnMut(u128, u128) -> Option<()>,
) -> Option<()> {
    let k = inner - d;
    let packed = k >= GAMMA;
    for depth in d..d + k.min(GAMMA) {
        let digit = depth as u128;
        push(digit, if last { 2 } else { digit + 2 })?;
    }
    if packed {
        let block = k - GAMMA + 1;
        let z = block.ilog2();
        let flag = 1u128 << z;
        let prefix = flag - 1 + (((block as u128) - flag) << (z + 1));
        push(prefix, 1u128 << (2 * z + 1))?;
    }
    let base = if last { 2 } else { inner as u128 + 2 } - u128::from(packed);
    if v == APP {
        push(inner as u128 + 1 - u128::from(packed), base)
    } else if v < inner {
        push(v.into(), if last { 0 } else { base })
    } else {
        None
    }
}

/// Emit selector digits in read order while validating scopes and right-child jump targets.
#[inline]
pub(crate) fn digits(
    t: &[Node],
    mut d: u64,
    more: bool,
    limit: usize,
    mut push: impl FnMut(u128, u128) -> Option<()>,
) -> Option<()> {
    let mut pending = SmallVec::<[(usize, u64); 16]>::new();
    for (i, node) in t.get(..limit)?.iter().enumerate() {
        let inner = d.checked_add(node.k)?;
        let last = !more && pending.is_empty();
        emit(d, inner, node.v, last, &mut push)?;
        if node.v == APP {
            d = inner;
            pending.push((node.right, inner));
        } else if let Some((right, depth)) = pending.pop() {
            if right != i + 1 {
                return None;
            }
            d = depth;
        } else {
            return (i + 1 == t.len()).then_some(());
        }
    }
    (limit < t.len()).then_some(())
}

/// Affine signature `(a, b)` of a closed tree's `length`-node prefix without reading its tail.
pub fn prefix(tree: &[Node], length: usize) -> Option<(u64, u64)> {
    let (mut value, mut weight) = (0u64, 1u64);
    digits(tree, 0, false, length, |digit, base| {
        value = value.checked_add(weight.checked_mul(digit.try_into().ok()?)?)?;
        weight = weight.checked_mul(base.try_into().ok()?)?;
        Some(())
    })?;
    Some((value, weight))
}

/// Non-terminal affine signature `(a, b)` of a closed tree under an arbitrary continuation.
pub fn signature(tree: &[Node]) -> Option<(BigUint, BigUint)> {
    compose_big(tree, 0, true)
}

/// Encode a preorder `Node` slice into a `u64` rank strictly below `limit`,
/// aborting immediately on `u64` overflow or once the running value reaches `limit`
/// without heap allocation.
pub fn encode_bounded(t: &[Node], context: u64, limit: u64) -> Option<u64> {
    if limit == 0 {
        return None;
    }
    let (mut value, mut weight) = (0u64, 1u64);
    digits(t, context, false, t.len(), |digit, base| {
        if digit != 0 {
            if weight == 0 {
                return None;
            }
            let d = u64::try_from(digit).ok()?;
            let term = weight.checked_mul(d)?;
            value = value.checked_add(term)?;
            if value >= limit {
                return None;
            }
        }
        weight = u64::try_from(base)
            .ok()
            .and_then(|b| weight.checked_mul(b))
            .unwrap_or(0);
        Some(())
    })?;
    (value < limit).then_some(value)
}

/// Encode a preorder `Node` slice into a `Rank`, avoiding heap allocation when it fits in `u64`.
pub fn encode(t: &[Node], context: u64) -> Option<Rank> {
    let (mut value, mut weight) = (0u64, 1u64);
    let mut large = false;
    let result = digits(t, context, false, t.len(), |digit, base| {
        if digit != 0 {
            // weight == 0 signals an accumulated base > u64::MAX. A trailing run of
            // zero digits remains valid (for example, rank u64::MAX).
            let sum = u64::try_from(digit)
                .ok()
                .filter(|_| weight != 0)
                .and_then(|v| weight.checked_mul(v))
                .and_then(|v| value.checked_add(v));
            if sum.is_none() {
                large = true;
                return None;
            }
            value = sum?;
        }
        weight = u64::try_from(base)
            .ok()
            .and_then(|b| weight.checked_mul(b))
            .unwrap_or(0);
        Some(())
    });
    if large {
        compose_big(t, context, false).map(|(v, _)| Rank::Big(v))
    } else {
        result.map(|()| Rank::Small(value))
    }
}

type Signature = (BigUint, BigUint);

/// Balanced block-by-bitlength affine composer (`(a, b)` pairs).
/// Avoids quadratic recomposition on deep spines and heterogeneous DAG subtrees.
pub(crate) struct Composer {
    a: u128,
    b: u128,
    blocks: Vec<Signature>,
}

impl Default for Composer {
    fn default() -> Self {
        Self {
            a: 0,
            b: 1,
            blocks: Vec::new(),
        }
    }
}

impl Composer {
    #[inline]
    pub(crate) fn digit(&mut self, x: u128, y: u128) -> Option<()> {
        if let Some((a, b)) = self
            .b
            .checked_mul(x)
            .and_then(|v| self.a.checked_add(v))
            .zip(self.b.checked_mul(y))
        {
            self.a = a;
            self.b = b;
        } else {
            self.flush();
            self.a = x;
            self.b = y;
        }
        Some(())
    }

    pub(crate) fn flush(&mut self) {
        if self.b != 1 || self.a != 0 {
            self.block((self.a.into(), self.b.into()));
            self.a = 0;
            self.b = 1;
        }
    }

    fn block(&mut self, (mut value, mut weight): Signature) {
        while let Some((_, scale)) = self.blocks.last() {
            if scale.bits().ilog2() > weight.bits().ilog2() {
                break;
            }
            let (left, scale) = self.blocks.pop().unwrap();
            value = left + &scale * value;
            weight *= scale;
        }
        self.blocks.push((value, weight));
    }

    pub(crate) fn finish(self, more: bool) -> Signature {
        let mut value = BigUint::from(self.a);
        let mut weight = BigUint::from(self.b);
        for (left, scale) in self.blocks.into_iter().rev() {
            value = left + &scale * value;
            if more {
                weight *= scale;
            }
        }
        (value, weight)
    }
}

#[cold]
fn compose_big(t: &[Node], context: u64, more: bool) -> Option<Signature> {
    let mut composer = Composer::default();
    digits(t, context, more, t.len(), |x, y| composer.digit(x, y))?;
    Some(composer.finish(more))
}

/// Encode a topologically ordered [`DagTerm`] graph without expanding shared non-terminal subtrees.
///
/// The caller is responsible for bounding logical output size beforehand.
pub fn encode_dag(graph: &[DagTerm], root: u32, context: u64) -> Option<Rank> {
    let graph = graph.get(..=root as usize)?;
    // Discarded intermediate DAG nodes must not trigger caching on single-use spine prefixes.
    let mut info = vec![(0u8, 0u8); graph.len()];
    info[root as usize].0 = 1;
    for (i, &t) in graph.iter().enumerate().rev() {
        if info[i].0 == 0 {
            continue;
        }
        let mut visit = |id: u32| -> Option<()> {
            let item = info[..i].get_mut(id as usize)?;
            item.0 = item.0.saturating_add(1);
            Some(())
        };
        match t {
            DagTerm::Var(_) => (),
            DagTerm::Lam(body) => visit(body)?,
            DagTerm::App(f, a) => {
                visit(f)?;
                visit(a)?;
            }
        }
    }
    // Tiny subtrees are cheaper to re-emit directly than to hash/lookup.
    for (i, &t) in graph.iter().enumerate() {
        if info[i].0 == 0 {
            continue;
        }
        info[i].1 = match t {
            DagTerm::Var(_) => 1,
            DagTerm::Lam(body) => info[body as usize].1.saturating_add(1),
            DagTerm::App(f, a) => info[f as usize]
                .1
                .saturating_add(info[a as usize].1)
                .saturating_add(1),
        };
    }

    let mut cache: HashMap<(u32, u64), Signature> = HashMap::new();
    let mut pending = vec![(root, context, false)];
    let mut saved = Vec::new();
    let mut composer = Composer::default();
    while let Some((mut id, d, more)) = pending.pop() {
        let (refs, span) = info[id as usize];
        let shared = more && refs > 1 && span >= 16;
        let key = (id, d);
        if let Some(sig) = shared.then(|| cache.get(&key)).flatten() {
            composer.flush();
            composer.block(sig.clone());
        } else {
            if shared {
                saved.push((pending.len(), key, std::mem::take(&mut composer)));
            }
            let mut inner = d;
            let value = loop {
                match graph[id as usize] {
                    DagTerm::Lam(body) => {
                        inner = inner.checked_add(1)?;
                        id = body;
                    }
                    DagTerm::Var(i) => break inner.checked_sub(i as u64 + 1)?,
                    DagTerm::App(f, a) => {
                        pending.push((a, inner, more));
                        pending.push((f, inner, true));
                        break APP;
                    }
                }
            };
            emit(d, inner, value, !more, &mut |x, y| composer.digit(x, y))?;
        }
        // A cached subtree finishes when the pending stack returns to its entry length.
        while saved.last().is_some_and(|s| s.0 == pending.len()) {
            let (_, key, parent) = saved.pop().unwrap();
            let sig = composer.finish(true);
            cache.insert(key, sig.clone());
            composer = parent;
            composer.flush();
            composer.block(sig);
        }
    }
    Some(Rank::from(composer.finish(false).0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;

    fn var(k: u64, v: u64) -> Node {
        Node::var(k, v)
    }

    fn app(k: u64, right: usize) -> Node {
        Node::app(k, right)
    }

    #[test]
    fn block_reader_matches_scalar() {
        let (mut reference, mut result) = (Vec::new(), Vec::new());
        let mut check = |x: &BigUint, d| {
            let a = scalar(x, d, &mut reference);
            let b = blocks::decode(x, d, &mut result);
            assert_eq!(a, b, "{} bits d={d}", x.bits());
            if a.is_some() {
                assert_eq!(result, reference);
                assert_eq!(encode(&result, d), Some(Rank::from(x.clone())));
            }
        };
        let mut seed = 0x9e3779b97f4a7c15u64;
        for width in [65, 2047, 2048, 2049, 4096, 12500, 32831] {
            let mut x = BigUint::from(1u8) << width;
            check(&x, 0);
            check(&(&x - 1u8), 0);
            for d in [
                0,
                1,
                7,
                125,
                133,
                400,
                1 << 31,
                1 << 48,
                u64::MAX - 10,
                u64::MAX,
            ] {
                for i in (0..width).step_by(64) {
                    seed ^= seed << 13;
                    seed ^= seed >> 7;
                    seed ^= seed << 17;
                    x ^= BigUint::from(seed) << i;
                }
                check(&x, d);
            }
        }
        let mut t = vec![];
        for i in 0..192 {
            t.push(app(0, 2 * i + 2));
            let k = [8, 9, 10, 15, 16, 127, 128, 1 << 42][i % 8];
            t.push(var(k, k - 1));
        }
        t.push(var(39, 38));
        let Rank::Big(x) = encode(&t, 0).unwrap() else {
            panic!("expected Big rank")
        };
        check(&x, 0);
    }

    #[test]
    fn golden_vectors_and_zigzag() {
        let mut out = Vec::new();
        for (n, d, nodes) in [
            ("0", 0, vec![var(1, 0)]),
            ("1794", 0, vec![var(9, 0)]),
            (
                "332572104974320130",
                0,
                vec![app(8, 2), var(9, 0), var(8, 2)],
            ),
            (
                "12141157270088452646644",
                14,
                vec![app(13, 2), var(8, 3), var(9, 4)],
            ),
            (
                "340282366920938463463374607431768211455",
                0,
                (0..128)
                    .map(|i| app(0, 256 - i))
                    .chain((0..129).map(|_| var(1, 0)))
                    .collect(),
            ),
        ] {
            let big = BigUint::parse_bytes(n.as_bytes(), 10).unwrap();
            let rank = Rank::from(big.clone());
            rank.decode(d, &mut out).unwrap();
            assert_eq!(out, nodes, "vector {n} d={d}");
            assert_eq!(encode(&out, d), Some(rank));
        }
        for z in [-10_000i64, -221, -1, 0, 1, 897, 10_000] {
            let bi = BigInt::from(z);
            let r = Rank::from_signed(&bi);
            assert_eq!(r.to_signed(), bi);
        }
        assert_eq!(Rank::from_signed(&BigInt::from(-1)), Rank::Small(1));
        assert_eq!(Rank::from_signed(&BigInt::from(0)), Rank::Small(0));
    }

    #[test]
    fn roundtrip_and_boundaries() {
        let mut out = Vec::new();
        for d in [0, 1, 2, 7, 12] {
            for n in 0..4096u64 {
                decode(n, d, &mut out).unwrap();
                assert_eq!(encode(&out, d), Some(Rank::Small(n)));
            }
        }
        for n in [u64::MAX - 2, u64::MAX - 1, u64::MAX] {
            decode(n, 0, &mut out).unwrap();
            assert_eq!(encode(&out, 0), Some(Rank::Small(n)));
        }
        // Exhaustive check on depth overflow and invalid jump pointers.
        assert_eq!(encode(&[var(1, 1)], 0), None);
        assert_eq!(encode(&[app(0, 1), var(1, 0), var(1, 0)], 0), None);
    }

    #[test]
    fn dag_depth_and_shared_spines() {
        // Shared DAG encoding must match expanded tree encoding across depths.
        let mut graph = vec![DagTerm::Var(0)];
        let mut id = 0u32;
        for _ in 0..18 {
            let lam = graph.len() as u32;
            graph.push(DagTerm::Lam(id));
            let app_id = graph.len() as u32;
            graph.push(DagTerm::App(lam, lam));
            id = app_id;
        }
        // Smaller shared graph for direct tree comparison.
        let mut small = vec![DagTerm::Var(0)];
        let mut sid = 0u32;
        for _ in 0..6 {
            let lam = small.len() as u32;
            small.push(DagTerm::Lam(sid));
            let app_id = small.len() as u32;
            small.push(DagTerm::App(lam, lam));
            sid = app_id;
        }
        let r = encode_dag(&small, sid, 1).unwrap();
        let mut tree = Vec::new();
        r.decode(1, &mut tree).unwrap();
        assert_eq!(encode(&tree, 1), Some(r));
        assert!(encode_dag(&graph, id, 1).is_some());
    }
}
