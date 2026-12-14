//! Pure-β functional prelude and exact iterative encodings/decodings over preorder `&[Node]`.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible, zero OS/FS dependencies, zero η-conversions.
//! Every constructor enforces [`MAX_PRELUDE_NODES`] to prevent runaway allocation.
//!
//! ## Encoding conventions
//! - **Church booleans**: `true = \x y. x`, `false = \x y. y`.
//! - **Church numerals**: `n = \f x. f^n x` (`0 = \f x. x`, `1 = \f x. f x`). Strictly rejects
//!   η-contracted `I = \x. x` during decoding.
//! - **Pairs**: `pair a b = \f. f a b` with closed components `a` and `b`.
//! - **BLC Scott/pair lists**: `nil = \x y. y`, `cons h t = \f. f h t`.
//! - **`BinNat`**: LSB-first BLC Scott/pair list of Church booleans using boolean-consistent
//!   polarity (`0 = false = \x y. y`, `1 = true = \x y. x`), with `0` canonically encoded as `nil`.
//!   Note: John Tromp's `uni.lam` I/O stream uses *inverted* bit polarity (`0 = \x y. x`,
//!   `1 = \x y. y`); `BinNat` deliberately matches `encode_bool` for consistency with pure-β
//!   boolean combinators.

use crate::{Node, APP};
use num_bigint::BigUint;
use num_traits::ToPrimitive;

/// Hard node-count guard applied by all prelude encoders to prevent OOM on huge inputs.
pub const MAX_PRELUDE_NODES: usize = 1_000_000;

/// Standard 30-definition pure-β functional prelude (exact under pure β without η).
///
/// Notable pure-β η-expansions:
/// - `mul = \m n f x. m (n f) x;` (produces exact 2-binder Church numerals for all inputs)
/// - `pow = \b e f x. e b f x;` (guarantees `pow b 0 = \f x. f x`, never η-contracted `I`)
pub const PRELUDE_LAM: &str = "\
I = \\x. x;\n\
K = \\x y. x;\n\
S = \\x y z. x z (y z);\n\
B = \\f g x. f (g x);\n\
C = \\f x y. f y x;\n\
W = \\f x. f x x;\n\
Y = \\f. (\\x. f (x x)) (\\x. f (x x));\n\
Z = \\f. (\\x. f (\\v. x x v)) (\\x. f (\\v. x x v));\n\
true = \\x y. x;\n\
false = \\x y. y;\n\
if = \\p a b. p a b;\n\
and = \\p q. p q false;\n\
or = \\p q. p true q;\n\
not = \\p. p false true;\n\
pair = \\a b f. f a b;\n\
fst = \\p. p true;\n\
snd = \\p. p false;\n\
nil = \\x y. y;\n\
cons = \\h t f. f h t;\n\
null = \\l. l (\\h t d. false) true;\n\
head = \\l. l (\\h t. h);\n\
tail = \\l. l (\\h t. t);\n\
zero = \\f x. x;\n\
succ = \\n f x. f (n f x);\n\
add = \\m n f x. m f (n f x);\n\
mul = \\m n f x. m (n f) x;\n\
pow = \\b e f x. e b f x;\n\
pred = \\n f x. n (\\g h. h (g f)) (\\u. x) (\\u. u);\n\
sub = \\m n. n pred m;\n\
iszero = \\n. n (\\x. false) true;\n";

/// Validate that `tree` is a well-formed closed preorder `Node` tape (binder depth 0).
pub fn is_valid_closed(tree: &[Node]) -> bool {
    if tree.is_empty() {
        return false;
    }
    let mut pending: Vec<(usize, u64)> = Vec::new();
    let mut depth = 0u64;
    for (i, &node) in tree.iter().enumerate() {
        let Some(d) = depth.checked_add(node.k) else {
            return false;
        };
        if node.v == APP {
            if node.right <= i + 1 || node.right >= tree.len() {
                return false;
            }
            pending.push((node.right, d));
            depth = d;
        } else {
            if node.right != 0 || node.v >= d {
                return false;
            }
            match pending.pop() {
                Some((expected_right, outer_d)) => {
                    if expected_right != i + 1 {
                        return false;
                    }
                    depth = outer_d;
                }
                None => return i + 1 == tree.len(),
            }
        }
    }
    pending.is_empty()
}

/// Append a validated closed subtree into `out`, shifting variable levels by `+level_shift`
/// and application `right` pointers by `+base_idx`.
fn push_shifted_closed(
    out: &mut Vec<Node>,
    sub: &[Node],
    level_shift: u64,
    base_idx: usize,
) -> Option<()> {
    for &n in sub {
        if n.v == APP {
            let right = base_idx.checked_add(n.right)?;
            out.push(Node::app(n.k, right));
        } else {
            let v = n.v.checked_add(level_shift)?;
            if v == APP {
                return None;
            }
            out.push(Node::var(n.k, v));
        }
    }
    Some(())
}

/// Extract a closed subtree from `slice` (originally starting at `base_idx` under `level_shift`
/// outer binders), rejecting any reference to an outer binder (`v < level_shift`).
fn extract_unshifted_closed(
    slice: &[Node],
    level_shift: u64,
    base_idx: usize,
) -> Option<Vec<Node>> {
    if slice.is_empty() {
        return None;
    }
    let mut out = Vec::with_capacity(slice.len());
    for &n in slice {
        if n.v == APP {
            let right = n.right.checked_sub(base_idx)?;
            out.push(Node::app(n.k, right));
        } else {
            let v = n.v.checked_sub(level_shift)?;
            out.push(Node::var(n.k, v));
        }
    }
    is_valid_closed(&out).then_some(out)
}

/// Encode a boolean as a Church boolean (`true = \x y. x`, `false = \x y. y`).
pub fn encode_bool(value: bool) -> Vec<Node> {
    vec![Node::var(2, if value { 0 } else { 1 })]
}

/// Decode a closed Church boolean (`\x y. x` -> `true`, `\x y. y` -> `false`).
pub fn decode_bool(tree: &[Node]) -> Option<bool> {
    match tree {
        [Node {
            k: 2,
            v: 0,
            right: 0,
        }] => Some(true),
        [Node {
            k: 2,
            v: 1,
            right: 0,
        }] => Some(false),
        _ => None,
    }
}

/// Encode an arbitrary-precision non-negative integer as a pure-β Church numeral `\f x. f^n x`.
///
/// Returns `None` if the encoded tape (`2 * n + 1` nodes) exceeds [`MAX_PRELUDE_NODES`].
pub fn encode_church(n: &BigUint) -> Option<Vec<Node>> {
    let max_n = (MAX_PRELUDE_NODES - 1) / 2;
    let count = n.to_usize()?;
    if count > max_n {
        return None;
    }
    if count == 0 {
        return Some(vec![Node::var(2, 1)]);
    }
    let mut out = Vec::with_capacity(2 * count + 1);
    for i in 0..count {
        let k = if i == 0 { 2 } else { 0 };
        out.push(Node::app(k, 2 * i + 2));
        out.push(Node::var(0, 0));
    }
    out.push(Node::var(0, 1));
    Some(out)
}

/// Decode a closed pure-β Church numeral `\f x. f^n x` into an exact [`BigUint`].
///
/// Strictly rejects η-contracted `I = \x. x` (`[Node::var(1, 0)]`).
pub fn decode_church(tree: &[Node]) -> Option<BigUint> {
    if tree.is_empty() || tree.len().is_multiple_of(2) {
        return None;
    }
    if tree.len() == 1 {
        return (tree[0] == Node::var(2, 1)).then_some(BigUint::ZERO);
    }
    let n = (tree.len() - 1) / 2;
    for i in 0..n {
        let expected_k = if i == 0 { 2 } else { 0 };
        if tree[2 * i] != Node::app(expected_k, 2 * i + 2) || tree[2 * i + 1] != Node::var(0, 0) {
            return None;
        }
    }
    (tree[2 * n] == Node::var(0, 1)).then(|| BigUint::from(n))
}

/// Encode a closed pair `pair a b = \f. f a b` after validating both components are closed.
///
/// Returns `None` if either component is invalid/open or total size exceeds [`MAX_PRELUDE_NODES`].
pub fn encode_pair(a: &[Node], b: &[Node]) -> Option<Vec<Node>> {
    if !is_valid_closed(a) || !is_valid_closed(b) {
        return None;
    }
    let b_start = 3usize.checked_add(a.len())?;
    let total = b_start.checked_add(b.len())?;
    if total > MAX_PRELUDE_NODES {
        return None;
    }
    let mut out = Vec::with_capacity(total);
    out.push(Node::app(1, b_start));
    out.push(Node::app(0, 3));
    out.push(Node::var(0, 0));
    push_shifted_closed(&mut out, a, 1, 3)?;
    push_shifted_closed(&mut out, b, 1, b_start)?;
    Some(out)
}

/// Decode a closed pair `\f. f a b`, validating that both extracted components are closed.
pub fn decode_pair(tree: &[Node]) -> Option<(Vec<Node>, Vec<Node>)> {
    if !is_valid_closed(tree) || tree.len() < 5 {
        return None;
    }
    if tree[0].k != 1
        || tree[0].v != APP
        || tree[1] != Node::app(0, 3)
        || tree[2] != Node::var(0, 0)
    {
        return None;
    }
    let b_start = tree[0].right;
    if b_start <= 3 || b_start >= tree.len() {
        return None;
    }
    let a = extract_unshifted_closed(&tree[3..b_start], 1, 3)?;
    let b = extract_unshifted_closed(&tree[b_start..], 1, b_start)?;
    Some((a, b))
}

/// Encode a slice of closed terms as a BLC Scott/pair list (`nil = \x y. y`, `cons h t = \f. f h t`)
/// in a single O(total_nodes) pass.
///
/// Returns `None` if any element is invalid/open or total size exceeds [`MAX_PRELUDE_NODES`].
pub fn encode_list(items: &[&[Node]]) -> Option<Vec<Node>> {
    let mut total = 1usize;
    for &elem in items {
        if !is_valid_closed(elem) {
            return None;
        }
        total = total.checked_add(3)?.checked_add(elem.len())?;
        if total > MAX_PRELUDE_NODES {
            return None;
        }
    }
    let mut out = Vec::with_capacity(total);
    for (idx, &elem) in items.iter().enumerate() {
        let lvl = idx as u64;
        let base = out.len();
        let elem_start = base + 3;
        let tail_start = elem_start + elem.len();
        out.push(Node::app(1, tail_start));
        out.push(Node::app(0, elem_start));
        out.push(Node::var(0, lvl));
        push_shifted_closed(&mut out, elem, lvl.checked_add(1)?, elem_start)?;
    }
    let nil_var = (items.len() as u64).checked_add(1)?;
    if nil_var == APP {
        return None;
    }
    out.push(Node::var(2, nil_var));
    Some(out)
}

/// Iteratively decode a closed BLC Scott/pair list (`nil = \x y. y`, `cons h t = \f. f h t`),
/// validating that every element is closed.
pub fn decode_list(tree: &[Node]) -> Option<Vec<Vec<Node>>> {
    if !is_valid_closed(tree) {
        return None;
    }
    let mut out = Vec::new();
    let mut pos = 0usize;
    let mut lvl = 0u64;
    loop {
        if pos + 1 == tree.len() {
            let expected_nil = lvl.checked_add(1)?;
            return (tree[pos] == Node::var(2, expected_nil)).then_some(out);
        }
        if pos + 4 >= tree.len() {
            return None;
        }
        let head = tree[pos];
        if head.k != 1
            || head.v != APP
            || tree[pos + 1] != Node::app(0, pos + 3)
            || tree[pos + 2] != Node::var(0, lvl)
        {
            return None;
        }
        let tail_pos = head.right;
        if tail_pos <= pos + 3 || tail_pos >= tree.len() {
            return None;
        }
        let elem_shift = lvl.checked_add(1)?;
        let elem = extract_unshifted_closed(&tree[pos + 3..tail_pos], elem_shift, pos + 3)?;
        out.push(elem);
        pos = tail_pos;
        lvl = elem_shift;
    }
}

/// Encode an arbitrary-precision non-negative integer as a `BinNat` (LSB-first BLC Scott/pair list
/// of Church booleans with boolean-consistent polarity: `0 = false`, `1 = true`, `0 -> nil`)
/// in O(bits) time.
///
/// Returns `None` if the encoded tape (`4 * bits + 1` nodes) exceeds [`MAX_PRELUDE_NODES`].
pub fn encode_bin_nat(n: &BigUint) -> Option<Vec<Node>> {
    let bits = usize::try_from(n.bits()).ok()?;
    let total = bits.checked_mul(4)?.checked_add(1)?;
    if total > MAX_PRELUDE_NODES {
        return None;
    }
    let mut out = Vec::with_capacity(total);
    for i in 0..bits {
        let lvl = i as u64;
        let base = 4 * i;
        let bit_var = if n.bit(i as u64) { lvl + 1 } else { lvl + 2 };
        out.push(Node::app(1, base + 4));
        out.push(Node::app(0, base + 3));
        out.push(Node::var(0, lvl));
        out.push(Node::var(2, bit_var));
    }
    out.push(Node::var(2, (bits as u64) + 1));
    Some(out)
}

/// Iteratively decode a closed `BinNat` (LSB-first BLC Scott/pair list of Church booleans with
/// `0 = false`, `1 = true`) into an exact [`BigUint`] in O(bits) time.
pub fn decode_bin_nat(tree: &[Node]) -> Option<BigUint> {
    if tree.is_empty() || tree.len() % 4 != 1 {
        return None;
    }
    let bits = tree.len() / 4;
    let mut words = vec![0u32; bits.div_ceil(32)];
    for i in 0..bits {
        let lvl = i as u64;
        let pos = 4 * i;
        if tree[pos] != Node::app(1, pos + 4)
            || tree[pos + 1] != Node::app(0, pos + 3)
            || tree[pos + 2] != Node::var(0, lvl)
        {
            return None;
        }
        let bit = tree[pos + 3];
        if bit.k != 2 || bit.right != 0 {
            return None;
        }
        if bit.v == lvl + 1 {
            words[i / 32] |= 1u32 << (i % 32);
        } else if bit.v != lvl + 2 {
            return None;
        }
    }
    if tree[4 * bits] != Node::var(2, (bits as u64) + 1) {
        return None;
    }
    Some(BigUint::new(words))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lambda::{parse_lam, parse_lam_with_prelude};

    #[test]
    fn bool_and_church_roundtrips_and_rejects_eta_identity() {
        assert_eq!(decode_bool(&encode_bool(true)), Some(true));
        assert_eq!(decode_bool(&encode_bool(false)), Some(false));
        assert_eq!(decode_bool(&[Node::var(1, 0)]), None);

        // Strictly reject η-contracted I = \x. x as Church 1.
        assert_eq!(decode_church(&parse_lam("\\x. x").unwrap()), None);

        for n in [0u64, 1, 2, 5, 42, 1000] {
            let big = BigUint::from(n);
            let encoded = encode_church(&big).unwrap();
            assert!(is_valid_closed(&encoded));
            assert_eq!(decode_church(&encoded), Some(big));
        }
        let huge = BigUint::from(MAX_PRELUDE_NODES);
        assert!(encode_church(&huge).is_none());
    }

    #[test]
    fn pair_list_and_bin_nat_roundtrips() {
        let t = encode_bool(true);
        let f = encode_bool(false);
        let c3 = encode_church(&BigUint::from(3u32)).unwrap();

        let p = encode_pair(&t, &c3).unwrap();
        assert!(is_valid_closed(&p));
        assert_eq!(decode_pair(&p), Some((t.clone(), c3.clone())));

        // Open component inside pair must be rejected by decode_pair.
        let bad_pair = parse_lam("\\f. f f (\\x. x)").unwrap();
        assert!(decode_pair(&bad_pair).is_none());

        let empty = encode_list(&[]).unwrap();
        assert_eq!(empty, parse_lam("\\x y. y").unwrap());
        assert_eq!(decode_list(&empty), Some(vec![]));

        let lst = encode_list(&[&t, &f, &c3, &p]).unwrap();
        assert!(is_valid_closed(&lst));
        assert_eq!(decode_list(&lst), Some(vec![t, f, c3, p]));

        for exp in [0u32, 1, 2, 3, 7, 64, 200] {
            let val = if exp == 0 {
                BigUint::ZERO
            } else {
                (BigUint::from(1u8) << exp) + BigUint::from(exp)
            };
            let enc = encode_bin_nat(&val).unwrap();
            assert!(is_valid_closed(&enc));
            assert_eq!(decode_bin_nat(&enc), Some(val));
        }
        assert_eq!(
            encode_bin_nat(&BigUint::ZERO).unwrap(),
            parse_lam("\\x y. y").unwrap()
        );
        // Check boolean-consistent polarity: 1 = [true], 2 = [false, true].
        let one = encode_bin_nat(&BigUint::from(1u8)).unwrap();
        assert_eq!(decode_list(&one).unwrap(), vec![encode_bool(true)]);
        let two = encode_bin_nat(&BigUint::from(2u8)).unwrap();
        assert_eq!(
            decode_list(&two).unwrap(),
            vec![encode_bool(false), encode_bool(true)]
        );
    }

    #[test]
    fn prelude_closed_zero_overhead_and_exact_user_error_location() {
        let closed = parse_lam("\\x. x").unwrap();
        let with_p = parse_lam_with_prelude("\\x. x").unwrap();
        assert_eq!(closed, with_p);

        let err = parse_lam_with_prelude("\n  unknown_var").unwrap_err();
        assert_eq!((err.line, err.col), (2, 3));
        assert!(err.message.contains("unknown_var"));

        let db_err = parse_lam_with_prelude("add 1").unwrap_err();
        assert_eq!((db_err.line, db_err.col), (1, 5));
        assert!(db_err.message.contains("De Bruijn"));

        // Every single prelude symbol must parse cleanly.
        for sym in [
            "I", "K", "S", "B", "C", "W", "Y", "Z", "true", "false", "if", "and", "or", "not",
            "pair", "fst", "snd", "nil", "cons", "null", "head", "tail", "zero", "succ", "add",
            "mul", "pow", "pred", "sub", "iszero",
        ] {
            let tree = parse_lam_with_prelude(sym).unwrap_or_else(|e| panic!("{sym}: {e}"));
            assert!(
                is_valid_closed(&tree),
                "{sym} must produce valid closed tree"
            );
        }
    }
}
