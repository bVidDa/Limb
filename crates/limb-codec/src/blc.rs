//! First-class Binary Lambda Calculus (BLC) parser and formatter directly over `&[Node]`.
//!
//! Avoids BigUint LID conversion overhead when interoperating with external BLC corpora.

use crate::{Node, APP};
use smallvec::SmallVec;

/// Parse a closed BLC bitstring (`0`/`1` ASCII bytes) directly into a preorder `Node` buffer.
pub fn parse_into(
    bits: &[u8],
    tree: &mut Vec<Node>,
    pending: &mut Vec<(usize, u64)>,
) -> Option<()> {
    tree.clear();
    pending.clear();
    let mut depth = 0u64;
    let mut pos = 0;
    loop {
        let start = depth;
        while bits.get(pos..pos + 2) == Some(b"00") {
            depth = depth.checked_add(1)?;
            pos += 2;
        }
        let k = depth - start;
        if bits.get(pos..pos + 2) == Some(b"01") {
            pending.push((tree.len(), depth));
            tree.push(Node {
                k,
                v: APP,
                right: 0,
            });
            pos += 2;
            continue;
        }
        let begin = pos;
        while bits.get(pos) == Some(&b'1') {
            pos += 1;
        }
        if pos == begin || bits.get(pos) != Some(&b'0') {
            return None;
        }
        let v = depth.checked_sub((pos - begin) as u64)?;
        pos += 1;
        tree.push(Node { k, v, right: 0 });
        if let Some((i, d)) = pending.pop() {
            tree[i].right = tree.len();
            depth = d;
        } else {
            return (pos == bits.len()).then_some(());
        }
    }
}

/// Format a closed preorder `Node` tree directly into a BLC bitstring buffer.
pub fn format_into(tree: &[Node], text: &mut String) -> Option<()> {
    text.clear();
    let mut depths = SmallVec::<[u64; 32]>::new();
    depths.push(0);
    for node in tree {
        let d = depths.pop()?.checked_add(node.k)?;
        for _ in 0..node.k {
            text.push_str("00");
        }
        if node.v == APP {
            text.push_str("01");
            depths.push(d);
            depths.push(d);
        } else {
            if node.v >= d {
                return None;
            }
            for _ in node.v..d {
                text.push('1');
            }
            text.push('0');
        }
    }
    depths.is_empty().then_some(())
}

/// Convenience allocating BLC parser.
pub fn parse_blc(bits: &str) -> Option<Vec<Node>> {
    let mut tree = Vec::new();
    let mut pending = Vec::new();
    parse_into(bits.as_bytes(), &mut tree, &mut pending)?;
    Some(tree)
}

/// Convenience allocating BLC formatter.
pub fn format_blc(tree: &[Node]) -> Option<String> {
    let mut text = String::new();
    format_into(tree, &mut text)?;
    Some(text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lid;

    #[test]
    fn blc_golden_and_roundtrip() {
        let i = parse_blc("0010").unwrap();
        assert_eq!(i, vec![Node::var(1, 0)]);
        assert_eq!(format_blc(&i).as_deref(), Some("0010"));

        let omega = parse_blc("010001101000011010").unwrap();
        assert_eq!(lid::encode(&omega, 0), Some(crate::Rank::Small(441)));
        assert_eq!(format_blc(&omega).as_deref(), Some("010001101000011010"));

        let mut tree = Vec::new();
        let mut parsed = Vec::new();
        let mut scratch = Vec::new();
        let mut text = String::new();
        for n in 0..4096u64 {
            lid::decode(n, 0, &mut tree).unwrap();
            format_into(&tree, &mut text).unwrap();
            parse_into(text.as_bytes(), &mut parsed, &mut scratch).unwrap();
            assert_eq!(parsed, tree, "BLC roundtrip mismatch at rank {n}");
        }
        assert!(parse_blc("").is_none());
        assert!(parse_blc("10").is_none()); // free variable
        assert!(parse_blc("00101").is_none()); // trailing bit
    }
}
