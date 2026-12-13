//! Preorder beta-contractions over valid codec trees.
//!
//! Every redex occurrence occupies a contiguous slice, even under duplication.

use crate::{Node, APP};
use smallvec::SmallVec;

/// Index of the leftmost-outermost beta-redex in preorder, if any.
#[inline]
pub fn first_redex(tree: &[Node]) -> Option<usize> {
    tree.windows(2).position(|w| w[0].v == APP && w[1].k != 0)
}

#[inline]
fn is_redex(tree: &[Node], index: usize) -> bool {
    tree.get(index).is_some_and(|n| n.v == APP) && tree.get(index + 1).is_some_and(|n| n.k != 0)
}

/// Locate a beta-redex by binary path (`'0'` = left/fun, `'1'` = right/arg).
/// Compressed binder runs do not alter the path.
pub fn find(tree: &[Node], path: &str) -> Option<usize> {
    let mut i = 0;
    for bit in path.bytes() {
        let n = tree.get(i)?;
        if n.v != APP {
            return None;
        }
        i = match bit {
            b'0' => i + 1,
            b'1' => n.right,
            _ => return None,
        };
    }
    is_redex(tree, i).then_some(i)
}

/// Collect `(path, index)` for every beta-redex in preorder.
pub fn positions(tree: &[Node]) -> Vec<(String, usize)> {
    let mut result = Vec::new();
    let mut path = String::new();
    let mut stack = SmallVec::<[usize; 16]>::new();
    for (i, n) in tree.iter().enumerate() {
        if n.v == APP {
            if is_redex(tree, i) {
                result.push((path.clone(), i));
            }
            stack.push(path.len());
            path.push('0');
        } else if let Some(len) = stack.pop() {
            path.truncate(len);
            path.push('1');
        }
    }
    result
}

/// Compute once the maximum binder lift an argument can tolerate without overflowing `u64`.
fn lift_limit(nodes: &[Node], mut depth: u64) -> Option<u64> {
    let mut pending = SmallVec::<[u64; 16]>::new();
    let mut max = depth;
    for n in nodes {
        depth = depth.checked_add(n.k)?;
        max = max.max(depth);
        if n.v == APP {
            pending.push(depth);
        } else if let Some(d) = pending.pop() {
            depth = d;
        }
    }
    Some(u64::MAX - max)
}

/// Contract the beta-redex at `index` into `out`.
/// Returns `None` if `index` is not a valid redex or depth overflows `u64`.
pub fn contract(tree: &[Node], context: u64, index: usize, out: &mut Vec<Node>) -> Option<()> {
    out.clear();
    if !is_redex(tree, index) {
        return None;
    }
    let app = tree[index];
    let arg = app.right;
    let mut last = arg;
    while tree.get(last)?.v == APP {
        let right = tree[last].right;
        if right <= last {
            return None;
        }
        last = right;
    }
    let end = last + 1;
    let body = tree.get(index + 1..arg)?;
    let argument = &tree[arg..end];

    // Only prefix ancestors whose right child jumps past `index` need target relocation.
    let mut x = context;
    let mut pos = 0;
    let mut crossing = SmallVec::<[usize; 16]>::new();
    while pos < index {
        let n = tree[pos];
        if n.v != APP || n.right <= pos {
            return None;
        }
        x = x.checked_add(n.k)?;
        if n.right > index {
            crossing.push(pos);
            pos += 1;
        } else {
            pos = n.right;
        }
    }
    x = x.checked_add(app.k)?;
    x.checked_add(body.first()?.k)?;
    out.reserve(tree.len());
    out.extend_from_slice(&tree[..index]);

    let mut pending = SmallVec::<[(usize, u64); 16]>::new();
    let mut depth = x;
    let mut max_lift = None;
    for (offset, &node) in body.iter().enumerate() {
        let k = node.k - u64::from(offset == 0);
        depth = depth.checked_add(k)?;
        if node.v == APP {
            pending.push((out.len(), depth));
            out.push(Node {
                k,
                v: APP,
                right: 0,
            });
            continue;
        }
        if node.v == x {
            let lift = depth - x;
            if lift != 0 {
                if max_lift.is_none() {
                    max_lift = Some(lift_limit(argument, x)?);
                }
                if lift > max_lift? {
                    return None;
                }
            }
            let start = out.len();
            out.extend_from_slice(argument);
            out[start].k = out[start].k.checked_add(k)?;
            for copy in &mut out[start..] {
                if copy.v == APP {
                    copy.right = start + (copy.right - arg);
                } else if copy.v >= x {
                    copy.v = copy.v.checked_add(lift)?;
                }
            }
        } else {
            out.push(Node {
                k,
                v: node.v - u64::from(node.v > x),
                right: 0,
            });
        }
        if let Some((parent, d)) = pending.pop() {
            out[parent].right = out.len();
            depth = d;
        }
    }
    out[index].k = out[index].k.checked_add(app.k)?;
    let next = out.len();
    for i in crossing {
        out[i].right = next + (tree[i].right - end);
    }
    out.extend_from_slice(&tree[end..]);
    if next != end {
        for n in &mut out[next..] {
            if n.v == APP {
                n.right = next + (n.right - end);
            }
        }
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn var(k: u64, v: u64) -> Node {
        Node::var(k, v)
    }

    fn app(k: u64, right: usize) -> Node {
        Node::app(k, right)
    }

    #[test]
    fn two_edges_same_target() {
        let i = var(1, 0);
        let t = [app(0, 2), i, app(0, 4), i, i];
        let mut out = Vec::new();
        let paths = positions(&t);
        assert_eq!(paths, [("".to_owned(), 0), ("1".to_owned(), 2)]);
        assert_eq!(first_redex(&t), Some(0));
        for (path, idx) in paths {
            assert_eq!(find(&t, &path), Some(idx));
            contract(&t, 0, idx, &mut out).unwrap();
            assert_eq!(out, [app(0, 2), i, i]);
        }
        assert_eq!(find(&t, "0"), None);
        assert_eq!(find(&t, "10"), None);
        assert_eq!(find(&t, "x"), None);
        assert_eq!(contract(&t, 0, 1, &mut out), None);
    }

    #[test]
    fn duplicate_under_binders_and_relocate_sibling() {
        let t = [
            app(1, 8),
            app(0, 5),
            app(1, 4),
            var(0, 1),
            var(1, 1),
            app(1, 7),
            var(0, 0),
            var(0, 1),
            app(0, 10),
            var(0, 0),
            var(0, 0),
        ];
        let mut out = Vec::new();
        contract(&t, 0, 1, &mut out).unwrap();
        assert_eq!(
            out,
            [
                app(1, 8),
                app(0, 5),
                app(1, 4),
                var(0, 0),
                var(0, 1),
                app(2, 7),
                var(0, 0),
                var(0, 2),
                app(0, 10),
                var(0, 0),
                var(0, 0),
            ]
        );
        assert_eq!(contract(&t, 0, 5, &mut out), None);
    }

    #[test]
    fn delete_in_left_child_and_repair_jumps() {
        let i = var(1, 0);
        let t = [app(0, 4), app(0, 3), var(2, 1), i, app(0, 6), i, i];
        let mut out = Vec::new();
        contract(&t, 0, 1, &mut out).unwrap();
        assert_eq!(out, [app(0, 2), i, app(0, 4), i, i]);
    }

    #[test]
    fn overflow_and_binder_merge() {
        let mut out = Vec::new();
        let t = [app(0, 2), var(2, 0), var(u64::MAX, 0)];
        assert_eq!(contract(&t, 0, 0, &mut out), None);
        let t = [app(7, 2), var(2, 10), var(9, 10)];
        contract(&t, 3, 0, &mut out).unwrap();
        assert_eq!(out, [var(17, 11)]);
    }
}
