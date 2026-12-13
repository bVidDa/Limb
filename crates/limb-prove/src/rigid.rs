//! Auxiliary beta-reduction finder locating destinations whose only redexes are `Ω`.
//!
//! Route lengths are not transferred to normal-order step counters.

use limb_codec::{edges, lid, Node, Rank, APP};
use smallvec::SmallVec;

#[derive(Debug, PartialEq, Eq, Clone)]
pub struct Destination {
    pub rank: Rank,
    pub route: String,
    pub redexes: usize,
}

enum Scan {
    End(usize),
    Contract(usize, u64),
}

fn is_delta(tree: &[Node], i: usize, depth: u64) -> bool {
    let n = tree[i];
    n.v == APP
        && n.k == 1
        && n.right == i + 2
        && tree[i + 1..=i + 2].iter().all(|v| v.k == 0 && v.v == depth)
}

fn scan(tree: &[Node]) -> Option<Scan> {
    let mut depth = 0u64;
    let mut stack = SmallVec::<[u64; 16]>::new();
    let mut count = 0;
    for (i, n) in tree.iter().enumerate() {
        depth = depth.checked_add(n.k)?;
        if n.v == APP {
            if tree[i + 1].k != 0 {
                if !is_delta(tree, i + 1, depth) || !is_delta(tree, n.right, depth) {
                    return Some(Scan::Contract(i, depth));
                }
                count += 1;
            }
            stack.push(depth);
        } else if let Some(d) = stack.pop() {
            depth = d;
        }
    }
    Some(Scan::End(count))
}

fn fits(tree: &[Node], pos: usize, level: u64, limit: usize) -> bool {
    let start = tree[pos].right;
    let mut last = start;
    while tree[last].v == APP {
        last = tree[last].right;
    }
    let size = last + 1 - start;
    let uses = tree[pos + 1..start].iter().filter(|v| v.v == level).count();
    let fixed = tree.len() - 1 - size - uses;
    uses <= (limit - fixed) / size
}

/// Find a short beta-reduction route from closed rank `n` to a destination whose
/// only remaining redexes are `Ω`. Returns `None` on normal forms, budget exhaustion,
/// or depth overflow.
pub fn rigid_destination(n: &Rank, max_steps: usize, max_nodes: usize) -> Option<Destination> {
    let mut tree = Vec::new();
    let mut output = Vec::new();
    n.decode(0, &mut tree)?;
    if tree.len() > max_nodes {
        return None;
    }
    let mut route = String::new();
    for step in 0..=max_steps {
        match scan(&tree)? {
            Scan::End(0) => return None,
            Scan::End(redexes) => {
                let rank = if step == 0 {
                    route.push('-');
                    n.clone()
                } else {
                    lid::encode(&tree, 0)?
                };
                return Some(Destination {
                    rank,
                    route,
                    redexes,
                });
            }
            Scan::Contract(pos, level) => {
                if step == max_steps || !fits(&tree, pos, level, max_nodes) {
                    return None;
                }
                if step > 0 {
                    route.push(',');
                }
                if pos == 0 {
                    route.push('r');
                }
                let mut i = 0;
                while i < pos {
                    let j = tree[i].right;
                    if pos < j {
                        route.push('0');
                        i += 1;
                    } else {
                        route.push('1');
                        i = j;
                    }
                }
                edges::contract(&tree, 0, pos, &mut output)?;
                std::mem::swap(&mut tree, &mut output);
            }
        }
    }
    None
}

/// Same as [`rigid_destination`], additionally returning the Lean-compatible unitary
/// β-reduction paths (`r<0/1...>`) where each unary λ consumes a `'0'` edge.
pub fn rigid_unitary_paths(
    n: &Rank,
    max_steps: usize,
    max_nodes: usize,
) -> Option<(Rank, Vec<String>, usize)> {
    let mut tree = Vec::new();
    let mut output = Vec::new();
    n.decode(0, &mut tree)?;
    if tree.len() > max_nodes {
        return None;
    }
    let mut paths = Vec::new();
    for step in 0..=max_steps {
        match scan(&tree)? {
            Scan::End(0) => return None,
            Scan::End(redexes) => {
                let rank = if step == 0 {
                    n.clone()
                } else {
                    lid::encode(&tree, 0)?
                };
                return Some((rank, paths, redexes));
            }
            Scan::Contract(pos, level) => {
                if step == max_steps || !fits(&tree, pos, level, max_nodes) {
                    return None;
                }
                paths.push(crate::cert::unitary_path(&tree, pos)?);
                edges::contract(&tree, 0, pos, &mut output)?;
                std::mem::swap(&mut tree, &mut output);
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::meet;
    use limb_eval::Engine;

    #[test]
    fn replay_and_exhaust() {
        let mut e = Engine::default();
        let mut tree = Vec::new();
        for n in 0..20_000 {
            let origin = Rank::Small(n);
            let d = rigid_destination(&origin, 6, 64);
            let mut x = origin;
            for k in 0..=6 {
                let edges = e.successors(&x, 0).unwrap();
                if let Some((_, y)) = edges.iter().find(|(_, y)| *y != x) {
                    if k == 6 {
                        assert!(d.is_none());
                        break;
                    }
                    x = y.clone();
                    x.decode(0, &mut tree).unwrap();
                    if tree.len() > 64 {
                        assert!(d.is_none());
                        break;
                    }
                } else {
                    if edges.is_empty() {
                        assert!(d.is_none());
                    } else {
                        let d = d.as_ref().unwrap();
                        assert_eq!(d.rank, x);
                        assert_eq!(d.redexes, edges.len());
                        assert_eq!(meet::follow(&mut e, n, &d.route), Some(x));
                    }
                    break;
                }
            }
        }
    }
}
