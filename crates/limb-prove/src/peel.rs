//! Dead outer lambda peeling and required-position closed-subterm extraction (`BW`).
//!
//! Operates directly on compressed preorder [`limb_codec::Node`] slices (0-based De Bruijn levels)
//! in pure Rust, zero floats, `wasm32-unknown-unknown` clean.

use crate::cert::unitary_path;
use limb_codec::{edges, Node, APP};
use std::collections::HashSet;

/// Count how many leading outer λ-abstractions in `tree` are unused (dead) throughout the term.
///
/// Runs in O(n) time: because `Node::v` stores 0-based De Bruijn levels (`0` = outermost binder),
/// the first `p` outer lambdas are dead iff every variable leaf satisfies `v >= p`.
pub fn dead_outer_lams(tree: &[Node]) -> usize {
    let Some(root) = tree.first() else {
        return 0;
    };
    if root.k == 0 {
        return 0;
    }
    let min_level = tree
        .iter()
        .filter(|n| n.v != APP)
        .map(|n| n.v)
        .min()
        .unwrap_or(root.k);
    usize::try_from(root.k.min(min_level)).unwrap_or(usize::MAX)
}

/// Peel `p` leading dead outer λ-abstractions from `tree`, shifting all variable levels down by `p`.
///
/// Clamps `p` to [`dead_outer_lams(tree)`] so the returned term is always closed and well-scoped.
pub fn peel_dead_lams(tree: &[Node], p: usize) -> Vec<Node> {
    let actual = p.min(dead_outer_lams(tree)) as u64;
    let mut out = tree.to_vec();
    if actual == 0 || out.is_empty() {
        return out;
    }
    out[0].k -= actual;
    for node in &mut out {
        if node.v != APP {
            node.v -= actual;
        }
    }
    out
}

/// Wrapper certificate (`BW`) lifting any inner BLC certificate of a required closed subterm
/// reached via `pre_paths` leftmost-outermost β-steps followed by required-position path `req_path`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReqWrapCert {
    pub pre_paths: Vec<String>,
    pub req_path: String,
}

impl ReqWrapCert {
    /// Format a `BW <orig_blc> <pre_paths|-> <req_path> | <inner_line>` wrapper certificate.
    pub fn format_blc(&self, orig_blc: &str, inner_line: &str) -> String {
        let pre = if self.pre_paths.is_empty() {
            "-".to_owned()
        } else {
            self.pre_paths.join(",")
        };
        format!("BW {orig_blc} {pre} {} | {inner_line}", self.req_path)
    }
}

/// Compute the exclusive end index of the preorder subtree rooted at `idx`.
fn subtree_end(tree: &[Node], idx: usize) -> Option<usize> {
    let mut last = idx;
    while tree.get(last)?.v == APP {
        let right = tree[last].right;
        if right <= last || right >= tree.len() {
            return None;
        }
        last = right;
    }
    Some(last + 1)
}

/// Return true if the subtree at `idx` is neutral (`var` or left-spine `app` ending in a `var`,
/// with zero leading lambdas on the head spine).
fn is_neutral(tree: &[Node], mut idx: usize) -> bool {
    loop {
        let Some(&node) = tree.get(idx) else {
            return false;
        };
        if node.k != 0 {
            return false;
        }
        if node.v != APP {
            return true;
        }
        idx += 1;
    }
}

/// Extract the subtree at `idx` after peeling `peel_k` of its own leading lambdas,
/// returning `Some(sub_tree)` iff the resulting subterm is strictly closed under `enclosing_depth`.
fn extract_closed(
    tree: &[Node],
    idx: usize,
    peel_k: u64,
    enclosing_depth: u64,
) -> Option<Vec<Node>> {
    let end = subtree_end(tree, idx)?;
    let slice = &tree[idx..end];
    let first = *slice.first()?;
    if peel_k > first.k {
        return None;
    }
    let cutoff = enclosing_depth.checked_add(peel_k)?;
    if slice.iter().any(|n| n.v != APP && n.v < cutoff) {
        return None;
    }
    let mut out = Vec::with_capacity(slice.len());
    for (off, &node) in slice.iter().enumerate() {
        let k = if off == 0 { node.k - peel_k } else { node.k };
        if node.v == APP {
            out.push(Node::app(k, node.right - idx));
        } else {
            out.push(Node::var(k, node.v - cutoff));
        }
    }
    Some(out)
}

/// Collect required closed subterms of `cur` along `lam` and neutral left-spine descent.
fn collect_required(
    cur: &[Node],
    pre_paths: &[String],
    seen: &mut HashSet<Vec<Node>>,
    out: &mut Vec<(Vec<String>, String, Vec<Node>)>,
) {
    // Iterative DFS over required positions: `(node_idx, enclosing_depth, unitary_path)`.
    let mut stack: Vec<(usize, u64, String)> = vec![(0, 0, String::from("r"))];
    while let Some((idx, depth, path)) = stack.pop() {
        let Some(&node) = cur.get(idx) else {
            continue;
        };
        // 1. Whole subtree at `idx` (when proper subterm or after >=1 beta step).
        if !(pre_paths.is_empty() && path == "r") {
            if let Some(sub) = extract_closed(cur, idx, 0, depth) {
                if seen.insert(sub.clone()) {
                    out.push((pre_paths.to_vec(), path.clone(), sub));
                }
            }
        }
        // 2. Peeling `1..=node.k` dead lambdas at `idx` (if `node.k` is manageable).
        if node.k > 0 {
            if let Some(end) = subtree_end(cur, idx) {
                let min_v = cur[idx..end]
                    .iter()
                    .filter(|n| n.v != APP)
                    .map(|n| n.v)
                    .min()
                    .unwrap_or(depth.saturating_add(node.k));
                let dead = min_v.saturating_sub(depth).min(node.k);
                if dead > 0 && dead <= 1024 {
                    if let Some(sub) = extract_closed(cur, idx, dead, depth) {
                        if seen.insert(sub.clone()) {
                            let mut p = path.clone();
                            p.extend(std::iter::repeat_n('0', dead as usize));
                            out.push((pre_paths.to_vec(), p, sub));
                        }
                    }
                }
            }
        }
        // 3. Descend into neutral application children after passing all `node.k` lambdas.
        if node.v == APP && node.k <= 1024 && is_neutral(cur, idx + 1) {
            let Some(child_depth) = depth.checked_add(node.k) else {
                continue;
            };
            let mut base = path;
            base.extend(std::iter::repeat_n('0', node.k as usize));
            let mut right_path = base.clone();
            right_path.push('1');
            base.push('0');
            stack.push((node.right, child_depth, right_path));
            stack.push((idx + 1, child_depth, base));
        }
    }
}

/// Find required closed subterms reachable from `tree` along `0..=max_steps` leftmost-outermost
/// β-contractions (capped at `2` steps by convention when called with `max_steps = 2`) followed by
/// `lam` and neutral left-spine descent.
///
/// Returns deduplicated `(pre_paths, req_path, sub_tree)` tuples suitable for constructing a
/// [`ReqWrapCert`] (`BW` wrapper).
pub fn find_required_closed_subterms(
    tree: &[Node],
    max_steps: usize,
) -> Vec<(Vec<String>, String, Vec<Node>)> {
    const MAX_STEP_NODES: usize = 2048;
    if tree.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut seen: HashSet<Vec<Node>> = HashSet::new();
    seen.insert(tree.to_vec());

    let mut cur = tree.to_vec();
    let mut next = Vec::new();
    let mut pre_paths = Vec::new();
    collect_required(&cur, &pre_paths, &mut seen, &mut out);

    for _ in 0..max_steps {
        let Some(pos) = edges::first_redex(&cur) else {
            break;
        };
        let Some(step_path) = unitary_path(&cur, pos) else {
            break;
        };
        if edges::contract(&cur, 0, pos, &mut next).is_none() || next.len() > MAX_STEP_NODES {
            break;
        }
        pre_paths.push(step_path);
        std::mem::swap(&mut cur, &mut next);
        collect_required(&cur, &pre_paths, &mut seen, &mut out);
    }
    out
}
