//! Strong normal-order closure machine directly over preorder `Node` slices.
//!
//! Avoids copying subtrees on variable substitution and automatically escalates
//! capture-heavy reductions to [`Need`] while preserving exact logical step counts.

use crate::{need::Need, Limits, Node, Status, APP};

const PROBE_STEPS: u64 = 768;

pub(crate) enum Attempt {
    Done((Status, u64)),
    Retry(Status),
}

pub(crate) fn probe_limit(steps: u64) -> u64 {
    if steps >= 4096 {
        PROBE_STEPS
    } else {
        steps
    }
}

#[derive(Clone, Copy)]
struct Closure {
    node: usize,
    env: usize,
}

// `[start, split)` holds captured arguments (stored reversed for bulk slicing);
// `[split, depth)` holds output binders.
struct Scope {
    parent: usize,
    start: u64,
    split: u64,
    depth: u64,
    output: u64,
    end: usize,
}

struct Branch {
    argument: Closure,
    parent: usize,
    depth: u64,
}

/// Reusable thread-local closure machine workspace.
#[derive(Default)]
pub struct Machine {
    args: Vec<Closure>,
    scopes: Vec<Scope>,
    captured: Vec<Closure>,
    branches: Vec<Branch>,
    need: Option<Box<Need>>,
}

#[inline]
pub(crate) fn delta(tree: &[Node], index: usize, depth: u64) -> bool {
    let node = tree[index];
    if node.k != 1 || node.v != APP || node.right != index + 2 || node.right >= tree.len() {
        return false;
    }
    let a = tree[index + 1];
    let b = tree[index + 2];
    a.k == 0 && b.k == 0 && a.v == depth && b.v == depth
}

impl Machine {
    #[inline]
    fn locate(&self, mut env: usize, level: u64) -> &Scope {
        while level < self.scopes[env].start {
            env = self.scopes[env].parent;
        }
        &self.scopes[env]
    }

    #[inline]
    fn binding(&self, scope: &Scope, level: u64) -> Closure {
        self.captured[scope.end - 1 - (level - scope.start) as usize]
    }

    /// Normalize a valid preorder `Node` slice with automatic `Need` escalation.
    /// `out` is valid only on `Status::Normal`. Returns `None` on `u64` depth overflow.
    pub fn run(
        &mut self,
        tree: &[Node],
        context: u64,
        max_steps: u64,
        max_nodes: u64,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        let limits = Limits {
            context,
            steps: max_steps,
            nodes: max_nodes,
        };
        match self.attempt::<true, false>(tree, limits, out)? {
            Attempt::Done(result) => Some(result),
            Attempt::Retry(_) => self.unshared(tree, context, max_steps, max_nodes, out),
        }
    }

    /// Normalize a valid preorder `Node` slice and compute its exact normal-form BLC bit-length
    /// inline with zero `Vec<Node>` allocation. Returns `Some((status, steps, blc_bits))`
    /// where `blc_bits` is exact on `Status::Normal` (and `0` otherwise), or `None` on overflow.
    pub fn run_blc_width(
        &mut self,
        tree: &[Node],
        context: u64,
        max_steps: u64,
        max_nodes: u64,
    ) -> Option<(Status, u64, u64)> {
        let mut dummy = Vec::new();
        let probe = probe_limit(max_steps);
        let first = if probe < max_steps && tree.len() >= 128 {
            8
        } else {
            probe
        };
        let (status, steps, width) = self.evaluate_until_width::<false, true>(
            tree, context, first, probe, max_nodes, &mut dummy,
        )?;
        if status == Status::Steps && probe < max_steps {
            let limits = Limits {
                context,
                steps: max_steps,
                nodes: max_nodes,
            };
            if let Some((st, s)) = self.by_need(tree, limits, &mut dummy) {
                let w = if st == Status::Normal {
                    blc_width_nodes(&dummy, context)?
                } else {
                    0
                };
                return Some((st, s, w));
            }
            return self.evaluate_until_width::<false, true>(
                tree, context, max_steps, max_steps, max_nodes, &mut dummy,
            );
        }
        Some((status, steps, width))
    }

    #[inline]
    pub(crate) fn attempt<const OUTPUT: bool, const DAG: bool>(
        &mut self,
        tree: &[Node],
        limits: Limits,
        out: &mut Vec<Node>,
    ) -> Option<Attempt> {
        let nodes = if DAG && limits.nodes >= 16_384 {
            4096
        } else {
            limits.nodes
        };
        let result =
            self.evaluate_probe::<OUTPUT>(tree, limits.context, limits.steps, nodes, out)?;
        if result.0 == Status::Steps && probe_limit(limits.steps) < limits.steps {
            if !DAG || tree.len() >= 128 {
                if let Some(answer) = self.by_need(tree, limits, out) {
                    return Some(Attempt::Done(answer));
                }
            }
            return Some(Attempt::Retry(Status::Steps));
        }
        if result.0 == Status::Nodes && nodes < limits.nodes {
            return Some(Attempt::Retry(Status::Nodes));
        }
        Some(Attempt::Done(result))
    }

    /// Unshared control path (no call-by-need updates).
    pub fn unshared(
        &mut self,
        tree: &[Node],
        context: u64,
        max_steps: u64,
        max_nodes: u64,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        self.evaluate::<true>(tree, context, max_steps, max_nodes, out)
    }

    pub(crate) fn by_need(
        &mut self,
        tree: &[Node],
        limits: Limits,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        let need = self.need.get_or_insert_with(Box::default);
        let work = limits.steps.saturating_mul(8).clamp(65_536, 4_000_000);
        let result = need.limited(tree, limits, work, out);
        if need.large() {
            self.need = None;
        }
        result
    }

    pub(crate) fn evaluate<const OUTPUT: bool>(
        &mut self,
        tree: &[Node],
        context: u64,
        max_steps: u64,
        max_nodes: u64,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        self.evaluate_until::<OUTPUT>(tree, context, max_steps, max_steps, max_nodes, out)
    }

    pub(crate) fn evaluate_probe<const OUTPUT: bool>(
        &mut self,
        tree: &[Node],
        context: u64,
        max_steps: u64,
        max_nodes: u64,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        let probe = probe_limit(max_steps);
        let first = if probe < max_steps && tree.len() >= 128 {
            8
        } else {
            probe
        };
        self.evaluate_until::<OUTPUT>(tree, context, first, probe, max_nodes, out)
    }

    fn evaluate_until<const OUTPUT: bool>(
        &mut self,
        tree: &[Node],
        context: u64,
        cut: u64,
        max_steps: u64,
        max_nodes: u64,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        let (status, steps, _) = self
            .evaluate_until_width::<OUTPUT, false>(tree, context, cut, max_steps, max_nodes, out)?;
        Some((status, steps))
    }

    fn evaluate_until_width<const OUTPUT: bool, const WIDTH: bool>(
        &mut self,
        tree: &[Node],
        context: u64,
        mut cut: u64,
        max_steps: u64,
        max_nodes: u64,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64, u64)> {
        if OUTPUT {
            out.clear();
        }
        self.args.clear();
        self.branches.clear();
        self.scopes.clear();
        self.captured.clear();
        self.scopes.push(Scope {
            parent: 0,
            start: 0,
            split: 0,
            depth: context,
            output: 0,
            end: 0,
        });
        let mut current = Closure { node: 0, env: 0 };
        let mut depth = context;
        let mut pending = 0;
        let mut steps = 0;
        let mut written = 0;
        let mut width = 0u64;
        loop {
            let node = *tree.get(current.node)?;
            let mut value = node.v;
            let mut neutral = false;
            if node.k != 0 {
                let start = self.scopes[current.env].depth;
                let inner = start.checked_add(node.k)?;
                let count = self.args.len();
                let used = node.k.min(count as u64);
                let keep = count - used as usize;
                if used > cut - steps {
                    if cut == max_steps || !self.captured.is_empty() {
                        return Some((Status::Steps, cut, 0));
                    }
                    cut = max_steps;
                    if used > cut - steps {
                        return Some((Status::Steps, cut, 0));
                    }
                }
                steps += used;
                let split = start + used;
                let output = depth;
                depth = depth.checked_add(node.k - used)?;
                pending += node.k - used;
                if node.v != APP {
                    if value >= inner {
                        return None;
                    }
                    if value >= start {
                        if value < split {
                            current = self.args[count - 1 - (value - start) as usize];
                            self.args.truncate(keep);
                            continue;
                        }
                        value = output + (value - split);
                        neutral = true;
                    }
                    self.args.truncate(keep);
                } else {
                    if used != 0 {
                        if delta(tree, current.node, start) {
                            let arg = self.args[count - 1];
                            if delta(tree, arg.node, self.scopes[arg.env].depth) {
                                return Some((Status::Cycle, steps, 0));
                            }
                        }
                        self.captured.extend_from_slice(&self.args[keep..]);
                        self.args.truncate(keep);
                    }
                    let parent = current.env;
                    current.env = self.scopes.len();
                    self.scopes.push(Scope {
                        parent,
                        start,
                        split,
                        depth: inner,
                        output,
                        end: self.captured.len(),
                    });
                }
            }

            if node.v == APP {
                if node.right <= current.node + 1 {
                    return None;
                }
                let argument = tree.get(node.right)?;
                let mut closure = Closure {
                    node: node.right,
                    env: current.env,
                };
                // Alias compression x -> y when pushing also catches indirect Ω redexes.
                if argument.k == 0 && argument.v != APP && current.env != 0 {
                    let scope = self.locate(current.env, argument.v);
                    if argument.v < scope.split {
                        closure = self.binding(scope, argument.v);
                    }
                }
                self.args.push(closure);
                current.node += 1;
                continue;
            }
            if !neutral {
                let scope = self.locate(current.env, value);
                if value < scope.split {
                    current = self.binding(scope, value);
                    continue;
                }
                if value >= scope.depth {
                    return None;
                }
                value = scope.output + (value - scope.split);
            }

            let used = if OUTPUT { out.len() as u64 } else { written };
            if self.args.len() as u64 >= max_nodes - used {
                return Some((Status::Nodes, steps, 0));
            }
            if !OUTPUT {
                written += self.args.len() as u64 + 1;
            }
            if WIDTH {
                let add = pending
                    .checked_mul(2)?
                    .checked_add((self.args.len() as u64).checked_mul(2)?)?
                    .checked_add(depth.checked_sub(value)?.checked_add(1)?)?;
                width = width.checked_add(add)?;
            }
            for argument in self.args.drain(..) {
                self.branches.push(Branch {
                    argument,
                    parent: if OUTPUT { out.len() } else { 0 },
                    depth,
                });
                if OUTPUT {
                    out.push(Node {
                        k: pending,
                        v: APP,
                        right: 0,
                    });
                    pending = 0;
                }
            }
            if OUTPUT {
                out.push(Node {
                    k: pending,
                    v: value,
                    right: 0,
                });
            }
            let Some(branch) = self.branches.pop() else {
                return Some((Status::Normal, steps, width));
            };
            if OUTPUT {
                out[branch.parent].right = out.len();
            }
            current = branch.argument;
            depth = branch.depth;
            pending = 0;
        }
    }
}

fn blc_width_nodes(tree: &[Node], context: u64) -> Option<u64> {
    let mut pending = Vec::new();
    let mut depth = context;
    let mut total = 0u64;
    for &node in tree {
        depth = depth.checked_add(node.k)?;
        total = total.checked_add(node.k.checked_mul(2)?)?;
        if node.v == APP {
            total = total.checked_add(2)?;
            pending.push(depth);
        } else {
            total = total.checked_add(depth.checked_sub(node.v)?.checked_add(1)?)?;
            if let Some(d) = pending.pop() {
                depth = d;
            }
        }
    }
    Some(total)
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
    fn capture_and_merged_binders() {
        let input = [app(0, 2), var(2, 1), app(1, 4), var(0, 0), var(0, 1)];
        let mut m = Machine::default();
        let mut out = vec![];
        assert_eq!(m.run(&input, 1, 1, 3, &mut out), Some((Status::Normal, 1)));
        assert_eq!(out, [app(2, 2), var(0, 0), var(0, 2)]);
        assert_eq!(m.run(&input, 1, 0, 3, &mut out), Some((Status::Steps, 0)));
        assert_eq!(m.run(&input, 1, 1, 2, &mut out), Some((Status::Nodes, 1)));
        assert_eq!(m.run(&[var(u64::MAX, 0)], 1, 1, 1, &mut out), None);
        assert_eq!(
            m.run(&[var(u64::MAX, 0)], 0, 0, 1, &mut out),
            Some((Status::Normal, 0))
        );
    }

    #[test]
    fn omega_is_detected_only_when_demanded() {
        let t = [
            app(0, 4),
            app(1, 3),
            var(0, 0),
            var(0, 0),
            app(1, 6),
            var(0, 0),
            var(0, 0),
        ];
        let mut m = Machine::default();
        let mut out = vec![];
        assert_eq!(m.run(&t, 0, 3, 10, &mut out), Some((Status::Cycle, 1)));
        let mut discard = vec![app(0, 2), var(2, 1)];
        discard.extend(t.map(|mut node| {
            if node.v == APP {
                node.right += 2;
            }
            node
        }));
        assert_eq!(
            m.run(&discard, 0, 1, 1, &mut out),
            Some((Status::Normal, 1))
        );
        assert_eq!(out, [var(1, 0)]);
    }

    #[test]
    fn large_probe_preserves_limits() {
        let mut machine = Machine::default();
        let mut expected = Vec::new();
        let mut out = Vec::new();
        for n in [7, 8, 9, 127, 4095, 4096, 4097] {
            let mut input: Vec<_> = (0..n)
                .flat_map(|i| [app(0, 2 * i + 2), var(1, 0)])
                .collect();
            input.extend((0..64).map(|i| app(u64::from(i == 0), 2 * n + 128 - i)));
            input.resize(2 * n + 129, var(0, 0));
            let expected_cut = if n > 768 {
                (Status::Steps, 768)
            } else {
                (Status::Normal, n as u64)
            };
            assert_eq!(
                machine.evaluate_probe::<true>(&input, 0, 4096, 129, &mut out),
                Some(expected_cut)
            );
            for steps in [8, 4095, 4096] {
                for nodes in [0, 128, 129] {
                    let control = machine
                        .unshared(&input, 0, steps, nodes, &mut expected)
                        .unwrap();
                    assert_eq!(
                        machine.run(&input, 0, steps, nodes, &mut out),
                        Some(control)
                    );
                    if control.0 == Status::Normal {
                        assert_eq!(out, expected);
                    }
                }
            }
        }
    }

    #[test]
    fn short_probe_requires_captures() {
        let mut machine = Machine::default();
        let mut out = Vec::new();
        let mut input = Vec::new();
        for n in 1..=32 {
            let i = input.len();
            input.extend([
                app(0, i + 4),
                app(1, i + 3),
                var(0, 0),
                var(0, 0),
                var(1, 0),
            ]);
            if n >= 31 {
                let cut = if n == 31 { 768 } else { 8 };
                assert_eq!(
                    machine.evaluate_probe::<true>(&input, 0, 4096, 1, &mut out),
                    Some((Status::Steps, cut))
                );
                assert_eq!(
                    machine.evaluate_probe::<false>(&input, 0, 4096, 1, &mut out),
                    Some((Status::Steps, cut))
                );
                assert_eq!(
                    machine.evaluate_probe::<true>(&input, 0, 4095, 1, &mut out),
                    Some((Status::Steps, 4095))
                );
                let cost = (2u64 << n) - 2;
                assert_eq!(
                    machine.run(&input, 0, cost - 1, 1, &mut out),
                    Some((Status::Steps, cost - 1))
                );
                assert_eq!(
                    machine.run(&input, 0, cost, 1, &mut out),
                    Some((Status::Normal, cost))
                );
                assert_eq!(out, [var(1, 0)]);
            }
            input.pop();
        }
    }

    #[test]
    fn deep_left_spine_and_argument_order() {
        let count = 10_000;
        let mut tree: Vec<_> = (0..count).map(|i| app(0, 2 * count - i)).collect();
        tree.resize(2 * count + 1, var(1, 0));
        let mut out = vec![];
        assert_eq!(
            Machine::default().run(&tree, 0, count as u64, 1, &mut out),
            Some((Status::Normal, count as u64))
        );
        assert_eq!(out, [var(1, 0)]);

        let t = [
            app(3, 6),
            app(0, 3),
            var(0, 0),
            app(0, 5),
            var(1, 3),
            var(0, 1),
            var(0, 2),
        ];
        assert_eq!(
            Machine::default().run(&t, 0, 1, 5, &mut out),
            Some((Status::Normal, 1))
        );
        assert_eq!(out, [app(3, 4), app(0, 3), var(0, 0), var(0, 1), var(0, 2)]);
    }

    #[test]
    fn run_blc_width_matches_unfolded_blc_exact() {
        let mut m = Machine::default();
        let mut tree = Vec::new();
        let mut out = Vec::new();
        for lid in 0..2048u64 {
            limb_codec::lid::decode(lid, 0, &mut tree).unwrap();
            for &(steps, nodes) in &[(128, 512), (4096, 8192)] {
                let (st_r, s_r) = m.run(&tree, 0, steps, nodes, &mut out).unwrap();
                let (st_w, s_w, w) = m.run_blc_width(&tree, 0, steps, nodes).unwrap();
                assert_eq!(
                    (st_w, s_w),
                    (st_r, s_r),
                    "status/steps mismatch at LID {lid}"
                );
                if st_r == Status::Normal {
                    let expected = limb_codec::blc::format_blc(&out).unwrap().len() as u64;
                    assert_eq!(w, expected, "BLC width mismatch at LID {lid}");
                }
            }
        }
    }
}
