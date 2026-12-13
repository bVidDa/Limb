//! Call-by-need strong normal-order evaluator with exact logical beta step accounting.
//!
//! Shares weak head normal forms of thunks without ever sharing readback under λ.
//! Cache hits save physical work while charging the exact logical normal-order beta cost.

use crate::{machine::delta, Limits, Node, Status, APP};

const NIL: u32 = u32::MAX;

#[derive(Clone, Copy)]
enum Item {
    Code(u32, u32, u32),
    Neutral(u32, u32),
}
use Item::*;

#[derive(Clone, Copy)]
struct Scope {
    parent: u32,
    end: u32,
    slot: u32, // NIL for output binder runs
    base: u32,
}

enum Frame {
    Apply(u32),
    Update(u32),
}

#[derive(Default)]
pub struct Need {
    slots: Vec<Item>,
    costs: Vec<u64>,
    scopes: Vec<Scope>,
    frames: Vec<Frame>,
    spine: Vec<(u32, u32)>,
    branches: Vec<(u32, usize, u32)>,
}

impl Need {
    pub(crate) fn large(&self) -> bool {
        self.slots.capacity() > 262_144
            || self.scopes.capacity() > 262_144
            || self.spine.capacity() > 262_144
            || self.branches.capacity() > 262_144
            || self.frames.capacity() > 262_144
    }

    /// Physical-work bounded variant for closed terms (no logical step limit).
    pub fn run(
        &mut self,
        tree: &[Node],
        max_work: u64,
        max_nodes: u64,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        self.evaluate::<false>(
            tree,
            Limits {
                context: 0,
                steps: u64::MAX,
                nodes: max_nodes,
            },
            max_work,
            out,
        )
    }

    /// Exact `Machine::run` semantics with call-by-need head sharing.
    /// `None` asks the caller to fall back to another strategy.
    pub fn limited(
        &mut self,
        tree: &[Node],
        limits: Limits,
        max_work: u64,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        self.evaluate::<true>(tree, limits, max_work, out)
    }

    #[inline]
    fn force<const LOGICAL: bool>(&mut self, slot: u32, steps: &mut u64, max: u64) -> Option<Item> {
        let item = self.slots[slot as usize];
        if matches!(item, Code(_, _, 0)) {
            if LOGICAL {
                self.costs[slot as usize] = *steps;
            }
            self.frames.push(Frame::Update(slot));
        } else if LOGICAL {
            let cost = self.costs[slot as usize];
            if cost > max - *steps {
                return None;
            }
            *steps += cost;
        }
        Some(item)
    }

    fn evaluate<const LOGICAL: bool>(
        &mut self,
        tree: &[Node],
        limits: Limits,
        max_work: u64,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        self.slots.clear();
        self.costs.clear();
        self.scopes.clear();
        self.frames.clear();
        self.spine.clear();
        self.branches.clear();
        out.clear();
        if tree.len() >= NIL as usize {
            return None;
        }
        let context = u32::try_from(limits.context).ok()?;
        self.scopes.push(Scope {
            parent: 0,
            end: context,
            slot: NIL,
            base: 0,
        });
        let mut item = Code(0, 0, tree.first()?.k.try_into().ok()?);
        let mut depth = context;
        let mut pending = 0u64;
        let mut work = 0;
        let mut steps = 0;
        let count = |work, steps| if LOGICAL { steps } else { work };
        let exhausted = || {
            if LOGICAL || max_work >= u64::from(NIL) {
                None
            } else {
                Some((Status::Steps, max_work))
            }
        };
        let stopped = Some((Status::Steps, limits.steps));
        let max_nodes = limits.nodes;
        let limit = max_work.min(u64::from(NIL) - 1);
        while work < limit {
            work += 1;
            if let Code(i, env, 0) = item {
                let n = tree[i as usize];
                if n.v == APP {
                    let a = tree[n.right];
                    let mut slot = NIL;
                    if LOGICAL && a.k == 0 && a.v != APP && a.v >= limits.context {
                        let mut scope = self.scopes[env as usize];
                        loop {
                            let parent = self.scopes[scope.parent as usize];
                            if a.v >= u64::from(parent.end) {
                                slot = scope.slot;
                                break;
                            }
                            if work == limit {
                                return exhausted();
                            }
                            work += 1;
                            scope = parent;
                        }
                    }
                    if slot == NIL {
                        slot = self.slots.len() as u32;
                        self.slots
                            .push(Code(n.right as u32, env, a.k.try_into().ok()?));
                        if LOGICAL {
                            self.costs.push(0);
                        }
                    }
                    self.frames.push(Frame::Apply(slot));
                    item = Code(i + 1, env, tree[i as usize + 1].k.try_into().ok()?);
                    continue;
                }
                let v = u32::try_from(n.v).ok()?;
                if v < context {
                    item = Neutral(v, NIL);
                    continue;
                }
                let mut scope = self.scopes[env as usize];
                if v >= scope.end {
                    return None;
                }
                loop {
                    let parent = self.scopes[scope.parent as usize];
                    if v >= parent.end {
                        if scope.slot == NIL {
                            item = Neutral(scope.base.checked_add(v - parent.end)?, NIL);
                        } else {
                            let Some(value) =
                                self.force::<LOGICAL>(scope.slot, &mut steps, limits.steps)
                            else {
                                return stopped;
                            };
                            item = value;
                        }
                        break;
                    }
                    if work == limit {
                        return exhausted();
                    }
                    work += 1;
                    scope = parent;
                }
                continue;
            }
            match self.frames.pop() {
                Some(Frame::Update(slot)) => {
                    self.slots[slot as usize] = item;
                    if LOGICAL {
                        self.costs[slot as usize] = steps - self.costs[slot as usize];
                    }
                }
                Some(Frame::Apply(slot)) => match item {
                    Code(i, env, remaining) => {
                        if LOGICAL {
                            if steps == limits.steps {
                                return stopped;
                            }
                            steps += 1;
                            if delta(tree, i as usize, self.scopes[env as usize].end.into())
                                && self.costs[slot as usize] == 0
                            {
                                if let Code(j, e, 1) = self.slots[slot as usize] {
                                    if delta(tree, j as usize, self.scopes[e as usize].end.into()) {
                                        return Some((Status::Cycle, steps));
                                    }
                                }
                            }
                        }
                        let end = self.scopes[env as usize].end.checked_add(1)?;
                        item = Code(i, self.scopes.len() as u32, remaining - 1);
                        self.scopes.push(Scope {
                            parent: env,
                            end,
                            slot,
                            base: 0,
                        });
                    }
                    Neutral(level, prev) => {
                        item = Neutral(level, self.spine.len() as u32);
                        self.spine.push((slot, prev));
                    }
                },
                None => match item {
                    Code(i, env, remaining) => {
                        let end = self.scopes[env as usize].end.checked_add(remaining)?;
                        item = Code(i, self.scopes.len() as u32, 0);
                        self.scopes.push(Scope {
                            parent: env,
                            end,
                            slot: NIL,
                            base: depth,
                        });
                        pending += u64::from(remaining);
                        depth = depth.checked_add(remaining)?;
                    }
                    Neutral(level, mut args) => {
                        while args != NIL {
                            if out.len() as u64 >= max_nodes {
                                return Some((Status::Nodes, count(work, steps)));
                            }
                            if work == limit {
                                return exhausted();
                            }
                            work += 1;
                            let (slot, rest) = self.spine[args as usize];
                            self.branches.push((slot, out.len(), depth));
                            out.push(Node {
                                k: pending,
                                v: APP,
                                right: 0,
                            });
                            pending = 0;
                            args = rest;
                        }
                        if out.len() as u64 >= max_nodes {
                            return Some((Status::Nodes, count(work, steps)));
                        }
                        out.push(Node {
                            k: pending,
                            v: level.into(),
                            right: 0,
                        });
                        pending = 0;
                        let Some((slot, parent, d)) = self.branches.pop() else {
                            return Some((Status::Normal, count(work, steps)));
                        };
                        out[parent].right = out.len();
                        depth = d;
                        let Some(value) = self.force::<LOGICAL>(slot, &mut steps, limits.steps)
                        else {
                            return stopped;
                        };
                        item = value;
                    }
                },
            }
        }
        exhausted()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::machine::Machine;
    use limb_codec::lid;

    #[test]
    fn exponential_cost_at_u64_boundary() {
        let mut need = Need::default();
        let mut tree = Vec::new();
        let mut out = Vec::new();
        let var = |k| Node::var(k, 0);
        let app = Node::app;
        for n in 1..=64 {
            let j = tree.len();
            tree.extend([app(0, j + 4), app(1, j + 3), var(0), var(0), var(1)]);
            let exact = (2u128 << n) - 2;
            let cap = u64::try_from(exact).unwrap_or(u64::MAX);
            for steps in [cap - 1, cap, u64::MAX] {
                let limits = Limits {
                    context: 0,
                    steps,
                    nodes: 1,
                };
                let row = need.limited(&tree, limits, 4096, &mut out);
                if exact <= u128::from(steps) {
                    assert_eq!(row, Some((Status::Normal, cap)));
                    assert_eq!(out, [var(1)]);
                } else {
                    assert_eq!(row, Some((Status::Steps, steps)));
                }
            }
            tree.pop();
        }
    }

    #[test]
    fn logical_costs_and_limits() {
        let mut need = Need::default();
        let mut plain = Machine::default();
        let (mut tree, mut actual, mut expected) = (vec![], vec![], vec![]);
        for context in [0, 1, 7] {
            for n in (0..5_000).chain([21185, 5301, 12665, 951705]) {
                lid::decode(n, context, &mut tree).unwrap();
                for (steps, nodes) in [(0, 0), (1, 2), (43, n % 9), (512, 512)] {
                    let limits = Limits {
                        context,
                        steps,
                        nodes,
                    };
                    let control = plain
                        .unshared(&tree, context, steps, nodes, &mut expected)
                        .unwrap();
                    let result = need.limited(&tree, limits, 100_000, &mut actual).unwrap();
                    assert_eq!(result, control, "{n} ctx={context} {steps}/{nodes}");
                    if control.0 == Status::Normal {
                        assert_eq!(actual, expected);
                    }
                }
            }
        }
        let limits = Limits {
            context: 0,
            steps: u64::MAX,
            nodes: 100,
        };
        lid::decode(117, 0, &mut tree).unwrap();
        assert_eq!(need.limited(&tree, limits, 1, &mut actual), None);
        assert_eq!(
            need.limited(&tree, limits, 100, &mut actual),
            Some((Status::Normal, 4))
        );
        assert_eq!(
            need.limited(
                &tree,
                Limits {
                    context: 1 << 40,
                    ..limits
                },
                100,
                &mut actual
            ),
            None
        );
    }

    #[test]
    fn differential() {
        let mut need = Need::default();
        let mut baseline = Machine::default();
        let mut src = Vec::new();
        let mut actual = Vec::new();
        let mut expected = Vec::new();
        for n in (0..5_000).chain([21185, 951705, 5710617, 34264089, 205584921]) {
            lid::decode(n, 0, &mut src).unwrap();
            let (s, _) = baseline
                .unshared(
                    &src,
                    0,
                    if n < 5_000 { 256 } else { 1_100_000 },
                    4096,
                    &mut expected,
                )
                .unwrap();
            if s == Status::Normal {
                let (t, k) = need.run(&src, 32_768, 4096, &mut actual).unwrap();
                assert_eq!(t, Status::Normal, "LID {n}");
                assert_eq!(actual, expected, "LID {n}");
                assert_eq!(
                    need.run(&src, k - 1, 4096, &mut actual),
                    Some((Status::Steps, k - 1))
                );
                assert_eq!(
                    need.run(&src, k, expected.len() as u64 - 1, &mut actual)
                        .unwrap()
                        .0,
                    Status::Nodes
                );
            }
        }
        lid::decode(441, 0, &mut src).unwrap();
        assert_eq!(
            need.run(&src, 10_000, 256, &mut actual),
            Some((Status::Steps, 10_000))
        );
    }
}
