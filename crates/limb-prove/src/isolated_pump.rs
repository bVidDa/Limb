//! Isolated-Stack Pump Divergence Prover (`BIP`).
//!
//! Hash-consed DAG weak-head reduction machine with `k = 1` monotonic-stack tracking and an
//! independent stack-drop replay verifier. Emits `BIP <bits> <start> <period> <growth>`
//! certificates independently verified by `lean/Theory/IsolatedPump.lean`.
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, deterministic, zero per-LID/BLC
//! hardcoding.

use limb_codec::{parse_blc, Node, APP};
use std::collections::HashMap;

/// Default fast-tier head-step limit.
pub const FAST_STEP_LIMIT: usize = 5_000;
/// Default fast-tier DAG node budget.
pub const FAST_MAX_NODES: usize = 25_000;
/// Default deep-tier head-step limit.
pub const DEEP_STEP_LIMIT: usize = 160_000;
/// Default deep-tier DAG node budget.
pub const DEEP_MAX_NODES: usize = 100_000;

const MAX_REC_DEPTH: usize = 2_048;

/// Verified isolated-stack pump divergence witness (`(L, a1 :: []) ->^period (L, a1 :: A)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IsoPumpCert {
    pub start: usize,
    pub period: usize,
    pub growth: usize,
}

impl IsoPumpCert {
    /// Format into the canonical ASCII wire line for `lean/Theory/IsolatedPump.lean`:
    /// `BIP <bits> <start> <period> <growth>`.
    pub fn format_blc(&self, bits: &str) -> String {
        format!("BIP {bits} {} {} {}", self.start, self.period, self.growth)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum DNode {
    Var(u32),
    Lam(u32),
    App(u32, u32),
}

struct Dag {
    nodes: Vec<DNode>,
    fdepth: Vec<u32>,
    rev: HashMap<DNode, u32>,
    lift_memo: HashMap<(u32, u32), u32>,
    subst_memo: HashMap<(u32, u32, u32), u32>,
    beta_memo: HashMap<(u32, u32), u32>,
    max_nodes: usize,
}

impl Dag {
    fn new(max_nodes: usize) -> Self {
        Self {
            nodes: Vec::with_capacity(max_nodes.min(16_384)),
            fdepth: Vec::with_capacity(max_nodes.min(16_384)),
            rev: HashMap::with_capacity(max_nodes.min(16_384)),
            lift_memo: HashMap::new(),
            subst_memo: HashMap::new(),
            beta_memo: HashMap::new(),
            max_nodes,
        }
    }

    fn intern(&mut self, node: DNode) -> Option<u32> {
        if let Some(&id) = self.rev.get(&node) {
            return Some(id);
        }
        let idx = self.nodes.len();
        if idx >= self.max_nodes {
            return None;
        }
        let fd = match node {
            DNode::Var(i) => i.saturating_add(1),
            DNode::Lam(b) => self.fdepth[b as usize].saturating_sub(1),
            DNode::App(f, a) => self.fdepth[f as usize].max(self.fdepth[a as usize]),
        };
        let id = idx as u32;
        self.nodes.push(node);
        self.fdepth.push(fd);
        self.rev.insert(node, id);
        Some(id)
    }

    fn build_nodes(&mut self, tape: &[Node], idx: usize, depth: u32, rec: usize) -> Option<u32> {
        if rec > MAX_REC_DEPTH || idx >= tape.len() {
            return None;
        }
        let node = tape[idx];
        let k = u32::try_from(node.k).ok()?;
        let d2 = depth.checked_add(k)?;
        let mut cur = if node.v == APP {
            let f = self.build_nodes(tape, idx + 1, d2, rec + 1)?;
            let a = self.build_nodes(tape, node.right, d2, rec + 1)?;
            self.intern(DNode::App(f, a))?
        } else {
            let level = u32::try_from(node.v).ok()?;
            if level >= d2 {
                return None;
            }
            self.intern(DNode::Var(d2 - 1 - level))?
        };
        for _ in 0..k {
            cur = self.intern(DNode::Lam(cur))?;
        }
        Some(cur)
    }

    fn lift(&mut self, cut: u32, tid: u32, rec: usize) -> Option<u32> {
        if self.fdepth[tid as usize] <= cut {
            return Some(tid);
        }
        if rec > MAX_REC_DEPTH {
            return None;
        }
        if let Some(&res) = self.lift_memo.get(&(cut, tid)) {
            return Some(res);
        }
        let res = match self.nodes[tid as usize] {
            DNode::Var(i) => self.intern(DNode::Var(i.checked_add(1)?))?,
            DNode::Lam(b) => {
                let b2 = self.lift(cut.checked_add(1)?, b, rec + 1)?;
                self.intern(DNode::Lam(b2))?
            }
            DNode::App(f, a) => {
                let f2 = self.lift(cut, f, rec + 1)?;
                let a2 = self.lift(cut, a, rec + 1)?;
                self.intern(DNode::App(f2, a2))?
            }
        };
        self.lift_memo.insert((cut, tid), res);
        Some(res)
    }

    fn subst(&mut self, k: u32, arg: u32, tid: u32, rec: usize) -> Option<u32> {
        if self.fdepth[tid as usize] <= k {
            return Some(tid);
        }
        if rec > MAX_REC_DEPTH {
            return None;
        }
        if let Some(&res) = self.subst_memo.get(&(k, arg, tid)) {
            return Some(res);
        }
        let res = match self.nodes[tid as usize] {
            DNode::Var(i) => {
                if i < k {
                    tid
                } else if i == k {
                    arg
                } else {
                    self.intern(DNode::Var(i - 1))?
                }
            }
            DNode::Lam(b) => {
                // Zero-lift closed-arg fast path (`fdepth[arg] == 0`) with general `lift` fallback.
                let arg2 = if self.fdepth[arg as usize] == 0 {
                    arg
                } else {
                    self.lift(0, arg, rec + 1)?
                };
                let b2 = self.subst(k.checked_add(1)?, arg2, b, rec + 1)?;
                self.intern(DNode::Lam(b2))?
            }
            DNode::App(f, a) => {
                let f2 = self.subst(k, arg, f, rec + 1)?;
                let a2 = self.subst(k, arg, a, rec + 1)?;
                self.intern(DNode::App(f2, a2))?
            }
        };
        self.subst_memo.insert((k, arg, tid), res);
        Some(res)
    }

    fn beta(&mut self, lam_id: u32, arg_id: u32) -> Option<u32> {
        if let Some(&res) = self.beta_memo.get(&(lam_id, arg_id)) {
            return Some(res);
        }
        let DNode::Lam(body) = self.nodes[lam_id as usize] else {
            return None;
        };
        let res = self.subst(0, arg_id, body, 0)?;
        self.beta_memo.insert((lam_id, arg_id), res);
        Some(res)
    }

    fn unwind(&self, mut tid: u32, stack: &mut Vec<u32>) -> u32 {
        while let DNode::App(f, a) = self.nodes[tid as usize] {
            stack.push(a);
            tid = f;
        }
        tid
    }
}

/// Independent stack-drop replay verifier matching `lean/Theory/IsolatedPump.lean::verifyIsoPump`.
///
/// Runs `cert.start` head steps, drops the entire lower stack below the top argument `a1`,
/// replays `cert.period` head steps with zero stack underflow, and verifies exact `(L, a1)`
/// recurrence with stack height `cert.growth + 1`.
pub fn verify_isolated_pump_nodes(nodes: &[Node], cert: &IsoPumpCert, max_nodes: usize) -> bool {
    if nodes.is_empty() || cert.period == 0 {
        return false;
    }
    let mut dag = Dag::new(max_nodes);
    let Some(mut t) = dag.build_nodes(nodes, 0, 0, 0) else {
        return false;
    };
    let mut stack: Vec<u32> = Vec::with_capacity(64);
    for _ in 0..cert.start {
        t = dag.unwind(t, &mut stack);
        let DNode::Lam(_) = dag.nodes[t as usize] else {
            return false;
        };
        let Some(arg) = stack.pop() else {
            return false;
        };
        let Some(next) = dag.beta(t, arg) else {
            return false;
        };
        t = next;
    }
    t = dag.unwind(t, &mut stack);
    let DNode::Lam(_) = dag.nodes[t as usize] else {
        return false;
    };
    let Some(&top_arg) = stack.last() else {
        return false;
    };
    let target = (t, top_arg);
    // Drop everything beneath `top_arg` so any stack underflow fails the replay.
    stack.clear();
    stack.push(top_arg);
    for _ in 0..cert.period {
        t = dag.unwind(t, &mut stack);
        let DNode::Lam(_) = dag.nodes[t as usize] else {
            return false;
        };
        let Some(arg) = stack.pop() else {
            return false;
        };
        let Some(next) = dag.beta(t, arg) else {
            return false;
        };
        t = next;
    }
    t = dag.unwind(t, &mut stack);
    let DNode::Lam(_) = dag.nodes[t as usize] else {
        return false;
    };
    t == target.0 && stack.last() == Some(&target.1) && stack.len() == cert.growth + 1
}

/// Search for a pure WHNF isolated-stack pump on `nodes` using `k = 1` monotonic-stack
/// tracking, and independently verify the candidate via stack-drop replay before returning.
pub fn prove_isolated_pump_nodes(
    nodes: &[Node],
    step_limit: usize,
    max_nodes: usize,
) -> Option<IsoPumpCert> {
    if nodes.is_empty() || step_limit == 0 || max_nodes == 0 {
        return None;
    }
    let mut dag = Dag::new(max_nodes);
    let mut t = dag.build_nodes(nodes, 0, 0, 0)?;
    let mut stack: Vec<u32> = Vec::with_capacity(64);
    let mut seen: HashMap<(u32, u32), (usize, usize)> = HashMap::new();
    let mut active: Vec<(usize, (u32, u32))> = Vec::new();
    let mut candidate: Option<IsoPumpCert> = None;

    for step in 0..=step_limit {
        t = dag.unwind(t, &mut stack);
        let DNode::Lam(_) = dag.nodes[t as usize] else {
            return None;
        };
        let &top_arg = stack.last()?;
        let key = (t, top_arg);
        let h = stack.len();
        while let Some(&(ah, past)) = active.last() {
            if ah > h {
                active.pop();
                seen.remove(&past);
            } else {
                break;
            }
        }
        if let Some(&(start, start_h)) = seen.get(&key) {
            candidate = Some(IsoPumpCert {
                start,
                period: step - start,
                growth: h - start_h,
            });
            break;
        }
        seen.insert(key, (step, h));
        active.push((h, key));
        if step == step_limit {
            return None;
        }
        let arg = stack.pop()?;
        t = dag.beta(t, arg)?;
    }

    let cert = candidate?;
    let verify_budget = max_nodes.saturating_add(max_nodes / 2).max(16_384);
    if verify_isolated_pump_nodes(nodes, &cert, verify_budget) {
        Some(cert)
    } else {
        None
    }
}

/// Fast-tier isolated-stack pump search (`step_limit = 5_000`, `max_nodes = 25_000`).
pub fn prove_isolated_pump_fast(nodes: &[Node]) -> Option<IsoPumpCert> {
    prove_isolated_pump_nodes(nodes, FAST_STEP_LIMIT, FAST_MAX_NODES)
}

/// Deep-tier isolated-stack pump search (`step_limit = 160_000`, `max_nodes = 100_000`).
pub fn prove_isolated_pump_deep(nodes: &[Node]) -> Option<IsoPumpCert> {
    prove_isolated_pump_nodes(nodes, DEEP_STEP_LIMIT, DEEP_MAX_NODES)
}

/// Parse a BLC bitstring and run either the fast or deep isolated-stack pump prover,
/// returning `(cert, wire_line)` on success.
pub fn prove_isolated_pump_blc(bits: &str, deep: bool) -> Option<(IsoPumpCert, String)> {
    let nodes = parse_blc(bits)?;
    let cert = if deep {
        prove_isolated_pump_deep(&nodes)
    } else {
        prove_isolated_pump_fast(&nodes)
    }?;
    let wire = cert.format_blc(bits);
    Some((cert, wire))
}
