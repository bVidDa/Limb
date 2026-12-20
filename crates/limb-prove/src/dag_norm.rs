//! Pure-beta sharing-aware DAG normalizer emitting `BDN` certificates for `Theory/DagNorm.lean`
//! (`verifyBlcDagNormWire`): hash-consed `var/lam/app` + explicit `liftN`/`sub` nodes certify
//! normal forms of exponential tree size (e.g. `B^256 base`) in `O(|DAG| + |steps|)`, one `O(1)`
//! Lean `checkStep` rule per step. Self-contained, zero floats, `wasm32`-clean, explicit budgets.

use limb_codec::{blc, Node};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

/// Default hash-consed DAG node budget.
pub const DEFAULT_MAX_NODES: usize = 60_000;
/// Default emitted-step budget.
pub const DEFAULT_MAX_STEPS: usize = 240_000;
/// Recursion-depth guard (normalize / push-substitution / push-lift nesting).
pub const MAX_DEPTH: u32 = 1_200;

/// One DAG node, mirroring Lean `DNode` (children are strictly smaller node ids).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum DNode {
    Var(u32),
    Lam(u32),
    App(u32, u32),
    /// `liftN cut d x`.
    Lift(u32, u32, u32),
    /// `sub k a b` = `subst k (sem a) (sem b)`.
    Sub(u32, u32, u32),
}

/// Lean `DStep` rule tags actually emitted by the normalizer (wire order of [`STEP_TAGS`]).
#[rustfmt::skip]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StepKind {
    Refl, Trans, LamC, AppC, Beta, SubC, LiftVar, LiftLam, LiftApp, SubVar, SubLam, SubApp,
}

/// Lean `parseStep` wire tags, indexed by `StepKind as usize`.
const STEP_TAGS: [&str; 12] = [
    "r", "t", "lc", "ac", "b", "sc", "nv", "nl", "na", "sv", "sl", "sa",
];

/// One certificate step `(kind, x, y, z)` (`z` only used by `Trans`, `y`/`z` unused by `Refl`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Step {
    pub kind: StepKind,
    pub x: u32,
    pub y: u32,
    pub z: u32,
}

/// `BDN` certificate: DAG, root (`sem root = t`), normal-form node, and the step trace proving
/// `Steps (sem root) (sem nf)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagNormCert {
    pub nodes: Vec<DNode>,
    pub steps: Vec<Step>,
    pub root: u32,
    pub nf: u32,
}

impl DagNormCert {
    /// Lean wire format `nodes|root|nf|steps` (parsed by `DagNorm.parseDagCert`).
    pub fn wire(&self) -> String {
        let mut s = String::with_capacity(self.nodes.len() * 8 + self.steps.len() * 10);
        for (i, nd) in self.nodes.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let _ = match *nd {
                DNode::Var(v) => write!(s, "v.{v}"),
                DNode::Lam(b) => write!(s, "l.{b}"),
                DNode::App(f, a) => write!(s, "a.{f}.{a}"),
                DNode::Lift(c, d, x) => write!(s, "n.{c}.{d}.{x}"),
                DNode::Sub(k, a, b) => write!(s, "s.{k}.{a}.{b}"),
            };
        }
        let _ = write!(s, "|{}|{}|", self.root, self.nf);
        for (i, st) in self.steps.iter().enumerate() {
            if i > 0 {
                s.push(',');
            }
            let _ = match st.kind {
                StepKind::Refl => write!(s, "r.{}", st.x),
                StepKind::Trans => write!(s, "t.{}.{}.{}", st.x, st.y, st.z),
                k => write!(s, "{}.{}.{}", STEP_TAGS[k as usize], st.x, st.y),
            };
        }
        s
    }

    /// Full certificate line `BDN <bits> <wire>`.
    pub fn format_blc(&self, bits: &str) -> String {
        format!("BDN {bits} {}", self.wire())
    }

    /// Unshared tree size of the certified normal form (saturating; shows the sharing gain).
    pub fn nf_tree_size(&self) -> u64 {
        let mut memo: Vec<u64> = Vec::with_capacity(self.nodes.len());
        for nd in &self.nodes {
            let sz = match *nd {
                DNode::Var(_) => 1,
                DNode::Lam(b) => memo[b as usize].saturating_add(1),
                DNode::App(f, a) => memo[f as usize]
                    .saturating_add(memo[a as usize])
                    .saturating_add(1),
                DNode::Lift(_, _, _) | DNode::Sub(_, _, _) => 0,
            };
            memo.push(sz);
        }
        memo.get(self.nf as usize).copied().unwrap_or(0)
    }
}

type Pair = (u32, u32);

fn depth_ok(g: u32) -> Option<()> {
    (g <= MAX_DEPTH).then_some(())
}

#[derive(Default)]
struct Emitter {
    nodes: Vec<DNode>,
    intern: HashMap<DNode, u32>,
    steps: Vec<Step>,
    proved: HashSet<Pair>,
    norm: HashMap<u32, u32>,
    subs: HashMap<(u32, u32, u32), Pair>,
    lifts: HashMap<(u32, u32, u32), Pair>,
    max_nodes: usize,
    max_steps: usize,
}

impl Emitter {
    fn new(max_nodes: usize, max_steps: usize) -> Self {
        let mut em = Self::default();
        (em.max_nodes, em.max_steps) = (max_nodes, max_steps);
        em
    }

    fn mk(&mut self, nd: DNode) -> Option<u32> {
        if let Some(&i) = self.intern.get(&nd) {
            return Some(i);
        }
        if self.nodes.len() >= self.max_nodes {
            return None;
        }
        let i = u32::try_from(self.nodes.len()).ok()?;
        self.nodes.push(nd);
        self.intern.insert(nd, i);
        Some(i)
    }

    fn emit(&mut self, kind: StepKind, x: u32, y: u32, z: u32) -> Option<()> {
        let pair = match kind {
            StepKind::Refl => (x, x),
            StepKind::Trans if x == y || y == z => return Some(()),
            StepKind::Trans => (x, z),
            _ => (x, y),
        };
        if self.proved.insert(pair) {
            if self.steps.len() >= self.max_steps {
                return None;
            }
            self.steps.push(Step { kind, x, y, z });
        }
        Some(())
    }

    fn intern_tape(&mut self, tree: &[Node], idx: usize, depth: u64, guard: u32) -> Option<u32> {
        depth_ok(guard)?;
        let nd = *tree.get(idx)?;
        let d = depth.checked_add(nd.k)?;
        let mut cur = if nd.is_app() {
            let f = self.intern_tape(tree, idx + 1, d, guard + 1)?;
            let a = self.intern_tape(tree, nd.right, d, guard + 1)?;
            self.mk(DNode::App(f, a))?
        } else {
            let i = d.checked_sub(1)?.checked_sub(nd.v)?;
            self.mk(DNode::Var(u32::try_from(i).ok()?))?
        };
        for _ in 0..nd.k {
            cur = self.mk(DNode::Lam(cur))?;
        }
        Some(cur)
    }

    /// Emits `kind: from → mid` and the congruence `cong: mid → y`, then `trans`; returns `y`.
    fn push_close(&mut self, kind: StepKind, from: u32, mid: DNode, y: DNode) -> Option<u32> {
        let cong = if matches!(y, DNode::Lam(_)) {
            StepKind::LamC
        } else {
            StepKind::AppC
        };
        let mid = self.mk(mid)?;
        self.emit(kind, from, mid, 0)?;
        let y = self.mk(y)?;
        self.emit(cong, mid, y, 0)?;
        self.emit(StepKind::Trans, from, mid, y)?;
        Some(y)
    }

    /// Returns `(liftN c d x, y)` with that pair proved and `y` pure.
    fn force_lift(&mut self, c: u32, d: u32, x: u32, g: u32) -> Option<Pair> {
        depth_ok(g)?;
        if let Some(&r) = self.lifts.get(&(c, d, x)) {
            return Some(r);
        }
        let ln = self.mk(DNode::Lift(c, d, x))?;
        let y = match self.nodes[x as usize] {
            DNode::Var(i) => {
                let y = self.mk(DNode::Var(if i < c { i } else { i.checked_add(d)? }))?;
                self.emit(StepKind::LiftVar, ln, y, 0)?;
                y
            }
            DNode::Lam(b) => {
                let (lb, nb) = self.force_lift(c.checked_add(1)?, d, b, g + 1)?;
                self.push_close(StepKind::LiftLam, ln, DNode::Lam(lb), DNode::Lam(nb))?
            }
            DNode::App(f, a) => {
                let (lf, nf) = self.force_lift(c, d, f, g + 1)?;
                let (la, na) = self.force_lift(c, d, a, g + 1)?;
                self.push_close(
                    StepKind::LiftApp,
                    ln,
                    DNode::App(lf, la),
                    DNode::App(nf, na),
                )?
            }
            DNode::Lift(..) | DNode::Sub(..) => return None,
        };
        self.lifts.insert((c, d, x), (ln, y));
        Some((ln, y))
    }

    /// Returns `(sub k a b, y)` with that pair proved and `y` pure (`a`, `b` pure).
    fn force_sub(&mut self, k: u32, a: u32, b: u32, g: u32) -> Option<Pair> {
        depth_ok(g)?;
        if let Some(&r) = self.subs.get(&(k, a, b)) {
            return Some(r);
        }
        let sn = self.mk(DNode::Sub(k, a, b))?;
        let y = match self.nodes[b as usize] {
            DNode::Var(i) => {
                let y = if i == k {
                    a
                } else {
                    self.mk(DNode::Var(if i < k { i } else { i - 1 }))?
                };
                self.emit(StepKind::SubVar, sn, y, 0)?;
                y
            }
            DNode::Lam(body) => {
                let k1 = k.checked_add(1)?;
                let (la, na) = self.force_lift(0, 1, a, g + 1)?;
                let s_in = self.mk(DNode::Sub(k1, la, body))?;
                let s_in2 = self.mk(DNode::Sub(k1, na, body))?;
                self.emit(StepKind::Refl, body, 0, 0)?;
                self.emit(StepKind::SubC, s_in, s_in2, 0)?;
                let (_, nb) = self.force_sub(k1, na, body, g + 1)?;
                self.emit(StepKind::Trans, s_in, s_in2, nb)?;
                self.push_close(StepKind::SubLam, sn, DNode::Lam(s_in), DNode::Lam(nb))?
            }
            DNode::App(f, u) => {
                let (sf, nf) = self.force_sub(k, a, f, g + 1)?;
                let (su, nu) = self.force_sub(k, a, u, g + 1)?;
                self.push_close(StepKind::SubApp, sn, DNode::App(sf, su), DNode::App(nf, nu))?
            }
            DNode::Lift(..) | DNode::Sub(..) => return None,
        };
        self.subs.insert((k, a, b), (sn, y));
        Some((sn, y))
    }

    /// Bottom-up (applicative, memoized-by-node) normalization of pure node `x`, proving `(x, y)`.
    fn normalize(&mut self, x: u32, g: u32) -> Option<u32> {
        depth_ok(g)?;
        if let Some(&y) = self.norm.get(&x) {
            return Some(y);
        }
        let y = match self.nodes[x as usize] {
            DNode::Var(_) => {
                self.emit(StepKind::Refl, x, 0, 0)?;
                x
            }
            DNode::Lam(b) => {
                let nb = self.normalize(b, g + 1)?;
                let y = self.mk(DNode::Lam(nb))?;
                self.emit(StepKind::LamC, x, y, 0)?;
                y
            }
            DNode::App(f, a) => {
                let nf = self.normalize(f, g + 1)?;
                let na = self.normalize(a, g + 1)?;
                let mid = self.mk(DNode::App(nf, na))?;
                self.emit(StepKind::AppC, x, mid, 0)?;
                if let DNode::Lam(body) = self.nodes[nf as usize] {
                    let sn = self.mk(DNode::Sub(0, na, body))?;
                    self.emit(StepKind::Beta, mid, sn, 0)?;
                    let (_, pushed) = self.force_sub(0, na, body, g + 1)?;
                    self.emit(StepKind::Trans, mid, sn, pushed)?;
                    let y = self.normalize(pushed, g + 1)?;
                    self.emit(StepKind::Trans, mid, pushed, y)?;
                    self.emit(StepKind::Trans, x, mid, y)?;
                    y
                } else {
                    mid
                }
            }
            DNode::Lift(..) | DNode::Sub(..) => return None,
        };
        self.norm.insert(x, y);
        Some(y)
    }
}

/// Prove `HasNormalForm` for a closed `Node` tape with explicit DAG-node / step budgets.
pub fn prove_dag_norm_nodes_with(
    tree: &[Node],
    max_nodes: usize,
    max_steps: usize,
) -> Option<DagNormCert> {
    let mut em = Emitter::new(max_nodes, max_steps);
    let root = em.intern_tape(tree, 0, 0, 0)?;
    let nf = em.normalize(root, 0)?;
    Some(DagNormCert {
        nodes: em.nodes,
        steps: em.steps,
        root,
        nf,
    })
}

/// Prove `HasNormalForm` for a closed `Node` tape (default budgets).
pub fn prove_dag_norm_nodes(tree: &[Node]) -> Option<DagNormCert> {
    prove_dag_norm_nodes_with(tree, DEFAULT_MAX_NODES, DEFAULT_MAX_STEPS)
}

/// Prove `HasNormalForm` for a closed BLC bitstring (default budgets).
pub fn prove_dag_norm_blc(bits: &str) -> Option<DagNormCert> {
    prove_dag_norm_nodes(&blc::parse_blc(bits)?)
}

/// Independent (slightly stricter) Rust mirror of Lean `verifyDagCert`: DAG well-formedness,
/// root match against the tape, replay of every `checkStep` rule (push rules must hit the
/// canonical hash-consed result node), and the `computeInfo` normality check on `nf`.
pub fn check_dag_norm_cert(cert: &DagNormCert, tree: &[Node]) -> bool {
    let n = &cert.nodes;
    let wf = n.iter().zip(0u32..).all(|(nd, i)| match *nd {
        DNode::Var(_) => true,
        DNode::Lam(b) | DNode::Lift(_, _, b) => b < i,
        DNode::App(f, a) | DNode::Sub(_, f, a) => f < i && a < i,
    });
    let mut fresh = Emitter::new(usize::MAX, 0);
    let Some(t_root) = fresh.intern_tape(tree, 0, 0, 0) else {
        return false;
    };
    // The prover interns the input tape first, so its root sub-DAG is a prefix of `cert.nodes`.
    let k = fresh.nodes.len();
    if !wf || t_root != cert.root || n.get(..k) != Some(&fresh.nodes[..]) {
        return false;
    }
    let idx: HashMap<DNode, u32> = n.iter().zip(0u32..).map(|(&nd, i)| (nd, i)).collect();
    let get = |i: u32| n.get(i as usize).copied();
    let mut p: HashSet<Pair> = HashSet::new();
    for st in &cert.steps {
        let (x, y, z) = (st.x, st.y, st.z);
        let has = |a: u32, b: u32| p.contains(&(a, b));
        let ok = match (st.kind, get(x), get(y)) {
            (StepKind::Refl, _, _) => true,
            (StepKind::Trans, _, _) => has(x, y) && has(y, z),
            (StepKind::LamC, Some(DNode::Lam(b)), Some(DNode::Lam(b2))) => has(b, b2),
            (StepKind::AppC, Some(DNode::App(f, a)), Some(DNode::App(f2, a2))) => {
                has(f, f2) && has(a, a2)
            }
            (StepKind::Beta, Some(DNode::App(f, a)), Some(DNode::Sub(0, a2, b2))) => {
                a == a2 && get(f) == Some(DNode::Lam(b2))
            }
            (StepKind::SubC, Some(DNode::Sub(k, a, b)), Some(DNode::Sub(k2, a2, b2))) => {
                k == k2 && has(a, a2) && has(b, b2)
            }
            (kind, Some(_), _) => push_expected(kind, n, &idx, x) == Some(y),
            _ => false,
        };
        if !ok {
            return false;
        }
        p.insert(match st.kind {
            StepKind::Refl => (x, x),
            StepKind::Trans => (x, z),
            _ => (x, y),
        });
    }
    p.contains(&(cert.root, cert.nf)) && normal_info(n).get(cert.nf as usize).is_some_and(|i| i.0)
}

/// Canonical one-step push result of a `liftN` / `sub` node `x` (`None` if the rule fails).
fn push_expected(kind: StepKind, n: &[DNode], idx: &HashMap<DNode, u32>, x: u32) -> Option<u32> {
    use DNode::{App, Lam, Lift, Sub, Var};
    let id = |nd: DNode| idx.get(&nd).copied();
    let app2 = |f: DNode, a: DNode| id(App(id(f)?, id(a)?));
    let nx @ (Lift(_, _, ch) | Sub(_, _, ch)) = *n.get(x as usize)? else {
        return None;
    };
    match (kind, nx, *n.get(ch as usize)?) {
        (StepKind::LiftVar, Lift(c, d, _), Var(i)) => {
            id(Var(if i < c { i } else { i.checked_add(d)? }))
        }
        (StepKind::LiftLam, Lift(c, d, _), Lam(b)) => id(Lam(id(Lift(c.checked_add(1)?, d, b))?)),
        (StepKind::LiftApp, Lift(c, d, _), App(f, a)) => app2(Lift(c, d, f), Lift(c, d, a)),
        (StepKind::SubVar, Sub(k, a, _), Var(i)) if i == k => Some(a),
        (StepKind::SubVar, Sub(k, _, _), Var(i)) => id(Var(if i < k { i } else { i - 1 })),
        (StepKind::SubLam, Sub(k, a, _), Lam(b)) => {
            id(Lam(id(Sub(k.checked_add(1)?, id(Lift(0, 1, a))?, b))?))
        }
        (StepKind::SubApp, Sub(k, a, _), App(f, u)) => app2(Sub(k, a, f), Sub(k, a, u)),
        _ => None,
    }
}

/// Lean `computeInfo`: `(normal, normal ∧ ¬lam)` per node, in topological order.
fn normal_info(n: &[DNode]) -> Vec<(bool, bool)> {
    let mut acc: Vec<(bool, bool)> = Vec::with_capacity(n.len());
    for nd in n {
        let g = |i: u32| acc.get(i as usize).copied().unwrap_or((false, false));
        let info = match *nd {
            DNode::Var(_) => (true, true),
            DNode::Lam(b) => (g(b).0, false),
            DNode::App(f, a) => {
                let ok = g(f).1 && g(a).0;
                (ok, ok)
            }
            DNode::Lift(_, _, x) => g(x),
            DNode::Sub(_, a, b) => {
                let ok = g(a).1 && g(b).0;
                (ok, ok && g(b).1)
            }
        };
        acc.push(info);
    }
    acc
}
