//! Pure-beta Simply Typed Lambda Calculus (STLC) normalization prover (`BT H` and `BT G`).
//!
//! Lifted and extended from `rain-1` / Astra 6.3 (PR #1 & `lambweh` note 32 `beta_types.py`):
//! - Runs O(n) homogeneous tower checking (`BT H <bits> <k>`, `T(0)=o, T(i+1)=T(i)→T(i)`,
//!   zero type annotations) first at each complete-development round `k ∈ 0..=max_dev_rounds`.
//! - Falls back to general STLC union-find inference with occurs check (`BT G <bits> <k> <pool> <bids>`),
//!   emitting DAG-shared Church binder annotations directly verifiable by `lean/Theory/SimpleTypes.lean`.
//!
//! Strictly pure beta-calculus (zero eta), zero floats, `wasm32-unknown-unknown` clean.

use crate::fast::{self, TermOp};
use limb_codec::Node;
use std::collections::HashMap;

const MAX_TYPED_OPS: usize = 512;
const MAX_POOL_ENTRIES: usize = 2048;

/// Lean-verifiable STLC strong-normalization certificate for `lean/Theory/SimpleTypes.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SimpleTypeCert {
    /// Homogeneous tower typing (`T(0)=o, T(i+1)=T(i)→T(i)`) after `rounds` complete developments.
    Homogeneous { rounds: usize },
    /// General Church-annotated STLC typing after `rounds` complete developments.
    General {
        rounds: usize,
        /// DAG-shared type pool entries (`"o"` or `"i>j"`).
        pool: Vec<String>,
        /// Preorder binder type indices into `pool`.
        binder_ids: Vec<usize>,
    },
}

impl SimpleTypeCert {
    /// Number of complete developments (`iterDev`) applied before typing.
    pub fn rounds(&self) -> usize {
        match self {
            Self::Homogeneous { rounds } | Self::General { rounds, .. } => *rounds,
        }
    }

    /// Format a Lean `lean/Theory/SimpleTypes.lean` `BT` certificate line.
    pub fn format_blc(&self, blc_bits: &str) -> String {
        match self {
            Self::Homogeneous { rounds } => format!("BT H {blc_bits} {rounds}"),
            Self::General {
                rounds,
                pool,
                binder_ids,
            } => {
                let pool_str = if pool.is_empty() {
                    "-".to_owned()
                } else {
                    pool.join(",")
                };
                let ids_str = if binder_ids.is_empty() {
                    "-".to_owned()
                } else {
                    binder_ids
                        .iter()
                        .map(usize::to_string)
                        .collect::<Vec<_>>()
                        .join(",")
                };
                format!("BT G {blc_bits} {rounds} {pool_str} {ids_str}")
            }
        }
    }
}

fn max_lam_depth(ops: &[TermOp], pos: usize) -> usize {
    match ops[pos] {
        TermOp::Var(_) => 0,
        TermOp::Lam => 1 + max_lam_depth(ops, pos + 1),
        TermOp::App(jump) => max_lam_depth(ops, pos + 1).max(max_lam_depth(ops, pos + jump)),
    }
}

fn check_homog_rec(ops: &[TermOp], pos: usize, env: &mut Vec<usize>, lvl: usize) -> bool {
    match ops[pos] {
        TermOp::Var(i) => env
            .len()
            .checked_sub(i + 1)
            .is_some_and(|idx| env[idx] == lvl),
        TermOp::Lam => {
            if lvl == 0 {
                return false;
            }
            env.push(lvl - 1);
            let ok = check_homog_rec(ops, pos + 1, env, lvl - 1);
            env.pop();
            ok
        }
        TermOp::App(jump) => {
            check_homog_rec(ops, pos + 1, env, lvl + 1)
                && check_homog_rec(ops, pos + jump, env, lvl)
        }
    }
}

/// Exact O(n) homogeneous tower checker matching `Limb.Theory.SimpleTypes.checkHomog`.
fn check_homog(ops: &[TermOp]) -> bool {
    if ops.is_empty() {
        return false;
    }
    let root_lvl = max_lam_depth(ops, 0);
    let mut env = Vec::new();
    check_homog_rec(ops, 0, &mut env, root_lvl)
}

#[derive(Clone, Copy)]
enum TyNode {
    Var(usize),
    Arr(usize, usize),
}

struct Unify {
    nodes: Vec<TyNode>,
}

impl Unify {
    fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    fn fresh(&mut self) -> usize {
        let id = self.nodes.len();
        self.nodes.push(TyNode::Var(id));
        id
    }

    fn mk_arr(&mut self, dom: usize, cod: usize) -> usize {
        let id = self.nodes.len();
        self.nodes.push(TyNode::Arr(dom, cod));
        id
    }

    fn find(&mut self, mut x: usize) -> usize {
        while let TyNode::Var(p) = self.nodes[x] {
            if p == x {
                return x;
            }
            let next = p;
            if let TyNode::Var(gp) = self.nodes[next] {
                self.nodes[x] = TyNode::Var(gp);
            }
            x = next;
        }
        x
    }

    fn occurs(&mut self, var: usize, target: usize, seen: &mut Vec<bool>) -> bool {
        let r = self.find(target);
        if r == var {
            return true;
        }
        if r >= seen.len() {
            seen.resize(self.nodes.len(), false);
        }
        if seen[r] {
            return false;
        }
        seen[r] = true;
        match self.nodes[r] {
            TyNode::Var(_) => false,
            TyNode::Arr(a, b) => self.occurs(var, a, seen) || self.occurs(var, b, seen),
        }
    }

    fn unify(&mut self, a: usize, b: usize) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return true;
        }
        match (self.nodes[ra], self.nodes[rb]) {
            (TyNode::Var(_), _) => {
                let mut seen = vec![false; self.nodes.len()];
                if self.occurs(ra, rb, &mut seen) {
                    return false;
                }
                self.nodes[ra] = TyNode::Var(rb);
                true
            }
            (_, TyNode::Var(_)) => {
                let mut seen = vec![false; self.nodes.len()];
                if self.occurs(rb, ra, &mut seen) {
                    return false;
                }
                self.nodes[rb] = TyNode::Var(ra);
                true
            }
            (TyNode::Arr(a1, a2), TyNode::Arr(b1, b2)) => self.unify(a1, b1) && self.unify(a2, b2),
        }
    }
}

fn constrain(
    ops: &[TermOp],
    pos: usize,
    uf: &mut Unify,
    env: &mut Vec<usize>,
    binders: &mut Vec<usize>,
) -> Option<usize> {
    match ops[pos] {
        TermOp::Var(i) => env.len().checked_sub(i + 1).map(|idx| env[idx]),
        TermOp::Lam => {
            let arg = uf.fresh();
            binders.push(arg);
            env.push(arg);
            let ret = constrain(ops, pos + 1, uf, env, binders)?;
            env.pop();
            Some(uf.mk_arr(arg, ret))
        }
        TermOp::App(jump) => {
            let f_ty = constrain(ops, pos + 1, uf, env, binders)?;
            let a_ty = constrain(ops, pos + jump, uf, env, binders)?;
            let res = uf.fresh();
            let expected = uf.mk_arr(a_ty, res);
            uf.unify(f_ty, expected).then_some(res)
        }
    }
}

struct PoolBuilder {
    pool: Vec<String>,
    base_id: Option<usize>,
    arr_ids: HashMap<(usize, usize), usize>,
    resolved: HashMap<usize, usize>,
}

impl PoolBuilder {
    fn new() -> Self {
        Self {
            pool: Vec::new(),
            base_id: None,
            arr_ids: HashMap::new(),
            resolved: HashMap::new(),
        }
    }

    fn emit(&mut self, uf: &mut Unify, x: usize) -> Option<usize> {
        let r = uf.find(x);
        if let Some(&id) = self.resolved.get(&r) {
            return Some(id);
        }
        let id = match uf.nodes[r] {
            TyNode::Var(_) => match self.base_id {
                Some(id) => id,
                None => {
                    if self.pool.len() >= MAX_POOL_ENTRIES {
                        return None;
                    }
                    let id = self.pool.len();
                    self.pool.push("o".to_owned());
                    self.base_id = Some(id);
                    id
                }
            },
            TyNode::Arr(a, b) => {
                let la = self.emit(uf, a)?;
                let lb = self.emit(uf, b)?;
                if let Some(&id) = self.arr_ids.get(&(la, lb)) {
                    id
                } else {
                    if self.pool.len() >= MAX_POOL_ENTRIES {
                        return None;
                    }
                    let id = self.pool.len();
                    self.pool.push(format!("{la}>{lb}"));
                    self.arr_ids.insert((la, lb), id);
                    id
                }
            }
        };
        self.resolved.insert(r, id);
        Some(id)
    }
}

fn infer_general(ops: &[TermOp]) -> Option<(Vec<String>, Vec<usize>)> {
    if ops.is_empty() {
        return None;
    }
    let mut uf = Unify::new();
    let mut env = Vec::new();
    let mut binders = Vec::new();
    constrain(ops, 0, &mut uf, &mut env, &mut binders)?;
    let mut pb = PoolBuilder::new();
    let mut binder_ids = Vec::with_capacity(binders.len());
    for tv in binders {
        binder_ids.push(pb.emit(&mut uf, tv)?);
    }
    Some((pb.pool, binder_ids))
}

/// Attempt to prove pure-beta strong normalization of a closed `Node` tree via STLC typing
/// over `0..=max_dev_rounds.min(4)` complete developments (`<= 512` opcodes).
///
/// Runs the O(n) homogeneous tower check (`BT H`) across `0..=rounds` first (zero type annotations),
/// then falls back to general STLC union-find with occurs check (`BT G`).
pub fn prove_simple_type_nodes(tree: &[Node], max_dev_rounds: usize) -> Option<SimpleTypeCert> {
    let mut cur = Vec::new();
    fast::read_term(tree, 0, 0, &mut cur)?;
    let rounds_cap = max_dev_rounds.min(4);
    let mut stages: Vec<Vec<TermOp>> = Vec::with_capacity(rounds_cap + 1);

    for k in 0..=rounds_cap {
        if cur.len() > MAX_TYPED_OPS {
            break;
        }
        if check_homog(&cur) {
            return Some(SimpleTypeCert::Homogeneous { rounds: k });
        }
        if k == rounds_cap {
            stages.push(cur);
            break;
        }
        let mut next = Vec::new();
        let dev_ok = fast::dev(&cur, &mut next).is_some();
        let unchanged = dev_ok && next == cur;
        stages.push(cur);
        if !dev_ok || unchanged {
            break;
        }
        cur = next;
    }

    for (k, ops) in stages.iter().enumerate() {
        if let Some((pool, binder_ids)) = infer_general(ops) {
            return Some(SimpleTypeCert::General {
                rounds: k,
                pool,
                binder_ids,
            });
        }
    }
    None
}
