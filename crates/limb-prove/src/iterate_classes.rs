//! Pure-beta positive iterate-class normalization prover (`lazy`, `constant`, `early`).
//!
//! Clean pure-Rust port of `rain-1/lambweh`'s `iterate_classes.py` (see `reports/iterate-classes.md`).
//! Evaluates a closed λ-term over abstract beta-conversion classes:
//! - `Number` (`N`): positive Church numerals `C_n` (`n >= 1`).
//! - `Rigid` (`R`): rigid neutral normal forms.
//! - `Constant(x)`: closures whose binder is unused and whose body lies in class `x`.
//! - `Lambda(body, env)`: closures over captured abstract environments.
//! - `Iterate(g)`: positive composition powers `λz. a^k z` (`a ∈ g`, `k >= 1`).
//!
//! Strictly pure beta-calculus (zero eta; `C_0` is NOT in `N`), zero floats,
//! `wasm32-unknown-unknown` clean. Soundness lemmas are formalized in
//! `lean/Theory/DecoratedChurch.lean`.

use crate::fast::{self, TermOp};
use limb_codec::Node;
use std::collections::{HashMap, HashSet};

const VAL_N: u32 = 0;
const VAL_RIGID: u32 = 1;
const DEFAULT_LIMIT: usize = 3000;
const MAX_PENDING: usize = 160;

/// Simplification policy for closure bodies during abstract evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IteratePolicy {
    Lazy,
    Constant,
    Early,
}

impl IteratePolicy {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Lazy => "lazy",
            Self::Constant => "constant",
            Self::Early => "early",
        }
    }
}

/// Statistics for a completed positive iterate-class full-normalization proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IterateClassProof {
    pub policy: IteratePolicy,
    pub values: usize,
    pub judgments: usize,
    pub invariants: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Expr {
    Var(u32),
    Lam(u32),
    App(u32, u32),
}

#[derive(Clone, Copy)]
struct ExprInfo {
    /// `None` if closed; `Some(m)` where `m` is the maximum free De Bruijn index.
    max_free: Option<u32>,
    /// True iff `Var(0)` occurs free in this expression.
    uses_zero: bool,
    /// True iff this expression is a literal positive Church numeral `λf z. f^n z` (`n >= 1`).
    pos_church: bool,
}

struct ExprArena {
    exprs: Vec<Expr>,
    info: Vec<ExprInfo>,
    ids: HashMap<Expr, u32>,
}

impl ExprArena {
    fn new() -> Self {
        Self {
            exprs: Vec::new(),
            info: Vec::new(),
            ids: HashMap::new(),
        }
    }

    fn is_pos_church(&self, body: u32) -> bool {
        let Expr::Lam(mut cur) = self.exprs[body as usize] else {
            return false;
        };
        let mut count = 0usize;
        while let Expr::App(f, x) = self.exprs[cur as usize] {
            if self.exprs[f as usize] != Expr::Var(1) {
                return false;
            }
            count += 1;
            cur = x;
        }
        count >= 1 && self.exprs[cur as usize] == Expr::Var(0)
    }

    fn uses_var(&self, id: u32, target: u32) -> bool {
        let Some(mf) = self.info[id as usize].max_free else {
            return false;
        };
        if target > mf {
            return false;
        }
        if target == 0 {
            return self.info[id as usize].uses_zero;
        }
        match self.exprs[id as usize] {
            Expr::Var(i) => i == target,
            Expr::Lam(b) => self.uses_var(b, target + 1),
            Expr::App(f, a) => self.uses_var(f, target) || self.uses_var(a, target),
        }
    }

    fn has_free_below(&self, id: u32, depth: u32) -> bool {
        if depth == 0 || self.info[id as usize].max_free.is_none() {
            return false;
        }
        match self.exprs[id as usize] {
            Expr::Var(i) => i < depth,
            Expr::Lam(b) => self.has_free_below(b, depth + 1),
            Expr::App(f, a) => self.has_free_below(f, depth) || self.has_free_below(a, depth),
        }
    }

    fn intern(&mut self, expr: Expr) -> u32 {
        if let Some(&id) = self.ids.get(&expr) {
            return id;
        }
        let info = match expr {
            Expr::Var(i) => ExprInfo {
                max_free: Some(i),
                uses_zero: i == 0,
                pos_church: false,
            },
            Expr::Lam(b) => {
                let bi = self.info[b as usize];
                let max_free = bi.max_free.and_then(|m| m.checked_sub(1));
                let uses_zero = self.uses_var(b, 1);
                let pos_church = self.is_pos_church(b);
                ExprInfo {
                    max_free,
                    uses_zero,
                    pos_church,
                }
            }
            Expr::App(f, a) => {
                let fi = self.info[f as usize];
                let ai = self.info[a as usize];
                let max_free = match (fi.max_free, ai.max_free) {
                    (Some(x), Some(y)) => Some(x.max(y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    (None, None) => None,
                };
                ExprInfo {
                    max_free,
                    uses_zero: fi.uses_zero || ai.uses_zero,
                    pos_church: false,
                }
            }
        };
        let id = self.exprs.len() as u32;
        self.exprs.push(expr);
        self.info.push(info);
        self.ids.insert(expr, id);
        id
    }

    fn load_ops(&mut self, ops: &[TermOp], pos: usize) -> Option<u32> {
        match *ops.get(pos)? {
            TermOp::Var(i) => Some(self.intern(Expr::Var(u32::try_from(i).ok()?))),
            TermOp::Lam => {
                let b = self.load_ops(ops, pos + 1)?;
                Some(self.intern(Expr::Lam(b)))
            }
            TermOp::App(jump) => {
                let f = self.load_ops(ops, pos + 1)?;
                let a = self.load_ops(ops, pos + jump)?;
                Some(self.intern(Expr::App(f, a)))
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
enum Val {
    Number,
    Rigid,
    Constant(u32),
    Lambda(u32, Box<[u32]>),
    Iterate(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum MemoKey {
    Normal(u32),
    App(u32, u32),
}

struct Prover {
    arena: ExprArena,
    policy: IteratePolicy,
    limit: usize,
    nodes: Vec<Val>,
    ids: HashMap<Val, u32>,
    table: HashMap<MemoKey, u32>,
    pending: HashSet<MemoKey>,
    invariants: usize,
}

impl Prover {
    fn new(arena: ExprArena, policy: IteratePolicy, limit: usize) -> Self {
        Self {
            arena,
            policy,
            limit,
            nodes: vec![Val::Number, Val::Rigid],
            ids: HashMap::new(),
            table: HashMap::new(),
            pending: HashSet::new(),
            invariants: 0,
        }
    }

    fn intern_val(&mut self, v: Val) -> Result<u32, ()> {
        if let Some(&id) = self.ids.get(&v) {
            return Ok(id);
        }
        if self.nodes.len() >= 3 * self.limit {
            return Err(());
        }
        let id = self.nodes.len() as u32;
        self.ids.insert(v.clone(), id);
        self.nodes.push(v);
        Ok(id)
    }

    fn prepare(&mut self, term: u32, env: &[u32]) -> Result<(u32, Box<[u32]>), ()> {
        let mut captures = Vec::new();
        let lifted = self.prepare_walk(term, 1, env, &mut captures)?;
        Ok((lifted, captures.into_boxed_slice()))
    }

    fn prepare_walk(
        &mut self,
        u: u32,
        depth: u32,
        env: &[u32],
        captures: &mut Vec<u32>,
    ) -> Result<u32, ()> {
        if !self.arena.has_free_below(u, depth) {
            let mut ext = Vec::with_capacity(depth as usize + env.len());
            ext.resize(depth as usize, VAL_RIGID);
            ext.extend_from_slice(env);
            let value = self.read(u, &ext)?;
            captures.push(value);
            let idx = depth + (captures.len() as u32) - 1;
            return Ok(self.arena.intern(Expr::Var(idx)));
        }
        match self.arena.exprs[u as usize] {
            Expr::Var(_) => Ok(u),
            Expr::Lam(b) => {
                let b2 = self.prepare_walk(b, depth + 1, env, captures)?;
                Ok(self.arena.intern(Expr::Lam(b2)))
            }
            Expr::App(f, a) => {
                let f2 = self.prepare_walk(f, depth, env, captures)?;
                let a2 = self.prepare_walk(a, depth, env, captures)?;
                Ok(self.arena.intern(Expr::App(f2, a2)))
            }
        }
    }

    fn read(&mut self, v: u32, env: &[u32]) -> Result<u32, ()> {
        match self.arena.exprs[v as usize] {
            Expr::Var(i) => env.get(i as usize).copied().ok_or(()),
            Expr::Lam(b) => {
                if self.arena.info[v as usize].pos_church {
                    return Ok(VAL_N);
                }
                if self.policy != IteratePolicy::Lazy && !self.arena.info[b as usize].uses_zero {
                    let mut ext = Vec::with_capacity(1 + env.len());
                    ext.push(VAL_RIGID);
                    ext.extend_from_slice(env);
                    let x = self.read(b, &ext)?;
                    return self.intern_val(Val::Constant(x));
                }
                if self.policy == IteratePolicy::Early {
                    let (body, captures) = self.prepare(b, env)?;
                    return self.intern_val(Val::Lambda(body, captures));
                }
                let width = self.arena.info[v as usize]
                    .max_free
                    .map_or(0, |m| m as usize + 1);
                let captured = env.get(..width).ok_or(())?.to_vec().into_boxed_slice();
                self.intern_val(Val::Lambda(b, captured))
            }
            Expr::App(f, a) => {
                let fv = self.read(f, env)?;
                let av = self.read(a, env)?;
                self.apply(fv, av)
            }
        }
    }

    fn normal(&mut self, x: u32) -> Result<(), ()> {
        if x == VAL_N || x == VAL_RIGID {
            return Ok(());
        }
        let key = MemoKey::Normal(x);
        if self.table.contains_key(&key) {
            return Ok(());
        }
        if self.pending.contains(&key)
            || self.pending.len() + self.table.len() >= self.limit
            || self.pending.len() >= MAX_PENDING
        {
            return Err(());
        }
        self.pending.insert(key);
        let res = match self.nodes[x as usize] {
            Val::Constant(inner) => self.normal(inner),
            _ => {
                let applied = self.apply(x, VAL_RIGID)?;
                self.normal(applied)
            }
        };
        self.pending.remove(&key);
        res?;
        self.table.insert(key, 0);
        Ok(())
    }

    fn apply(&mut self, f: u32, x: u32) -> Result<u32, ()> {
        let key = MemoKey::App(f, x);
        if let Some(&res) = self.table.get(&key) {
            return Ok(res);
        }
        if self.pending.contains(&key)
            || self.pending.len() + self.table.len() >= self.limit
            || self.pending.len() >= MAX_PENDING
        {
            return Err(());
        }
        self.pending.insert(key);
        let res = self.action(f, x);
        self.pending.remove(&key);
        let val = res?;
        self.table.insert(key, val);
        Ok(val)
    }

    fn action(&mut self, f: u32, x: u32) -> Result<u32, ()> {
        if f == VAL_RIGID {
            self.normal(x)?;
            return Ok(VAL_RIGID);
        }
        if f == VAL_N {
            if x == VAL_N || matches!(self.nodes[x as usize], Val::Iterate(_)) {
                return Ok(x);
            }
            return self.intern_val(Val::Iterate(x));
        }
        match self.nodes[f as usize].clone() {
            Val::Number | Val::Rigid => unreachable!(),
            Val::Constant(body_val) => Ok(body_val),
            Val::Lambda(body, env) => {
                let mut ext = Vec::with_capacity(1 + env.len());
                ext.push(x);
                ext.extend_from_slice(&env);
                self.read(body, &ext)
            }
            Val::Iterate(g) => {
                let y = self.apply(g, x)?;
                let z = self.apply(g, y)?;
                let out = if z != y {
                    let y_is_lam =
                        matches!(self.nodes[y as usize], Val::Lambda(..) | Val::Constant(_));
                    if !y_is_lam || self.nodes[z as usize] != Val::Iterate(y) {
                        return Err(());
                    }
                    if self.apply(g, z)? != z {
                        return Err(());
                    }
                    z
                } else {
                    y
                };
                self.invariants += 1;
                Ok(out)
            }
        }
    }
}

fn attempt(ops: &[TermOp], policy: IteratePolicy, limit: usize) -> Option<IterateClassProof> {
    let mut arena = ExprArena::new();
    let root = arena.load_ops(ops, 0)?;
    let width = arena.info[root as usize]
        .max_free
        .map_or(0, |m| m as usize + 1);
    let mut prover = Prover::new(arena, policy, limit);
    let env = vec![VAL_RIGID; width];
    let val = prover.read(root, &env).ok()?;
    prover.normal(val).ok()?;
    Some(IterateClassProof {
        policy,
        values: prover.nodes.len(),
        judgments: prover.table.len(),
        invariants: prover.invariants,
    })
}

/// Prove full pure-beta normalization of a closed `Node` slice using positive iterate classes,
/// trying `Lazy`, `Constant`, and `Early` policies in order (budget `3000` judgments each).
pub fn prove_iterate_class_nodes(tree: &[Node]) -> Option<IterateClassProof> {
    let mut ops = Vec::new();
    fast::read_term(tree, 0, 0, &mut ops)?;
    for policy in [
        IteratePolicy::Lazy,
        IteratePolicy::Constant,
        IteratePolicy::Early,
    ] {
        if let Some(proof) = attempt(&ops, policy, DEFAULT_LIMIT) {
            return Some(proof);
        }
    }
    None
}
