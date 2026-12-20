//! Shared IR, iterative reachable-subgraph pruner, and `BEndo` ASCII wire certificate emitter.
//!
//! Prunes an `IterProver` derivation table to the minimal reachable DAG from the root using an
//! explicit heap workstack (zero OS stack overflow), topologically renumbers value IDs, and
//! emits a single-line `BEndo` certificate accepted 1:1 by `lean/Theory/EndoClasses.lean`.

use crate::fast::TermOp;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EndoPolicy {
    Lazy,
    Constant,
    Early,
}

impl EndoPolicy {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Lazy => "lazy",
            Self::Constant => "constant",
            Self::Early => "early",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndoConfig {
    pub name: &'static str,
    pub policy: EndoPolicy,
    pub sink_collapse: bool,
    pub endo_mode: bool,
    pub limit: usize,
    pub max_pending: usize,
    pub probe_budget: usize,
}

const fn mk_cfg(
    name: &'static str,
    policy: EndoPolicy,
    sink_collapse: bool,
    endo_mode: bool,
    limit: usize,
    max_pending: usize,
    probe_budget: usize,
) -> EndoConfig {
    EndoConfig {
        name,
        policy,
        sink_collapse,
        endo_mode,
        limit,
        max_pending,
        probe_budget,
    }
}

/// Completed `EndoClasses` normalization proof with pruned `BEndo` wire certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EndoProof {
    pub config: &'static str,
    pub policy: EndoPolicy,
    pub values: usize,
    pub judgments: usize,
    pub invariants: usize,
    pub sink_collapses: usize,
    pub endo_widens: usize,
    pub cert: EndoCert,
}

/// Fast tier configs (`limit = 3_000`, `max_pending = 512`).
pub const FAST_CFGS: &[EndoConfig] = &[
    mk_cfg("v3_lazy_3k", EndoPolicy::Lazy, false, false, 3_000, 512, 0),
    mk_cfg(
        "v3_const_3k",
        EndoPolicy::Constant,
        false,
        false,
        3_000,
        512,
        0,
    ),
    mk_cfg(
        "v3_early_3k",
        EndoPolicy::Early,
        false,
        false,
        3_000,
        512,
        0,
    ),
];

/// Full cascade: fast tier (3k) -> Sink-Collapse (12k) -> Endo/Inter/S^(m) (15k) -> Deep (40k).
pub const FULL_CFGS: &[EndoConfig] = &[
    FAST_CFGS[0],
    FAST_CFGS[1],
    FAST_CFGS[2],
    mk_cfg(
        "v3_sink_lazy",
        EndoPolicy::Lazy,
        true,
        false,
        12_000,
        2_000,
        250,
    ),
    mk_cfg(
        "v3_sink_const",
        EndoPolicy::Constant,
        true,
        false,
        12_000,
        2_000,
        250,
    ),
    mk_cfg(
        "v3_sink_early",
        EndoPolicy::Early,
        true,
        false,
        12_000,
        2_000,
        250,
    ),
    mk_cfg(
        "v3_endo_const",
        EndoPolicy::Constant,
        true,
        true,
        15_000,
        2_000,
        300,
    ),
    mk_cfg(
        "v3_endo_early",
        EndoPolicy::Early,
        true,
        true,
        15_000,
        2_000,
        300,
    ),
    mk_cfg(
        "v3_deep_lazy_40k",
        EndoPolicy::Lazy,
        true,
        true,
        40_000,
        6_000,
        250,
    ),
    mk_cfg(
        "v3_deep_const_40k",
        EndoPolicy::Constant,
        true,
        true,
        40_000,
        6_000,
        250,
    ),
    mk_cfg(
        "v3_deep_early_40k",
        EndoPolicy::Early,
        true,
        true,
        40_000,
        6_000,
        250,
    ),
];

/// Wide deep tier (`limit = 150_000`, `endo_mode = false`) for large finite derivation DAGs.
pub const WIDE_CFGS: &[EndoConfig] = &[
    mk_cfg(
        "v3_wide_lazy_150k",
        EndoPolicy::Lazy,
        true,
        false,
        150_000,
        24_000,
        250,
    ),
    mk_cfg(
        "v3_wide_const_150k",
        EndoPolicy::Constant,
        true,
        false,
        150_000,
        24_000,
        250,
    ),
    mk_cfg(
        "v3_wide_early_150k",
        EndoPolicy::Early,
        true,
        false,
        150_000,
        24_000,
        250,
    ),
];

pub(crate) const VAL_N: u32 = 0;
pub(crate) const VAL_S: u32 = 1;
pub(crate) const VAL_ANY: u32 = 2;
pub(crate) const VAL_TOP: u32 = 3;
pub(crate) const VAL_E: u32 = 4;
pub(crate) const VAL_S2: u32 = 5;
pub(crate) const VAL_S3: u32 = 6;
pub(crate) const VAL_F: u32 = 7;
pub(crate) const VAL_E2: u32 = 8;
pub(crate) const VAL_F2: u32 = 9;
pub(crate) const VAL_E3: u32 = 10;
pub(crate) const VAL_E12: u32 = 11;

pub(crate) fn init_base_state() -> (Vec<Val>, HashMap<Val, u32>, HashMap<u32, NormRule>) {
    crate::endo_classes_union::init_base_state()
}

pub(crate) fn record_fast_sub(subs: &mut HashMap<(u32, u32), SubRule>, sub: u32, sup: u32) -> bool {
    let mut put = |u, v, r| {
        subs.entry((u, v)).or_insert(r);
    };
    if sub == sup {
        put(sub, sup, SubRule::Refl);
        return true;
    }
    if sup == VAL_TOP {
        put(sub, VAL_TOP, SubRule::ToTop);
        return true;
    }
    if sub == VAL_TOP {
        return false;
    }
    match (sub, sup) {
        (
            VAL_N | VAL_S | VAL_ANY | VAL_E | VAL_S2 | VAL_S3 | VAL_F | VAL_E2 | VAL_F2 | VAL_E3
            | VAL_E12,
            VAL_ANY,
        ) => put(sub, VAL_ANY, SubRule::ToAny),
        (VAL_S, VAL_E) => put(VAL_S, VAL_E, SubRule::SinkArr(VAL_S)),
        (VAL_E, VAL_S2) => {
            put(VAL_S, VAL_S, SubRule::Refl);
            put(VAL_S, VAL_E, SubRule::SinkArr(VAL_S));
            put(VAL_E, VAL_S2, SubRule::ArrCongr(VAL_S, VAL_S, VAL_S, VAL_E));
        }
        (VAL_S, VAL_S2) => {
            record_fast_sub(subs, VAL_S, VAL_E);
            record_fast_sub(subs, VAL_E, VAL_S2);
            subs.entry((VAL_S, VAL_S2)).or_insert(SubRule::Trans(VAL_E));
        }
        (VAL_S2, VAL_S3) => {
            record_fast_sub(subs, VAL_E, VAL_S2);
            subs.entry((VAL_S, VAL_S)).or_insert(SubRule::Refl);
            subs.entry((VAL_S2, VAL_S3))
                .or_insert(SubRule::ArrCongr(VAL_S, VAL_E, VAL_S, VAL_S2));
        }
        (VAL_S, VAL_S3) => {
            record_fast_sub(subs, VAL_S, VAL_S2);
            record_fast_sub(subs, VAL_S2, VAL_S3);
            subs.entry((VAL_S, VAL_S3))
                .or_insert(SubRule::Trans(VAL_S2));
        }
        (VAL_S, VAL_F) => put(VAL_S, VAL_F, SubRule::SinkArr(VAL_E)),
        (VAL_F, VAL_E) => {
            put(VAL_S, VAL_E, SubRule::SinkArr(VAL_S));
            put(VAL_S, VAL_S, SubRule::Refl);
            put(VAL_F, VAL_E, SubRule::ArrCongr(VAL_E, VAL_S, VAL_S, VAL_S));
        }
        (VAL_F, VAL_E2) => {
            put(VAL_E, VAL_E, SubRule::Refl);
            put(VAL_S, VAL_E, SubRule::SinkArr(VAL_S));
            put(VAL_F, VAL_E2, SubRule::ArrCongr(VAL_E, VAL_S, VAL_E, VAL_E));
        }
        (VAL_S, VAL_E2) => {
            record_fast_sub(subs, VAL_S, VAL_F);
            record_fast_sub(subs, VAL_F, VAL_E2);
            subs.entry((VAL_S, VAL_E2)).or_insert(SubRule::Trans(VAL_F));
        }
        (VAL_S, VAL_F2) => put(VAL_S, VAL_F2, SubRule::SinkArr(VAL_E2)),
        (VAL_F2, VAL_E3) => {
            record_fast_sub(subs, VAL_S, VAL_E2);
            subs.entry((VAL_E2, VAL_E2)).or_insert(SubRule::Refl);
            subs.entry((VAL_F2, VAL_E3))
                .or_insert(SubRule::ArrCongr(VAL_E2, VAL_S, VAL_E2, VAL_E2));
        }
        (VAL_S, VAL_E3) => {
            record_fast_sub(subs, VAL_S, VAL_F2);
            record_fast_sub(subs, VAL_F2, VAL_E3);
            subs.entry((VAL_S, VAL_E3))
                .or_insert(SubRule::Trans(VAL_F2));
        }
        (VAL_E12, VAL_E) => put(VAL_E12, VAL_E, SubRule::InterL(VAL_E, VAL_E2)),
        (VAL_E12, VAL_E2) => put(VAL_E12, VAL_E2, SubRule::InterR(VAL_E, VAL_E2)),
        (VAL_S, VAL_E12) | (VAL_F, VAL_E12) => {
            record_fast_sub(subs, sub, VAL_E);
            record_fast_sub(subs, sub, VAL_E2);
            subs.entry((sub, VAL_E12))
                .or_insert(SubRule::InterIntro(VAL_E, VAL_E2));
        }
        _ => return false,
    }
    true
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Expr {
    Var(u32),
    Lam(u32),
    App(u32, u32),
}

#[derive(Clone, Copy)]
pub(crate) struct ExprInfo {
    pub(crate) max_free: Option<u32>,
    pub(crate) uses_zero: bool,
    pub(crate) pos_church: bool,
    pub(crate) v0_in_fn: bool,
}

pub(crate) struct ExprArena {
    pub(crate) exprs: Vec<Expr>,
    pub(crate) info: Vec<ExprInfo>,
    ids: HashMap<Expr, u32>,
}

impl ExprArena {
    pub(crate) fn new() -> Self {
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
        if self.info[id as usize].max_free.is_none_or(|mf| target > mf) {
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

    fn has_var_in_fn(&self, id: u32, target: u32) -> bool {
        if self.info[id as usize].max_free.is_none_or(|mf| target > mf) {
            return false;
        }
        match self.exprs[id as usize] {
            Expr::Var(_) => false,
            Expr::Lam(b) => self.has_var_in_fn(b, target + 1),
            Expr::App(f, a) => {
                self.exprs[f as usize] == Expr::Var(target)
                    || self.has_var_in_fn(f, target)
                    || self.has_var_in_fn(a, target)
            }
        }
    }

    pub(crate) fn has_free_below(&self, id: u32, depth: u32) -> bool {
        if depth == 0 || self.info[id as usize].max_free.is_none() {
            return false;
        }
        match self.exprs[id as usize] {
            Expr::Var(i) => i < depth,
            Expr::Lam(b) => self.has_free_below(b, depth + 1),
            Expr::App(f, a) => self.has_free_below(f, depth) || self.has_free_below(a, depth),
        }
    }

    pub(crate) fn drop_below(&mut self, id: u32, d: u32, cutoff: u32) -> u32 {
        match self.exprs[id as usize] {
            Expr::Var(i) if i < cutoff => id,
            Expr::Var(i) => self.intern(Expr::Var(i - d)),
            Expr::Lam(b) => {
                let b2 = self.drop_below(b, d, cutoff + 1);
                self.intern(Expr::Lam(b2))
            }
            Expr::App(f, a) => {
                let f2 = self.drop_below(f, d, cutoff);
                let a2 = self.drop_below(a, d, cutoff);
                self.intern(Expr::App(f2, a2))
            }
        }
    }

    pub(crate) fn intern(&mut self, expr: Expr) -> u32 {
        if let Some(&id) = self.ids.get(&expr) {
            return id;
        }
        let info = match expr {
            Expr::Var(i) => ExprInfo {
                max_free: Some(i),
                uses_zero: i == 0,
                pos_church: false,
                v0_in_fn: false,
            },
            Expr::Lam(b) => ExprInfo {
                max_free: self.info[b as usize]
                    .max_free
                    .and_then(|m| m.checked_sub(1)),
                uses_zero: self.uses_var(b, 1),
                pos_church: self.is_pos_church(b),
                v0_in_fn: self.has_var_in_fn(b, 1),
            },
            Expr::App(f, a) => {
                let (fi, ai) = (self.info[f as usize], self.info[a as usize]);
                let max_free = match (fi.max_free, ai.max_free) {
                    (Some(x), Some(y)) => Some(x.max(y)),
                    (Some(x), None) | (None, Some(x)) => Some(x),
                    (None, None) => None,
                };
                ExprInfo {
                    max_free,
                    uses_zero: fi.uses_zero || ai.uses_zero,
                    pos_church: false,
                    v0_in_fn: self.exprs[f as usize] == Expr::Var(0) || fi.v0_in_fn || ai.v0_in_fn,
                }
            }
        };
        let id = self.exprs.len() as u32;
        self.exprs.push(expr);
        self.info.push(info);
        self.ids.insert(expr, id);
        id
    }

    pub(crate) fn load_ops(&mut self, ops: &[TermOp], pos: usize) -> Option<u32> {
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

    pub(crate) fn format_open_blc(&self, id: u32, out: &mut String) {
        match self.exprs[id as usize] {
            Expr::Lam(b) => {
                out.push_str("00");
                self.format_open_blc(b, out);
            }
            Expr::App(f, a) => {
                out.push_str("01");
                self.format_open_blc(f, out);
                self.format_open_blc(a, out);
            }
            Expr::Var(i) => {
                for _ in 0..=i {
                    out.push('1');
                }
                out.push('0');
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub(crate) enum Val {
    Number,
    Sink,
    Any,
    Top,
    Arr(u32, u32),
    Inter(u32, u32),
    Union(u32, u32),
    Constant(u32),
    Lambda(u32, Box<[u32]>),
    Iterate(u32),
}

#[derive(Clone, Debug)]
pub(crate) enum EvalWit {
    Var(u32),
    Num(u32),
    Top(u32),
    Const(u32, Box<EvalWit>),
    Lam(u32),
    Early(u32, Vec<EvalWit>),
    App(Box<EvalWit>, Box<EvalWit>, u32),
    Sub(Box<EvalWit>, u32),
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum NormRule {
    Base,
    Const(u32),
    Lam(u32),
    InterL(u32),
    Union(u32, u32),
}

#[derive(Clone, Copy, Debug)]
#[allow(dead_code)]
pub(crate) enum SubRule {
    Refl,
    Trans(u32),
    ToAny,
    ToTop,
    SinkArr(u32),
    ArrCongr(u32, u32, u32, u32),
    LamIter,
    SinkCollapse,
    ArrIntro(u32, u32, u32),
    InterL(u32, u32),
    InterR(u32, u32),
    InterIntro(u32, u32),
    UnionL(u32, u32),
    UnionR(u32, u32),
    UnionElim(u32, u32),
}

#[derive(Clone, Debug)]
pub(crate) enum AppRule {
    Sink,
    NumNum,
    NumIter,
    NumIterSelf,
    Const(u32),
    Arr(u32, u32),
    Sub(u32, u32, u32),
    Lam(EvalWit),
    Iter(u32, u32, u32),
    UnionL(u32, u32, u32, u32),
    UnionR(u32, u32, u32, u32),
}

/// Reachable-subgraph-pruned `BEndo` wire certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EndoCert {
    pub bits: String,
    pub wire: String,
    pub pruned_vals: usize,
    pub pruned_steps: usize,
}

#[derive(Clone)]
pub(crate) enum RawStep {
    Norm(u32, NormRule),
    Sub(u32, u32, SubRule),
    App(u32, u32, u32, AppRule),
}

pub(crate) enum Visit {
    Norm(u32),
    Sub(u32, u32),
    App(u32, u32),
    Emit(RawStep),
}

fn mark_val(nodes: &[Val], used: &mut HashSet<u32>, root: u32) {
    let mut stack = vec![root];
    while let Some(v) = stack.pop() {
        if !used.insert(v) {
            continue;
        }
        match &nodes[v as usize] {
            Val::Number | Val::Sink | Val::Any | Val::Top => {}
            Val::Arr(d, c) | Val::Inter(d, c) | Val::Union(d, c) => {
                stack.push(*d);
                stack.push(*c);
            }
            Val::Constant(b) | Val::Iterate(b) => stack.push(*b),
            Val::Lambda(_, env) => stack.extend_from_slice(env),
        }
    }
}

fn collect_wit(
    nodes: &[Val],
    w: &EvalWit,
    env: &[u32],
    used: &mut HashSet<u32>,
    tasks: &mut Vec<Visit>,
) -> u32 {
    match w {
        EvalWit::Var(i) => {
            let v = env[*i as usize];
            mark_val(nodes, used, v);
            v
        }
        EvalWit::Num(id) | EvalWit::Top(id) | EvalWit::Lam(id) => {
            mark_val(nodes, used, *id);
            *id
        }
        EvalWit::Const(id, bw) => {
            mark_val(nodes, used, *id);
            collect_wit(nodes, bw, env, used, tasks);
            *id
        }
        EvalWit::Early(id, caps) => {
            mark_val(nodes, used, *id);
            for c in caps {
                collect_wit(nodes, c, env, used, tasks);
            }
            *id
        }
        EvalWit::App(fw, aw, res) => {
            let f = collect_wit(nodes, fw, env, used, tasks);
            let a = collect_wit(nodes, aw, env, used, tasks);
            tasks.push(Visit::App(f, a));
            mark_val(nodes, used, *res);
            *res
        }
        EvalWit::Sub(inner, to_id) => {
            let from = collect_wit(nodes, inner, env, used, tasks);
            tasks.push(Visit::Sub(from, *to_id));
            mark_val(nodes, used, *to_id);
            *to_id
        }
    }
}

fn write_wit(w: &EvalWit, r: &HashMap<u32, usize>, out: &mut String) {
    match w {
        EvalWit::Var(i) => {
            let _ = write!(out, " v {i}");
        }
        EvalWit::Num(id) => {
            let _ = write!(out, " n {}", r[id]);
        }
        EvalWit::Top(id) => {
            let _ = write!(out, " t {}", r[id]);
        }
        EvalWit::Const(id, bw) => {
            let _ = write!(out, " c {}", r[id]);
            write_wit(bw, r, out);
        }
        EvalWit::Lam(id) => {
            let _ = write!(out, " l {}", r[id]);
        }
        EvalWit::Early(id, caps) => {
            let _ = write!(out, " e {} {}", r[id], caps.len());
            for c in caps {
                write_wit(c, r, out);
            }
        }
        EvalWit::App(fw, aw, res) => {
            let _ = write!(out, " a {}", r[res]);
            write_wit(fw, r, out);
            write_wit(aw, r, out);
        }
        EvalWit::Sub(inner, to_id) => {
            let _ = write!(out, " s {}", r[to_id]);
            write_wit(inner, r, out);
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn build_endo_cert(
    bits: String,
    arena: &ExprArena,
    nodes: &[Val],
    norm_proofs: &HashMap<u32, NormRule>,
    sub_proofs: &HashMap<(u32, u32), SubRule>,
    app_proofs: &HashMap<(u32, u32), (u32, AppRule)>,
    root_val: u32,
    root_wit: &EvalWit,
) -> EndoCert {
    let (mut used, mut s_norm, mut s_sub, mut s_app) = (
        HashSet::new(),
        HashSet::new(),
        HashSet::new(),
        HashSet::new(),
    );
    let mut steps = Vec::new();
    let mut tasks = vec![Visit::Norm(root_val)];
    collect_wit(nodes, root_wit, &[], &mut used, &mut tasks);

    while let Some(task) = tasks.pop() {
        match task {
            Visit::Emit(s) => steps.push(s),
            Visit::Norm(v) => {
                if !s_norm.insert(v) {
                    continue;
                }
                mark_val(nodes, &mut used, v);
                let rule = norm_proofs[&v];
                tasks.push(Visit::Emit(RawStep::Norm(v, rule)));
                match rule {
                    NormRule::Base => {}
                    NormRule::Const(b) | NormRule::InterL(b) => tasks.push(Visit::Norm(b)),
                    NormRule::Lam(y) => {
                        mark_val(nodes, &mut used, VAL_S);
                        tasks.push(Visit::Norm(y));
                        tasks.push(Visit::App(v, VAL_S));
                    }
                    NormRule::Union(a, b) => {
                        tasks.push(Visit::Norm(b));
                        tasks.push(Visit::Norm(a));
                    }
                }
            }
            Visit::Sub(u, v) => {
                if !s_sub.insert((u, v)) {
                    continue;
                }
                mark_val(nodes, &mut used, u);
                mark_val(nodes, &mut used, v);
                let rule = sub_proofs[&(u, v)];
                tasks.push(Visit::Emit(RawStep::Sub(u, v, rule)));
                match rule {
                    SubRule::Refl
                    | SubRule::LamIter
                    | SubRule::ToTop
                    | SubRule::InterL(..)
                    | SubRule::InterR(..)
                    | SubRule::UnionL(..)
                    | SubRule::UnionR(..) => {}
                    SubRule::Trans(m) => {
                        tasks.push(Visit::Sub(m, v));
                        tasks.push(Visit::Sub(u, m));
                    }
                    SubRule::ToAny => tasks.push(Visit::Norm(u)),
                    SubRule::SinkArr(d) => {
                        mark_val(nodes, &mut used, VAL_S);
                        tasks.push(Visit::Norm(d));
                    }
                    SubRule::ArrCongr(d1, c1, d2, c2) => {
                        tasks.push(Visit::Sub(c1, c2));
                        tasks.push(Visit::Sub(d2, d1));
                    }
                    SubRule::SinkCollapse => {
                        mark_val(nodes, &mut used, VAL_ANY);
                        mark_val(nodes, &mut used, VAL_S);
                        tasks.push(Visit::App(u, VAL_ANY));
                    }
                    SubRule::ArrIntro(d, c, r) => {
                        mark_val(nodes, &mut used, VAL_S);
                        if d != VAL_S && d != VAL_ANY && d != VAL_TOP {
                            tasks.push(Visit::Sub(VAL_S, d));
                        }
                        tasks.push(Visit::Norm(c));
                        tasks.push(Visit::App(u, d));
                        tasks.push(Visit::Sub(r, c));
                    }
                    SubRule::InterIntro(a, b) => {
                        tasks.push(Visit::Sub(u, b));
                        tasks.push(Visit::Sub(u, a));
                    }
                    SubRule::UnionElim(a, b) => {
                        tasks.push(Visit::Sub(b, v));
                        tasks.push(Visit::Sub(a, v));
                    }
                }
            }
            Visit::App(f, x) => {
                if !s_app.insert((f, x)) {
                    continue;
                }
                mark_val(nodes, &mut used, f);
                mark_val(nodes, &mut used, x);
                let (y, rule) = app_proofs[&(f, x)].clone();
                mark_val(nodes, &mut used, y);
                tasks.push(Visit::Emit(RawStep::App(f, x, y, rule.clone())));
                match rule {
                    AppRule::Sink => tasks.push(Visit::Norm(x)),
                    AppRule::NumNum
                    | AppRule::NumIter
                    | AppRule::NumIterSelf
                    | AppRule::Const(_) => {}
                    AppRule::Arr(d, _) => tasks.push(Visit::Sub(x, d)),
                    AppRule::Sub(f2, x2, y2) => {
                        tasks.push(Visit::Sub(y2, y));
                        tasks.push(Visit::App(f2, x2));
                        tasks.push(Visit::Sub(x, x2));
                        tasks.push(Visit::Sub(f, f2));
                    }
                    AppRule::Lam(ref wit) => {
                        if let Val::Lambda(_, env) = &nodes[f as usize] {
                            let mut ext = Vec::with_capacity(1 + env.len());
                            ext.push(x);
                            ext.extend_from_slice(env);
                            collect_wit(nodes, wit, &ext, &mut used, &mut tasks);
                        }
                    }
                    AppRule::Iter(g, y0, gz) => {
                        tasks.push(Visit::Sub(gz, y));
                        tasks.push(Visit::App(g, y));
                        tasks.push(Visit::Sub(y0, y));
                        tasks.push(Visit::App(g, x));
                    }
                    AppRule::UnionL(a, b, ya, yb) => {
                        crate::endo_classes_union::visit_app_union(
                            false, f, x, y, a, b, ya, yb, &mut tasks,
                        );
                    }
                    AppRule::UnionR(a, b, ya, yb) => {
                        crate::endo_classes_union::visit_app_union(
                            true, f, x, y, a, b, ya, yb, &mut tasks,
                        );
                    }
                }
            }
        }
    }

    let mut ordered: Vec<u32> = used.into_iter().collect();
    ordered.sort_unstable();
    let r: HashMap<u32, usize> = ordered.iter().enumerate().map(|(i, &v)| (v, i)).collect();

    let mut wire = String::with_capacity(256 + steps.len() * 16);
    let _ = write!(wire, "BEndo {bits} {}", ordered.len());
    for &old in &ordered {
        match &nodes[old as usize] {
            Val::Number => wire.push_str(" N"),
            Val::Sink => wire.push_str(" S"),
            Val::Any => wire.push_str(" A"),
            Val::Top => wire.push_str(" T"),
            Val::Arr(d, c) => {
                let _ = write!(wire, " R {} {}", r[d], r[c]);
            }
            Val::Inter(a, b) => {
                let _ = write!(wire, " & {} {}", r[a], r[b]);
            }
            Val::Union(a, b) => {
                let _ = write!(wire, " | {} {}", r[a], r[b]);
            }
            Val::Constant(b) => {
                let _ = write!(wire, " C {}", r[b]);
            }
            Val::Lambda(body, env) => {
                wire.push_str(" L ");
                arena.format_open_blc(*body, &mut wire);
                let _ = write!(wire, " {}", env.len());
                for e in env.iter() {
                    let _ = write!(wire, " {}", r[e]);
                }
            }
            Val::Iterate(g) => {
                let _ = write!(wire, " I {}", r[g]);
            }
        }
    }
    let _ = write!(wire, " {}", steps.len());
    for step in &steps {
        match step {
            RawStep::Norm(v, NormRule::Base) => {
                let _ = write!(wire, " nb {}", r[v]);
            }
            RawStep::Norm(v, NormRule::Const(b)) => {
                let _ = write!(wire, " nc {} {}", r[v], r[b]);
            }
            RawStep::Norm(v, NormRule::Lam(y)) => {
                let _ = write!(wire, " nl {} {} {}", r[v], r[&VAL_S], r[y]);
            }
            RawStep::Norm(v, NormRule::InterL(a)) => {
                let _ = write!(wire, " ni {} {}", r[v], r[a]);
            }
            RawStep::Norm(v, NormRule::Union(a, b)) => {
                crate::endo_classes_union::write_norm_union(*v, *a, *b, &r, &mut wire);
            }
            RawStep::Sub(u, _, SubRule::Refl) => {
                let _ = write!(wire, " sr {}", r[u]);
            }
            RawStep::Sub(u, v, SubRule::Trans(m)) => {
                let _ = write!(wire, " st {} {} {}", r[u], r[m], r[v]);
            }
            RawStep::Sub(u, v, SubRule::ToAny) => {
                let _ = write!(wire, " sa {} {}", r[u], r[v]);
            }
            RawStep::Sub(u, v, SubRule::ToTop) => {
                let _ = write!(wire, " sp {} {}", r[u], r[v]);
            }
            RawStep::Sub(u, v, SubRule::SinkArr(d)) => {
                let _ = write!(wire, " ss {} {} {} {}", r[u], r[v], r[d], r[&VAL_S]);
            }
            RawStep::Sub(u, v, SubRule::ArrCongr(d1, c1, d2, c2)) => {
                let _ = write!(
                    wire,
                    " sg {} {} {} {} {} {}",
                    r[u], r[v], r[d1], r[c1], r[d2], r[c2]
                );
            }
            RawStep::Sub(u, v, SubRule::LamIter) => {
                let _ = write!(wire, " si {} {}", r[u], r[v]);
            }
            RawStep::Sub(u, v, SubRule::SinkCollapse) => {
                let _ = write!(wire, " sc {} {} {}", r[u], r[&VAL_ANY], r[v]);
            }
            RawStep::Sub(u, v, SubRule::ArrIntro(d, c, res)) => {
                let _ = write!(
                    wire,
                    " sn {} {} {} {} {} {}",
                    r[u], r[v], r[d], r[c], r[res], r[&VAL_S]
                );
            }
            RawStep::Sub(u, _, SubRule::InterL(a, b)) => {
                let _ = write!(wire, " il {} {} {}", r[u], r[a], r[b]);
            }
            RawStep::Sub(u, _, SubRule::InterR(a, b)) => {
                let _ = write!(wire, " ir {} {} {}", r[u], r[a], r[b]);
            }
            RawStep::Sub(u, v, SubRule::InterIntro(a, b)) => {
                let _ = write!(wire, " ii {} {} {} {}", r[u], r[v], r[a], r[b]);
            }
            RawStep::Sub(
                u,
                v,
                rule @ (SubRule::UnionL(..) | SubRule::UnionR(..) | SubRule::UnionElim(..)),
            ) => {
                crate::endo_classes_union::write_sub_union(*u, *v, *rule, &r, &mut wire);
            }
            RawStep::App(f, x, _, AppRule::Sink) => {
                let _ = write!(wire, " as {} {}", r[f], r[x]);
            }
            RawStep::App(f, _, _, AppRule::NumNum) => {
                let _ = write!(wire, " an {}", r[f]);
            }
            RawStep::App(f, x, y, AppRule::NumIter) => {
                let _ = write!(wire, " ai {} {} {}", r[f], r[x], r[y]);
            }
            RawStep::App(f, x, _, AppRule::NumIterSelf) => {
                let _ = write!(wire, " ap {} {}", r[f], r[x]);
            }
            RawStep::App(f, x, _, AppRule::Const(b)) => {
                let _ = write!(wire, " ac {} {} {}", r[f], r[b], r[x]);
            }
            RawStep::App(f, x, _, AppRule::Arr(d, c)) => {
                let _ = write!(wire, " ar {} {} {} {}", r[f], r[d], r[c], r[x]);
            }
            RawStep::App(f, x, y, AppRule::Sub(f2, x2, y2)) => {
                let _ = write!(
                    wire,
                    " au {} {} {} {} {} {}",
                    r[f], r[x], r[f2], r[x2], r[y2], r[y]
                );
            }
            RawStep::App(f, x, y, AppRule::Lam(wit)) => {
                let _ = write!(wire, " al {} {} {}", r[f], r[x], r[y]);
                write_wit(wit, &r, &mut wire);
            }
            RawStep::App(f, x, y, AppRule::Iter(g, y0, gz)) => {
                let _ = write!(
                    wire,
                    " at {} {} {} {} {} {}",
                    r[f], r[g], r[x], r[y0], r[y], r[gz]
                );
            }
            RawStep::App(f, x, y, AppRule::UnionL(a, b, ya, yb)) => {
                crate::endo_classes_union::write_app_union(
                    false, *f, *x, *y, *a, *b, *ya, *yb, &r, &mut wire,
                );
            }
            RawStep::App(f, x, y, AppRule::UnionR(a, b, ya, yb)) => {
                crate::endo_classes_union::write_app_union(
                    true, *f, *x, *y, *a, *b, *ya, *yb, &r, &mut wire,
                );
            }
        }
    }
    let _ = write!(wire, " {}", r[&root_val]);
    write_wit(root_wit, &r, &mut wire);
    EndoCert {
        bits,
        wire,
        pruned_vals: ordered.len(),
        pruned_steps: steps.len(),
    }
}
