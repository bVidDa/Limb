//! Shared IR, iterative reachable-subgraph pruner, and `BEndo` ASCII wire certificate emitter.
//!
//! Prunes an `IterProver` derivation table to the minimal reachable DAG from the root using an
//! explicit heap workstack (zero OS stack overflow), topologically renumbers value IDs, and
//! emits a single-line `BEndo` certificate accepted 1:1 by `lean/Theory/EndoClasses.lean`.

use crate::fast::TermOp;
use std::collections::{HashMap, HashSet};
use std::fmt::Write;

pub(crate) const VAL_N: u32 = 0;
pub(crate) const VAL_S: u32 = 1;
pub(crate) const VAL_ANY: u32 = 2;
pub(crate) const VAL_E: u32 = 3;
pub(crate) const VAL_F: u32 = 4;
pub(crate) const VAL_E2: u32 = 5;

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
    Endo,
    FEndo,
    E2,
    Constant(u32),
    Lambda(u32, Box<[u32]>),
    Iterate(u32),
}

#[derive(Clone, Debug)]
pub(crate) enum EvalWit {
    Var(u32),
    Num(u32),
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
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum SubRule {
    Refl,
    Trans(u32),
    ToAny,
    SinkArr(u32),
    ArrCongr(u32, u32, u32, u32),
    LamIter,
    SinkCollapse,
    ArrIntro(u32, u32, u32),
}

#[derive(Clone, Debug)]
pub(crate) enum AppRule {
    Sink,
    NumNum,
    NumIter,
    NumIterSelf,
    Const(u32),
    Arr(u32, u32),
    Lam(EvalWit),
    Iter(u32, u32, u32),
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
enum RawStep {
    Norm(u32, NormRule),
    Sub(u32, u32, SubRule),
    App(u32, u32, u32, AppRule),
}

enum Visit {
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
            Val::Number | Val::Sink | Val::Any => {}
            Val::Endo => stack.push(VAL_S),
            Val::FEndo => {
                stack.push(VAL_E);
                stack.push(VAL_S);
            }
            Val::E2 => stack.push(VAL_E),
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
        EvalWit::Num(id) | EvalWit::Lam(id) => {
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

fn write_wit(w: &EvalWit, remap: &HashMap<u32, usize>, out: &mut String) {
    match w {
        EvalWit::Var(i) => {
            let _ = write!(out, " v {i}");
        }
        EvalWit::Num(id) => {
            let _ = write!(out, " n {}", remap[id]);
        }
        EvalWit::Const(id, bw) => {
            let _ = write!(out, " c {}", remap[id]);
            write_wit(bw, remap, out);
        }
        EvalWit::Lam(id) => {
            let _ = write!(out, " l {}", remap[id]);
        }
        EvalWit::Early(id, caps) => {
            let _ = write!(out, " e {} {}", remap[id], caps.len());
            for c in caps {
                write_wit(c, remap, out);
            }
        }
        EvalWit::App(fw, aw, res) => {
            let _ = write!(out, " a {}", remap[res]);
            write_wit(fw, remap, out);
            write_wit(aw, remap, out);
        }
        EvalWit::Sub(inner, to_id) => {
            let _ = write!(out, " s {}", remap[to_id]);
            write_wit(inner, remap, out);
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
                    NormRule::Const(b) => tasks.push(Visit::Norm(b)),
                    NormRule::Lam(y) => {
                        mark_val(nodes, &mut used, VAL_S);
                        tasks.push(Visit::Norm(y));
                        tasks.push(Visit::App(v, VAL_S));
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
                    SubRule::Refl | SubRule::LamIter => {}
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
                        if d != VAL_S && d != VAL_ANY {
                            tasks.push(Visit::Sub(VAL_S, d));
                        }
                        tasks.push(Visit::Norm(c));
                        tasks.push(Visit::App(u, d));
                        tasks.push(Visit::Sub(r, c));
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
            Val::Endo => {
                let s = r[&VAL_S];
                let _ = write!(wire, " R {s} {s}");
            }
            Val::FEndo => {
                let _ = write!(wire, " R {} {}", r[&VAL_E], r[&VAL_S]);
            }
            Val::E2 => {
                let e = r[&VAL_E];
                let _ = write!(wire, " R {e} {e}");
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
            RawStep::Sub(u, _, SubRule::Refl) => {
                let _ = write!(wire, " sr {}", r[u]);
            }
            RawStep::Sub(u, v, SubRule::Trans(m)) => {
                let _ = write!(wire, " st {} {} {}", r[u], r[m], r[v]);
            }
            RawStep::Sub(u, v, SubRule::ToAny) => {
                let _ = write!(wire, " sa {} {}", r[u], r[v]);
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
