//! Pure-beta iterative higher-order `EndoClasses` normalization prover (`Lazy`/`Constant`/`Early`
//! + Sink-Collapse + certified endomorphisms `E`/`F`/`E2` + `Iterate` widening).
//!
//! Uses an explicit heap workstack (zero OS stack overflow at `limit = 40_000`) and emits
//! reachable-subgraph-pruned topological `BEndo` wire certificates verified 1:1 by
//! `lean/Theory/EndoClasses.lean::verifyBlcEndo`. `wasm32`-clean, zero floats.

use crate::endo_classes_cert::{
    build_endo_cert, AppRule, EndoCert, EvalWit, Expr, ExprArena, NormRule, SubRule, Val, VAL_ANY,
    VAL_E, VAL_E2, VAL_F, VAL_N, VAL_S,
};
use crate::fast;
use limb_codec::{blc, Node};
use std::collections::{HashMap, HashSet};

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
    mk_cfg("v2_lazy_3k", EndoPolicy::Lazy, false, false, 3_000, 512, 0),
    mk_cfg(
        "v2_const_3k",
        EndoPolicy::Constant,
        false,
        false,
        3_000,
        512,
        0,
    ),
    mk_cfg(
        "v2_early_3k",
        EndoPolicy::Early,
        false,
        false,
        3_000,
        512,
        0,
    ),
];

/// Full cascade: fast tier (3k) -> Sink-Collapse (12k) -> Endo/E2 (15k) -> Deep tier (40k).
pub const FULL_CFGS: &[EndoConfig] = &[
    FAST_CFGS[0],
    FAST_CFGS[1],
    FAST_CFGS[2],
    mk_cfg(
        "v2_sink_lazy",
        EndoPolicy::Lazy,
        true,
        false,
        12_000,
        2_000,
        250,
    ),
    mk_cfg(
        "v2_sink_const",
        EndoPolicy::Constant,
        true,
        false,
        12_000,
        2_000,
        250,
    ),
    mk_cfg(
        "v2_sink_early",
        EndoPolicy::Early,
        true,
        false,
        12_000,
        2_000,
        250,
    ),
    mk_cfg(
        "v2_endo_const",
        EndoPolicy::Constant,
        true,
        true,
        15_000,
        2_000,
        300,
    ),
    mk_cfg(
        "v2_endo_early",
        EndoPolicy::Early,
        true,
        true,
        15_000,
        2_000,
        300,
    ),
    mk_cfg(
        "v2_deep_lazy_40k",
        EndoPolicy::Lazy,
        true,
        true,
        40_000,
        6_000,
        250,
    ),
    mk_cfg(
        "v2_deep_const_40k",
        EndoPolicy::Constant,
        true,
        true,
        40_000,
        6_000,
        250,
    ),
    mk_cfg(
        "v2_deep_early_40k",
        EndoPolicy::Early,
        true,
        true,
        40_000,
        6_000,
        250,
    ),
];

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum MemoKey {
    Normal(u32),
    App(u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EvalErr {
    Unknown,
    AbortProbe,
}

enum Frame {
    Eval(u32, Box<[u32]>),
    AfterConst,
    AfterAppLeft(u32, Box<[u32]>),
    AfterAppRight(u32, EvalWit),
    AfterAppFinish(EvalWit, EvalWit),
    PrepWalk(u32, u32, Box<[u32]>, usize),
    PrepAfterCapture(u32, usize),
    PrepAfterLam(usize),
    PrepAfterAppLeft(u32, u32, Box<[u32]>, usize),
    PrepAfterAppRight(u32, usize),
    PrepFinishLam(usize),
    NormalStart(u32),
    NormalAfterApply(MemoKey, u32),
    NormalFinish(MemoKey, u32, NormRule),
    ApplyStart(u32, u32),
    ApplyAfterRigidNorm(MemoKey, u32, u32),
    ApplyFinish(MemoKey, u32, u32),
    IterAfterY(MemoKey, u32, u32, u32),
    IterAfterZ(MemoKey, u32, u32, u32, u32),
    IterAfterEnlarge(MemoKey, u32, u32, u32, u32, u32),
}

struct PrepState {
    captures: Vec<u32>,
    cap_wits: Vec<EvalWit>,
    expr_stack: Vec<u32>,
}

struct IterProver {
    arena: ExprArena,
    cfg: EndoConfig,
    nodes: Vec<Val>,
    ids: HashMap<Val, u32>,
    table: HashMap<MemoKey, u32>,
    pending: HashSet<MemoKey>,
    norm_proofs: HashMap<u32, NormRule>,
    sub_proofs: HashMap<(u32, u32), SubRule>,
    app_proofs: HashMap<(u32, u32), (u32, AppRule)>,
    invariants: usize,
    sink_collapses: usize,
    endo_widens: usize,
    sink_cache: HashMap<u32, bool>,
    endo_cache: HashMap<(u32, u32), bool>,
    probing: bool,
    probe_depth: usize,
    probe_budget: usize,
}

impl IterProver {
    fn new(arena: ExprArena, cfg: EndoConfig) -> Self {
        let nodes = vec![
            Val::Number,
            Val::Sink,
            Val::Any,
            Val::Endo,
            Val::FEndo,
            Val::E2,
        ];
        let ids = nodes
            .iter()
            .enumerate()
            .map(|(i, v)| (v.clone(), i as u32))
            .collect();
        let norm_proofs = [VAL_N, VAL_S, VAL_ANY, VAL_E, VAL_F, VAL_E2]
            .into_iter()
            .map(|b| (b, NormRule::Base))
            .collect();
        Self {
            arena,
            cfg,
            nodes,
            ids,
            table: HashMap::new(),
            pending: HashSet::new(),
            norm_proofs,
            sub_proofs: HashMap::new(),
            app_proofs: HashMap::new(),
            invariants: 0,
            sink_collapses: 0,
            endo_widens: 0,
            sink_cache: HashMap::new(),
            endo_cache: HashMap::new(),
            probing: false,
            probe_depth: 0,
            probe_budget: 0,
        }
    }

    fn err(&self) -> EvalErr {
        if self.probing {
            EvalErr::AbortProbe
        } else {
            EvalErr::Unknown
        }
    }

    fn intern_val(&mut self, v: Val) -> Result<u32, EvalErr> {
        if let Some(&id) = self.ids.get(&v) {
            return Ok(id);
        }
        if self.nodes.len() >= 3 * self.cfg.limit {
            return Err(self.err());
        }
        let id = self.nodes.len() as u32;
        self.ids.insert(v.clone(), id);
        self.nodes.push(v);
        Ok(id)
    }

    fn record_sub(&mut self, u: u32, v: u32, rule: SubRule) {
        self.sub_proofs.entry((u, v)).or_insert(rule);
    }

    fn record_fast_sub(&mut self, sub: u32, sup: u32) -> bool {
        if sub == sup {
            self.record_sub(sub, sup, SubRule::Refl);
            return true;
        }
        match (sub, sup) {
            (VAL_N | VAL_S | VAL_ANY | VAL_E | VAL_F | VAL_E2, VAL_ANY) => {
                self.record_sub(sub, VAL_ANY, SubRule::ToAny);
                true
            }
            (VAL_S, VAL_E) => {
                self.record_sub(VAL_S, VAL_E, SubRule::SinkArr(VAL_S));
                true
            }
            (VAL_S, VAL_F) => {
                self.record_sub(VAL_S, VAL_F, SubRule::SinkArr(VAL_E));
                true
            }
            (VAL_F, VAL_E) => {
                self.record_sub(VAL_S, VAL_E, SubRule::SinkArr(VAL_S));
                self.record_sub(VAL_S, VAL_S, SubRule::Refl);
                self.record_sub(VAL_F, VAL_E, SubRule::ArrCongr(VAL_E, VAL_S, VAL_S, VAL_S));
                true
            }
            (VAL_F, VAL_E2) => {
                self.record_sub(VAL_E, VAL_E, SubRule::Refl);
                self.record_sub(VAL_S, VAL_E, SubRule::SinkArr(VAL_S));
                self.record_sub(VAL_F, VAL_E2, SubRule::ArrCongr(VAL_E, VAL_S, VAL_E, VAL_E));
                true
            }
            (VAL_S, VAL_E2) => {
                self.record_fast_sub(VAL_S, VAL_F);
                self.record_fast_sub(VAL_F, VAL_E2);
                self.record_sub(VAL_S, VAL_E2, SubRule::Trans(VAL_F));
                true
            }
            _ => false,
        }
    }

    fn is_lam_val(&self, v: u32) -> bool {
        matches!(
            self.nodes[v as usize],
            Val::Lambda(..) | Val::Constant(_) | Val::Iterate(_)
        )
    }

    fn check_budget(&self, key: MemoKey) -> Result<(), EvalErr> {
        if self.pending.contains(&key)
            || self.pending.len() + self.table.len() >= self.cfg.limit
            || self.pending.len() >= self.cfg.max_pending
        {
            return Err(self.err());
        }
        Ok(())
    }

    fn finish_app(
        &mut self,
        key: MemoKey,
        f: u32,
        x: u32,
        y: u32,
        rule: AppRule,
        lp: &mut Vec<MemoKey>,
    ) {
        self.pending.remove(&key);
        lp.pop();
        self.app_proofs.entry((f, x)).or_insert((y, rule));
        if x != VAL_ANY {
            self.table.insert(key, y);
        }
    }

    fn push_lam(
        &mut self,
        lam_id: u32,
        body: u32,
        base_wit: EvalWit,
        vals: &mut Vec<u32>,
        wits: &mut Vec<EvalWit>,
    ) {
        if self.cfg.sink_collapse
            && !self.arena.info[body as usize].v0_in_fn
            && self.probe_sink(lam_id)
        {
            self.record_sub(lam_id, VAL_S, SubRule::SinkCollapse);
            vals.push(VAL_S);
            wits.push(EvalWit::Sub(Box::new(base_wit), VAL_S));
        } else {
            vals.push(lam_id);
            wits.push(base_wit);
        }
    }

    fn run_frames(&mut self, initial: Vec<Frame>) -> Result<(u32, Option<EvalWit>), EvalErr> {
        let mut stack = initial;
        let (mut vals, mut wits, mut preps, mut lp) =
            (Vec::new(), Vec::new(), Vec::<PrepState>::new(), Vec::new());

        let res: Result<(u32, Option<EvalWit>), EvalErr> = (|| {
            while let Some(frame) = stack.pop() {
                match frame {
                    Frame::Eval(eid, env) => match self.arena.exprs[eid as usize] {
                        Expr::Var(i) => {
                            let v = *env.get(i as usize).ok_or_else(|| self.err())?;
                            vals.push(v);
                            wits.push(EvalWit::Var(i));
                        }
                        Expr::Lam(b) => {
                            if self.arena.info[eid as usize].pos_church {
                                vals.push(VAL_N);
                                wits.push(EvalWit::Num(VAL_N));
                                continue;
                            }
                            if self.cfg.policy != EndoPolicy::Lazy
                                && !self.arena.info[b as usize].uses_zero
                            {
                                let dropped = self.arena.drop_below(b, 1, 0);
                                stack.push(Frame::AfterConst);
                                stack.push(Frame::Eval(dropped, env));
                                continue;
                            }
                            if self.cfg.policy == EndoPolicy::Early {
                                let slot = preps.len();
                                preps.push(PrepState {
                                    captures: Vec::new(),
                                    cap_wits: Vec::new(),
                                    expr_stack: Vec::new(),
                                });
                                stack.push(Frame::PrepFinishLam(slot));
                                stack.push(Frame::PrepWalk(b, 1, env, slot));
                                continue;
                            }
                            let w = self.arena.info[eid as usize]
                                .max_free
                                .map_or(0, |m| m as usize + 1);
                            let sub_env = env
                                .get(..w)
                                .ok_or_else(|| self.err())?
                                .to_vec()
                                .into_boxed_slice();
                            let lam_id = self.intern_val(Val::Lambda(b, sub_env))?;
                            self.push_lam(lam_id, b, EvalWit::Lam(lam_id), &mut vals, &mut wits);
                        }
                        Expr::App(f, a) => {
                            stack.push(Frame::AfterAppLeft(a, env.clone()));
                            stack.push(Frame::Eval(f, env));
                        }
                    },
                    Frame::AfterConst => {
                        let (x, bw) = (vals.pop().unwrap(), wits.pop().unwrap());
                        let cid = self.intern_val(Val::Constant(x))?;
                        let base_wit = EvalWit::Const(cid, Box::new(bw));
                        if self.cfg.sink_collapse && x == VAL_S {
                            self.sink_collapses += 1;
                            self.app_proofs
                                .entry((cid, VAL_ANY))
                                .or_insert((VAL_S, AppRule::Const(VAL_S)));
                            self.record_sub(cid, VAL_S, SubRule::SinkCollapse);
                            vals.push(VAL_S);
                            wits.push(EvalWit::Sub(Box::new(base_wit), VAL_S));
                        } else {
                            vals.push(cid);
                            wits.push(base_wit);
                        }
                    }
                    Frame::AfterAppLeft(a, env) => {
                        let (fv, fw) = (vals.pop().unwrap(), wits.pop().unwrap());
                        stack.push(Frame::AfterAppRight(fv, fw));
                        stack.push(Frame::Eval(a, env));
                    }
                    Frame::AfterAppRight(fv, fw) => {
                        let (av, aw) = (vals.pop().unwrap(), wits.pop().unwrap());
                        stack.push(Frame::AfterAppFinish(fw, aw));
                        stack.push(Frame::ApplyStart(fv, av));
                    }
                    Frame::AfterAppFinish(fw, aw) => {
                        let res_v = vals.pop().unwrap();
                        vals.push(res_v);
                        wits.push(EvalWit::App(Box::new(fw), Box::new(aw), res_v));
                    }
                    Frame::PrepWalk(u, depth, env, slot) => {
                        if !self.arena.has_free_below(u, depth) {
                            let dropped = self.arena.drop_below(u, depth, 0);
                            stack.push(Frame::PrepAfterCapture(depth, slot));
                            stack.push(Frame::Eval(dropped, env));
                            continue;
                        }
                        match self.arena.exprs[u as usize] {
                            Expr::Var(_) => preps[slot].expr_stack.push(u),
                            Expr::Lam(b) => {
                                stack.push(Frame::PrepAfterLam(slot));
                                stack.push(Frame::PrepWalk(b, depth + 1, env, slot));
                            }
                            Expr::App(f, a) => {
                                stack.push(Frame::PrepAfterAppLeft(a, depth, env.clone(), slot));
                                stack.push(Frame::PrepWalk(f, depth, env, slot));
                            }
                        }
                    }
                    Frame::PrepAfterCapture(depth, slot) => {
                        let (val, cw) = (vals.pop().unwrap(), wits.pop().unwrap());
                        let st = &mut preps[slot];
                        st.captures.push(val);
                        st.cap_wits.push(cw);
                        let vexpr = self
                            .arena
                            .intern(Expr::Var(depth + (st.captures.len() as u32) - 1));
                        st.expr_stack.push(vexpr);
                    }
                    Frame::PrepAfterLam(slot) => {
                        let b2 = preps[slot].expr_stack.pop().unwrap();
                        let l2 = self.arena.intern(Expr::Lam(b2));
                        preps[slot].expr_stack.push(l2);
                    }
                    Frame::PrepAfterAppLeft(a, depth, env, slot) => {
                        let f2 = preps[slot].expr_stack.pop().unwrap();
                        stack.push(Frame::PrepAfterAppRight(f2, slot));
                        stack.push(Frame::PrepWalk(a, depth, env, slot));
                    }
                    Frame::PrepAfterAppRight(f2, slot) => {
                        let a2 = preps[slot].expr_stack.pop().unwrap();
                        let ap = self.arena.intern(Expr::App(f2, a2));
                        preps[slot].expr_stack.push(ap);
                    }
                    Frame::PrepFinishLam(slot) => {
                        let body = preps[slot].expr_stack.pop().unwrap();
                        let caps = std::mem::take(&mut preps[slot].captures).into_boxed_slice();
                        let cw = std::mem::take(&mut preps[slot].cap_wits);
                        let lam_id = self.intern_val(Val::Lambda(body, caps))?;
                        self.push_lam(
                            lam_id,
                            body,
                            EvalWit::Early(lam_id, cw),
                            &mut vals,
                            &mut wits,
                        );
                    }
                    Frame::NormalStart(x) => {
                        if matches!(x, VAL_N | VAL_S | VAL_ANY | VAL_E | VAL_F | VAL_E2) {
                            vals.push(0);
                            continue;
                        }
                        let key = MemoKey::Normal(x);
                        if self.table.contains_key(&key) {
                            vals.push(0);
                            continue;
                        }
                        self.check_budget(key)?;
                        self.pending.insert(key);
                        lp.push(key);
                        match self.nodes[x as usize] {
                            Val::Constant(inner) => {
                                stack.push(Frame::NormalFinish(key, x, NormRule::Const(inner)));
                                stack.push(Frame::NormalStart(inner));
                            }
                            _ => {
                                stack.push(Frame::NormalAfterApply(key, x));
                                stack.push(Frame::ApplyStart(x, VAL_S));
                            }
                        }
                    }
                    Frame::NormalAfterApply(key, x) => {
                        let applied = vals.pop().unwrap();
                        stack.push(Frame::NormalFinish(key, x, NormRule::Lam(applied)));
                        stack.push(Frame::NormalStart(applied));
                    }
                    Frame::NormalFinish(key, x, rule) => {
                        let _ = vals.pop().unwrap();
                        self.pending.remove(&key);
                        lp.pop();
                        self.norm_proofs.entry(x).or_insert(rule);
                        self.table.insert(key, 0);
                        vals.push(0);
                    }
                    Frame::ApplyStart(f, x) => {
                        if self.probing {
                            if self.probe_budget == 0 {
                                return Err(EvalErr::AbortProbe);
                            }
                            self.probe_budget -= 1;
                        }
                        if f == VAL_ANY {
                            return Err(EvalErr::AbortProbe);
                        }
                        let key = MemoKey::App(f, x);
                        if let Some(&(res, _)) = self.app_proofs.get(&(f, x)) {
                            vals.push(res);
                            continue;
                        }
                        self.check_budget(key)?;
                        self.pending.insert(key);
                        lp.push(key);
                        if f == VAL_S {
                            stack.push(Frame::ApplyAfterRigidNorm(key, f, x));
                            stack.push(Frame::NormalStart(x));
                            continue;
                        }
                        if f == VAL_N {
                            let (out, rule) = if x == VAL_N {
                                (VAL_N, AppRule::NumNum)
                            } else if matches!(self.nodes[x as usize], Val::Iterate(_)) {
                                (x, AppRule::NumIterSelf)
                            } else {
                                (self.intern_val(Val::Iterate(x))?, AppRule::NumIter)
                            };
                            self.finish_app(key, f, x, out, rule, &mut lp);
                            vals.push(out);
                            continue;
                        }
                        if matches!(f, VAL_E | VAL_F | VAL_E2) {
                            let (dom, cod) = match f {
                                VAL_E => (VAL_S, VAL_S),
                                VAL_F => (VAL_E, VAL_S),
                                _ => (VAL_E, VAL_E),
                            };
                            if self.record_fast_sub(x, dom)
                                || (self.cfg.endo_mode && self.probe_val_is_cls(x, dom))
                            {
                                self.finish_app(key, f, x, cod, AppRule::Arr(dom, cod), &mut lp);
                                vals.push(cod);
                                continue;
                            }
                            return Err(self.err());
                        }
                        match self.nodes[f as usize].clone() {
                            Val::Constant(b) => {
                                self.finish_app(key, f, x, b, AppRule::Const(b), &mut lp);
                                vals.push(b);
                            }
                            Val::Lambda(body, env) => {
                                let mut ext = Vec::with_capacity(1 + env.len());
                                ext.push(x);
                                ext.extend_from_slice(&env);
                                stack.push(Frame::ApplyFinish(key, f, x));
                                stack.push(Frame::Eval(body, ext.into_boxed_slice()));
                            }
                            Val::Iterate(g) => {
                                stack.push(Frame::IterAfterY(key, f, g, x));
                                stack.push(Frame::ApplyStart(g, x));
                            }
                            _ => unreachable!(),
                        }
                    }
                    Frame::ApplyAfterRigidNorm(key, f, x) => {
                        let _ = vals.pop().unwrap();
                        self.finish_app(key, f, x, VAL_S, AppRule::Sink, &mut lp);
                        vals.push(VAL_S);
                    }
                    Frame::ApplyFinish(key, f, x) => {
                        let (val, wit) = (vals.pop().unwrap(), wits.pop().unwrap());
                        self.finish_app(key, f, x, val, AppRule::Lam(wit), &mut lp);
                        vals.push(val);
                    }
                    Frame::IterAfterY(key, f, g, x) => {
                        let y = vals.pop().unwrap();
                        stack.push(Frame::IterAfterZ(key, f, g, x, y));
                        stack.push(Frame::ApplyStart(g, y));
                    }
                    Frame::IterAfterZ(key, f, g, x, y) => {
                        let z = vals.pop().unwrap();
                        if z == y {
                            self.invariants += 1;
                            self.record_sub(y, y, SubRule::Refl);
                            self.finish_app(key, f, x, y, AppRule::Iter(g, y, y), &mut lp);
                            vals.push(y);
                            continue;
                        }
                        if matches!(self.nodes[y as usize], Val::Lambda(..) | Val::Constant(_))
                            && self.nodes[z as usize] == Val::Iterate(y)
                        {
                            stack.push(Frame::IterAfterEnlarge(key, f, g, x, y, z));
                            stack.push(Frame::ApplyStart(g, z));
                            continue;
                        }
                        if self.cfg.endo_mode && !self.probing {
                            if let Some((u_cls, gu)) = self.try_endo_widen_iterate(g, y) {
                                self.invariants += 1;
                                self.endo_widens += 1;
                                self.finish_app(key, f, x, u_cls, AppRule::Iter(g, y, gu), &mut lp);
                                vals.push(u_cls);
                                continue;
                            }
                        }
                        return Err(self.err());
                    }
                    Frame::IterAfterEnlarge(key, f, g, x, y, z) => {
                        if vals.pop().unwrap() != z {
                            return Err(self.err());
                        }
                        self.invariants += 1;
                        self.record_sub(y, z, SubRule::LamIter);
                        self.record_sub(z, z, SubRule::Refl);
                        self.finish_app(key, f, x, z, AppRule::Iter(g, y, z), &mut lp);
                        vals.push(z);
                    }
                }
            }
            Ok((vals.pop().unwrap_or(0), wits.pop()))
        })();

        if res.is_err() {
            for k in lp {
                self.pending.remove(&k);
            }
        }
        res
    }

    fn run_probe(&mut self, budget: usize, frames: Vec<Frame>) -> Result<u32, EvalErr> {
        let (old_p, old_b) = (self.probing, self.probe_budget);
        self.probe_depth += 1;
        self.probing = true;
        if self.probe_depth == 1 {
            self.probe_budget = budget;
        }
        let res = self.run_frames(frames).map(|(v, _)| v);
        self.probe_depth -= 1;
        self.probing = old_p;
        if self.probe_depth == 0 {
            self.probe_budget = old_b;
        }
        res
    }

    fn probe_sink(&mut self, lam_id: u32) -> bool {
        if self.probe_depth >= 6 {
            return false;
        }
        if let Some(&c) = self.sink_cache.get(&lam_id) {
            return c;
        }
        self.sink_cache.insert(lam_id, false);
        let ok = matches!(
            self.run_probe(
                self.cfg.probe_budget,
                vec![Frame::ApplyStart(lam_id, VAL_ANY)]
            ),
            Ok(VAL_S)
        );
        self.sink_cache.insert(lam_id, ok);
        if ok {
            self.sink_collapses += 1;
        }
        ok
    }

    fn probe_val_is_cls(&mut self, v: u32, target: u32) -> bool {
        if self.record_fast_sub(v, target) {
            return true;
        }
        if !self.is_lam_val(v) || self.probe_depth >= 4 {
            return false;
        }
        if let Some(&c) = self.endo_cache.get(&(v, target)) {
            return c;
        }
        self.endo_cache.insert((v, target), false);
        let b = self.cfg.probe_budget;
        let ok = match target {
            VAL_S => {
                let ok = matches!(
                    self.run_probe(b, vec![Frame::ApplyStart(v, VAL_ANY)]),
                    Ok(VAL_S)
                );
                if ok {
                    self.record_sub(v, VAL_S, SubRule::SinkCollapse);
                }
                ok
            }
            VAL_E | VAL_F => {
                let dom = if target == VAL_E { VAL_S } else { VAL_E };
                let ok = matches!(
                    self.run_probe(b, vec![Frame::ApplyStart(v, dom)]),
                    Ok(VAL_S)
                );
                if ok {
                    if dom == VAL_E {
                        self.record_fast_sub(VAL_S, VAL_E);
                    }
                    self.record_sub(VAL_S, VAL_S, SubRule::Refl);
                    self.record_sub(v, target, SubRule::ArrIntro(dom, VAL_S, VAL_S));
                }
                ok
            }
            VAL_E2 => match self.run_probe(b, vec![Frame::ApplyStart(v, VAL_E)]) {
                Ok(r) if self.probe_val_is_cls(r, VAL_E) => {
                    self.record_fast_sub(VAL_S, VAL_E);
                    self.record_sub(v, VAL_E2, SubRule::ArrIntro(VAL_E, VAL_E, r));
                    true
                }
                _ => false,
            },
            _ => false,
        };
        self.endo_cache.insert((v, target), ok);
        ok
    }

    fn try_endo_widen_iterate(&mut self, g: u32, y: u32) -> Option<(u32, u32)> {
        for target in [VAL_S, VAL_F, VAL_E, VAL_E2] {
            if !self.probe_val_is_cls(y, target) {
                continue;
            }
            if let Ok(gu) = self.run_probe(
                self.cfg.probe_budget * 2,
                vec![Frame::ApplyStart(g, target)],
            ) {
                if self.probe_val_is_cls(gu, target) {
                    return Some((target, gu));
                }
            }
        }
        None
    }

    fn prove_closed_root(&mut self, root: u32) -> Option<(u32, EvalWit)> {
        if self.arena.info[root as usize].max_free.is_some() {
            return None;
        }
        let (val, wit) = self
            .run_frames(vec![Frame::Eval(root, Box::new([]))])
            .ok()?;
        let root_wit = wit?;
        self.run_frames(vec![Frame::NormalStart(val)]).ok()?;
        Some((val, root_wit))
    }
}

fn attempt_ops(ops: &[fast::TermOp], bits: &str, cfg: EndoConfig) -> Option<EndoProof> {
    let mut arena = ExprArena::new();
    let root = arena.load_ops(ops, 0)?;
    let mut prover = IterProver::new(arena, cfg);
    let (root_val, root_wit) = prover.prove_closed_root(root)?;
    let cert = build_endo_cert(
        bits.to_string(),
        &prover.arena,
        &prover.nodes,
        &prover.norm_proofs,
        &prover.sub_proofs,
        &prover.app_proofs,
        root_val,
        &root_wit,
    );
    Some(EndoProof {
        config: cfg.name,
        policy: cfg.policy,
        values: prover.nodes.len(),
        judgments: prover.table.len(),
        invariants: prover.invariants,
        sink_collapses: prover.sink_collapses,
        endo_widens: prover.endo_widens,
        cert,
    })
}

pub fn prove_endo_with_config(tree: &[Node], cfg: EndoConfig) -> Option<EndoProof> {
    let mut ops = Vec::new();
    fast::read_term(tree, 0, 0, &mut ops)?;
    attempt_ops(&ops, &blc::format_blc(tree)?, cfg)
}

pub fn prove_endo_fast_nodes(tree: &[Node]) -> Option<EndoProof> {
    let mut ops = Vec::new();
    fast::read_term(tree, 0, 0, &mut ops)?;
    let bits = blc::format_blc(tree)?;
    FAST_CFGS.iter().find_map(|&c| attempt_ops(&ops, &bits, c))
}

pub fn prove_endo_nodes(tree: &[Node]) -> Option<EndoProof> {
    let mut ops = Vec::new();
    fast::read_term(tree, 0, 0, &mut ops)?;
    let bits = blc::format_blc(tree)?;
    FULL_CFGS.iter().find_map(|&c| attempt_ops(&ops, &bits, c))
}

pub fn prove_endo_fast_blc(bits: &str) -> Option<EndoProof> {
    prove_endo_fast_nodes(&blc::parse_blc(bits)?)
}

pub fn prove_endo_blc(bits: &str) -> Option<EndoProof> {
    prove_endo_nodes(&blc::parse_blc(bits)?)
}
