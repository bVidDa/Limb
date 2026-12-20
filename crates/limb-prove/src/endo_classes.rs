//! Pure-beta iterative higher-order `EndoClasses` v3 normalization prover (`Lazy`/`Constant`/`Early`
//! + `ClsTop`/`Const` short-circuit + Sink-Collapse + `ClsInter`/`S^(m)`/`E`/`F`/`E2`/`F2`/`E3`
//! + `Iterate` widening + mandatory per-config `max_ops` cap).
//!
//! Uses an explicit heap workstack (zero OS stack overflow at `limit = 150_000`) and emits
//! reachable-subgraph-pruned topological `BEndo` wire certificates verified 1:1 by
//! `lean/Theory/EndoClasses.lean::verifyBlcEndo`. `wasm32`-clean, zero floats.

use crate::endo_classes_cert::{
    build_endo_cert, init_base_state, record_fast_sub, AppRule, EvalWit, Expr, ExprArena, NormRule,
    SubRule, Val, VAL_ANY, VAL_E, VAL_E12, VAL_E2, VAL_E3, VAL_F, VAL_F2, VAL_N, VAL_S, VAL_S2,
    VAL_S3, VAL_TOP,
};
pub use crate::endo_classes_cert::{
    EndoConfig, EndoPolicy, EndoProof, FAST_CFGS, FULL_CFGS, WIDE_CFGS,
};
use crate::fast;
use limb_codec::{blc, Node};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum MemoKey {
    Normal(u32),
    App(u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EvalErr {
    Unknown,
    Budget,
}

enum Frame {
    PopHandler,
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
    NormalUnionAfterA(MemoKey, u32, u32, u32),
    NormalFinish(MemoKey, u32, NormRule),
    ApplyStart(u32, u32),
    ApplyAfterRigidNorm(MemoKey, u32, u32),
    ApplyFinish(MemoKey, u32, u32),
    InterFinish(MemoKey, u32, u32, u32, u32, bool),
    UnionAppAfterLeft(MemoKey, u32, u32, u32, u32),
    UnionAppFinish(MemoKey, u32, u32, u32, u32, u32),
    IterAfterY(MemoKey, u32, u32, u32),
    IterAfterZ(MemoKey, u32, u32, u32, u32),
    IterAfterEnlarge(MemoKey, u32, u32, u32, u32, u32),
}

enum Fallback {
    ConstToLam(u32, u32, Box<[u32]>),
    PrepCapTop(u32, usize),
    AppArgTop(u32, EvalWit),
    InterRight(MemoKey, u32, u32, u32, u32),
}

struct Handler {
    stack_len: usize,
    vals_len: usize,
    wits_len: usize,
    preps_len: usize,
    lp_len: usize,
    action: Fallback,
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
    total_ops: usize,
    max_ops: usize,
}

impl IterProver {
    fn new(arena: ExprArena, cfg: EndoConfig) -> Self {
        let (nodes, ids, norm_proofs) = init_base_state();
        let max_ops = cfg.limit.saturating_mul(25).max(80_000);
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
            total_ops: 0,
            max_ops,
        }
    }

    fn bump_ops(&mut self) -> Result<(), EvalErr> {
        if self.total_ops >= self.max_ops {
            return Err(EvalErr::Budget);
        }
        self.total_ops += 1;
        Ok(())
    }

    fn intern_val(&mut self, v: Val) -> Result<u32, EvalErr> {
        if let Some(&id) = self.ids.get(&v) {
            return Ok(id);
        }
        if self.nodes.len() >= 3 * self.cfg.limit {
            return Err(EvalErr::Budget);
        }
        let id = self.nodes.len() as u32;
        self.ids.insert(v.clone(), id);
        self.nodes.push(v);
        Ok(id)
    }

    fn record_sub(&mut self, u: u32, v: u32, rule: SubRule) {
        self.sub_proofs.entry((u, v)).or_insert(rule);
    }
    fn fast_sub(&mut self, sub: u32, sup: u32) -> bool {
        record_fast_sub(&mut self.sub_proofs, sub, sup)
    }
    fn is_lam_val(&self, v: u32) -> bool {
        matches!(
            self.nodes[v as usize],
            Val::Lambda(..) | Val::Constant(_) | Val::Iterate(_)
        )
    }

    fn check_budget(&self, key: MemoKey) -> Result<(), EvalErr> {
        if self.pending.contains(&key) {
            return Err(EvalErr::Unknown);
        }
        if self.pending.len() + self.table.len() >= self.cfg.limit
            || self.pending.len() >= self.cfg.max_pending
        {
            return Err(EvalErr::Budget);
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
        if x != VAL_ANY && x != VAL_TOP {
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

    #[allow(clippy::too_many_arguments)]
    fn build_non_const_lam(
        &mut self,
        eid: u32,
        b: u32,
        env: Box<[u32]>,
        stack: &mut Vec<Frame>,
        preps: &mut Vec<PrepState>,
        vals: &mut Vec<u32>,
        wits: &mut Vec<EvalWit>,
    ) -> Result<(), EvalErr> {
        if self.cfg.policy == EndoPolicy::Early {
            let slot = preps.len();
            preps.push(PrepState {
                captures: Vec::new(),
                cap_wits: Vec::new(),
                expr_stack: Vec::new(),
            });
            stack.push(Frame::PrepFinishLam(slot));
            stack.push(Frame::PrepWalk(b, 1, env, slot));
            return Ok(());
        }
        let w = self.arena.info[eid as usize]
            .max_free
            .map_or(0, |m| m as usize + 1);
        let sub_env = env
            .get(..w)
            .ok_or(EvalErr::Unknown)?
            .to_vec()
            .into_boxed_slice();
        let lam_id = self.intern_val(Val::Lambda(b, sub_env))?;
        self.push_lam(lam_id, b, EvalWit::Lam(lam_id), vals, wits);
        Ok(())
    }

    fn run_frames(&mut self, initial: Vec<Frame>) -> Result<(u32, Option<EvalWit>), EvalErr> {
        let mut stack = initial;
        let (mut vals, mut wits, mut preps, mut lp, mut handlers) = (
            Vec::new(),
            Vec::new(),
            Vec::<PrepState>::new(),
            Vec::new(),
            Vec::<Handler>::new(),
        );
        macro_rules! push_try {
            ($stack_len:expr, $action:expr) => {{
                stack.push(Frame::PopHandler);
                handlers.push(Handler {
                    stack_len: $stack_len,
                    vals_len: vals.len(),
                    wits_len: wits.len(),
                    preps_len: preps.len(),
                    lp_len: lp.len(),
                    action: $action,
                });
            }};
        }

        let res: Result<(u32, Option<EvalWit>), EvalErr> = 'outer: loop {
            let Some(frame) = stack.pop() else {
                break Ok((vals.pop().unwrap_or(0), wits.pop()));
            };
            let step: Result<(), EvalErr> = (|| match frame {
                Frame::PopHandler => {
                    handlers.pop();
                    Ok(())
                }
                Frame::Eval(eid, env) => {
                    self.bump_ops()?;
                    match self.arena.exprs[eid as usize] {
                        Expr::Var(i) => {
                            let v = *env.get(i as usize).ok_or(EvalErr::Unknown)?;
                            vals.push(v);
                            wits.push(EvalWit::Var(i));
                            Ok(())
                        }
                        Expr::Lam(b) => {
                            if self.arena.info[eid as usize].pos_church {
                                vals.push(VAL_N);
                                wits.push(EvalWit::Num(VAL_N));
                                return Ok(());
                            }
                            if self.cfg.policy != EndoPolicy::Lazy
                                && !self.arena.info[b as usize].uses_zero
                            {
                                let dropped = self.arena.drop_below(b, 1, 0);
                                let h_len = stack.len();
                                stack.push(Frame::AfterConst);
                                push_try!(h_len, Fallback::ConstToLam(eid, b, env.clone()));
                                stack.push(Frame::Eval(dropped, env));
                                return Ok(());
                            }
                            self.build_non_const_lam(
                                eid, b, env, &mut stack, &mut preps, &mut vals, &mut wits,
                            )
                        }
                        Expr::App(f, a) => {
                            stack.push(Frame::AfterAppLeft(a, env.clone()));
                            stack.push(Frame::Eval(f, env));
                            Ok(())
                        }
                    }
                }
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
                    Ok(())
                }
                Frame::AfterAppLeft(a, env) => {
                    let (fv, fw) = (vals.pop().unwrap(), wits.pop().unwrap());
                    if let Val::Constant(b) = self.nodes[fv as usize] {
                        self.app_proofs
                            .entry((fv, VAL_TOP))
                            .or_insert((b, AppRule::Const(b)));
                        vals.push(b);
                        wits.push(EvalWit::App(
                            Box::new(fw),
                            Box::new(EvalWit::Top(VAL_TOP)),
                            b,
                        ));
                        return Ok(());
                    }
                    if !self.probing && matches!(self.nodes[fv as usize], Val::Lambda(..)) {
                        let h_len = stack.len();
                        push_try!(h_len, Fallback::AppArgTop(fv, fw.clone()));
                    }
                    stack.push(Frame::AfterAppRight(fv, fw));
                    stack.push(Frame::Eval(a, env));
                    Ok(())
                }
                Frame::AfterAppRight(fv, fw) => {
                    let (av, aw) = (vals.pop().unwrap(), wits.pop().unwrap());
                    stack.push(Frame::AfterAppFinish(fw, aw));
                    stack.push(Frame::ApplyStart(fv, av));
                    Ok(())
                }
                Frame::AfterAppFinish(fw, aw) => {
                    let res_v = vals.pop().unwrap();
                    vals.push(res_v);
                    wits.push(EvalWit::App(Box::new(fw), Box::new(aw), res_v));
                    Ok(())
                }
                Frame::PrepWalk(u, depth, env, slot) => {
                    if !self.arena.has_free_below(u, depth) {
                        let dropped = self.arena.drop_below(u, depth, 0);
                        let h_len = stack.len();
                        stack.push(Frame::PrepAfterCapture(depth, slot));
                        if !self.probing {
                            push_try!(h_len, Fallback::PrepCapTop(depth, slot));
                        }
                        stack.push(Frame::Eval(dropped, env));
                        return Ok(());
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
                    Ok(())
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
                    Ok(())
                }
                Frame::PrepAfterLam(slot) => {
                    let b2 = preps[slot].expr_stack.pop().unwrap();
                    let l2 = self.arena.intern(Expr::Lam(b2));
                    preps[slot].expr_stack.push(l2);
                    Ok(())
                }
                Frame::PrepAfterAppLeft(a, depth, env, slot) => {
                    let f2 = preps[slot].expr_stack.pop().unwrap();
                    stack.push(Frame::PrepAfterAppRight(f2, slot));
                    stack.push(Frame::PrepWalk(a, depth, env, slot));
                    Ok(())
                }
                Frame::PrepAfterAppRight(f2, slot) => {
                    let a2 = preps[slot].expr_stack.pop().unwrap();
                    let ap = self.arena.intern(Expr::App(f2, a2));
                    preps[slot].expr_stack.push(ap);
                    Ok(())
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
                    Ok(())
                }
                Frame::NormalStart(x) => {
                    self.bump_ops()?;
                    if x == VAL_TOP {
                        return Err(EvalErr::Unknown);
                    }
                    if self.norm_proofs.contains_key(&x) {
                        vals.push(0);
                        return Ok(());
                    }
                    let key = MemoKey::Normal(x);
                    if self.table.contains_key(&key) {
                        vals.push(0);
                        return Ok(());
                    }
                    self.check_budget(key)?;
                    self.pending.insert(key);
                    lp.push(key);
                    match self.nodes[x as usize] {
                        Val::Constant(inner) => {
                            stack.push(Frame::NormalFinish(key, x, NormRule::Const(inner)));
                            stack.push(Frame::NormalStart(inner));
                        }
                        Val::Union(a, b) => {
                            stack.push(Frame::NormalUnionAfterA(key, x, a, b));
                            stack.push(Frame::NormalStart(a));
                        }
                        _ => {
                            stack.push(Frame::NormalAfterApply(key, x));
                            stack.push(Frame::ApplyStart(x, VAL_S));
                        }
                    }
                    Ok(())
                }
                Frame::NormalAfterApply(key, x) => {
                    let applied = vals.pop().unwrap();
                    stack.push(Frame::NormalFinish(key, x, NormRule::Lam(applied)));
                    stack.push(Frame::NormalStart(applied));
                    Ok(())
                }
                Frame::NormalUnionAfterA(key, x, a, b) => {
                    let _ = vals.pop().unwrap();
                    stack.push(Frame::NormalFinish(key, x, NormRule::Union(a, b)));
                    stack.push(Frame::NormalStart(b));
                    Ok(())
                }
                Frame::NormalFinish(key, x, rule) => {
                    let _ = vals.pop().unwrap();
                    self.pending.remove(&key);
                    lp.pop();
                    self.norm_proofs.entry(x).or_insert(rule);
                    self.table.insert(key, 0);
                    vals.push(0);
                    Ok(())
                }
                Frame::ApplyStart(f, x) => {
                    self.bump_ops()?;
                    if self.probing {
                        if self.probe_budget == 0 {
                            return Err(EvalErr::Budget);
                        }
                        self.probe_budget -= 1;
                    }
                    if f == VAL_ANY || f == VAL_TOP {
                        return Err(EvalErr::Unknown);
                    }
                    if let Some(&(res, _)) = self.app_proofs.get(&(f, x)) {
                        vals.push(res);
                        return Ok(());
                    }
                    let key = MemoKey::App(f, x);
                    self.check_budget(key)?;
                    self.pending.insert(key);
                    lp.push(key);
                    match self.nodes[f as usize].clone() {
                        Val::Sink => {
                            stack.push(Frame::ApplyAfterRigidNorm(key, f, x));
                            stack.push(Frame::NormalStart(x));
                        }
                        Val::Number => {
                            let (out, rule) = if x == VAL_N {
                                (VAL_N, AppRule::NumNum)
                            } else if matches!(self.nodes[x as usize], Val::Iterate(_)) {
                                (x, AppRule::NumIterSelf)
                            } else {
                                (self.intern_val(Val::Iterate(x))?, AppRule::NumIter)
                            };
                            self.finish_app(key, f, x, out, rule, &mut lp);
                            vals.push(out);
                        }
                        Val::Arr(dom, cod) => {
                            if self.fast_sub(x, dom)
                                || (self.cfg.endo_mode && self.probe_val_is_cls(x, dom))
                            {
                                self.finish_app(key, f, x, cod, AppRule::Arr(dom, cod), &mut lp);
                                vals.push(cod);
                            } else {
                                return Err(EvalErr::Unknown);
                            }
                        }
                        Val::Inter(a, b) => {
                            let h_len = stack.len();
                            stack.push(Frame::InterFinish(key, f, a, b, x, true));
                            push_try!(h_len, Fallback::InterRight(key, f, a, b, x));
                            stack.push(Frame::ApplyStart(a, x));
                        }
                        Val::Union(a, b) => {
                            stack.push(Frame::UnionAppAfterLeft(key, f, a, b, x));
                            stack.push(Frame::ApplyStart(a, x));
                        }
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
                        Val::Any | Val::Top => unreachable!(),
                    }
                    Ok(())
                }
                Frame::ApplyAfterRigidNorm(key, f, x) => {
                    let _ = vals.pop().unwrap();
                    self.finish_app(key, f, x, VAL_S, AppRule::Sink, &mut lp);
                    vals.push(VAL_S);
                    Ok(())
                }
                Frame::ApplyFinish(key, f, x) => {
                    let (val, wit) = (vals.pop().unwrap(), wits.pop().unwrap());
                    self.finish_app(key, f, x, val, AppRule::Lam(wit), &mut lp);
                    vals.push(val);
                    Ok(())
                }
                Frame::InterFinish(key, f, a, b, x, is_left) => {
                    let y = vals.pop().unwrap();
                    let (target, sub_rule) = if is_left {
                        (a, SubRule::InterL(a, b))
                    } else {
                        (b, SubRule::InterR(a, b))
                    };
                    self.record_sub(f, target, sub_rule);
                    self.record_sub(x, x, SubRule::Refl);
                    self.record_sub(y, y, SubRule::Refl);
                    self.finish_app(key, f, x, y, AppRule::Sub(target, x, y), &mut lp);
                    vals.push(y);
                    Ok(())
                }
                Frame::UnionAppAfterLeft(key, f, a, b, x) => {
                    let ya = vals.pop().unwrap();
                    stack.push(Frame::UnionAppFinish(key, f, a, b, x, ya));
                    stack.push(Frame::ApplyStart(b, x));
                    Ok(())
                }
                Frame::UnionAppFinish(key, f, a, b, x, ya) => {
                    let yb = vals.pop().unwrap();
                    let res = if ya == yb {
                        self.record_sub(ya, ya, SubRule::Refl);
                        ya
                    } else {
                        let u = self.intern_val(Val::Union(ya, yb))?;
                        self.record_sub(ya, u, SubRule::UnionL(ya, yb));
                        self.record_sub(yb, u, SubRule::UnionR(ya, yb));
                        u
                    };
                    self.finish_app(key, f, x, res, AppRule::UnionL(a, b, ya, yb), &mut lp);
                    vals.push(res);
                    Ok(())
                }
                Frame::IterAfterY(key, f, g, x) => {
                    let y = vals.pop().unwrap();
                    stack.push(Frame::IterAfterZ(key, f, g, x, y));
                    stack.push(Frame::ApplyStart(g, y));
                    Ok(())
                }
                Frame::IterAfterZ(key, f, g, x, y) => {
                    let z = vals.pop().unwrap();
                    if z == y {
                        self.invariants += 1;
                        self.record_sub(y, y, SubRule::Refl);
                        self.finish_app(key, f, x, y, AppRule::Iter(g, y, y), &mut lp);
                        vals.push(y);
                        return Ok(());
                    }
                    if matches!(self.nodes[y as usize], Val::Lambda(..) | Val::Constant(_))
                        && self.nodes[z as usize] == Val::Iterate(y)
                    {
                        stack.push(Frame::IterAfterEnlarge(key, f, g, x, y, z));
                        stack.push(Frame::ApplyStart(g, z));
                        return Ok(());
                    }
                    if let Some((u_cls, gu)) = self.try_orbit_cycle(g, y, z) {
                        self.invariants += 1;
                        self.finish_app(key, f, x, u_cls, AppRule::Iter(g, y, gu), &mut lp);
                        vals.push(u_cls);
                        return Ok(());
                    }
                    if self.cfg.endo_mode && !self.probing {
                        if let Some((u_cls, gu)) = self.try_endo_widen_iterate(g, y) {
                            self.invariants += 1;
                            self.endo_widens += 1;
                            self.finish_app(key, f, x, u_cls, AppRule::Iter(g, y, gu), &mut lp);
                            vals.push(u_cls);
                            return Ok(());
                        }
                    }
                    Err(EvalErr::Unknown)
                }
                Frame::IterAfterEnlarge(key, f, g, x, y, z) => {
                    if vals.pop().unwrap() != z {
                        return Err(EvalErr::Unknown);
                    }
                    self.invariants += 1;
                    self.record_sub(y, z, SubRule::LamIter);
                    self.record_sub(z, z, SubRule::Refl);
                    self.finish_app(key, f, x, z, AppRule::Iter(g, y, z), &mut lp);
                    vals.push(z);
                    Ok(())
                }
            })();

            if let Err(e) = step {
                if e == EvalErr::Budget {
                    break 'outer Err(e);
                }
                let Some(h) = handlers.pop() else {
                    break 'outer Err(e);
                };
                stack.truncate(h.stack_len);
                vals.truncate(h.vals_len);
                wits.truncate(h.wits_len);
                preps.truncate(h.preps_len);
                while lp.len() > h.lp_len {
                    if let Some(k) = lp.pop() {
                        self.pending.remove(&k);
                    }
                }
                let fb_res = match h.action {
                    Fallback::ConstToLam(eid, b, env) => self.build_non_const_lam(
                        eid, b, env, &mut stack, &mut preps, &mut vals, &mut wits,
                    ),
                    Fallback::PrepCapTop(depth, slot) => {
                        vals.push(VAL_TOP);
                        wits.push(EvalWit::Top(VAL_TOP));
                        stack.push(Frame::PrepAfterCapture(depth, slot));
                        Ok(())
                    }
                    Fallback::AppArgTop(fv, fw) => {
                        stack.push(Frame::AfterAppFinish(fw, EvalWit::Top(VAL_TOP)));
                        stack.push(Frame::ApplyStart(fv, VAL_TOP));
                        Ok(())
                    }
                    Fallback::InterRight(key, f, a, b, x) => {
                        stack.push(Frame::InterFinish(key, f, a, b, x, false));
                        stack.push(Frame::ApplyStart(b, x));
                        Ok(())
                    }
                };
                if let Err(e2) = fb_res {
                    break 'outer Err(e2);
                }
            }
        };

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
        if self.probe_depth >= 6 || self.total_ops >= self.max_ops {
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
        if self.fast_sub(v, target) {
            return true;
        }
        if !self.is_lam_val(v) || self.probe_depth >= 5 || self.total_ops >= self.max_ops {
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
            VAL_E | VAL_F | VAL_F2 => {
                let dom = match target {
                    VAL_E => VAL_S,
                    VAL_F => VAL_E,
                    _ => VAL_E2,
                };
                let ok = matches!(
                    self.run_probe(b, vec![Frame::ApplyStart(v, dom)]),
                    Ok(VAL_S)
                );
                if ok {
                    if dom != VAL_S {
                        self.fast_sub(VAL_S, dom);
                    }
                    self.record_sub(VAL_S, VAL_S, SubRule::Refl);
                    self.record_sub(v, target, SubRule::ArrIntro(dom, VAL_S, VAL_S));
                }
                ok
            }
            VAL_S2 | VAL_S3 | VAL_E2 | VAL_E3 => {
                let (dom, cod) = match target {
                    VAL_S2 => (VAL_S, VAL_E),
                    VAL_S3 => (VAL_S, VAL_S2),
                    VAL_E2 => (VAL_E, VAL_E),
                    _ => (VAL_E2, VAL_E2),
                };
                match self.run_probe(b, vec![Frame::ApplyStart(v, dom)]) {
                    Ok(r) if self.probe_val_is_cls(r, cod) => {
                        if dom != VAL_S {
                            self.fast_sub(VAL_S, dom);
                        }
                        self.record_sub(v, target, SubRule::ArrIntro(dom, cod, r));
                        true
                    }
                    _ => false,
                }
            }
            VAL_E12 if self.probe_val_is_cls(v, VAL_E) && self.probe_val_is_cls(v, VAL_E2) => {
                self.record_sub(v, VAL_E12, SubRule::InterIntro(VAL_E, VAL_E2));
                true
            }
            _ => false,
        };
        self.endo_cache.insert((v, target), ok);
        ok
    }

    fn try_orbit_cycle(&mut self, g: u32, y: u32, z: u32) -> Option<(u32, u32)> {
        if self.probe_depth >= 3 || self.total_ops >= self.max_ops {
            return None;
        }
        let budget = self.cfg.probe_budget.max(128);
        let mut orbit = Vec::with_capacity(crate::endo_classes_union::MAX_ORBIT_CYCLE);
        orbit.push(y);
        orbit.push(z);
        while orbit.len() <= crate::endo_classes_union::MAX_ORBIT_CYCLE {
            let cur = *orbit.last().unwrap();
            let Ok(next) = self.run_probe(budget, vec![Frame::ApplyStart(g, cur)]) else {
                break;
            };
            if let Some(j) = orbit.iter().position(|&v| v == next) {
                let u_root = crate::endo_classes_union::build_orbit_union(
                    g,
                    &orbit,
                    j,
                    &mut self.nodes,
                    &mut self.ids,
                    self.cfg.limit,
                    &mut self.sub_proofs,
                    &mut self.app_proofs,
                )?;
                let gu = self.app_proofs.get(&(g, u_root))?.0;
                return Some((u_root, gu));
            }
            if orbit.len() >= crate::endo_classes_union::MAX_ORBIT_CYCLE {
                break;
            }
            orbit.push(next);
        }
        None
    }

    fn try_endo_widen_iterate(&mut self, g: u32, y: u32) -> Option<(u32, u32)> {
        for target in [
            VAL_S, VAL_F, VAL_S2, VAL_S3, VAL_E12, VAL_E, VAL_E2, VAL_F2, VAL_E3,
        ] {
            if self.total_ops >= self.max_ops {
                return None;
            }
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

fn prove_cfgs(tree: &[Node], cfgs: &[EndoConfig]) -> Option<EndoProof> {
    let mut ops = Vec::new();
    fast::read_term(tree, 0, 0, &mut ops)?;
    let bits = blc::format_blc(tree)?;
    cfgs.iter().find_map(|&c| attempt_ops(&ops, &bits, c))
}

pub fn prove_endo_with_config(tree: &[Node], cfg: EndoConfig) -> Option<EndoProof> {
    prove_cfgs(tree, &[cfg])
}

pub fn prove_endo_fast_nodes(tree: &[Node]) -> Option<EndoProof> {
    prove_cfgs(tree, FAST_CFGS)
}

pub fn prove_endo_nodes(tree: &[Node]) -> Option<EndoProof> {
    prove_cfgs(tree, FULL_CFGS)
}

pub fn prove_endo_wide_nodes(tree: &[Node]) -> Option<EndoProof> {
    prove_cfgs(tree, WIDE_CFGS)
}

pub fn prove_endo_fast_blc(bits: &str) -> Option<EndoProof> {
    prove_endo_fast_nodes(&blc::parse_blc(bits)?)
}

pub fn prove_endo_blc(bits: &str) -> Option<EndoProof> {
    prove_endo_nodes(&blc::parse_blc(bits)?)
}

pub fn prove_endo_wide_blc(bits: &str) -> Option<EndoProof> {
    prove_endo_wide_nodes(&blc::parse_blc(bits)?)
}
