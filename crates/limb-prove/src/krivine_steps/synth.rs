//! Full-β `Steps` Parametric Krivine Synthesizer (`BKS`): CEGLG lemma synthesis,
//! 2-parameter `(n, m)` `AL2` lemma discovery, and checkpoint anti-unification.

use super::cert::{inst_stk, PStkItem, PTerm, SOp, StepLemmaCert, Term};
use super::unify::{
    generalize_sig_repl, match_state, max_tvar_sig, strip_stk_offset, strip_tvar_offset, MatchRes,
};
use super::vm::{
    exec_sops, flatten_wrap, lo_step_pterm, lo_walk_pterm, p_equiv, push_apps, stk_exact_equiv,
    stk_prefix_equiv, SymState,
};
use super::{fuse_stk_reps, refold_pterm, refold_stk};
use std::collections::{HashMap, HashSet};

pub(crate) struct SynthCtx<'a> {
    pub ws: &'a [Term],
    pub lemmas: Vec<StepLemmaCert>,
    pub sample_xs: Vec<Term>,
    pub lo_cache: HashMap<PTerm, Option<(usize, PTerm)>>,
    pub failed_lemmas: HashSet<(PTerm, Vec<PStkItem>)>,
    pub sl_work_left: usize,
    pub budget_calls: usize,
    pub work_budget: usize,
}

pub(crate) enum ProveOutcome {
    Proved {
        ops: Vec<SOp>,
        strict: bool,
        matched: Option<MatchRes>,
    },
    Failed {
        ih_hint: Option<(PTerm, PTerm)>,
    },
}

#[derive(Clone, Copy)]
pub(crate) struct PathOpts {
    pub allow_kmove: bool,
    pub wmode_prefix_tgt: bool,
    pub match_target_vars: bool,
    pub need_strict: bool,
    pub depth: usize,
    pub max_ops: usize,
}

fn auto_lo_reduce_cached(
    ws: &[Term],
    cache: &mut HashMap<PTerm, Option<(usize, PTerm)>>,
    arg: &PTerm,
    max_k: usize,
) -> Option<(usize, PTerm)> {
    if let Some(hit) = cache.get(arg) {
        return hit.clone();
    }
    let res = auto_lo_reduce(ws, arg, max_k).0;
    if cache.len() < 1024 {
        cache.insert(arg.clone(), res.clone());
    }
    res
}

fn auto_lo_reduce(ws: &[Term], arg: &PTerm, max_k: usize) -> (Option<(usize, PTerm)>, usize) {
    let orig = arg.expand_const();
    let orig_sz = orig.size();
    if orig_sz > 400 {
        return (None, 0);
    }
    let (mut cur, mut steps, mut reached, mut used) = (orig, 0usize, false, 0usize);
    for _ in 0..max_k {
        used += 1;
        match lo_step_pterm(ws, 40, &cur) {
            Some(nxt) if nxt.size() <= 700 => {
                cur = nxt;
                steps += 1;
            }
            Some(_) => break,
            None => {
                reached = true;
                break;
            }
        }
    }
    if steps > 0 && (reached || cur.size() < orig_sz) && cur.size() <= orig_sz + 40 {
        return (lo_walk_pterm(ws, steps, arg).map(|v| (steps, v)), used);
    }
    (None, used)
}

impl<'a> SynthCtx<'a> {
    fn try_apply_op(
        &self,
        st: &mut SymState,
        ops: &mut Vec<SOp>,
        op: SOp,
        ih: Option<&StepLemmaCert>,
        allow_k: bool,
    ) -> bool {
        if let Ok(nst) = exec_sops(
            self.ws,
            &self.lemmas,
            ih,
            allow_k,
            st.clone(),
            std::slice::from_ref(&op),
        ) {
            *st = nst;
            ops.push(op);
            true
        } else {
            false
        }
    }

    fn try_existing_lemmas(
        &self,
        st: &mut SymState,
        ops: &mut Vec<SOp>,
        rf_h: &PTerm,
        rf_s: &[PStkItem],
        ih: Option<&StepLemmaCert>,
        allow_k: bool,
    ) -> bool {
        for lid in (0..self.lemmas.len()).rev() {
            let lem = &self.lemmas[lid];
            if let (Some(mr), _) = match_state(
                self.ws,
                &lem.lhs_head,
                &lem.lhs_stk,
                rf_h,
                rf_s,
                None,
                false,
            ) {
                let op = SOp::ApplyLemma {
                    lid,
                    c: mr.c,
                    d: mr.d,
                    mc: mr.mc,
                    mc2: mr.mc2,
                    md: mr.md,
                    env: mr.env,
                };
                if self.try_apply_op(st, ops, op, ih, allow_k) {
                    return true;
                }
            }
        }
        false
    }

    #[allow(clippy::too_many_arguments)]
    fn apply_new_lemma(
        &self,
        lid: usize,
        st: &mut SymState,
        ops: &mut Vec<SOp>,
        rf_h: &PTerm,
        rf_s: &[PStkItem],
        ih: Option<&StepLemmaCert>,
        allow_k: bool,
    ) -> bool {
        let lem = &self.lemmas[lid];
        if let (Some(mr), _) = match_state(
            self.ws,
            &lem.lhs_head,
            &lem.lhs_stk,
            rf_h,
            rf_s,
            None,
            false,
        ) {
            let op = SOp::ApplyLemma {
                lid,
                c: mr.c,
                d: mr.d,
                mc: mr.mc,
                mc2: mr.mc2,
                md: mr.md,
                env: mr.env,
            };
            return self.try_apply_op(st, ops, op, ih, allow_k);
        }
        false
    }

    pub(crate) fn prove_path(
        &mut self,
        start_h: PTerm,
        start_s: Vec<PStkItem>,
        tgt_h: &PTerm,
        tgt_s: &[PStkItem],
        ih_lem: Option<&StepLemmaCert>,
        opts: PathOpts,
    ) -> ProveOutcome {
        let mut st = SymState {
            head: start_h,
            stk: start_s,
            strict: false,
        };
        let (mut ops, mut best_hint) = (Vec::new(), None);
        for _ in 0..opts.max_ops {
            if self.work_budget == 0 {
                return ProveOutcome::Failed { ih_hint: best_hint };
            }
            self.work_budget -= 1;
            st.head = push_apps(st.head, &mut st.stk);
            for idx in 0..st.stk.len().min(6) {
                if self.work_budget == 0 {
                    return ProveOutcome::Failed { ih_hint: best_hint };
                }
                if let PStkItem::Single(ref arg) = st.stk[idx] {
                    if let Some((k, red)) =
                        auto_lo_reduce_cached(self.ws, &mut self.lo_cache, arg, 30)
                    {
                        st.stk[idx] = PStkItem::Single(red);
                        ops.push(SOp::LoArg { idx, k });
                    }
                }
            }
            let (rf_h, rf_s) = (
                refold_pterm(self.ws, &st.head),
                fuse_stk_reps(self.ws, &refold_stk(self.ws, &st.stk)),
            );
            if st.head.size() > 2500 || st.stk.len() > 80 {
                return ProveOutcome::Failed { ih_hint: best_hint };
            }
            if !opts.need_strict || st.strict {
                if opts.match_target_vars {
                    if let (Some(mr), _) = match_state(
                        self.ws,
                        tgt_h,
                        tgt_s,
                        &rf_h,
                        &rf_s,
                        None,
                        !opts.wmode_prefix_tgt,
                    ) {
                        if mr.c >= 1 && (mr.c > 1 || mr.d > 0 || !mr.env.is_empty() || st.strict) {
                            return ProveOutcome::Proved {
                                ops,
                                strict: st.strict,
                                matched: Some(mr),
                            };
                        }
                    }
                } else if p_equiv(self.ws, 50, &st.head, tgt_h)
                    && if opts.wmode_prefix_tgt {
                        stk_prefix_equiv(self.ws, 80, &st.stk, tgt_s).is_some()
                    } else {
                        stk_exact_equiv(self.ws, &st.stk, tgt_s)
                    }
                {
                    return ProveOutcome::Proved {
                        ops,
                        strict: st.strict,
                        matched: None,
                    };
                }
            }
            let blocked_wrap =
                matches!(flatten_wrap(&rf_h), PTerm::Wrap { a, a2, b: 0, .. } if a > 0 || a2 > 0);
            let blocked_rep = matches!((&st.head, st.stk.first()), (PTerm::Lam(_) | PTerm::Const(Term::Lam(_)), Some(PStkItem::Rep { a, b: 0, .. })) if *a > 0);
            let blocked_tvar = matches!(st.head, PTerm::TVar(_));
            let blocked_arg = !blocked_wrap
                && matches!(&st.head, PTerm::Lam(_) | PTerm::Const(Term::Lam(_)))
                && matches!(rf_s.first(), Some(PStkItem::Single(t)) if matches!(flatten_wrap(t), PTerm::Wrap { a, a2: 0, b: 0, .. } if a > 0));

            if blocked_arg {
                if let Some(ih) = ih_lem {
                    if let (Some(mr), _) = match_state(
                        self.ws,
                        &ih.lhs_head,
                        &ih.lhs_stk,
                        &rf_h,
                        &rf_s,
                        Some((1, 0)),
                        false,
                    ) {
                        if self.try_apply_op(
                            &mut st,
                            &mut ops,
                            SOp::ApplyIH { env: mr.env },
                            Some(ih),
                            opts.allow_kmove,
                        ) {
                            continue;
                        }
                    }
                }
                if self.try_existing_lemmas(
                    &mut st,
                    &mut ops,
                    &rf_h,
                    &rf_s,
                    ih_lem,
                    opts.allow_kmove,
                ) {
                    continue;
                }
                if opts.depth < 2 && self.budget_calls > 0 {
                    self.budget_calls -= 1;
                    if let Some(lid) =
                        self.synthesize_2param_peel_lemma(&rf_h, &rf_s, opts.depth + 1)
                    {
                        if self.apply_new_lemma(
                            lid,
                            &mut st,
                            &mut ops,
                            &rf_h,
                            &rf_s,
                            ih_lem,
                            opts.allow_kmove,
                        ) {
                            continue;
                        }
                    }
                }
            }
            if blocked_wrap || blocked_rep || blocked_tvar {
                if blocked_wrap {
                    if let Some((k, red)) =
                        auto_lo_reduce_cached(self.ws, &mut self.lo_cache, &st.head, 30)
                    {
                        st.head = red;
                        ops.push(SOp::LoHead { k });
                        continue;
                    }
                }
                if let Some(ih) = ih_lem {
                    let (m, hint) = match_state(
                        self.ws,
                        &ih.lhs_head,
                        &ih.lhs_stk,
                        &rf_h,
                        &rf_s,
                        Some((1, 0)),
                        false,
                    );
                    if let Some(mr) = m {
                        if self.try_apply_op(
                            &mut st,
                            &mut ops,
                            SOp::ApplyIH { env: mr.env },
                            Some(ih),
                            opts.allow_kmove,
                        ) {
                            continue;
                        }
                    } else if best_hint.is_none() && hint.is_some() {
                        best_hint = hint;
                    }
                }
                if self.try_existing_lemmas(
                    &mut st,
                    &mut ops,
                    &rf_h,
                    &rf_s,
                    ih_lem,
                    opts.allow_kmove,
                ) {
                    continue;
                }
                if best_hint.is_some() {
                    return ProveOutcome::Failed { ih_hint: best_hint };
                }
                if (blocked_wrap || blocked_rep)
                    && opts.depth < 5
                    && self.budget_calls > 0
                    && self.sl_work_left > 0
                {
                    self.budget_calls -= 1;
                    if let Some(lid) = self.synthesize_lemma_for(&rf_h, &rf_s, opts.depth + 1) {
                        if self.apply_new_lemma(
                            lid,
                            &mut st,
                            &mut ops,
                            &rf_h,
                            &rf_s,
                            ih_lem,
                            opts.allow_kmove,
                        ) {
                            continue;
                        }
                    }
                }
                return ProveOutcome::Failed { ih_hint: best_hint };
            }
            let next_op = match flatten_wrap(&st.head) {
                PTerm::Wrap {
                    a: 0, a2: 0, b: 0, ..
                } => SOp::UnfoldWrap,
                PTerm::Wrap { b, .. } if b > 0 => SOp::UnfoldWrap,
                PTerm::Lam(_) | PTerm::Const(Term::Lam(_)) => match st.stk.first() {
                    Some(PStkItem::Single(_)) => SOp::Beta,
                    Some(PStkItem::Rep { a: 0, b: 0, .. }) => SOp::UnfoldRep,
                    Some(PStkItem::Rep { b, .. }) if *b > 0 => SOp::UnfoldRep,
                    None if opts.allow_kmove => SOp::EnterLam,
                    _ => return ProveOutcome::Failed { ih_hint: best_hint },
                },
                _ => return ProveOutcome::Failed { ih_hint: best_hint },
            };
            if !self.try_apply_op(&mut st, &mut ops, next_op, ih_lem, opts.allow_kmove) {
                return ProveOutcome::Failed { ih_hint: best_hint };
            }
        }
        ProveOutcome::Failed { ih_hint: best_hint }
    }

    pub(crate) fn try_prove_lemma(
        &mut self,
        mut lh: PTerm,
        mut ls: Vec<PStkItem>,
        mut rh: PTerm,
        mut rs: Vec<PStkItem>,
        depth: usize,
    ) -> Option<usize> {
        let base_opts = PathOpts {
            allow_kmove: false,
            wmode_prefix_tgt: false,
            match_target_vars: false,
            need_strict: false,
            depth,
            max_ops: 80,
        };
        let step_opts = PathOpts {
            max_ops: 100,
            ..base_opts
        };
        for _ in 0..4 {
            if self.work_budget == 0 {
                return None;
            }
            let mv = lh.max_tvar().max(rh.max_tvar()).unwrap_or(0);
            let env: Vec<PTerm> = (0..=mv.max(8)).map(PTerm::TVar).collect();
            let ProveOutcome::Proved {
                ops: bops,
                strict: bstr,
                ..
            } = self.prove_path(
                lh.inst(0, 0, &env, 0),
                inst_stk(&ls, 0, 0, &env),
                &rh.inst(0, 0, &env, 0),
                &inst_stk(&rs, 0, 0, &env),
                None,
                base_opts,
            )
            else {
                return None;
            };
            let cand = StepLemmaCert {
                lhs_head: lh.clone(),
                lhs_stk: ls.clone(),
                rhs_head: rh.clone(),
                rhs_stk: rs.clone(),
                strict: bstr,
                base_ops: bops.clone(),
                step_ops: Vec::new(),
            };
            match self.prove_path(
                lh.inst(1, 1, &env, 0),
                inst_stk(&ls, 1, 1, &env),
                &rh.inst(1, 1, &env, 0),
                &inst_stk(&rs, 1, 1, &env),
                Some(&cand),
                step_opts,
            ) {
                ProveOutcome::Proved {
                    ops: sops,
                    strict: sstr,
                    ..
                } => {
                    let lid = self.lemmas.len();
                    self.lemmas.push(StepLemmaCert {
                        lhs_head: lh,
                        lhs_stk: ls,
                        rhs_head: rh,
                        rhs_stk: rs,
                        strict: bstr && sstr,
                        base_ops: bops,
                        step_ops: sops,
                    });
                    return Some(lid);
                }
                ProveOutcome::Failed {
                    ih_hint: Some((tgt, _)),
                } => {
                    if let PTerm::Wrap { wid, a, b, .. } = flatten_wrap(&tgt) {
                        if a > 0 || b > 0 {
                            if let Some((nh, ns, nrh, nrs, nid)) =
                                generalize_sig_repl(self.ws, &lh, &ls, &rh, &rs, &tgt, Some(wid))
                            {
                                let saved = self.sample_xs.clone();
                                let wit = tgt.eval(self.ws, 0, 0, &self.sample_xs);
                                while self.sample_xs.len() <= nid as usize {
                                    self.sample_xs.push(wit.clone());
                                }
                                self.sample_xs[nid as usize] = wit;
                                let env2: Vec<PTerm> = (0..=nh
                                    .max_tvar()
                                    .max(nrh.max_tvar())
                                    .unwrap_or(0)
                                    .max(nid)
                                    .max(8))
                                    .map(PTerm::TVar)
                                    .collect();
                                if let ProveOutcome::Proved {
                                    ops: b2,
                                    strict: bs2,
                                    ..
                                } = self.prove_path(
                                    nh.inst(0, 0, &env2, 0),
                                    inst_stk(&ns, 0, 0, &env2),
                                    &nrh.inst(0, 0, &env2, 0),
                                    &inst_stk(&nrs, 0, 0, &env2),
                                    None,
                                    base_opts,
                                ) {
                                    let c2 = StepLemmaCert {
                                        lhs_head: nh.clone(),
                                        lhs_stk: ns.clone(),
                                        rhs_head: nrh.clone(),
                                        rhs_stk: nrs.clone(),
                                        strict: bs2,
                                        base_ops: b2.clone(),
                                        step_ops: Vec::new(),
                                    };
                                    if let ProveOutcome::Proved {
                                        ops: s2,
                                        strict: ss2,
                                        ..
                                    } = self.prove_path(
                                        nh.inst(1, 1, &env2, 0),
                                        inst_stk(&ns, 1, 1, &env2),
                                        &nrh.inst(1, 1, &env2, 0),
                                        &inst_stk(&nrs, 1, 1, &env2),
                                        Some(&c2),
                                        step_opts,
                                    ) {
                                        let lid = self.lemmas.len();
                                        self.lemmas.push(StepLemmaCert {
                                            lhs_head: nh,
                                            lhs_stk: ns,
                                            rhs_head: nrh,
                                            rhs_stk: nrs,
                                            strict: bs2 && ss2,
                                            base_ops: b2,
                                            step_ops: s2,
                                        });
                                        self.sample_xs = saved;
                                        return Some(lid);
                                    }
                                }
                                self.sample_xs = saved;
                            }
                        }
                    }
                    let (nh, ns, nrh, nrs, _) =
                        generalize_sig_repl(self.ws, &lh, &ls, &rh, &rs, &tgt, None)?;
                    let nid = max_tvar_sig(&nh, &ns, &nrh, &nrs).unwrap_or(0) as usize;
                    let wit = tgt.eval(self.ws, 0, 0, &self.sample_xs);
                    while self.sample_xs.len() <= nid {
                        self.sample_xs.push(wit.clone());
                    }
                    self.sample_xs[nid] = wit;
                    let cand_rh = if nh == lh && nrh != rh {
                        let e: Vec<PTerm> = (0..=nid.max(8) as u32).map(PTerm::TVar).collect();
                        if matches!(
                            self.prove_path(
                                nh.inst(0, 0, &e, 0),
                                inst_stk(&ns, 0, 0, &e),
                                &rh.inst(0, 0, &e, 0),
                                &inst_stk(&nrs, 0, 0, &e),
                                None,
                                base_opts
                            ),
                            ProveOutcome::Proved { .. }
                        ) {
                            rh.clone()
                        } else {
                            nrh
                        }
                    } else {
                        nrh
                    };
                    let ((slh, c1), (sls, c2), (srh, c3), (srs, c4)) = (
                        strip_tvar_offset(&nh),
                        strip_stk_offset(&ns),
                        strip_tvar_offset(&cand_rh),
                        strip_stk_offset(&nrs),
                    );
                    if ((c1 || c2 || c3 || c4) && slh != nh) || sls != ns {
                        lh = slh;
                        ls = sls;
                        rh = srh;
                        rs = srs;
                    } else {
                        lh = nh;
                        ls = ns;
                        rh = cand_rh;
                        rs = nrs;
                    }
                }
                ProveOutcome::Failed { ih_hint: None } => return None,
            }
        }
        None
    }
}
