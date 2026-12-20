//! Demand-driven inductive lemma synthesis (CEGLG), symbolic loop proof search,
//! and Böhm-tree BFS entry solver for `KrivineParam` (`BKP`).
//!
//! Pure Rust, `wasm32-unknown-unknown` clean (deterministic work budgets, zero `Instant`),
//! zero floats, zero per-LID hardcoding.

use super::cert::{
    exec_ops, flatten_wrap, inst_stk, p_equiv, push_apps, stk_exact_equiv, stk_prefix_equiv,
    KrivineParamCert, LemmaCert, LoopMode, POp, PStkItem, PTerm, SymState,
};
use super::eval::{
    compress_stk, compress_term, discover_wrappers, eval_concrete_head_run, fuse_stk_reps,
    refold_pterm, refold_stk, run_concrete_trace,
};
use super::unify::{
    collect_wrap_const_bases, generalize_lemma_sig, match_state, max_tvar_in_sig, replace_pterm,
    strip_stk_tvar_offset, strip_tvar_wrap_offset, AntiUnifier, MatchRes,
};
use super::verify_param_cert;
use crate::schemes::SchemeTerm;
use std::collections::HashSet;
use SchemeTerm::Lam;

struct SynthCtx<'a> {
    ws: &'a [SchemeTerm],
    lemmas: Vec<LemmaCert>,
    sample_xs: Vec<SchemeTerm>,
    budget_calls: usize,
    work_budget: usize,
}

enum ProveOutcome {
    Proved {
        ops: Vec<POp>,
        strict: bool,
        matched: Option<MatchRes>,
    },
    Failed {
        ih_hint: Option<(PTerm, PTerm)>,
    },
}

#[derive(Clone, Copy)]
struct PathOpts {
    allow_kmove: bool,
    wmode_prefix_tgt: bool,
    match_target_vars: bool,
    need_strict: bool,
    depth: usize,
    max_ops: usize,
}

impl<'a> SynthCtx<'a> {
    fn prove_path(
        &mut self,
        start_h: PTerm,
        start_s: Vec<PStkItem>,
        tgt_h: &PTerm,
        tgt_s: &[PStkItem],
        ih_lemma: Option<&LemmaCert>,
        opts: PathOpts,
    ) -> ProveOutcome {
        let mut st = SymState {
            head: start_h,
            stk: start_s,
            strict: false,
        };
        let mut ops = Vec::new();
        let mut best_ih_hint: Option<(PTerm, PTerm)> = None;

        for _ in 0..opts.max_ops {
            if self.work_budget == 0 {
                return ProveOutcome::Failed {
                    ih_hint: best_ih_hint,
                };
            }
            st.head = push_apps(st.head, &mut st.stk);
            if st.head.size() > 2500 || st.stk.len() > 80 {
                return ProveOutcome::Failed {
                    ih_hint: best_ih_hint,
                };
            }
            self.work_budget = self.work_budget.saturating_sub(1);
            let rf_head = refold_pterm(self.ws, &st.head);
            let rf_stk = fuse_stk_reps(self.ws, &refold_stk(self.ws, &st.stk));

            if !opts.need_strict || st.strict {
                if opts.match_target_vars {
                    let (m, _) = match_state(
                        self.ws,
                        tgt_h,
                        tgt_s,
                        &rf_head,
                        &rf_stk,
                        None,
                        !opts.wmode_prefix_tgt,
                    );
                    if let Some(mr) = m {
                        if mr.c >= 1 && (mr.c > 1 || mr.d > 0 || !mr.env.is_empty() || st.strict) {
                            return ProveOutcome::Proved {
                                ops,
                                strict: st.strict,
                                matched: Some(mr),
                            };
                        }
                    }
                } else if p_equiv(self.ws, 50, &st.head, tgt_h) {
                    let stk_ok = if opts.wmode_prefix_tgt {
                        stk_prefix_equiv(self.ws, 80, &st.stk, tgt_s).is_some()
                    } else {
                        stk_exact_equiv(self.ws, &st.stk, tgt_s)
                    };
                    if stk_ok {
                        return ProveOutcome::Proved {
                            ops,
                            strict: st.strict,
                            matched: None,
                        };
                    }
                }
            }

            let is_blocked_wrap =
                matches!(flatten_wrap(&rf_head), PTerm::Wrap { a, b: 0, .. } if a > 0);
            let is_blocked_rep = matches!(
                (&st.head, st.stk.first()),
                (PTerm::Lam(_) | PTerm::Const(Lam(_)), Some(PStkItem::Rep { a, b: 0, .. })) if *a > 0
            );
            let is_blocked_tvar = matches!(st.head, PTerm::TVar(_));

            if is_blocked_wrap || is_blocked_rep || is_blocked_tvar {
                if let Some(ih) = ih_lemma {
                    let (m, hint) = match_state(
                        self.ws,
                        &ih.lhs_head,
                        &ih.lhs_stk,
                        &rf_head,
                        &rf_stk,
                        Some((1, 0)),
                        false,
                    );
                    if let Some(mr) = m {
                        let op = POp::ApplyIH { env: mr.env };
                        if let Ok(nst) = exec_ops(
                            self.ws,
                            &self.lemmas,
                            Some(ih),
                            opts.allow_kmove,
                            st.clone(),
                            std::slice::from_ref(&op),
                        ) {
                            st = nst;
                            ops.push(op);
                            continue;
                        }
                    } else if best_ih_hint.is_none() && hint.is_some() {
                        best_ih_hint = hint;
                    }
                }

                let mut applied = false;
                for lid in (0..self.lemmas.len()).rev() {
                    let lem = &self.lemmas[lid];
                    let (m, _) = match_state(
                        self.ws,
                        &lem.lhs_head,
                        &lem.lhs_stk,
                        &rf_head,
                        &rf_stk,
                        None,
                        false,
                    );
                    if let Some(mr) = m {
                        let op = POp::ApplyLemma {
                            lid,
                            c: mr.c,
                            d: mr.d,
                            env: mr.env,
                        };
                        if let Ok(nst) = exec_ops(
                            self.ws,
                            &self.lemmas,
                            ih_lemma,
                            opts.allow_kmove,
                            st.clone(),
                            std::slice::from_ref(&op),
                        ) {
                            st = nst;
                            ops.push(op);
                            applied = true;
                            break;
                        }
                    }
                }
                if applied {
                    continue;
                }

                if best_ih_hint.is_some() {
                    return ProveOutcome::Failed {
                        ih_hint: best_ih_hint,
                    };
                }
                if (is_blocked_wrap || is_blocked_rep) && opts.depth < 5 && self.budget_calls > 0 {
                    self.budget_calls -= 1;
                    if let Some(new_lid) =
                        self.synthesize_lemma_for(&rf_head, &rf_stk, opts.depth + 1)
                    {
                        let lem = &self.lemmas[new_lid];
                        let (m, _) = match_state(
                            self.ws,
                            &lem.lhs_head,
                            &lem.lhs_stk,
                            &rf_head,
                            &rf_stk,
                            None,
                            false,
                        );
                        if let Some(mr) = m {
                            let op = POp::ApplyLemma {
                                lid: new_lid,
                                c: mr.c,
                                d: mr.d,
                                env: mr.env,
                            };
                            if let Ok(nst) = exec_ops(
                                self.ws,
                                &self.lemmas,
                                ih_lemma,
                                opts.allow_kmove,
                                st.clone(),
                                std::slice::from_ref(&op),
                            ) {
                                st = nst;
                                ops.push(op);
                                continue;
                            }
                        }
                    }
                }
                return ProveOutcome::Failed {
                    ih_hint: best_ih_hint,
                };
            }

            let next_op = match flatten_wrap(&st.head) {
                PTerm::Wrap { a: 0, b: 0, .. } => POp::UnfoldWrap,
                PTerm::Wrap { b, .. } if b > 0 => POp::UnfoldWrap,
                PTerm::Lam(_) | PTerm::Const(Lam(_)) => match st.stk.first() {
                    Some(PStkItem::Single(_)) => POp::Beta,
                    Some(PStkItem::Rep { a: 0, b: 0, .. }) => POp::UnfoldRep,
                    Some(PStkItem::Rep { b, .. }) if *b > 0 => POp::UnfoldRep,
                    None if opts.allow_kmove => POp::EnterLam,
                    _ => {
                        return ProveOutcome::Failed {
                            ih_hint: best_ih_hint,
                        }
                    }
                },
                _ => {
                    return ProveOutcome::Failed {
                        ih_hint: best_ih_hint,
                    }
                }
            };
            match exec_ops(
                self.ws,
                &self.lemmas,
                ih_lemma,
                opts.allow_kmove,
                st.clone(),
                std::slice::from_ref(&next_op),
            ) {
                Ok(nst) => {
                    st = nst;
                    ops.push(next_op);
                }
                Err(_) => {
                    return ProveOutcome::Failed {
                        ih_hint: best_ih_hint,
                    }
                }
            }
        }
        ProveOutcome::Failed {
            ih_hint: best_ih_hint,
        }
    }

    fn try_prove_lemma(
        &mut self,
        mut lhs_h: PTerm,
        mut lhs_s: Vec<PStkItem>,
        mut rhs_h: PTerm,
        mut rhs_s: Vec<PStkItem>,
        depth: usize,
    ) -> Option<usize> {
        for _ in 0..4 {
            if self.work_budget == 0 {
                return None;
            }
            let max_v = [lhs_h.max_tvar(), rhs_h.max_tvar()]
                .into_iter()
                .flatten()
                .max()
                .unwrap_or(0);
            let id_env: Vec<PTerm> = (0..=max_v.max(8)).map(PTerm::TVar).collect();

            let base_opts = PathOpts {
                allow_kmove: false,
                wmode_prefix_tgt: false,
                match_target_vars: false,
                need_strict: false,
                depth,
                max_ops: 80,
            };
            let (base_ops, base_strict) = match self.prove_path(
                lhs_h.inst(0, 0, &id_env, 0),
                inst_stk(&lhs_s, 0, 0, &id_env),
                &rhs_h.inst(0, 0, &id_env, 0),
                &inst_stk(&rhs_s, 0, 0, &id_env),
                None,
                base_opts,
            ) {
                ProveOutcome::Proved { ops, strict, .. } => (ops, strict),
                ProveOutcome::Failed { .. } => return None,
            };

            let cand_lem = LemmaCert {
                lhs_head: lhs_h.clone(),
                lhs_stk: lhs_s.clone(),
                rhs_head: rhs_h.clone(),
                rhs_stk: rhs_s.clone(),
                strict: base_strict,
                base_ops: base_ops.clone(),
                step_ops: Vec::new(),
            };
            let step_opts = PathOpts {
                max_ops: 100,
                ..base_opts
            };
            match self.prove_path(
                lhs_h.inst(1, 1, &id_env, 0),
                inst_stk(&lhs_s, 1, 1, &id_env),
                &rhs_h.inst(1, 1, &id_env, 0),
                &inst_stk(&rhs_s, 1, 1, &id_env),
                Some(&cand_lem),
                step_opts,
            ) {
                ProveOutcome::Proved {
                    ops: step_ops,
                    strict: step_strict,
                    ..
                } => {
                    let lid = self.lemmas.len();
                    self.lemmas.push(LemmaCert {
                        lhs_head: lhs_h,
                        lhs_stk: lhs_s,
                        rhs_head: rhs_h,
                        rhs_stk: rhs_s,
                        strict: base_strict && step_strict,
                        base_ops,
                        step_ops,
                    });
                    return Some(lid);
                }
                ProveOutcome::Failed {
                    ih_hint: Some((target, _)),
                } => {
                    let (nh, ns, nrh, nrs) =
                        generalize_lemma_sig(self.ws, &lhs_h, &lhs_s, &rhs_h, &rhs_s, &target)?;
                    let new_id = max_tvar_in_sig(&nh, &ns, &nrh, &[]).unwrap_or(0) as usize;
                    let witness = target.eval(self.ws, 0, 0, &self.sample_xs);
                    while self.sample_xs.len() <= new_id {
                        self.sample_xs.push(witness.clone());
                    }
                    self.sample_xs[new_id] = witness;
                    let (slh, c1) = strip_tvar_wrap_offset(&nh);
                    let (sls, c2) = strip_stk_tvar_offset(&ns);
                    let (srh, c3) = strip_tvar_wrap_offset(&nrh);
                    let (srs, c4) = strip_stk_tvar_offset(&nrs);
                    if ((c1 || c2 || c3 || c4) && slh != nh) || sls != ns {
                        lhs_h = slh;
                        lhs_s = sls;
                        rhs_h = srh;
                        rhs_s = srs;
                    } else {
                        lhs_h = nh;
                        lhs_s = ns;
                        rhs_h = nrh;
                        rhs_s = nrs;
                    }
                }
                ProveOutcome::Failed { ih_hint: None } => return None,
            }
        }
        None
    }

    fn synthesize_lemma_for(
        &mut self,
        cur_head: &PTerm,
        cur_stk: &[PStkItem],
        depth: usize,
    ) -> Option<usize> {
        if self.work_budget == 0 {
            return None;
        }
        let xs = self.sample_xs.clone();
        let mut oracle_bgt = self.work_budget.min(1_800);
        let start_bgt = oracle_bgt;
        let r0 = eval_concrete_head_run(self.ws, cur_head, cur_stk, 0, &xs, 120, &mut oracle_bgt);
        let r1 = eval_concrete_head_run(self.ws, cur_head, cur_stk, 1, &xs, 350, &mut oracle_bgt);
        let r2 = eval_concrete_head_run(self.ws, cur_head, cur_stk, 2, &xs, 900, &mut oracle_bgt);
        self.work_budget = self.work_budget.saturating_sub(start_bgt - oracle_bgt);
        if r0.is_empty() || r1.is_empty() || r2.is_empty() || self.work_budget == 0 {
            return None;
        }

        let (init_len0, init_len1, init_len2) = (r0[0].2.len(), r1[0].2.len(), r2[0].2.len());
        let mut candidates = Vec::new();
        let mut seen_sigs = HashSet::new();

        for k in 0..=cur_stk.len().min(4) {
            let tail_items = &cur_stk[k..];
            let tail_len = |n: u32| -> usize {
                tail_items
                    .iter()
                    .map(|it| match it {
                        PStkItem::Single(_) => 1,
                        PStkItem::Rep { a, b, blk } => ((a * n + b) as usize) * blk.len(),
                    })
                    .sum()
            };
            let (t0, t1, t2) = (tail_len(0), tail_len(1), tail_len(2));
            if t0 > init_len0 || t1 > init_len1 || t2 > init_len2 {
                continue;
            }
            let (tail0, tail1, tail2) = (
                &r0[0].2[init_len0 - t0..],
                &r1[0].2[init_len1 - t1..],
                &r2[0].2[init_len2 - t2..],
            );
            let find_returns = |run: &[(usize, SchemeTerm, Vec<SchemeTerm>, usize)],
                                tlen: usize,
                                tail: &[SchemeTerm]| {
                run.iter()
                    .filter(|(_, _, s, mt)| {
                        *mt >= tlen
                            && s.len() >= tlen
                            && s.len() <= tlen + 4
                            && &s[s.len() - tlen..] == tail
                    })
                    .map(|(b, h, s, _)| (*b, h.clone(), s[..s.len() - tlen].to_vec()))
                    .collect::<Vec<_>>()
            };
            let rets0 = find_returns(&r0, t0, tail0);
            let rets1 = find_returns(&r1, t1, tail1);
            let rets2 = find_returns(&r2, t2, tail2);
            if rets0.is_empty() || rets1.is_empty() || rets2.is_empty() {
                continue;
            }
            let lhs_h = cur_head.clone();
            let lhs_s = cur_stk[..k].to_vec();

            // Precompute compressed xs + LHS usage mask and O(1) lookup set for rets2.
            let comp_xs: Vec<(u32, PTerm)> = xs
                .iter()
                .enumerate()
                .filter_map(|(vi, xval)| {
                    let vi32 = vi as u32;
                    let used_in_lhs = cur_head.max_tvar().is_some_and(|m| vi32 <= m)
                        || lhs_s.iter().any(|it| match it {
                            PStkItem::Single(t) => t.max_tvar().is_some_and(|m| vi32 <= m),
                            PStkItem::Rep { blk, .. } => {
                                blk.iter().any(|t| t.max_tvar().is_some_and(|m| vi32 <= m))
                            }
                        });
                    used_in_lhs.then(|| (vi32, compress_term(self.ws, xval)))
                })
                .collect();
            let rets2_set: HashSet<(&SchemeTerm, &[SchemeTerm])> = rets2
                .iter()
                .map(|(_, h2, s2)| (h2, s2.as_slice()))
                .collect();

            let comp_rets1: Vec<(usize, PTerm, Vec<PStkItem>)> = rets1
                .iter()
                .take(200)
                .map(|(b1, h1, s1)| {
                    (
                        *b1,
                        compress_term(self.ws, h1),
                        compress_stk(self.ws, s1, true),
                    )
                })
                .collect();
            self.work_budget = self.work_budget.saturating_sub(comp_rets1.len() * 4);
            if self.work_budget == 0 {
                return None;
            }

            for &(b0, ref h0, ref s0) in rets0.iter().take(24) {
                if self.work_budget == 0 {
                    return None;
                }
                let ch0 = compress_term(self.ws, h0);
                let cs0 = compress_stk(self.ws, s0, true);
                let mut matched_for_b0 = 0usize;
                for &(b1, ref ch1, ref cs1) in &comp_rets1 {
                    if self.work_budget == 0 {
                        return None;
                    }
                    self.work_budget = self.work_budget.saturating_sub(1);
                    if (b1 == 0 && b0 == 0) || cs0.len() != cs1.len() {
                        continue;
                    }
                    if matched_for_b0 >= 10 {
                        break;
                    }
                    let mut au = AntiUnifier::default();
                    let Some(rh) = au.unify_pterm(&ch0, ch1, 0) else {
                        continue;
                    };
                    let mut rs = Vec::new();
                    let mut ok = true;
                    for (x, y) in cs0.iter().zip(cs1.iter()) {
                        if let Some(u) = au.unify_stk_item(x, y) {
                            rs.push(u);
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    if !ok || !au.vars.is_empty() {
                        continue;
                    }
                    let (mut rh_m, mut rs_m) = (rh, rs);
                    for (vi32, cx) in &comp_xs {
                        rh_m = replace_pterm(self.ws, &rh_m, cx, &PTerm::TVar(*vi32)).0;
                        for it in &mut rs_m {
                            match it {
                                PStkItem::Single(t) => {
                                    *t = replace_pterm(self.ws, t, cx, &PTerm::TVar(*vi32)).0;
                                }
                                PStkItem::Rep { blk, .. } => {
                                    for t in blk {
                                        *t = replace_pterm(self.ws, t, cx, &PTerm::TVar(*vi32)).0;
                                    }
                                }
                            }
                        }
                    }
                    let exp_h2 = rh_m.eval(self.ws, 0, 2, &xs);
                    let exp_s2: Vec<SchemeTerm> = rs_m
                        .iter()
                        .flat_map(|it| match it {
                            PStkItem::Single(t) => vec![t.eval(self.ws, 0, 2, &xs)],
                            PStkItem::Rep { a, b, blk } => {
                                let ev: Vec<SchemeTerm> =
                                    blk.iter().map(|t| t.eval(self.ws, 0, 2, &xs)).collect();
                                (0..(a * 2 + b)).flat_map(|_| ev.clone()).collect()
                            }
                        })
                        .collect();
                    if rets2_set.contains(&(&exp_h2, exp_s2.as_slice())) {
                        let sig = (lhs_h.clone(), lhs_s.clone(), rh_m, rs_m);
                        if seen_sigs.insert(sig.clone()) {
                            candidates.push(sig);
                            matched_for_b0 += 1;
                        }
                    }
                }
            }
        }

        for (lh, ls, rh, rs) in candidates.into_iter().take(12) {
            if let Some(lid) =
                self.try_prove_lemma(lh.clone(), ls.clone(), rh.clone(), rs.clone(), depth)
            {
                return Some(lid);
            }
            let mut const_bases = Vec::new();
            collect_wrap_const_bases(&lh, &mut const_bases);
            for it in &ls {
                if let PStkItem::Single(t) = it {
                    collect_wrap_const_bases(t, &mut const_bases);
                }
            }
            for cb in const_bases.into_iter().take(3) {
                let Some((glh, gls, grh, grs)) =
                    generalize_lemma_sig(self.ws, &lh, &ls, &rh, &rs, &cb)
                else {
                    continue;
                };
                let new_id = max_tvar_in_sig(&glh, &gls, &grh, &[]).unwrap_or(0) as usize;
                let witness = cb.eval(self.ws, 0, 0, &self.sample_xs);
                let saved_xs = self.sample_xs.clone();
                while self.sample_xs.len() <= new_id {
                    self.sample_xs.push(witness.clone());
                }
                self.sample_xs[new_id] = witness;
                let (slh, c1) = strip_tvar_wrap_offset(&glh);
                let (sls, c2) = strip_stk_tvar_offset(&gls);
                let (srh, c3) = strip_tvar_wrap_offset(&grh);
                let (srs, c4) = strip_stk_tvar_offset(&grs);
                if c1 || c2 || c3 || c4 {
                    if let Some(lid) = self.try_prove_lemma(slh, sls, srh, srs, depth) {
                        self.sample_xs = saved_xs;
                        return Some(lid);
                    }
                }
                if let Some(lid) =
                    self.try_prove_lemma(glh.clone(), gls.clone(), grh.clone(), grs.clone(), depth)
                {
                    self.sample_xs = saved_xs;
                    return Some(lid);
                }
                let max_v = [glh.max_tvar(), rh.max_tvar()]
                    .into_iter()
                    .flatten()
                    .max()
                    .unwrap_or(0);
                if max_v < 6 {
                    if let Some(lid) = self.try_prove_lemma(glh, gls, rh.clone(), rs.clone(), depth)
                    {
                        self.sample_xs = saved_xs;
                        return Some(lid);
                    }
                }
                self.sample_xs = saved_xs;
            }
        }
        None
    }
}

pub(crate) fn synthesize_from_entry(
    root: &SchemeTerm,
    entry: &SchemeTerm,
    pre_to_entry: &[POp],
    total_budget: &mut usize,
) -> Option<KrivineParamCert> {
    if *total_budget == 0 {
        return None;
    }
    let (trace, _) = run_concrete_trace(entry, 1800, 4000);
    if trace.len() < 6 {
        return None;
    }
    let wrappers = discover_wrappers(&trace);
    let mut wrapper_sets: Vec<Vec<SchemeTerm>> = wrappers.iter().map(|w| vec![w.clone()]).collect();
    wrapper_sets.push(vec![]);

    let mut suf_min = vec![usize::MAX; trace.len()];
    let mut cm = usize::MAX;
    for i in (0..trace.len()).rev() {
        cm = cm.min(trace[i].stk.len());
        suf_min[i] = cm;
    }
    let mut ckpts: Vec<usize> = (0..trace.len())
        .filter(|&i| {
            trace[i].stk.is_empty() || trace[i].is_enter_lam || trace[i].stk.len() == suf_min[i]
        })
        .collect();
    if ckpts.len() < 12 {
        for i in 1..trace.len().saturating_sub(1) {
            if trace[i].stk.len() <= trace[i - 1].stk.len()
                && trace[i].stk.len() <= trace[i + 1].stk.len()
                && !ckpts.contains(&i)
            {
                ckpts.push(i);
            }
        }
        ckpts.sort_unstable();
    }
    if ckpts.len() > 44 {
        let mut slim: Vec<usize> = ckpts.iter().copied().take(28).collect();
        let stride = ((ckpts.len() - 28) / 16).max(1);
        slim.extend(ckpts[28..].iter().copied().step_by(stride));
        ckpts = slim;
    }

    let per_ws = (*total_budget / wrapper_sets.len().max(1)).clamp(10_000, 24_000);
    for ws in wrapper_sets {
        if *total_budget == 0 {
            return None;
        }
        let mut ws_budget = per_ws.min(*total_budget);
        let comp: Vec<(usize, PTerm, Vec<PStkItem>)> = ckpts
            .iter()
            .map(|&ci| {
                let st = &trace[ci];
                (
                    ci,
                    compress_term(&ws, &st.head),
                    compress_stk(&ws, &st.stk, true),
                )
            })
            .collect();

        let mut tried_invs = HashSet::new();
        let mut cands = Vec::new();
        for a_i in 0..comp.len() {
            let (ci1, ref h1, ref s1) = comp[a_i];
            for &(ci2, ref h2, ref s2) in &comp[(a_i + 1)..] {
                if ci2 - ci1 > 800 {
                    continue;
                }
                let used_enter_lam = trace[ci1..ci2].iter().any(|t| t.is_enter_lam);
                let mode = if used_enter_lam || (s1.is_empty() && s2.is_empty()) {
                    LoopMode::KMode
                } else {
                    LoopMode::WMode
                };
                let stk_len = match mode {
                    LoopMode::KMode => {
                        if s1.len() != s2.len() {
                            continue;
                        }
                        s1.len()
                    }
                    LoopMode::WMode => {
                        if s1.len() > s2.len() {
                            continue;
                        }
                        s1.len().min(6)
                    }
                };
                let mut au = AntiUnifier::default();
                let Some(inv_h) = au.unify_pterm(h1, h2, 0) else {
                    continue;
                };
                let mut inv_s = Vec::new();
                let mut ok = true;
                for j in 0..stk_len {
                    if let Some(u) = au.unify_stk_item(&s1[j], &s2[j]) {
                        inv_s.push(u);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if !ok
                    || matches!(inv_h, PTerm::TVar(_))
                    || !tried_invs.insert((inv_h.clone(), inv_s.clone(), mode == LoopMode::KMode))
                {
                    continue;
                }
                let init_xs: Vec<PTerm> = au.vars.iter().map(|(v1, _)| v1.clone()).collect();
                cands.push((ci1, ci2, mode, inv_h, inv_s, init_xs, au.has_growing_param));
            }
        }

        cands.sort_by_key(|(ci1, ci2, _, inv_h, inv_s, init_xs, growing)| {
            (
                usize::from(!*growing),
                init_xs.len(),
                inv_h.size() + inv_s.len() * 4,
                ci2 - ci1,
                *ci1,
            )
        });

        for (ci1, _ci2, mode, inv_h, inv_s, init_xs, _growing) in cands.into_iter().take(24) {
            if ws_budget == 0 {
                break;
            }
            let cand_bgt = ws_budget.min(10_000);
            let sample_xs: Vec<SchemeTerm> =
                init_xs.iter().map(|p| p.eval(&ws, 0, 0, &[])).collect();
            let mut ctx = SynthCtx {
                ws: &ws,
                lemmas: Vec::new(),
                sample_xs,
                budget_calls: 18,
                work_budget: cand_bgt,
            };
            let res = ctx.prove_path(
                inv_h.clone(),
                inv_s.clone(),
                &inv_h,
                &inv_s,
                None,
                PathOpts {
                    allow_kmove: mode == LoopMode::KMode,
                    wmode_prefix_tgt: mode == LoopMode::WMode,
                    match_target_vars: true,
                    need_strict: true,
                    depth: 0,
                    max_ops: 150,
                },
            );
            let spent = cand_bgt - ctx.work_budget;
            ws_budget = ws_budget.saturating_sub(spent.max(1));
            *total_budget = total_budget.saturating_sub(spent.max(1));
            if let ProveOutcome::Proved {
                ops: loop_ops,
                strict: true,
                matched: Some(mr),
            } = res
            {
                let mut pre_ops = pre_to_entry.to_vec();
                pre_ops.extend(trace[..ci1].iter().map(|t| t.op.clone()));
                let cert = KrivineParamCert {
                    wrappers: ws.clone(),
                    lemmas: ctx.lemmas,
                    mode,
                    pre_ops,
                    n0: 0,
                    init_xs,
                    inv_head: inv_h,
                    inv_stk: inv_s,
                    loop_ops,
                    step_c: mr.c,
                    step_d: mr.d,
                    next_xs: mr.env,
                };
                if verify_param_cert(&cert, root).is_ok() {
                    return Some(cert);
                }
            }
        }
    }
    None
}
