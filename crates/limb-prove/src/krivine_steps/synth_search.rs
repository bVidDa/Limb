//! Checkpoint anti-unification, lemma discovery, and top-level `BKS` search loop.

use super::cert::{inst_stk, term_size, KrivineStepsCert, LoopMode, PStkItem, PTerm, SOp, Term};
use super::synth::{PathOpts, ProveOutcome, SynthCtx};
use super::unify::{
    collect_wrap_const_bases, generalize_sig_repl, max_tvar_sig, replace_pterm, strip_stk_offset,
    strip_tvar_offset, AntiUnifier,
};
use super::vm::{flatten_wrap, p_equiv, stk_exact_equiv, stk_prefix_equiv, verify_steps_cert};
use super::{
    compress_stk, compress_term, discover_wrappers, eval_concrete_lo_run, run_lo_concrete_trace,
};
use std::collections::{HashMap, HashSet};

impl<'a> SynthCtx<'a> {
    pub(crate) fn synthesize_lemma_for(
        &mut self,
        cur_h: &PTerm,
        cur_s: &[PStkItem],
        depth: usize,
    ) -> Option<usize> {
        if self.work_budget == 0 || self.sl_work_left == 0 {
            return None;
        }
        let key = (cur_h.clone(), cur_s.to_vec());
        if self.failed_lemmas.contains(&key) {
            return None;
        }
        let xs = self.sample_xs.clone();
        let mut ob = self.sl_work_left.min(1_200);
        let start_ob = ob;
        let r0 = eval_concrete_lo_run(self.ws, cur_h, cur_s, 0, &xs, 80, &mut ob);
        let r1 = eval_concrete_lo_run(self.ws, cur_h, cur_s, 1, &xs, 220, &mut ob);
        let r2 = eval_concrete_lo_run(self.ws, cur_h, cur_s, 2, &xs, 450, &mut ob);
        let used = start_ob - ob;
        self.sl_work_left = self.sl_work_left.saturating_sub(used.max(1));
        self.work_budget = self.work_budget.saturating_sub(used / 4);
        if r0.is_empty() || r1.is_empty() || r2.is_empty() || self.work_budget == 0 {
            if self.failed_lemmas.len() < 256 {
                self.failed_lemmas.insert(key);
            }
            return None;
        }
        let (il0, il1, il2) = (r0[0].2.len(), r1[0].2.len(), r2[0].2.len());
        let (mut cands, mut seen) = (Vec::new(), HashSet::new());
        for k in 0..=cur_s.len().min(4) {
            let tlen = |n: u32| -> usize {
                cur_s[k..]
                    .iter()
                    .map(|it| match it {
                        PStkItem::Single(_) => 1,
                        PStkItem::Rep { a, b, blk } => ((a * n + b) as usize) * blk.len(),
                    })
                    .sum()
            };
            let (t0, t1, t2) = (tlen(0), tlen(1), tlen(2));
            if t0 > il0 || t1 > il1 || t2 > il2 {
                continue;
            }
            let find_rets =
                |run: &[(usize, Term, Vec<Term>, usize)], tl: usize, tail: &[Term]| -> Vec<_> {
                    run.iter()
                        .filter(|(_, _, s, mt)| {
                            *mt >= tl
                                && s.len() >= tl
                                && s.len() <= tl + 4
                                && &s[s.len() - tl..] == tail
                        })
                        .map(|(b, h, s, _)| (*b, h.clone(), s[..s.len() - tl].to_vec()))
                        .collect()
                };
            let (rets0, rets1, rets2) = (
                find_rets(&r0, t0, &r0[0].2[il0 - t0..]),
                find_rets(&r1, t1, &r1[0].2[il1 - t1..]),
                find_rets(&r2, t2, &r2[0].2[il2 - t2..]),
            );
            if rets0.is_empty() || rets1.is_empty() || rets2.is_empty() {
                continue;
            }
            let lhs_s = cur_s[..k].to_vec();
            let comp1: Vec<_> = rets1
                .iter()
                .take(80)
                .map(|(b1, h1, s1)| {
                    (
                        *b1,
                        compress_term(self.ws, h1),
                        compress_stk(self.ws, s1, true),
                    )
                })
                .collect();
            self.work_budget = self.work_budget.saturating_sub(comp1.len() * 2);
            for &(b0, ref h0, ref s0) in rets0.iter().take(12) {
                if self.work_budget < 200 {
                    break;
                }
                let (ch0, cs0) = (compress_term(self.ws, h0), compress_stk(self.ws, s0, true));
                let mut m_cnt = 0usize;
                for &(b1, ref ch1, ref cs1) in &comp1 {
                    if self.work_budget < 200 || m_cnt >= 10 {
                        break;
                    }
                    self.work_budget -= 1;
                    if (b1 == 0 && b0 == 0) || cs0.len() != cs1.len() {
                        continue;
                    }
                    let mut au = AntiUnifier::default();
                    let Some(mut rh) = au.unify_pterm(&ch0, ch1, 0) else {
                        continue;
                    };
                    let mut rs = Vec::new();
                    if !cs0
                        .iter()
                        .zip(cs1)
                        .all(|(x, y)| au.unify_stk_item(x, y).map(|u| rs.push(u)).is_some())
                        || !au.vars.is_empty()
                    {
                        continue;
                    }
                    for (vi, xv) in xs.iter().enumerate() {
                        let vi32 = vi as u32;
                        let used = cur_h.max_tvar().is_some_and(|m| vi32 <= m)
                            || lhs_s.iter().any(|it| match it {
                                PStkItem::Single(t) => t.max_tvar().is_some_and(|m| vi32 <= m),
                                PStkItem::Rep { blk, .. } => {
                                    blk.iter().any(|t| t.max_tvar().is_some_and(|m| vi32 <= m))
                                }
                            });
                        if used {
                            let cx = compress_term(self.ws, xv);
                            rh = replace_pterm(self.ws, &rh, &cx, &PTerm::TVar(vi32)).0;
                            for it in &mut rs {
                                match it {
                                    PStkItem::Single(t) => {
                                        *t = replace_pterm(self.ws, t, &cx, &PTerm::TVar(vi32)).0
                                    }
                                    PStkItem::Rep { blk, .. } => {
                                        for t in blk {
                                            *t = replace_pterm(self.ws, t, &cx, &PTerm::TVar(vi32))
                                                .0;
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let eh2 = rh.eval(self.ws, 0, 2, &xs);
                    let es2: Vec<Term> = rs
                        .iter()
                        .flat_map(|it| match it {
                            PStkItem::Single(t) => vec![t.eval(self.ws, 0, 2, &xs)],
                            PStkItem::Rep { a, b, blk } => {
                                let ev: Vec<_> =
                                    blk.iter().map(|t| t.eval(self.ws, 0, 2, &xs)).collect();
                                (0..(a * 2 + b)).flat_map(|_| ev.clone()).collect()
                            }
                        })
                        .collect();
                    if rets2.iter().any(|(_, h2, s2)| h2 == &eh2 && s2 == &es2) {
                        let sig = (cur_h.clone(), lhs_s.clone(), rh, rs);
                        if seen.insert(sig.clone()) {
                            cands.push(sig);
                            m_cnt += 1;
                        }
                    }
                }
            }
        }
        for (lh, ls, rh, rs) in cands.into_iter().take(12) {
            if let Some(lid) =
                self.try_prove_lemma(lh.clone(), ls.clone(), rh.clone(), rs.clone(), depth)
            {
                return Some(lid);
            }
            if let PTerm::Wrap {
                wid: hw,
                a: ha,
                a2: 0,
                b: 0,
                base: hbase,
            } = flatten_wrap(&lh)
            {
                if ha > 0 {
                    for (si, it) in ls.iter().enumerate() {
                        if let PStkItem::Single(t) = it {
                            if let PTerm::Wrap {
                                wid: sw,
                                a: sa,
                                a2: 0,
                                b: sb,
                                base: sbase,
                            } = flatten_wrap(t)
                            {
                                if sw == hw && sa > ha {
                                    let rem = PTerm::Wrap {
                                        wid: sw,
                                        a: sa - ha,
                                        a2: 0,
                                        b: sb,
                                        base: sbase.clone(),
                                    };
                                    let nv = max_tvar_sig(&lh, &ls, &rh, &rs).map_or(0, |m| m + 1);
                                    let (vy, vx) = (PTerm::TVar(nv), PTerm::TVar(nv + 1));
                                    let mut gls = ls.clone();
                                    gls[si] = PStkItem::Single(PTerm::Wrap {
                                        wid: sw,
                                        a: ha,
                                        a2: 0,
                                        b: 0,
                                        base: Box::new(vy.clone()),
                                    });
                                    let (grh0, mut ch) = replace_pterm(self.ws, &rh, &rem, &vy);
                                    let grs0: Vec<_> = rs
                                        .iter()
                                        .map(|r| match r {
                                            PStkItem::Single(rt) => {
                                                let (n, c) = replace_pterm(self.ws, rt, &rem, &vy);
                                                ch |= c;
                                                PStkItem::Single(n)
                                            }
                                            o => o.clone(),
                                        })
                                        .collect();
                                    if ch {
                                        if let Some(lid) = self.try_prove_lemma(
                                            lh.clone(),
                                            gls.clone(),
                                            grh0.clone(),
                                            grs0.clone(),
                                            depth,
                                        ) {
                                            return Some(lid);
                                        }
                                        let glh = PTerm::Wrap {
                                            wid: hw,
                                            a: ha,
                                            a2: 0,
                                            b: 0,
                                            base: Box::new(vx.clone()),
                                        };
                                        let grs1 = grs0
                                            .iter()
                                            .map(|r| match r {
                                                PStkItem::Single(rt) => PStkItem::Single(
                                                    replace_pterm(self.ws, rt, &hbase, &vx).0,
                                                ),
                                                o => o.clone(),
                                            })
                                            .collect();
                                        if let Some(lid) = self.try_prove_lemma(
                                            glh,
                                            gls,
                                            replace_pterm(self.ws, &grh0, &hbase, &vx).0,
                                            grs1,
                                            depth,
                                        ) {
                                            return Some(lid);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            for it in &ls {
                if let PStkItem::Single(t) = it {
                    if let PTerm::Wrap { wid, a, b, .. } = flatten_wrap(t) {
                        if a > 0 || b > 0 {
                            if let Some((glh, gls, grh, grs, _)) =
                                generalize_sig_repl(self.ws, &lh, &ls, &rh, &rs, t, Some(wid))
                            {
                                if let Some(lid) = self.try_prove_lemma(
                                    glh.clone(),
                                    gls.clone(),
                                    grh.clone(),
                                    grs.clone(),
                                    depth,
                                ) {
                                    return Some(lid);
                                }
                                let mut cbs2 = Vec::new();
                                collect_wrap_const_bases(&glh, &mut cbs2);
                                for cb2 in cbs2.into_iter().take(2) {
                                    if let Some((g2, gs2, r2, rs2, _)) = generalize_sig_repl(
                                        self.ws, &glh, &gls, &grh, &grs, &cb2, None,
                                    ) {
                                        if let Some(lid) =
                                            self.try_prove_lemma(g2, gs2, r2, rs2, depth)
                                        {
                                            return Some(lid);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let mut cbs = Vec::new();
            collect_wrap_const_bases(&lh, &mut cbs);
            for it in &ls {
                if let PStkItem::Single(t) = it {
                    collect_wrap_const_bases(t, &mut cbs);
                }
            }
            for cb in cbs.into_iter().take(3) {
                let Some((glh, gls, grh, grs, _)) =
                    generalize_sig_repl(self.ws, &lh, &ls, &rh, &rs, &cb, None)
                else {
                    continue;
                };
                let nid = max_tvar_sig(&glh, &gls, &grh, &[]).unwrap_or(0) as usize;
                let saved = self.sample_xs.clone();
                let wit = cb.eval(self.ws, 0, 0, &self.sample_xs);
                while self.sample_xs.len() <= nid {
                    self.sample_xs.push(wit.clone());
                }
                self.sample_xs[nid] = wit;
                let ((slh, c1), (sls, c2), (srh, c3), (srs, c4)) = (
                    strip_tvar_offset(&glh),
                    strip_stk_offset(&gls),
                    strip_tvar_offset(&grh),
                    strip_stk_offset(&grs),
                );
                if c1 || c2 || c3 || c4 {
                    if let Some(lid) = self.try_prove_lemma(slh, sls, srh, srs, depth) {
                        self.sample_xs = saved;
                        return Some(lid);
                    }
                }
                if let Some(lid) = self.try_prove_lemma(glh.clone(), gls.clone(), grh, grs, depth) {
                    self.sample_xs = saved;
                    return Some(lid);
                }
                if glh.max_tvar().max(rh.max_tvar()).unwrap_or(0) < 6 {
                    if let Some(lid) = self.try_prove_lemma(glh, gls, rh.clone(), rs.clone(), depth)
                    {
                        self.sample_xs = saved;
                        return Some(lid);
                    }
                }
                self.sample_xs = saved;
            }
        }
        if self.failed_lemmas.len() < 256 {
            self.failed_lemmas.insert(key);
        }
        None
    }

    pub(crate) fn synthesize_2param_peel_lemma(
        &mut self,
        rf_h: &PTerm,
        rf_s: &[PStkItem],
        depth: usize,
    ) -> Option<usize> {
        let Some(PStkItem::Single(s0)) = rf_s.first() else {
            return None;
        };
        let PTerm::Wrap {
            wid,
            a,
            a2: 0,
            b: 0,
            ..
        } = flatten_wrap(s0)
        else {
            return None;
        };
        if a == 0 {
            return None;
        }
        fn min_n_b(p: &PTerm) -> Option<u32> {
            match p {
                PTerm::Wrap {
                    a, a2: 0, b, base, ..
                } if *a > 0 => Some(min_n_b(base).map_or(*b / *a, |m| m.min(*b / *a))),
                PTerm::Wrap { base, .. } | PTerm::Lam(base) => min_n_b(base),
                PTerm::App(f, x) => match (min_n_b(f), min_n_b(x)) {
                    (Some(u), Some(v)) => Some(u.min(v)),
                    (u, v) => u.or(v),
                },
                _ => None,
            }
        }
        fn move_n_to_m(p: &PTerm, sb: u32) -> PTerm {
            match p {
                PTerm::Wrap {
                    wid,
                    a,
                    a2: 0,
                    b,
                    base,
                } if *a > 0 => PTerm::Wrap {
                    wid: *wid,
                    a: 0,
                    a2: *a,
                    b: b.saturating_sub(*a * sb),
                    base: Box::new(move_n_to_m(base, sb)),
                },
                PTerm::Wrap {
                    wid,
                    a,
                    a2,
                    b,
                    base,
                } => PTerm::Wrap {
                    wid: *wid,
                    a: *a,
                    a2: *a2,
                    b: *b,
                    base: Box::new(move_n_to_m(base, sb)),
                },
                PTerm::Lam(b) => PTerm::Lam(Box::new(move_n_to_m(b, sb))),
                PTerm::App(f, x) => {
                    PTerm::App(Box::new(move_n_to_m(f, sb)), Box::new(move_n_to_m(x, sb)))
                }
                o => o.clone(),
            }
        }
        let max_k = rf_s.len().min(3);
        let mut min_b = min_n_b(rf_h);
        for it in &rf_s[1..max_k] {
            if let PStkItem::Single(t) = it {
                if let Some(mb) = min_n_b(t) {
                    min_b = Some(min_b.map_or(mb, |x| x.min(mb)));
                }
            }
        }
        let sb = min_b.unwrap_or(0);
        let h_m = move_n_to_m(rf_h, sb);
        for k in 1..=max_k {
            let mut ls = vec![PStkItem::Single(PTerm::Wrap {
                wid,
                a,
                a2: 0,
                b: 0,
                base: Box::new(PTerm::TVar(0)),
            })];
            let mut rs = vec![PStkItem::Single(PTerm::TVar(0))];
            if rf_s[1..k].iter().all(|it| match it {
                PStkItem::Single(t) => {
                    let tm = move_n_to_m(t, sb);
                    ls.push(PStkItem::Single(tm.clone()));
                    rs.push(PStkItem::Single(tm));
                    true
                }
                _ => false,
            }) {
                if let Some(lid) = self.try_prove_lemma(h_m.clone(), ls, h_m.clone(), rs, depth) {
                    return Some(lid);
                }
            }
        }
        None
    }
}

pub(crate) fn synthesize_from_entry(
    root: &Term,
    entry: &Term,
    pre_to_entry: &[SOp],
    total_budget: &mut usize,
) -> Option<KrivineStepsCert> {
    if *total_budget == 0 {
        return None;
    }
    let (trace, rig_hit) = run_lo_concrete_trace(entry, 650, 3000);
    if trace.len() < 6 || rig_hit.is_some() {
        return None;
    }
    let wrappers = discover_wrappers(&trace);
    let mut wsets: Vec<Vec<Term>> = wrappers.iter().map(|w| vec![w.clone()]).collect();
    let np = wrappers.len().min(4);
    for i in 0..np {
        for j in (i + 1)..np {
            wsets.push(vec![wrappers[i].clone(), wrappers[j].clone()]);
        }
    }
    wsets.push(vec![]);
    wsets.truncate(if trace.len() < 200 { 1 } else { 5 });

    let mut suf_min = vec![usize::MAX; trace.len()];
    let mut cm = usize::MAX;
    for i in (0..trace.len()).rev() {
        cm = cm.min(trace[i].stk.len());
        suf_min[i] = cm;
    }
    let mut ckpt_set = HashSet::new();
    for (i, st) in trace.iter().enumerate() {
        if st.stk.is_empty() || st.is_enter_lam || st.stk.len() == suf_min[i] {
            ckpt_set.insert(i);
        }
    }
    let mut hv: HashMap<&Term, Vec<usize>> = HashMap::new();
    for (i, st) in trace.iter().enumerate() {
        if term_size(&st.head) <= 55 {
            hv.entry(&st.head).or_default().push(i);
        }
    }
    let mut hvl: Vec<_> = hv.into_iter().filter(|(_, v)| v.len() >= 3).collect();
    hvl.sort_by_key(|a| std::cmp::Reverse(a.1.len()));
    for (_, vis) in hvl.into_iter().take(6) {
        for &idx in vis.iter().take(12) {
            ckpt_set.insert(idx);
            if idx + 1 < trace.len() {
                ckpt_set.insert(idx + 1);
            }
        }
        for &idx in vis.iter().step_by((vis.len() / 8).max(1)).take(8) {
            ckpt_set.insert(idx);
        }
    }
    for i in 1..trace.len().saturating_sub(1) {
        if trace[i].stk.len() <= trace[i - 1].stk.len()
            && trace[i].stk.len() < trace[i + 1].stk.len()
            && trace[i].stk.len() <= 14
        {
            ckpt_set.insert(i);
            ckpt_set.insert(i + 1);
        }
    }
    let mut ckpts: Vec<usize> = ckpt_set.into_iter().collect();
    ckpts.sort_unstable();
    if ckpts.len() > 72 {
        let mut slim: Vec<usize> = ckpts[..48].to_vec();
        slim.extend(
            ckpts[48..]
                .iter()
                .copied()
                .step_by(((ckpts.len() - 48) / 24).max(1)),
        );
        ckpts = slim;
    }

    let per_ws = (*total_budget).min(8_000);
    let mut sl_work_left = if trace.len() < 200 {
        300usize
    } else {
        4_500usize
    };
    for ws in wsets {
        if *total_budget == 0 {
            return None;
        }
        let mut ws_bgt = per_ws.min(*total_budget);
        let comp_rep: Vec<_> = ckpts
            .iter()
            .map(|&ci| {
                (
                    ci,
                    compress_term(&ws, &trace[ci].head),
                    compress_stk(&ws, &trace[ci].stk, true),
                )
            })
            .collect();
        let comp_flat: Vec<_> = ckpts
            .iter()
            .map(|&ci| {
                (
                    ci,
                    compress_term(&ws, &trace[ci].head),
                    compress_stk(&ws, &trace[ci].stk, false),
                )
            })
            .collect();
        let (mut tried, mut cands) = (HashSet::new(), Vec::new());
        for comp in [&comp_flat, &comp_rep] {
            for a_i in 0..comp.len() {
                let (ci1, ref h1, ref s1) = comp[a_i];
                for &(ci2, ref h2, ref s2) in &comp[(a_i + 1)..] {
                    if ci2 - ci1 > 400 {
                        continue;
                    }
                    let mode = if trace[ci1..ci2].iter().any(|t| t.is_enter_lam)
                        || (s1.is_empty() && s2.is_empty())
                    {
                        LoopMode::KMode
                    } else {
                        LoopMode::WMode
                    };
                    let stk_lens: Vec<usize> = match mode {
                        LoopMode::KMode => {
                            if s1.len() == s2.len() {
                                vec![s1.len()]
                            } else {
                                continue;
                            }
                        }
                        LoopMode::WMode => {
                            let min_raw = trace[ci1..=ci2]
                                .iter()
                                .map(|t| t.stk.len())
                                .min()
                                .unwrap_or(0);
                            let act = trace[ci1]
                                .stk
                                .len()
                                .saturating_sub(min_raw)
                                .max(1)
                                .min(s1.len())
                                .min(s2.len())
                                .min(5);
                            let mut ls = Vec::new();
                            if s1.is_empty() && s2.is_empty() {
                                ls.push(0);
                            } else if s1.len() >= act && s2.len() >= act {
                                ls.push(act);
                                if act < s1.len().min(s2.len()).min(5) {
                                    ls.push(act + 1);
                                }
                                let full = s1.len().min(s2.len()).min(5);
                                if full > act + 1 && s1.len() <= s2.len() {
                                    ls.push(full);
                                }
                            }
                            ls
                        }
                    };
                    for sl in stk_lens {
                        let mut au = AntiUnifier::default();
                        let Some(ih) = au.unify_pterm(h1, h2, 0) else {
                            continue;
                        };
                        let mut is = Vec::with_capacity(sl);
                        if !(0..sl).all(|j| {
                            au.unify_stk_item(&s1[j], &s2[j])
                                .map(|u| is.push(u))
                                .is_some()
                        }) {
                            continue;
                        }
                        if matches!(ih, PTerm::TVar(_))
                            || !tried.insert((ih.clone(), is.clone(), mode == LoopMode::KMode))
                        {
                            continue;
                        }
                        let (ix1, ix2): (Vec<_>, Vec<_>) = au.vars.into_iter().unzip();
                        let has_3pt = au.has_growing_param
                            && ix1.is_empty()
                            && ih.size() <= 80
                            && is.len() <= 5
                            && {
                                let (hn2, sn2) = (ih.inst(0, 2, &[], 0), inst_stk(&is, 0, 2, &[]));
                                comp.iter().any(|&(ci3, ref h3, ref s3)| {
                                    ci3 > ci2
                                        && h3.size() <= 120
                                        && p_equiv(&ws, 10, &hn2, h3)
                                        && if mode == LoopMode::KMode {
                                            stk_exact_equiv(&ws, s3, &sn2)
                                        } else {
                                            stk_prefix_equiv(&ws, 20, s3, &sn2).is_some()
                                        }
                                })
                            };
                        cands.push((
                            ci1,
                            ci2,
                            mode,
                            ih,
                            is,
                            ix1,
                            ix2,
                            au.has_growing_param,
                            has_3pt,
                        ));
                    }
                }
            }
        }
        cands.sort_by_key(|(ci1, ci2, _, ih, is, ix1, _, gr, h3)| {
            (
                !*h3,
                !*gr,
                ix1.len(),
                ih.size() + is.len() * 4,
                ci2 - ci1,
                *ci1,
            )
        });
        let mut lo_cache: HashMap<PTerm, Option<(usize, PTerm)>> = HashMap::new();
        let mut failed_lemmas: HashSet<(PTerm, Vec<PStkItem>)> = HashSet::new();
        for (ci1, ci2, mode, ih, is, ix1, ix2, gr, _) in cands
            .into_iter()
            .take(if trace.len() < 200 { 8 } else { 24 })
        {
            if ws_bgt == 0 {
                break;
            }
            let mut vars = vec![(ci1, ih.clone(), is.clone(), ix1)];
            if gr {
                let id: Vec<PTerm> = (0..=ix2.len().max(8) as u32).map(PTerm::TVar).collect();
                vars.push((ci2, ih.inst(1, 1, &id, 0), inst_stk(&is, 1, 1, &id), ix2));
            }
            for (sci, vh, vs, vix) in vars {
                if ws_bgt == 0 {
                    break;
                }
                let cb = ws_bgt.min(if trace.len() < 200 { 400 } else { 2_200 });
                let mut ctx = SynthCtx {
                    ws: &ws,
                    lemmas: Vec::new(),
                    sample_xs: vix.iter().map(|p| p.eval(&ws, 0, 0, &[])).collect(),
                    lo_cache: std::mem::take(&mut lo_cache),
                    failed_lemmas: std::mem::take(&mut failed_lemmas),
                    sl_work_left,
                    budget_calls: if trace.len() < 200 { 2 } else { 8 },
                    work_budget: cb,
                };
                let res = ctx.prove_path(
                    vh.clone(),
                    vs.clone(),
                    &vh,
                    &vs,
                    None,
                    PathOpts {
                        allow_kmove: mode == LoopMode::KMode,
                        wmode_prefix_tgt: mode == LoopMode::WMode,
                        match_target_vars: true,
                        need_strict: true,
                        depth: 0,
                        max_ops: 180,
                    },
                );
                lo_cache = ctx.lo_cache;
                failed_lemmas = ctx.failed_lemmas;
                sl_work_left = ctx.sl_work_left;
                let spent = (cb - ctx.work_budget).max(1);
                ws_bgt = ws_bgt.saturating_sub(spent);
                *total_budget = total_budget.saturating_sub(spent);
                if let ProveOutcome::Proved {
                    ops: loop_ops,
                    strict: true,
                    matched: Some(mr),
                } = res
                {
                    let mut pre_ops = pre_to_entry.to_vec();
                    for t in &trace[..sci] {
                        pre_ops.extend(t.ops.iter().cloned());
                    }
                    let cert = KrivineStepsCert {
                        wrappers: ws.clone(),
                        lemmas: ctx.lemmas,
                        mode,
                        pre_ops,
                        n0: 0,
                        init_xs: vix,
                        inv_head: vh,
                        inv_stk: vs,
                        loop_ops,
                        step_c: mr.c,
                        step_d: mr.d,
                        next_xs: mr.env,
                    };
                    if verify_steps_cert(&cert, root).is_ok() {
                        return Some(cert);
                    }
                }
            }
        }
    }
    None
}
