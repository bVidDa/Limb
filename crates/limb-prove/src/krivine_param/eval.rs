//! Concrete Head+Lam tracing, 1-hole wrapper discovery/compression, anti-unification,
//! structural pattern matching, and concrete stack-watermark oracle for `KrivineParam`.

use super::cert::{
    app, encode_open_blc, flatten_wrap, lam, p_equiv, term_abstract_sub, term_closed, term_size,
    term_size_capped, term_split_apps, term_subst_capped, POp, PStkItem, PTerm,
};
use crate::schemes::SchemeTerm;
use std::collections::{HashMap, HashSet};
use SchemeTerm::{App, Lam, Var};

#[derive(Clone, Debug)]
pub(crate) struct TraceStep {
    pub head: SchemeTerm,
    pub stk: Vec<SchemeTerm>,
    pub op: POp,
    pub is_enter_lam: bool,
}

pub(crate) type RigHit = (SchemeTerm, Vec<SchemeTerm>, Vec<POp>);

/// Run concrete Krivine-style Head+Lam trace on `start` up to `max_betas`.
pub(crate) fn run_concrete_trace(
    start: &SchemeTerm,
    max_betas: usize,
    max_size: usize,
) -> (Vec<TraceStep>, Option<RigHit>) {
    let (mut head, mut stk) = term_split_apps(start.clone());
    let mut trace = Vec::new();
    let mut betas = 0usize;
    let mut lam_depth = 0usize;
    let mut ops_so_far = Vec::new();

    while betas < max_betas {
        let (h2, mut extra) = term_split_apps(head);
        head = h2;
        if !extra.is_empty() {
            extra.extend(stk);
            stk = extra;
        }
        if term_size_capped(&head, max_size).is_none() || stk.len() > 400 {
            break;
        }
        match head.clone() {
            Var(_) => return (trace, Some((head, stk, ops_so_far))),
            Lam(body) => {
                if !stk.is_empty() {
                    trace.push(TraceStep {
                        head: head.clone(),
                        stk: stk.clone(),
                        op: POp::Beta,
                        is_enter_lam: false,
                    });
                    let arg = stk.remove(0);
                    let mut bgt = max_size;
                    match term_subst_capped(&body, 0, &arg, &mut bgt) {
                        Some(nh) => head = nh,
                        None => break,
                    }
                    betas += 1;
                    ops_so_far.push(POp::Beta);
                } else {
                    trace.push(TraceStep {
                        head: head.clone(),
                        stk: Vec::new(),
                        op: POp::EnterLam,
                        is_enter_lam: true,
                    });
                    head = (*body).clone();
                    lam_depth += 1;
                    ops_so_far.push(POp::EnterLam);
                    if lam_depth > 200 {
                        break;
                    }
                }
            }
            App(_, _) => unreachable!(),
        }
    }
    (trace, None)
}

fn unshift_term(t: &SchemeTerm, d: usize, cur_d: usize) -> Option<SchemeTerm> {
    match t {
        Var(i) if *i < cur_d => Some(Var(*i)),
        Var(i) if *i < cur_d + d => None,
        Var(i) => Some(Var(*i - d)),
        Lam(b) => Some(lam(unshift_term(b, d, cur_d + 1)?)),
        App(f, a) => Some(app(unshift_term(f, d, cur_d)?, unshift_term(a, d, cur_d)?)),
    }
}

pub(crate) fn unapply_wrap(w: &SchemeTerm, u: &SchemeTerm) -> Option<SchemeTerm> {
    fn go(w: &SchemeTerm, u: &SchemeTerm, d: usize, bind: &mut Option<SchemeTerm>) -> bool {
        match (w, u) {
            (Var(i), _) if *i == d => {
                let Some(cand) = unshift_term(u, d, 0) else {
                    return false;
                };
                match bind {
                    None => {
                        *bind = Some(cand);
                        true
                    }
                    Some(prev) => prev == &cand,
                }
            }
            (Var(i), Var(j)) => {
                let expected = if *i < d { *i } else { *i - 1 };
                expected == *j
            }
            (Lam(wb), Lam(ub)) => go(wb, ub, d + 1, bind),
            (App(wf, wa), App(uf, ua)) => go(wf, uf, d, bind) && go(wa, ua, d, bind),
            _ => false,
        }
    }
    let mut bind = None;
    if go(w, u, 0, &mut bind) {
        let base = bind?;
        let mut bgt = 4000;
        if term_subst_capped(w, 0, &base, &mut bgt).as_ref() == Some(u) {
            return Some(base);
        }
    }
    None
}

fn peel_wrap_chain(w: &SchemeTerm, t: &SchemeTerm) -> (u32, SchemeTerm) {
    let mut cur = t.clone();
    let mut k = 0u32;
    while k < 300 {
        if let Some(next) = unapply_wrap(w, &cur) {
            if term_size(&next) < term_size(&cur) {
                cur = next;
                k += 1;
                continue;
            }
        }
        break;
    }
    (k, cur)
}

pub(crate) fn unshift_pterm(p: &PTerm, d: u32, cur_d: u32) -> Option<PTerm> {
    if d == 0 {
        return Some(p.clone());
    }
    match p {
        PTerm::BVar(i) if *i < cur_d => Some(PTerm::BVar(*i)),
        PTerm::BVar(i) if *i < cur_d + d => None,
        PTerm::BVar(i) => Some(PTerm::BVar(*i - d)),
        PTerm::TVar(i) => Some(PTerm::TVar(*i)),
        PTerm::Const(t) => Some(PTerm::Const(t.clone())),
        PTerm::Lam(b) => Some(PTerm::Lam(Box::new(unshift_pterm(b, d, cur_d + 1)?))),
        PTerm::App(f, a) => Some(PTerm::App(
            Box::new(unshift_pterm(f, d, cur_d)?),
            Box::new(unshift_pterm(a, d, cur_d)?),
        )),
        PTerm::Wrap { wid, a, b, base } => Some(PTerm::Wrap {
            wid: *wid,
            a: *a,
            b: *b,
            base: Box::new(unshift_pterm(base, d, cur_d)?),
        }),
    }
}

fn unapply_wrap_pterm(
    ws: &[SchemeTerm],
    w: &SchemeTerm,
    p: &PTerm,
    d: u32,
    bind: &mut Option<PTerm>,
) -> bool {
    match (w, p) {
        (Var(i), _) if *i == d as usize => {
            let Some(cand) = unshift_pterm(p, d, 0) else {
                return false;
            };
            match bind {
                None => {
                    *bind = Some(cand);
                    true
                }
                Some(prev) => p_equiv(ws, 20, prev, &cand),
            }
        }
        (Var(i), PTerm::BVar(j)) => {
            let expected = if *i < d as usize { *i } else { *i - 1 };
            expected == *j as usize
        }
        (Lam(wb), PTerm::Lam(pb)) => unapply_wrap_pterm(ws, wb, pb, d + 1, bind),
        (Lam(wb), PTerm::Const(Lam(pb))) => {
            unapply_wrap_pterm(ws, wb, &PTerm::from_term(pb), d + 1, bind)
        }
        (App(wf, wa), PTerm::App(pf, pa)) => {
            unapply_wrap_pterm(ws, wf, pf, d, bind) && unapply_wrap_pterm(ws, wa, pa, d, bind)
        }
        (App(wf, wa), PTerm::Const(App(pf, pa))) => {
            unapply_wrap_pterm(ws, wf, &PTerm::from_term(pf), d, bind)
                && unapply_wrap_pterm(ws, wa, &PTerm::from_term(pa), d, bind)
        }
        _ => false,
    }
}

pub(crate) fn refold_pterm(ws: &[SchemeTerm], p: &PTerm) -> PTerm {
    let rec = match p {
        PTerm::BVar(_) | PTerm::TVar(_) | PTerm::Const(_) => p.clone(),
        PTerm::Lam(b) => PTerm::Lam(Box::new(refold_pterm(ws, b))),
        PTerm::App(f, a) => {
            PTerm::App(Box::new(refold_pterm(ws, f)), Box::new(refold_pterm(ws, a)))
        }
        PTerm::Wrap { wid, a, b, base } => PTerm::Wrap {
            wid: *wid,
            a: *a,
            b: *b,
            base: Box::new(refold_pterm(ws, base)),
        },
    };
    let flat = flatten_wrap(&rec);
    for (wid, w) in ws.iter().enumerate() {
        let mut bind = None;
        if unapply_wrap_pterm(ws, w, &flat, 0, &mut bind) {
            if let Some(inner) = bind {
                let folded = flatten_wrap(&PTerm::Wrap {
                    wid,
                    a: 0,
                    b: 1,
                    base: Box::new(inner),
                });
                if p_equiv(ws, 30, &flat, &folded) {
                    return folded;
                }
            }
        }
    }
    flat
}

pub(crate) fn refold_stk(ws: &[SchemeTerm], stk: &[PStkItem]) -> Vec<PStkItem> {
    stk.iter()
        .map(|it| match it {
            PStkItem::Single(t) => PStkItem::Single(refold_pterm(ws, t)),
            PStkItem::Rep { a, b, blk } => PStkItem::Rep {
                a: *a,
                b: *b,
                blk: blk.iter().map(|t| refold_pterm(ws, t)).collect(),
            },
        })
        .collect()
}

fn collect_subterms(t: &SchemeTerm, depth: usize, out: &mut Vec<SchemeTerm>) {
    if depth == 0 || out.len() > 200 {
        return;
    }
    match t {
        Var(_) => {}
        Lam(b) => {
            if let Some(u) = unshift_term(b, 1, 0) {
                out.push(u);
            }
            let mut inner = Vec::new();
            collect_subterms(b, depth - 1, &mut inner);
            for x in inner {
                if let Some(u) = unshift_term(&x, 1, 0) {
                    out.push(u);
                }
            }
        }
        App(f, a) => {
            out.push((**f).clone());
            out.push((**a).clone());
            collect_subterms(f, depth - 1, out);
            collect_subterms(a, depth - 1, out);
        }
    }
}

pub(crate) fn discover_wrappers(trace: &[TraceStep]) -> Vec<SchemeTerm> {
    let mut scores: HashMap<SchemeTerm, (u32, usize)> = HashMap::new();
    let mut sampled: Vec<&SchemeTerm> = Vec::new();
    let stride = (trace.len() / 80).max(1);
    for (i, st) in trace.iter().enumerate() {
        if st.stk.is_empty() || st.is_enter_lam || i % stride == 0 {
            sampled.push(&st.head);
            for a in st.stk.iter().take(4) {
                sampled.push(a);
            }
        }
    }
    let mut seen_u: HashSet<&SchemeTerm> = HashSet::new();
    for u in sampled {
        let usz = term_size(u);
        if !(4..=350).contains(&usz) || !seen_u.insert(u) {
            continue;
        }
        let mut subs = Vec::new();
        collect_subterms(u, 8, &mut subs);
        for v in subs {
            let vsz = term_size(&v);
            if vsz < 2 || vsz >= usz {
                continue;
            }
            let (w, cnt) = term_abstract_sub(u, &v, 0);
            let wsz = term_size(&w);
            if cnt == 0 || w == Var(0) || !(3..=90).contains(&wsz) || !term_closed(&w, 1) {
                continue;
            }
            let mut bgt = 4000;
            if term_subst_capped(&w, 0, &v, &mut bgt).as_ref() != Some(u) {
                continue;
            }
            let (chain_k, _) = peel_wrap_chain(&w, u);
            if chain_k >= 2 {
                let entry = scores.entry(w).or_insert((0, 0));
                entry.0 = entry.0.max(chain_k);
                entry.1 += 1;
            }
        }
    }
    let mut list: Vec<(SchemeTerm, (u32, usize))> = scores.into_iter().collect();
    list.sort_by(|a, b| {
        b.1 .0
            .cmp(&a.1 .0)
            .then_with(|| term_size(&a.0).cmp(&term_size(&b.0)))
            .then_with(|| b.1 .1.cmp(&a.1 .1))
            .then_with(|| encode_open_blc(&a.0).cmp(&encode_open_blc(&b.0)))
    });
    list.into_iter().take(6).map(|(w, _)| w).collect()
}

fn has_deep_wrap(ws: &[SchemeTerm], t: &SchemeTerm) -> bool {
    if term_size(t) < 4 {
        return false;
    }
    for w in ws {
        if let Some(next) = unapply_wrap(w, t) {
            if term_size(&next) < term_size(t) && unapply_wrap(w, &next).is_some() {
                return true;
            }
        }
    }
    match t {
        Var(_) => false,
        Lam(b) => has_deep_wrap(ws, b),
        App(f, a) => has_deep_wrap(ws, f) || has_deep_wrap(ws, a),
    }
}

pub(crate) fn compress_term(ws: &[SchemeTerm], t: &SchemeTerm) -> PTerm {
    let mut best: Option<(usize, u32, SchemeTerm)> = None;
    for (wid, w) in ws.iter().enumerate() {
        let (k, base) = peel_wrap_chain(w, t);
        if k >= 1 && best.as_ref().is_none_or(|b| k > b.1) {
            best = Some((wid, k, base));
        }
    }
    if let Some((wid, k, base)) = best {
        return PTerm::Wrap {
            wid,
            a: 0,
            b: k,
            base: Box::new(compress_term(ws, &base)),
        };
    }
    if term_closed(t, 0) && term_size(t) <= 40 && !has_deep_wrap(ws, t) {
        return PTerm::Const(t.clone());
    }
    match t {
        Var(i) => PTerm::BVar(*i as u32),
        Lam(b) => PTerm::Lam(Box::new(compress_term(ws, b))),
        App(f, a) => PTerm::App(
            Box::new(compress_term(ws, f)),
            Box::new(compress_term(ws, a)),
        ),
    }
}

pub(crate) fn compress_stk(
    ws: &[SchemeTerm],
    stk: &[SchemeTerm],
    group_reps: bool,
) -> Vec<PStkItem> {
    let singles: Vec<PTerm> = stk.iter().map(|t| compress_term(ws, t)).collect();
    if !group_reps {
        return singles.into_iter().map(PStkItem::Single).collect();
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < singles.len() {
        let mut best: Option<(usize, u32)> = None;
        for blk_len in 1..=3 {
            if i + blk_len * 2 > singles.len() {
                continue;
            }
            let pat = &singles[i..i + blk_len];
            let mut reps = 1u32;
            while i + ((reps as usize) + 1) * blk_len <= singles.len()
                && &singles[i + (reps as usize) * blk_len..i + ((reps as usize) + 1) * blk_len]
                    == pat
            {
                reps += 1;
            }
            if reps >= 2 {
                let cov = (reps as usize) * blk_len;
                if best.is_none_or(|(bl, r)| cov > (r as usize) * bl) {
                    best = Some((blk_len, reps));
                }
            }
        }
        if let Some((blk_len, reps)) = best {
            out.push(PStkItem::Rep {
                a: 0,
                b: reps,
                blk: singles[i..i + blk_len].to_vec(),
            });
            i += (reps as usize) * blk_len;
        } else {
            out.push(PStkItem::Single(singles[i].clone()));
            i += 1;
        }
    }
    out
}

pub(crate) fn fuse_stk_reps(ws: &[SchemeTerm], stk: &[PStkItem]) -> Vec<PStkItem> {
    let mut cur: Vec<PStkItem> = stk
        .iter()
        .filter(|it| !matches!(it, PStkItem::Rep { a: 0, b: 0, .. }))
        .cloned()
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        let mut next: Vec<PStkItem> = Vec::with_capacity(cur.len());
        let mut i = 0;
        while i < cur.len() {
            let mut fused = false;
            for blk_len in 1..=3 {
                if i + blk_len < cur.len() {
                    if let PStkItem::Rep { a, b, blk } = &cur[i + blk_len] {
                        if blk.len() == blk_len
                            && (0..blk_len).all(|j| match &cur[i + j] {
                                PStkItem::Single(t) => p_equiv(ws, 20, t, &blk[j]),
                                _ => false,
                            })
                        {
                            next.push(PStkItem::Rep {
                                a: *a,
                                b: *b + 1,
                                blk: blk.clone(),
                            });
                            i += blk_len + 1;
                            fused = true;
                            changed = true;
                            break;
                        }
                    }
                }
            }
            if fused {
                continue;
            }
            if i + 1 < cur.len() {
                if let (
                    PStkItem::Rep {
                        a: a1,
                        b: b1,
                        blk: blk1,
                    },
                    PStkItem::Rep {
                        a: a2,
                        b: b2,
                        blk: blk2,
                    },
                ) = (&cur[i], &cur[i + 1])
                {
                    if blk1.len() == blk2.len()
                        && blk1
                            .iter()
                            .zip(blk2.iter())
                            .all(|(x, y)| p_equiv(ws, 20, x, y))
                    {
                        next.push(PStkItem::Rep {
                            a: a1 + a2,
                            b: b1 + b2,
                            blk: blk1.clone(),
                        });
                        i += 2;
                        changed = true;
                        continue;
                    }
                }
            }
            next.push(cur[i].clone());
            i += 1;
        }
        cur = next;
    }
    cur
}

/// Evaluate `(head, stk)` at concrete `(n, xs)` and run pure head-betas (`Head` only),
/// returning `(betas, head, stk, min_untouched_tail_len)` under a deterministic step budget.
pub(crate) fn eval_concrete_head_run(
    ws: &[SchemeTerm],
    head: &PTerm,
    stk: &[PStkItem],
    n: u32,
    xs: &[SchemeTerm],
    max_betas: usize,
    work_budget: &mut usize,
) -> Vec<(usize, SchemeTerm, Vec<SchemeTerm>, usize)> {
    let mut h = head.eval(ws, 0, n, xs);
    let mut s = Vec::new();
    for it in stk {
        match it {
            PStkItem::Single(t) => s.push(t.eval(ws, 0, n, xs)),
            PStkItem::Rep { a, b, blk } => {
                let cnt = a * n + b;
                let ev: Vec<SchemeTerm> = blk.iter().map(|t| t.eval(ws, 0, n, xs)).collect();
                for _ in 0..cnt {
                    s.extend(ev.iter().cloned());
                }
            }
        }
    }
    let mut min_tail = s.len();
    let mut out = Vec::new();
    let mut betas = 0;

    loop {
        if *work_budget == 0 {
            break;
        }
        *work_budget = work_budget.saturating_sub(1);
        let (h2, mut extra) = term_split_apps(h);
        h = h2;
        if !extra.is_empty() {
            extra.extend(s);
            s = extra;
        }
        if term_size_capped(&h, 4000).is_none() || s.len() > 400 {
            break;
        }
        out.push((betas, h.clone(), s.clone(), min_tail));
        if betas >= max_betas {
            break;
        }
        match h {
            Lam(body) if !s.is_empty() => {
                let arg = s.remove(0);
                if s.len() < min_tail {
                    min_tail = s.len();
                }
                let mut bgt = 4000;
                match term_subst_capped(&body, 0, &arg, &mut bgt) {
                    Some(nh) => h = nh,
                    None => break,
                }
                betas += 1;
            }
            _ => break,
        }
    }
    out
}
