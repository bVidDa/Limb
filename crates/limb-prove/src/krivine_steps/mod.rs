//! Full-β `Steps` Parametric Stack-Polymorphic Krivine Engine (`BKS`).
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, deterministic, zero per-LID hardcoding.
//! Mirrors `lean/Theory/KrivineParamStepsCore.lean` and `lean/Theory/KrivineParamSteps.lean`.

mod cert;
mod synth;
mod synth_search;
mod unify;
mod vm;

pub use cert::{KrivineStepsCert, LoopMode};

use cert::{
    app, encode_open_blc, lam, term_abstract_sub, term_closed, term_lo_nf, term_size,
    term_size_capped, term_split_apps, term_subst_capped, PStkItem, PTerm, SOp, Term,
};
use limb_codec::Node;
use std::collections::{HashMap, HashSet, VecDeque};
use vm::{flatten_wrap, p_equiv, verify_steps_cert};

const DEFAULT_BFS_NODES: usize = 6;
const DEFAULT_TOTAL_BUDGET: usize = 8_000;

/// Search for a verified `BKS` divergence proof on a decoded `Node` tape.
pub fn find_krivine_steps_nodes(tree: &[Node]) -> Option<KrivineStepsCert> {
    let root = Term::from_nodes(tree)?;
    let cert = solve_bks(&root, DEFAULT_BFS_NODES)?;
    verify_steps_cert(&cert, &root).ok()?;
    Some(cert)
}

fn solve_bks(root: &Term, max_bfs_nodes: usize) -> Option<KrivineStepsCert> {
    let mut total_budget = DEFAULT_TOTAL_BUDGET;
    let mut queue: VecDeque<(Term, Vec<SOp>)> = VecDeque::new();
    let mut visited: HashSet<Term> = HashSet::new();
    queue.push_back((root.clone(), Vec::new()));
    visited.insert(root.clone());

    let mut explored = 0usize;
    while let Some((entry, pre_ops)) = queue.pop_front() {
        if explored >= max_bfs_nodes || total_budget == 0 {
            break;
        }
        explored += 1;
        if let Some(cert) =
            synth_search::synthesize_from_entry(root, &entry, &pre_ops, &mut total_budget)
        {
            return Some(cert);
        }
        let (_, rig_hit) = run_lo_concrete_trace(&entry, 200, 3000);
        if let Some((_, stk, ops_to_rig)) = rig_hit {
            for (idx, arg) in stk.into_iter().enumerate() {
                if term_size(&arg) <= 1200 && visited.insert(arg.clone()) {
                    let mut next_pre = pre_ops.clone();
                    next_pre.extend_from_slice(&ops_to_rig);
                    next_pre.push(SOp::PickRig(idx));
                    queue.push_back((arg, next_pre));
                }
            }
        }
    }
    None
}

// ============================================================================
// LO-Normalized Concrete Krivine Tracing & Wrapper Discovery
// ============================================================================

#[derive(Clone, Debug)]
pub(crate) struct TraceStep {
    pub head: Term,
    pub stk: Vec<Term>,
    pub ops: Vec<SOp>,
    pub is_enter_lam: bool,
}

pub(crate) type RigHit = (Term, Vec<Term>, Vec<SOp>);

pub(crate) fn run_lo_concrete_trace(
    start: &Term,
    max_betas: usize,
    max_size: usize,
) -> (Vec<TraceStep>, Option<RigHit>) {
    let mut head = start.clone();
    let mut stk: Vec<Term> = Vec::new();
    let mut trace: Vec<TraceStep> = Vec::new();
    let mut betas = 0usize;
    let mut lam_depth = 0usize;
    let mut ops_so_far: Vec<SOp> = Vec::new();
    let mut pending_lo: Vec<SOp> = Vec::new();

    while betas < max_betas {
        let (h2, mut extra) = term_split_apps(head);
        head = h2;
        if !extra.is_empty() {
            let n_new = extra.len();
            extra.extend(stk);
            stk = extra;
            for (idx, slot) in stk.iter_mut().enumerate().take(n_new.min(6)) {
                let sz = term_size(slot);
                if sz <= 450 {
                    let (nf, k, reached) = term_lo_nf(slot, 160, 1000);
                    if k > 0 && (reached || term_size(&nf) < sz) && term_size(&nf) <= sz + 40 {
                        *slot = nf;
                        pending_lo.push(SOp::LoArg { idx, k });
                        ops_so_far.push(SOp::LoArg { idx, k });
                    }
                }
            }
        }
        if !pending_lo.is_empty() {
            if let Some(prev) = trace.last_mut() {
                prev.ops.append(&mut pending_lo);
            }
        }
        if term_size(&head) > max_size || stk.len() > 200 {
            break;
        }
        match head.clone() {
            Term::Var(_) => return (trace, Some((head, stk, ops_so_far))),
            Term::Lam(body) => {
                if !stk.is_empty() {
                    let mut step_ops = std::mem::take(&mut pending_lo);
                    step_ops.push(SOp::Beta);
                    trace.push(TraceStep {
                        head: head.clone(),
                        stk: stk.clone(),
                        ops: step_ops,
                        is_enter_lam: false,
                    });
                    let arg = stk.remove(0);
                    let mut bgt = max_size;
                    match term_subst_capped(&body, 0, &arg, &mut bgt) {
                        Some(nh) => head = nh,
                        None => break,
                    }
                    betas += 1;
                    ops_so_far.push(SOp::Beta);
                } else {
                    let mut step_ops = std::mem::take(&mut pending_lo);
                    step_ops.push(SOp::EnterLam);
                    trace.push(TraceStep {
                        head: head.clone(),
                        stk: Vec::new(),
                        ops: step_ops,
                        is_enter_lam: true,
                    });
                    head = (*body).clone();
                    lam_depth += 1;
                    ops_so_far.push(SOp::EnterLam);
                    if lam_depth > 150 {
                        break;
                    }
                }
            }
            Term::App(_, _) => unreachable!(),
        }
    }
    (trace, None)
}

fn unshift_term(t: &Term, d: usize, cur_d: usize) -> Option<Term> {
    match t {
        Term::Var(i) if *i < cur_d => Some(Term::Var(*i)),
        Term::Var(i) if *i < cur_d + d => None,
        Term::Var(i) => Some(Term::Var(*i - d)),
        Term::Lam(b) => Some(lam(unshift_term(b, d, cur_d + 1)?)),
        Term::App(f, a) => Some(app(unshift_term(f, d, cur_d)?, unshift_term(a, d, cur_d)?)),
    }
}

pub(crate) fn unapply_wrap(w: &Term, u: &Term) -> Option<Term> {
    fn go(w: &Term, u: &Term, d: usize, bind: &mut Option<Term>) -> bool {
        match (w, u) {
            (Term::Var(i), _) if *i == d => {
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
            (Term::Var(i), Term::Var(j)) => (if *i < d { *i } else { *i - 1 }) == *j,
            (Term::Lam(wb), Term::Lam(ub)) => go(wb, ub, d + 1, bind),
            (Term::App(wf, wa), Term::App(uf, ua)) => go(wf, uf, d, bind) && go(wa, ua, d, bind),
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

fn peel_wrap_chain(w: &Term, t: &Term) -> (u32, Term) {
    let mut cur = t.clone();
    let mut k = 0u32;
    while k < 60 {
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
        PTerm::Wrap {
            wid,
            a,
            a2,
            b,
            base,
        } => Some(PTerm::Wrap {
            wid: *wid,
            a: *a,
            a2: *a2,
            b: *b,
            base: Box::new(unshift_pterm(base, d, cur_d)?),
        }),
    }
}

fn unapply_wrap_pterm(ws: &[Term], w: &Term, p: &PTerm, d: u32, bind: &mut Option<PTerm>) -> bool {
    match (w, p) {
        (Term::Var(i), _) if *i == d as usize => {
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
        (Term::Var(i), PTerm::BVar(j)) => {
            (if *i < d as usize { *i } else { *i - 1 }) == *j as usize
        }
        (Term::Lam(wb), PTerm::Lam(pb)) => unapply_wrap_pterm(ws, wb, pb, d + 1, bind),
        (Term::Lam(wb), PTerm::Const(Term::Lam(pb))) => {
            unapply_wrap_pterm(ws, wb, &PTerm::from_term(pb), d + 1, bind)
        }
        (Term::App(wf, wa), PTerm::App(pf, pa)) => {
            unapply_wrap_pterm(ws, wf, pf, d, bind) && unapply_wrap_pterm(ws, wa, pa, d, bind)
        }
        (Term::App(wf, wa), PTerm::Const(Term::App(pf, pa))) => {
            unapply_wrap_pterm(ws, wf, &PTerm::from_term(pf), d, bind)
                && unapply_wrap_pterm(ws, wa, &PTerm::from_term(pa), d, bind)
        }
        _ => false,
    }
}

pub(crate) fn refold_pterm(ws: &[Term], p: &PTerm) -> PTerm {
    let rec = match p {
        PTerm::BVar(_) | PTerm::TVar(_) | PTerm::Const(_) => p.clone(),
        PTerm::Lam(b) => PTerm::Lam(Box::new(refold_pterm(ws, b))),
        PTerm::App(f, a) => {
            PTerm::App(Box::new(refold_pterm(ws, f)), Box::new(refold_pterm(ws, a)))
        }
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
            base: Box::new(refold_pterm(ws, base)),
        },
    };
    let flat = flatten_wrap(&rec);
    if flat.size() > 350 {
        return flat;
    }
    for (wid, w) in ws.iter().enumerate() {
        let mut bind = None;
        if unapply_wrap_pterm(ws, w, &flat, 0, &mut bind) {
            if let Some(inner) = bind {
                let folded = flatten_wrap(&PTerm::Wrap {
                    wid,
                    a: 0,
                    a2: 0,
                    b: 1,
                    base: Box::new(inner),
                });
                if p_equiv(ws, 25, &flat, &folded) {
                    return folded;
                }
            }
        }
    }
    flat
}

pub(crate) fn refold_stk(ws: &[Term], stk: &[PStkItem]) -> Vec<PStkItem> {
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

fn collect_subterms(t: &Term, depth: usize, out: &mut Vec<Term>) {
    if depth == 0 || out.len() > 200 {
        return;
    }
    match t {
        Term::Var(_) => {}
        Term::Lam(b) => {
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
        Term::App(f, a) => {
            out.push((**f).clone());
            out.push((**a).clone());
            collect_subterms(f, depth - 1, out);
            collect_subterms(a, depth - 1, out);
        }
    }
}

pub(crate) fn discover_wrappers(trace: &[TraceStep]) -> Vec<Term> {
    let mut scores: HashMap<Term, (u32, usize)> = HashMap::new();
    let mut sampled: Vec<&Term> = Vec::new();
    let stride = (trace.len() / 80).max(1);
    for (i, st) in trace.iter().enumerate() {
        if i < 60 || st.stk.is_empty() || st.is_enter_lam || i % stride == 0 {
            sampled.push(&st.head);
            for a in st.stk.iter().take(4) {
                sampled.push(a);
            }
        }
    }
    let mut seen_u: HashSet<Term> = HashSet::new();
    let mut work_u: Vec<Term> = Vec::new();
    for u in sampled {
        let usz = term_size(u);
        if (4..=300).contains(&usz) && seen_u.insert(u.clone()) {
            work_u.push(u.clone());
            let mut inner = Vec::new();
            collect_subterms(u, 5, &mut inner);
            for sub in inner.into_iter().take(24) {
                let ssz = term_size(&sub);
                if (6..=220).contains(&ssz) && seen_u.insert(sub.clone()) {
                    work_u.push(sub);
                }
            }
        }
    }
    let mut disc_bgt = 12_000usize;
    'outer: for u in &work_u {
        let usz = term_size(u);
        let mut subs = Vec::new();
        collect_subterms(u, 8, &mut subs);
        let mut seen_v: HashSet<Term> = HashSet::new();
        for v in subs {
            if disc_bgt == 0 {
                break 'outer;
            }
            disc_bgt -= 1;
            let vsz = term_size(&v);
            if vsz < 2 || vsz >= usz || !seen_v.insert(v.clone()) {
                continue;
            }
            let (w, cnt) = term_abstract_sub(u, &v, 0);
            let wsz = term_size(&w);
            if cnt == 0
                || cnt > 2
                || w == Term::Var(0)
                || !(2..=60).contains(&wsz)
                || !term_closed(&w, 1)
            {
                continue;
            }
            let mut bgt = 4000;
            if term_subst_capped(&w, 0, &v, &mut bgt).as_ref() != Some(u) {
                continue;
            }
            let (chain_k, _) = peel_wrap_chain(&w, u);
            let min_k = if wsz == 2 { 3 } else { 2 };
            if chain_k >= min_k {
                let entry = scores.entry(w).or_insert((0, 0));
                entry.0 = entry.0.max(chain_k);
                entry.1 += 1;
            }
        }
    }
    let mut list: Vec<(Term, (u32, usize))> = scores.into_iter().collect();
    list.sort_by(|a, b| {
        b.1 .0
            .cmp(&a.1 .0)
            .then_with(|| term_size(&a.0).cmp(&term_size(&b.0)))
            .then_with(|| b.1 .1.cmp(&a.1 .1))
            .then_with(|| encode_open_blc(&a.0).cmp(&encode_open_blc(&b.0)))
    });
    list.into_iter().take(6).map(|(w, _)| w).collect()
}

fn has_deep_wrap(ws: &[Term], t: &Term) -> bool {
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
        Term::Var(_) => false,
        Term::Lam(b) => has_deep_wrap(ws, b),
        Term::App(f, a) => has_deep_wrap(ws, f) || has_deep_wrap(ws, a),
    }
}

pub(crate) fn compress_term(ws: &[Term], t: &Term) -> PTerm {
    let mut best: Option<(usize, u32, Term)> = None;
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
            a2: 0,
            b: k,
            base: Box::new(compress_term(ws, &base)),
        };
    }
    if term_closed(t, 0) && term_size(t) <= 60 && !has_deep_wrap(ws, t) {
        return PTerm::Const(t.clone());
    }
    match t {
        Term::Var(i) => PTerm::BVar(*i as u32),
        Term::Lam(b) => PTerm::Lam(Box::new(compress_term(ws, b))),
        Term::App(f, a) => PTerm::App(
            Box::new(compress_term(ws, f)),
            Box::new(compress_term(ws, a)),
        ),
    }
}

pub(crate) fn compress_stk(ws: &[Term], stk: &[Term], group_reps: bool) -> Vec<PStkItem> {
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

pub(crate) fn fuse_stk_reps(ws: &[Term], stk: &[PStkItem]) -> Vec<PStkItem> {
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
                        && blk1.iter().zip(blk2).all(|(x, y)| p_equiv(ws, 20, x, y))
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

pub(crate) fn eval_concrete_lo_run(
    ws: &[Term],
    head: &PTerm,
    stk: &[PStkItem],
    n: u32,
    xs: &[Term],
    max_betas: usize,
    work_budget: &mut usize,
) -> Vec<(usize, Term, Vec<Term>, usize)> {
    let mut h = head.eval(ws, 0, n, xs);
    let mut s = Vec::new();
    for it in stk {
        match it {
            PStkItem::Single(t) => s.push(t.eval(ws, 0, n, xs)),
            PStkItem::Rep { a, b, blk } => {
                let ev: Vec<Term> = blk.iter().map(|t| t.eval(ws, 0, n, xs)).collect();
                for _ in 0..(a * n + b) {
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
            let n_new = extra.len();
            extra.extend(s);
            s = extra;
            for slot in s.iter_mut().take(n_new.min(4)) {
                if *work_budget == 0 {
                    break;
                }
                let sz = term_size_capped(slot, 401);
                if sz <= 400 {
                    let (nf, k, reached) = term_lo_nf(slot, 60, 700);
                    *work_budget = work_budget.saturating_sub(k);
                    if k > 0 && (reached || term_size(&nf) < sz) && term_size(&nf) <= sz + 30 {
                        *slot = nf;
                    }
                }
            }
        }
        out.push((betas, h.clone(), s.clone(), min_tail));
        if betas >= max_betas || term_size(&h) > 3000 || s.len() > 200 {
            break;
        }
        match h {
            Term::Lam(body) if !s.is_empty() => {
                let arg = s.remove(0);
                min_tail = min_tail.min(s.len());
                let mut bgt = 3000;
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
