//! General pure-beta parametric unary-counter divergence searcher & `BCL` emitter.
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, zero external deps,
//! deterministic, zero per-LID/BLC hardcoding. Emits `BCL S1` and `BCL S2` wire lines
//! verified 1:1 by `lean/Theory/CounterLoop.lean`.

use crate::schemes::{nodes_to_scheme_term, SchemeTerm};
use limb_codec::{blc, lid, Node};
use std::collections::HashSet;
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

const MAX_TERM_SIZE: usize = 2_048;
const MAX_TRACE_STEPS: usize = 52;
const MAX_S2_OPS: usize = 36;

/// Verified `CounterLoop` divergence certificate checkable by `Limb.Theory.CounterLoop`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CounterLoopCert {
    S1(S1Cert),
    S2(S2Cert),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct S1Cert {
    pub nl: usize, pub cut_h: usize, pub cut_b: usize, pub n0: usize,
    pub k_unf_h: usize, pub k_unf_l: usize, pub k_peel: usize, pub k_fin: usize,
    pub w0: String, pub base: String, pub y0: String, pub state0: String,
    pub peel0: String, pub tail: Vec<String>, pub y_next: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct S2Atom { pub k: usize, pub d: usize, pub base: String }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum S2Out { Const(String), Arg(usize, usize) }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum S2Op {
    HeadRule { arity: usize, k_step: usize, out: Vec<S2Out> },
    WrapRule { arity: usize, k_step: usize, out: Vec<S2Out> },
    Peel { dk: usize, dd: usize },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct S2Cert {
    pub cut: usize, pub swap: bool, pub k_peel: usize,
    pub w0: String, pub init: Vec<S2Atom>, pub ops: Vec<S2Op>,
}

impl CounterLoopCert {
    /// Wire mode tag (`S1` or `S2`).
    pub fn mode(&self) -> &'static str {
        match self { Self::S1(_) => "S1", Self::S2(_) => "S2" }
    }

    /// Format into the canonical `BCL` wire line for `Limb.Theory.CounterLoop.verifyBlcCounterLoopLine`.
    pub fn format_blc(&self, bits: &str) -> String {
        match self {
            Self::S1(c) => {
                let tail = if c.tail.is_empty() { "-".to_string() } else { c.tail.join(";") };
                format!(
                    "BCL S1 {bits} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
                    c.nl, c.cut_h, c.cut_b, c.n0, c.k_unf_h, c.k_unf_l, c.k_peel, c.k_fin,
                    c.w0, c.base, c.y0, c.state0, c.peel0, tail, c.y_next
                )
            }
            Self::S2(c) => {
                let swap = usize::from(c.swap);
                let init = c.init.iter().map(|a| format!("{},{},{}", a.k, a.d, a.base)).collect::<Vec<_>>().join(";");
                let ops = c.ops.iter().map(|op| match op {
                    S2Op::HeadRule { arity, k_step, out } => format!("H:{arity}:{k_step}:{}", fmt_outs(out)),
                    S2Op::WrapRule { arity, k_step, out } => format!("W:{arity}:{k_step}:{}", fmt_outs(out)),
                    S2Op::Peel { dk, dd } => format!("P:{dk}:{dd}"),
                }).collect::<Vec<_>>().join(";");
                format!("BCL S2 {bits} {} {swap} {} {} {init} {ops}", c.cut, c.k_peel, c.w0)
            }
        }
    }
}

fn fmt_outs(out: &[S2Out]) -> String {
    out.iter().map(|o| match o {
        S2Out::Const(t) => format!("C={t}"),
        S2Out::Arg(i, d) => format!("A={i}+{d}"),
    }).collect::<Vec<_>>().join("|")
}

/// Search for a `BCL` unary-counter divergence proof on a decoded `Node` tape.
pub fn find_counter_loop_nodes(nodes: &[Node]) -> Option<CounterLoopCert> {
    let t = nodes_to_scheme_term(nodes)?;
    search_s1(&t).or_else(|| search_s2(&t))
}

/// Search for a `BCL` unary-counter divergence proof on a BLC bitstring.
pub fn find_counter_loop_blc(bits: &str) -> Option<CounterLoopCert> {
    find_counter_loop_nodes(&blc::parse_blc(bits)?)
}

/// Search for a `BCL` unary-counter divergence proof on a `nuevo-lambda` LID.
pub fn find_counter_loop_lid(id: u64) -> Option<CounterLoopCert> {
    let mut nodes = Vec::new();
    lid::decode(id, 0, &mut nodes)?;
    find_counter_loop_nodes(&nodes)
}

// ============================================================================
// Term Utilities (Exact 1:1 Mirror of `CounterLoopCore.lean`)
// ============================================================================

fn app(f: SchemeTerm, a: SchemeTerm) -> SchemeTerm { App(Arc::new(f), Arc::new(a)) }
fn lam(b: SchemeTerm) -> SchemeTerm { Lam(Arc::new(b)) }
fn term_size(t: &SchemeTerm) -> usize {
    match t { Var(_) => 1, Lam(b) => 1 + term_size(b), App(f, a) => 1 + term_size(f) + term_size(a) }
}
fn closed(d: usize, t: &SchemeTerm) -> bool {
    match t { Var(i) => *i < d, Lam(b) => closed(d + 1, b), App(f, a) => closed(d, f) && closed(d, a) }
}
fn lift(cut: usize, t: &SchemeTerm) -> SchemeTerm {
    match t {
        Var(i) => Var(if *i < cut { *i } else { *i + 1 }),
        Lam(b) => lam(lift(cut + 1, b)),
        App(f, a) => app(lift(cut, f), lift(cut, a)),
    }
}
fn lift_n(n: usize, cut: usize, t: &SchemeTerm) -> SchemeTerm { (0..n).fold(t.clone(), |acc, _| lift(cut, &acc)) }
fn subst(k: usize, u: &SchemeTerm, t: &SchemeTerm) -> SchemeTerm {
    match t {
        Var(i) if *i < k => Var(*i),
        Var(i) if *i == k => u.clone(),
        Var(i) => Var(*i - 1),
        Lam(b) => lam(subst(k + 1, &lift(0, u), b)),
        App(f, a) => app(subst(k, u, f), subst(k, u, a)),
    }
}
fn subst2(nl: usize, x: &SchemeTerm, y: &SchemeTerm, t: &SchemeTerm) -> SchemeTerm { subst(nl, x, &subst(nl + 1, y, t)) }
fn wrap(nl: usize, w0: &SchemeTerm, x: &SchemeTerm) -> SchemeTerm { subst(nl, x, w0) }
fn wrap_n(nl: usize, w0: &SchemeTerm, n: usize, x: &SchemeTerm) -> SchemeTerm {
    (0..n).fold(x.clone(), |acc, _| wrap(nl, w0, &acc))
}
fn head_step(t: &SchemeTerm) -> Option<SchemeTerm> {
    let App(f, a) = t else { return None };
    match f.as_ref() {
        Lam(b) => { let r = subst(0, a, b); (term_size(&r) <= MAX_TERM_SIZE).then_some(r) }
        _ => head_step(f).map(|f2| app(f2, (**a).clone())),
    }
}
fn lo_step(t: &SchemeTerm) -> Option<SchemeTerm> {
    match t {
        App(f, a) => match f.as_ref() {
            Lam(b) => { let r = subst(0, a, b); (term_size(&r) <= MAX_TERM_SIZE).then_some(r) }
            _ => lo_step(f).map(|f2| app(f2, (**a).clone())).or_else(|| lo_step(a).map(|a2| app((**f).clone(), a2))),
        },
        Lam(b) => lo_step(b).map(lam),
        Var(_) => None,
    }
}
fn walk_head(k: usize, t: &SchemeTerm) -> Option<SchemeTerm> { (0..k).try_fold(t.clone(), |cur, _| head_step(&cur)) }
fn head_trace(t: &SchemeTerm, max_steps: usize) -> Vec<SchemeTerm> {
    let mut tr = vec![t.clone()];
    while tr.len() <= max_steps {
        let Some(nxt) = head_step(tr.last().unwrap()) else { break };
        tr.push(nxt);
    }
    tr
}
fn strip_lams(nl: usize, mut t: &SchemeTerm) -> Option<SchemeTerm> {
    for _ in 0..nl { let Lam(b) = t else { return None }; t = b; }
    Some(t.clone())
}
fn split_apps(mut t: &SchemeTerm) -> (SchemeTerm, Vec<SchemeTerm>) {
    let mut args = Vec::new();
    while let App(f, a) = t { args.push((**a).clone()); t = f; }
    args.reverse();
    (t.clone(), args)
}
fn apply_args(f: SchemeTerm, args: &[SchemeTerm]) -> SchemeTerm { args.iter().fold(f, |acc, a| app(acc, a.clone())) }
fn has_head_prefix(target: &SchemeTerm, u: &SchemeTerm) -> bool {
    u == target || matches!(u, App(f, _) if has_head_prefix(target, f))
}
fn next_state(nl: usize, w0: &SchemeTerm, y_next: &SchemeTerm, state0: &SchemeTerm) -> SchemeTerm {
    subst(nl + 1, y_next, &subst(nl, &lift(nl + 1, w0), &lift(nl + 1, &lift(nl + 2, state0))))
}
fn encode_open_blc(t: &SchemeTerm) -> String {
    fn go(t: &SchemeTerm, out: &mut String) {
        match t {
            Var(i) => { for _ in 0..=*i { out.push('1'); } out.push('0'); }
            Lam(b) => { out.push_str("00"); go(b, out); }
            App(f, a) => { out.push_str("01"); go(f, out); go(a, out); }
        }
    }
    let mut out = String::new();
    go(t, &mut out);
    out
}

fn abstract_subterm(needle: &SchemeTerm, var_idx: usize, t: &SchemeTerm) -> (SchemeTerm, bool) {
    fn go(needle: &SchemeTerm, depth: usize, var_idx: usize, t: &SchemeTerm) -> (SchemeTerm, bool) {
        if *t == lift_n(depth, 0, needle) { return (Var(var_idx + depth), true); }
        match t {
            Var(i) => (Var(*i), false),
            Lam(b) => { let (b2, hit) = go(needle, depth + 1, var_idx, b); (lam(b2), hit) }
            App(f, a) => {
                let ((f2, hf), (a2, ha)) = (go(needle, depth, var_idx, f), go(needle, depth, var_idx, a));
                (app(f2, a2), hf || ha)
            }
        }
    }
    go(needle, 0, var_idx, t)
}

fn unlift_n(depth: usize, t: &SchemeTerm) -> Option<SchemeTerm> {
    fn go(depth: usize, cut: usize, t: &SchemeTerm) -> Option<SchemeTerm> {
        match t {
            Var(i) if *i < cut => Some(Var(*i)),
            Var(i) if *i >= cut + depth => Some(Var(*i - depth)),
            Var(_) => None,
            Lam(b) => go(depth, cut + 1, b).map(lam),
            App(f, a) => Some(app(go(depth, cut, f)?, go(depth, cut, a)?)),
        }
    }
    go(depth, 0, t)
}

/// Unwrap one `w0` layer (`Var(slot)` replaced by `inner` with `closed(inner_d, inner)`).
fn unwrap_one_scoped(slot: usize, inner_d: usize, w0: &SchemeTerm, t: &SchemeTerm) -> Option<SchemeTerm> {
    fn go(slot: usize, inner_d: usize, depth: usize, pat: &SchemeTerm, t: &SchemeTerm, bound: &mut Option<SchemeTerm>) -> bool {
        match pat {
            Var(i) if *i == slot + depth => {
                let Some(inner) = unlift_n(depth, t) else { return false };
                if !closed(inner_d, &inner) { return false; }
                match bound { None => { *bound = Some(inner); true } Some(prev) => *prev == inner }
            }
            Var(i) => matches!(t, Var(j) if i == j),
            Lam(pb) => matches!(t, Lam(tb) if go(slot, inner_d, depth + 1, pb, tb, bound)),
            App(pf, pa) => matches!(t, App(tf, ta)
                if go(slot, inner_d, depth, pf, tf, bound) && go(slot, inner_d, depth, pa, ta, bound)),
        }
    }
    let mut bound = None;
    go(slot, inner_d, 0, w0, t, &mut bound).then(|| bound.filter(|inner| subst(slot, inner, w0) == *t)).flatten()
}

fn unwrap_all(nl: usize, w0: &SchemeTerm, t: &SchemeTerm) -> (usize, SchemeTerm) {
    let (mut depth, mut cur) = (0, t.clone());
    while depth < 16 {
        let Some(inner) = unwrap_one_scoped(nl, nl, w0, &cur) else { break };
        cur = inner; depth += 1;
    }
    (depth, cur)
}

fn collect_subterms(t: &SchemeTerm, depth: usize, nl: usize, max_sz: usize, out: &mut Vec<SchemeTerm>, seen: &mut HashSet<SchemeTerm>) {
    if term_size(t) <= max_sz {
        if let Some(u) = unlift_n(depth, t) {
            if closed(nl, &u) && seen.insert(u.clone()) { out.push(u); }
        }
    }
    match t {
        Var(_) => {}
        Lam(b) => collect_subterms(b, depth + 1, nl, max_sz, out, seen),
        App(f, a) => { collect_subterms(f, depth, nl, max_sz, out, seen); collect_subterms(a, depth, nl, max_sz, out, seen); }
    }
}

fn discover_wrappers(nl: usize, trace: &[SchemeTerm]) -> Vec<SchemeTerm> {
    let (mut subs, mut seen) = (Vec::new(), HashSet::new());
    for step in trace.iter().take(36) { collect_subterms(step, 0, nl, 90, &mut subs, &mut seen); }
    let (mut wrappers, mut w_seen) = (Vec::new(), HashSet::new());
    for u in &subs {
        let Lam(b) = u else { continue };
        let (mut inners, mut in_seen) = (Vec::new(), HashSet::new());
        collect_subterms(b, 1, nl, 75, &mut inners, &mut in_seen);
        for inner in inners {
            if inner == *u { continue; }
            let (cand, hit) = abstract_subterm(&inner, nl, u);
            if hit && matches!(cand, Lam(_)) && term_size(&cand) <= 36
                && (unwrap_one_scoped(nl, nl, &cand, &inner).is_some() || term_size(&cand) <= 18)
                && closed(nl + 1, &cand) && !closed(nl, &cand) && w_seen.insert(cand.clone())
            {
                wrappers.push(cand);
            }
        }
    }
    wrappers
}

fn find_k_lo(start: &SchemeTerm, lim: usize, pred: impl Fn(&SchemeTerm) -> bool) -> Option<usize> {
    let mut cur = start.clone();
    for k in 0..=lim {
        if pred(&cur) { return Some(k); }
        cur = lo_step(&cur)?;
    }
    None
}

// ============================================================================
// Mode `S1` Automatic Searcher
// ============================================================================

fn discover_peels_s1(nl: usize, w0: &SchemeTerm, small_consts: &[SchemeTerm]) -> Vec<(SchemeTerm, usize)> {
    let (vc, vx, vy) = (Var(nl), Var(nl + 1), Var(nl + 2));
    let mut cands = vec![
        app(vc.clone(), vc.clone()),
        app(vc.clone(), lam(lift(0, &vc))),
        app(app(vc.clone(), subst(nl, &vx, &lift(nl + 1, w0))), app(vc.clone(), vy)),
    ];
    for m in small_consts {
        if term_size(m) <= 8 {
            cands.push(app(app(vc.clone(), m.clone()), vc.clone()));
        }
    }
    if let Lam(b) = w0 {
        if let App(f, q) = b.as_ref() {
            if matches!(f.as_ref(), Var(0)) {
                if let Some(q0) = unlift_n(1, q) {
                    if closed(nl + 1, &q0) { cands.push(app(q0.clone(), q0)); }
                }
            }
        }
        let unf = subst(0, &vc, b);
        if closed(nl + 1, &unf) && term_size(&unf) <= 24 { cands.push(unf); }
    }
    let (mut out, mut seen) = (Vec::new(), HashSet::new());
    for p0 in cands {
        if !closed(nl + 3, &p0) || !seen.insert(p0.clone()) { continue; }
        let lhs = subst(nl, w0, &lift(nl + 1, &p0));
        if let Some(k) = find_k_lo(&lhs, 16, |u| *u == p0) {
            if k > 0 { out.push((p0, k)); }
        }
    }
    out
}

struct S1Cand<'a> {
    nl: usize, cut_h: usize, cut_b: usize, n0: usize, k_peel: usize,
    w0: &'a SchemeTerm, base: &'a SchemeTerm, y0: &'a SchemeTerm,
    state0: &'a SchemeTerm, peel0: &'a SchemeTerm, y_next: &'a SchemeTerm,
}

fn verify_s1_cand(t: &SchemeTerm, c: &S1Cand<'_>) -> Option<S1Cert> {
    if c.nl > 8 || c.cut_h > 64 || c.cut_b > 64 || c.n0 > 8 || c.k_peel > 32
        || !(closed(c.nl + 1, c.w0) && closed(c.nl, c.base) && closed(c.nl, c.y0)
            && closed(c.nl + 2, c.state0) && closed(c.nl + 3, c.peel0) && closed(c.nl + 2, c.y_next))
    {
        return None;
    }
    let u_entry = walk_head(c.cut_b, &strip_lams(c.nl, &walk_head(c.cut_h, t)?)?)?;
    if !has_head_prefix(&subst2(c.nl, &wrap_n(c.nl, c.w0, c.n0, c.base), c.y0, c.state0), &u_entry) {
        return None;
    }
    let peel_at_x = subst(c.nl + 1, &Var(c.nl), c.peel0);
    let peel_base = subst(c.nl, c.base, c.peel0);
    let ns = next_state(c.nl, c.w0, c.y_next, c.state0);

    let mut u1 = head_step(c.state0)?;
    for k_unf_h in 1..=6usize {
        let mut u2 = u1.clone();
        for k_unf_l in 0..=16usize {
            let (hd, args) = split_apps(&u2);
            let mut pref = hd;
            for r in 0..=args.len() {
                if pref == peel_at_x {
                    for end in r..=args.len() {
                        let tail = &args[r..end];
                        if !tail.iter().all(|a| closed(c.nl + 2, a)) { continue; }
                        let fin_start = apply_args(peel_base.clone(), tail);
                        if let Some(k_fin) = find_k_lo(&fin_start, 16, |u| has_head_prefix(&ns, u)) {
                            return Some(S1Cert {
                                nl: c.nl, cut_h: c.cut_h, cut_b: c.cut_b, n0: c.n0,
                                k_unf_h, k_unf_l, k_peel: c.k_peel, k_fin,
                                w0: encode_open_blc(c.w0), base: encode_open_blc(c.base),
                                y0: encode_open_blc(c.y0), state0: encode_open_blc(c.state0),
                                peel0: encode_open_blc(c.peel0),
                                tail: tail.iter().map(encode_open_blc).collect(),
                                y_next: encode_open_blc(c.y_next),
                            });
                        }
                    }
                }
                if r < args.len() { pref = app(pref, args[r].clone()); }
            }
            let Some(nxt) = lo_step(&u2) else { break };
            u2 = nxt;
        }
        let Some(nxt) = head_step(&u1) else { break };
        u1 = nxt;
    }
    None
}

fn passive_y_cands(nl: usize, w0: &SchemeTerm, a0: &SchemeTerm, a1: &SchemeTerm) -> Vec<(SchemeTerm, SchemeTerm, SchemeTerm)> {
    let mut out = Vec::new();
    let (yn, hit) = abstract_subterm(a0, nl + 1, a1);
    if hit && closed(nl + 2, &yn) { out.push((a0.clone(), yn, Var(nl + 1))); }
    if let (Some(in0), Some(in1)) = (unwrap_one_scoped(nl, nl, w0, a0), unwrap_one_scoped(nl, nl, w0, a1)) {
        let (yn, hit) = abstract_subterm(&in0, nl + 1, &in1);
        if hit && closed(nl + 2, &yn) {
            out.push((in0.clone(), yn, subst(nl, &Var(nl + 1), &lift(nl + 1, w0))));
        }
        if let (Lam(b0), Lam(b1)) = (&in0, &in1) {
            if let (Some(k0), Some(k1)) = (unlift_n(1, b0), unlift_n(1, b1)) {
                if closed(nl, &k0) && closed(nl, &k1) {
                    let (yn, hit) = abstract_subterm(&k0, nl + 1, &k1);
                    if hit && closed(nl + 2, &yn) {
                        out.push((k0, yn, wrap(nl, w0, &lam(lift(0, &Var(nl + 1))))));
                    }
                }
            }
        }
    }
    out
}

fn search_s1(t: &SchemeTerm) -> Option<CounterLoopCert> {
    let head_tr = head_trace(t, MAX_TRACE_STEPS);
    for nl in 0..=1usize {
        let cut_h = if nl == 0 {
            0
        } else {
            let Some(pos) = head_tr.iter().take(10).position(|u| strip_lams(nl, u).is_some()) else {
                continue;
            };
            pos
        };
        let Some(body0) = strip_lams(nl, &head_tr[cut_h]) else { continue };
        let trace = head_trace(&body0, MAX_TRACE_STEPS);
        let wrappers = discover_wrappers(nl, &trace);
        if wrappers.is_empty() { continue; }
        let (mut small_consts, mut c_seen) = (Vec::new(), HashSet::new());
        for s in trace.iter().take(2) {
            collect_subterms(s, 0, nl, 8, &mut small_consts, &mut c_seen);
        }
        let spines: Vec<(SchemeTerm, Vec<SchemeTerm>)> = trace.iter().map(split_apps).collect();
        let id_term = lam(Var(0));

        for w0 in &wrappers {
            let peels = discover_peels_s1(nl, w0, &small_consts);
            if peels.is_empty() { continue; }
            for i in 0..spines.len().min(42) {
                for j in (i + 1)..spines.len().min(48) {
                    if spines[i].0 != spines[j].0 { continue; }
                    let max_m = spines[i].1.len().min(spines[j].1.len()).min(4);
                    for m in 1..=max_m {
                        let (a0, a1) = (&spines[i].1[..m], &spines[j].1[..m]);
                        let inc: Vec<usize> = (0..m).filter(|&p| a1[p] == wrap(nl, w0, &a0[p])).collect();
                        if inc.len() != 1 { continue; }
                        let p = inc[0];
                        let diff: Vec<usize> = (0..m).filter(|&q| q != p && a0[q] != a1[q]).collect();
                        if diff.len() > 1 { continue; }
                        let (depth, base) = unwrap_all(nl, w0, &a0[p]);
                        if depth > 4 || term_size(&base) > 64 { continue; }
                        let y_cands = if let Some(&q) = diff.first() {
                            passive_y_cands(nl, w0, &a0[q], &a1[q])
                        } else {
                            vec![(id_term.clone(), Var(nl + 1), Var(nl + 1))]
                        };
                        for extra in 0..=depth.min(1) {
                            let x_expr = wrap_n(nl, w0, extra, &Var(nl));
                            for (y0, y_next, y_slot) in &y_cands {
                                let st_args: Vec<SchemeTerm> = a0
                                    .iter()
                                    .enumerate()
                                    .map(|(idx, arg)| {
                                        if idx == p { x_expr.clone() }
                                        else if diff.first() == Some(&idx) { y_slot.clone() }
                                        else { arg.clone() }
                                    })
                                    .collect();
                                let state0 = apply_args(spines[i].0.clone(), &st_args);
                                for (peel0, k_peel) in &peels {
                                    let cand = S1Cand {
                                        nl, cut_h, cut_b: i, n0: depth - extra, k_peel: *k_peel,
                                        w0, base: &base, y0, state0: &state0, peel0, y_next,
                                    };
                                    if let Some(cert) = verify_s1_cand(t, &cand) {
                                        return Some(CounterLoopCert::S1(cert));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    None
}

// ============================================================================
// Mode `S2` Automatic Searcher (Multi-Phase Symmetric-Peel Unary Counter)
// ============================================================================

#[derive(Clone, PartialEq, Eq)]
struct AtomTerm { k: usize, d: usize, base: SchemeTerm }

enum OutTerm { Const(SchemeTerm), Arg(usize, usize) }

fn parse_out_spec(w0: &SchemeTerm, n_vars: usize, t: &SchemeTerm) -> Option<OutTerm> {
    if closed(0, t) { return Some(OutTerm::Const(t.clone())); }
    let mut cur = t.clone();
    for add_d in 0..=3usize {
        if let Var(i) = cur {
            return (i < n_vars).then_some(OutTerm::Arg(i, add_d));
        }
        cur = unwrap_one_scoped(0, n_vars, w0, &cur)?;
    }
    None
}

fn parse_out_spine(w0: &SchemeTerm, n_vars: usize, rhs: &SchemeTerm) -> Option<Vec<OutTerm>> {
    let (hd, args) = split_apps(rhs);
    let mut res = Vec::with_capacity(1 + args.len());
    res.push(parse_out_spec(w0, n_vars, &hd)?);
    for a in args { res.push(parse_out_spec(w0, n_vars, &a)?); }
    Some(res)
}

fn encode_outs(outs: &[OutTerm]) -> Vec<S2Out> {
    outs.iter().map(|o| match o {
        OutTerm::Const(t) => S2Out::Const(encode_open_blc(t)),
        OutTerm::Arg(i, d) => S2Out::Arg(*i, *d),
    }).collect()
}

fn inst_outs(args: &[AtomTerm], outs: &[OutTerm]) -> Option<Vec<AtomTerm>> {
    outs.iter().map(|o| match o {
        OutTerm::Const(c) => Some(AtomTerm { k: 0, d: 0, base: c.clone() }),
        OutTerm::Arg(i, d) => args.get(*i).map(|a| AtomTerm { k: a.k, d: a.d + *d, base: a.base.clone() }),
    }).collect()
}

fn try_rule(
    w0: &SchemeTerm, head_term: &SchemeTerm, var_start: usize,
    max_ar: usize, max_k: usize, args_prefix: &[AtomTerm], rest: &[AtomTerm],
) -> Option<(usize, usize, Vec<S2Out>, Vec<AtomTerm>)> {
    for arity in 1..=max_ar {
        let vars: Vec<SchemeTerm> = (var_start..var_start + arity).map(Var).collect();
        let mut cur = apply_args(head_term.clone(), &vars);
        for k_step in 1..=max_k {
            let Some(nxt) = head_step(&cur) else { break };
            cur = nxt;
            if let Some(outs) = parse_out_spine(w0, var_start + arity, &cur) {
                let mut args = args_prefix.to_vec();
                args.extend_from_slice(&rest[..arity]);
                if let Some(mut nh) = inst_outs(&args, &outs) {
                    nh.extend_from_slice(&rest[arity..]);
                    return Some((arity, k_step, encode_outs(&outs), nh));
                }
            }
        }
    }
    None
}

fn simulate_s2(w0: &SchemeTerm, swap: bool, init: &[AtomTerm]) -> Option<Vec<S2Op>> {
    let target: Vec<AtomTerm> =
        init.iter().map(|a| AtomTerm { k: a.k, d: a.d + a.k, base: a.base.clone() }).collect();
    let (mut sp, mut ops, mut strict) = (init.to_vec(), Vec::new(), false);
    for _ in 0..MAX_S2_OPS {
        if strict && sp == target { return Some(ops); }
        if sp.is_empty() || sp.len() > 10 { return None; }
        if sp[0].k == 0 && sp[0].d == 0 {
            let (arity, k_step, out, nh) =
                try_rule(w0, &sp[0].base, 0, (sp.len() - 1).min(3), 4, &[], &sp[1..])?;
            sp = nh; ops.push(S2Op::HeadRule { arity, k_step, out }); strict = true; continue;
        }
        if sp.len() >= 2 {
            let (mk, md) = (sp[0].k.min(sp[1].k), sp[0].d.min(sp[1].d));
            if !swap && (mk > 0 || md > 0) {
                sp[0].k -= mk; sp[0].d -= md; sp[1].k -= mk; sp[1].d -= md;
                ops.push(S2Op::Peel { dk: mk, dd: md }); continue;
            }
            if swap {
                let (ek, ed) = (mk - (mk % 2), md - (md % 2));
                if ek > 0 || ed > 0 {
                    sp[0].k -= ek; sp[0].d -= ed; sp[1].k -= ek; sp[1].d -= ed;
                    ops.push(S2Op::Peel { dk: ek, dd: ed }); continue;
                }
                if md >= 1 {
                    let a0 = AtomTerm { k: sp[1].k, d: sp[1].d - 1, base: sp[1].base.clone() };
                    let a1 = AtomTerm { k: sp[0].k, d: sp[0].d - 1, base: sp[0].base.clone() };
                    sp[0] = a0; sp[1] = a1; ops.push(S2Op::Peel { dk: 0, dd: 1 }); continue;
                }
            }
        }
        if sp[0].d >= 1 && sp.len() >= 2 {
            let inner = AtomTerm { k: sp[0].k, d: sp[0].d - 1, base: sp[0].base.clone() };
            if let Some((arity, k_step, out, nh)) =
                try_rule(w0, w0, 1, (sp.len() - 1).min(2), 3, &[inner], &sp[1..])
            {
                sp = nh; ops.push(S2Op::WrapRule { arity, k_step, out }); strict = true; continue;
            }
        }
        return None;
    }
    None
}

fn search_s2(t: &SchemeTerm) -> Option<CounterLoopCert> {
    let trace = head_trace(t, 96);
    let mut valid_w = Vec::new();
    for w0 in discover_wrappers(0, &trace) {
        let lhs = app(w0.clone(), subst(0, &Var(1), &w0));
        if let Some(k) = find_k_lo(&lhs, 8, |u| *u == app(Var(0), Var(1))) {
            if k > 0 { valid_w.push((w0, false, k)); }
        } else if let Some(k) = find_k_lo(&lhs, 8, |u| *u == app(Var(1), Var(0))) {
            if k > 0 { valid_w.push((w0, true, k)); }
        }
    }
    if valid_w.is_empty() { return None; }
    let spines: Vec<Vec<SchemeTerm>> =
        trace.iter().map(|u| { let (hd, mut args) = split_apps(u); args.insert(0, hd); args }).collect();
    for (w0, swap, k_peel) in valid_w {
        let decs: Vec<Vec<(usize, SchemeTerm)>> =
            spines.iter().map(|sp| sp.iter().map(|a| unwrap_all(0, &w0, a)).collect()).collect();
        for i in 0..decs.len().min(50) {
            let len = decs[i].len();
            if !(2..=5).contains(&len) { continue; }
            for j in (i + 1)..decs.len() {
                if decs[j].len() != len
                    || !(0..len).all(|m| decs[i][m].1 == decs[j][m].1 && decs[j][m].0 >= decs[i][m].0)
                { continue; }
                let ks: Vec<usize> = (0..len).map(|m| decs[j][m].0 - decs[i][m].0).collect();
                if ks.iter().all(|&k| k == 0) || ks[0] != 0 { continue; }
                for &mult in if swap { &[1usize, 2][..] } else { &[1usize][..] } {
                    let init: Vec<AtomTerm> = (0..len)
                        .map(|m| AtomTerm { k: ks[m] * mult, d: decs[i][m].0, base: decs[i][m].1.clone() })
                        .collect();
                    if let Some(ops) = simulate_s2(&w0, swap, &init) {
                        return Some(CounterLoopCert::S2(S2Cert {
                            cut: i, swap, k_peel, w0: encode_open_blc(&w0),
                            init: init.iter().map(|a| S2Atom { k: a.k, d: a.d, base: encode_open_blc(&a.base) }).collect(),
                            ops,
                        }));
                    }
                }
            }
        }
    }
    None
}
