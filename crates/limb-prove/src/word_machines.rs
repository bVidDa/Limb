//! Weak-head word-machine divergence searchers & certificate emitters (`BWM`).
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, zero external deps,
//! deterministic, zero per-LID/BLC hardcoding. Supports all 6 modes verified by
//! `lean/Theory/WordMachines.lean`: `DC` (DemandCycle), `FC` (ForcingChain),
//! `UP` (UnaryPump), plus bounded single-target schemes `TL`, `RS`, `RB`.

use crate::schemes::{nodes_to_scheme_term, SchemeTerm};
use limb_codec::{blc, lid, Node};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

/// Verified word-machine divergence certificate checkable by `Limb.Theory.WordMachines`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WordMachineCert {
    RB { nl: usize, cut: usize, outer: usize, rigid: usize, inner: usize, pop: usize },
    FC { is_left: bool, cut: usize, outer: usize, inner: usize },
    TL { cut: usize, outer: usize, inner: usize },
    RS { cut: usize, site: String, outer: usize, inner: usize },
    UP { cut: usize, outer: usize, inner: usize, seed: String, block: String, facts: String },
    DC { cut: usize, outer: usize, inner: usize, pref_n: usize, start_i: usize, end_j: usize },
}

impl WordMachineCert {
    pub fn mode(&self) -> &'static str {
        match self {
            Self::RB { .. } => "RB", Self::FC { .. } => "FC", Self::TL { .. } => "TL",
            Self::RS { .. } => "RS", Self::UP { .. } => "UP", Self::DC { .. } => "DC",
        }
    }

    /// Format into the canonical `BWM` wire line for `Limb.Theory.WordMachines`.
    pub fn format_blc(&self, bits: &str) -> String {
        match self {
            Self::RB { nl, cut, outer, rigid, inner, pop } => format!("BWM RB {bits} {nl} {cut} {outer} {rigid} {inner} {pop}"),
            Self::FC { is_left, cut, outer, inner } => format!("BWM FC {bits} {} {cut} {outer} {inner}", if *is_left { "L" } else { "R" }),
            Self::TL { cut, outer, inner } => format!("BWM TL {bits} {cut} {outer} {inner}"),
            Self::RS { cut, site, outer, inner } => format!("BWM RS {bits} {cut} {site} {outer} {inner}"),
            Self::UP { cut, outer, inner, seed, block, facts } => format!("BWM UP {bits} {cut} {outer} {inner} {seed} {block} {facts}"),
            Self::DC { cut, outer, inner, pref_n, start_i, end_j } => format!("BWM DC {bits} {cut} {outer} {inner} {pref_n} {start_i} {end_j}"),
        }
    }
}
/// Search for any of the 6 `BWM` divergence proofs on a compressed `Node` tape.
pub fn find_word_machine_nodes(nodes: &[Node]) -> Option<WordMachineCert> {
    let t = nodes_to_scheme_term(nodes)?;
    find_fc(&t).or_else(|| find_tl(&t)).or_else(|| find_rs(&t))
        .or_else(|| find_rb(&t)).or_else(|| find_up(&t)).or_else(|| find_dc(&t))
}
/// Search for a `BWM` certificate directly from a BLC bitstring.
pub fn find_word_machine_blc(bits: &str) -> Option<WordMachineCert> {
    find_word_machine_nodes(&blc::parse_blc(bits)?)
}
/// Search for a `BWM` certificate from a `nuevo-lambda` LID.
pub fn find_word_machine_lid(id: u64) -> Option<WordMachineCert> {
    let mut nodes = Vec::new();
    lid::decode(id, 0, &mut nodes)?;
    find_word_machine_nodes(&nodes)
}

// ============================================================================
// Core De Bruijn helpers (exact 1:1 match with `WordMachinesCore.lean`)
// ============================================================================

fn lam(b: SchemeTerm) -> SchemeTerm { Lam(Arc::new(b)) }
fn app(f: SchemeTerm, a: SchemeTerm) -> SchemeTerm { App(Arc::new(f), Arc::new(a)) }

fn lift(c: usize, t: &SchemeTerm) -> SchemeTerm {
    match t {
        Var(i) => Var(if *i < c { *i } else { *i + 1 }),
        Lam(b) => lam(lift(c + 1, b)),
        App(f, a) => app(lift(c, f), lift(c, a)),
    }
}
fn subst(j: usize, v: &SchemeTerm, t: &SchemeTerm) -> SchemeTerm {
    match t {
        Var(i) => match i.cmp(&j) {
            std::cmp::Ordering::Less => Var(*i),
            std::cmp::Ordering::Equal => v.clone(),
            std::cmp::Ordering::Greater => Var(*i - 1),
        },
        Lam(b) => lam(subst(j + 1, &lift(0, v), b)),
        App(f, a) => app(subst(j, v, f), subst(j, v, a)),
    }
}
fn head_step(t: &SchemeTerm) -> Option<SchemeTerm> {
    match t {
        App(f, a) => match f.as_ref() {
            Lam(b) => Some(subst(0, a, b)),
            _ => head_step(f).map(|f2| app(f2, a.as_ref().clone())),
        },
        _ => None,
    }
}
fn walk_head_trace(t: &SchemeTerm, max_steps: usize) -> Vec<(usize, SchemeTerm)> {
    let (mut out, mut cur) = (vec![(0, t.clone())], t.clone());
    for k in 1..=max_steps {
        let Some(next) = head_step(&cur) else { break };
        if !next.fits_budget(2048) { break; }
        cur = next; out.push((k, cur.clone()));
    }
    out
}
fn closed(d: usize, t: &SchemeTerm) -> bool {
    match t { Var(i) => *i < d, Lam(b) => closed(d + 1, b), App(f, a) => closed(d, f) && closed(d, a) }
}
fn split_apps(mut t: &SchemeTerm) -> (&SchemeTerm, Vec<&SchemeTerm>) {
    let mut args = Vec::new();
    while let App(f, a) = t { args.push(a.as_ref()); t = f.as_ref(); }
    args.reverse(); (t, args)
}
fn is_rigid_head(d: usize, t: &SchemeTerm) -> bool {
    match t { Var(i) => *i < d, Lam(_) => false, App(f, _) => is_rigid_head(d, f) }
}
fn has_free(k: usize, t: &SchemeTerm) -> bool {
    match t { Var(i) => *i == k, Lam(b) => has_free(k + 1, b), App(f, a) => has_free(k, f) || has_free(k, a) }
}
fn is_lambda_i(t: &SchemeTerm) -> bool {
    match t { Var(_) => true, Lam(b) => has_free(0, b) && is_lambda_i(b), App(f, a) => is_lambda_i(f) && is_lambda_i(a) }
}
fn collect_subs<'a>(t: &'a SchemeTerm, p: &mut String, max_d: usize, out: &mut Vec<(String, &'a SchemeTerm)>) {
    out.push((if p.is_empty() { "-".into() } else { p.clone() }, t));
    if p.len() >= max_d { return; }
    match t {
        Var(_) => {}
        Lam(b) => { p.push('0'); collect_subs(b, p, max_d, out); p.pop(); }
        App(f, a) => {
            p.push('0'); collect_subs(f, p, max_d, out); p.pop();
            p.push('1'); collect_subs(a, p, max_d, out); p.pop();
        }
    }
}

// ============================================================================
// Modes `FC`, `TL`, `RS`, `RB`
// ============================================================================

fn find_fc(t: &SchemeTerm) -> Option<WordMachineCert> {
    let rhs = app(Var(0), app(Var(2), app(Var(1), lam(Var(3)))));
    for (cut, u) in walk_head_trace(t, 8) {
        let (f, args) = split_apps(&u);
        if !closed(0, f) { continue; }
        let is_left = if args.len() >= 2 && args[0] == f && args[1] == f { true }
            else if matches!(args.first(), Some(App(a, b)) if a.as_ref() == f && b.as_ref() == f) { false }
            else { continue };
        for (outer, v) in walk_head_trace(&app(f.clone(), Var(0)), 8).into_iter().skip(1) {
            let App(x0, h0) = &v else { continue };
            if x0.as_ref() != &Var(0) || !closed(1, h0) { continue; }
            let lhs = app(app(h0.as_ref().clone(), Var(1)), Var(2));
            if let Some((inner, _)) = walk_head_trace(&lhs, 8).into_iter().skip(1).find(|(_, w)| w == &rhs) {
                return Some(WordMachineCert::FC { is_left, cut, outer, inner });
            }
        }
    }
    None
}
fn find_tl(t: &SchemeTerm) -> Option<WordMachineCert> {
    let rhs = app(Var(0), app(Var(2), Var(3)));
    for (cut, u) in walk_head_trace(t, 8) {
        let (f, args) = split_apps(&u);
        if !closed(0, f) || !matches!(args.first(), Some(App(a, b)) if a.as_ref() == f && b.as_ref() == f) { continue; }
        for (outer, v) in walk_head_trace(&app(f.clone(), Var(0)), 8).into_iter().skip(1) {
            let App(v1, x0b) = &v else { continue };
            let App(x0a, g0) = v1.as_ref() else { continue };
            if x0a.as_ref() != &Var(0) || x0b.as_ref() != &Var(0) || !closed(1, g0) { continue; }
            let lhs = app(app(app(g0.as_ref().clone(), Var(1)), Var(2)), Var(3));
            if let Some((inner, _)) = walk_head_trace(&lhs, 8).into_iter().skip(1).find(|(_, w)| w == &rhs) {
                return Some(WordMachineCert::TL { cut, outer, inner });
            }
        }
    }
    None
}
fn find_rs(t: &SchemeTerm) -> Option<WordMachineCert> {
    if !is_lambda_i(t) { return None; }
    let rhs = app(Var(0), lam(lam(app(Var(3), app(Var(1), Var(0))))));
    for (cut, u) in walk_head_trace(t, 8) {
        let (mut subs, mut path) = (Vec::new(), String::new());
        collect_subs(&u, &mut path, 4, &mut subs);
        for (site, sub) in subs {
            let App(f, f2) = sub else { continue };
            if f != f2 || !closed(0, f) { continue; }
            for (outer, v) in walk_head_trace(&app(f.as_ref().clone(), Var(0)), 8).into_iter().skip(1) {
                let App(v1, x0b) = &v else { continue };
                let App(x0a, t0) = v1.as_ref() else { continue };
                if x0a.as_ref() != &Var(0) || x0b.as_ref() != &Var(0) || !closed(1, t0) { continue; }
                if let Some((inner, _)) = walk_head_trace(&app(t0.as_ref().clone(), Var(1)), 8).into_iter().skip(1).find(|(_, w)| w == &rhs) {
                    return Some(WordMachineCert::RS { cut, site, outer, inner });
                }
            }
        }
    }
    None
}

fn find_rb(t: &SchemeTerm) -> Option<WordMachineCert> {
    let mut cur = t;
    for nl in 0..=4 {
        for (cut, u) in walk_head_trace(cur, 8) {
            let App(f, f2) = &u else { continue };
            if f != f2 || !closed(nl, f) { continue; }
            for (outer, v) in walk_head_trace(&app(f.as_ref().clone(), Var(nl)), 8).into_iter().skip(1) {
                let App(v1, a0) = &v else { continue };
                let App(x0, h0) = v1.as_ref() else { continue };
                if x0.as_ref() != &Var(nl) || !closed(nl + 1, h0) || !closed(nl + 1, a0) { continue; }
                let Some((rigid, _)) = walk_head_trace(a0, 4).into_iter().find(|(_, ar)| is_rigid_head(nl, ar)) else { continue };
                let pad_exp = app(Var(nl), Var(nl + 1));
                for (inner, w) in walk_head_trace(&app(h0.as_ref().clone(), Var(nl + 1)), 8).into_iter().skip(1) {
                    let App(w1, pad) = &w else { continue };
                    let App(x1, p01) = w1.as_ref() else { continue };
                    if x1.as_ref() != &Var(nl) || pad.as_ref() != &pad_exp || !closed(nl + 2, p01) { continue; }
                    if let Some((pop, _)) = walk_head_trace(&app(p01.as_ref().clone(), Var(nl + 2)), 8)
                        .into_iter().skip(1).find(|(_, r)| r == &Var(nl + 1))
                    {
                        return Some(WordMachineCert::RB { nl, cut, outer, rigid, inner, pop });
                    }
                }
            }
        }
        match cur { Lam(b) => cur = b.as_ref(), _ => break }
    }
    None
}

// ============================================================================
// Mode `UP` — UnaryPump (Note 47)
// ============================================================================

#[derive(Clone, PartialEq, Eq, Hash)]
enum UReq { R(String), App(String, String) }
enum UFrame { P1(String), Rp1(String), Rp2(String, String), Rp3(String), Rp4(String), Rp5(String) }
enum URes { Hit, Val(String), Stuck(Option<UReq>) }

fn up_blocks() -> Vec<String> {
    let mut b: Vec<String> = vec!["P".into(), "PPK".into()];
    for _ in 2..13 { let l = b.last().unwrap().clone(); b.push(format!("{l}{l}K")); }
    b
}
fn up_tidx(ch: u8) -> Option<usize> {
    if (b'a'..=b'm').contains(&ch) { Some((ch - b'a') as usize) } else { None }
}
fn up_sub(q: &UReq, s: &str) -> UReq {
    match q { UReq::R(w) => UReq::R(w.replace('?', s)), UReq::App(a, b) => UReq::App(a.replace('?', s), b.replace('?', s)) }
}

type UpObs<'a> = &'a mut dyn FnMut(&UReq, &[UReq]) -> bool;

fn up_eval(
    blocks: &[String], facts: &HashMap<UReq, String>, stop: Option<&UReq>,
    mut obs: Option<UpObs<'_>>, limit: usize, start: UReq,
) -> URes {
    let (mut stk, mut trail) = (Vec::new(), Vec::new());
    let (mut cur_q, mut cur_v) = (Some(start), None);
    for _ in 0..limit {
        if let Some(q) = cur_q.take() {
            let mlen = match &q { UReq::R(w) => w.len(), UReq::App(a, b) => a.len().max(b.len()) };
            if mlen > 4096 { return URes::Stuck(None); }
            if stop == Some(&q) { return URes::Hit; }
            if let Some(f) = obs.as_mut() { if f(&q, &trail) { return URes::Hit; } }
            if let Some(v) = facts.get(&q) { cur_v = Some(v.clone()); continue; }
            match &q {
                UReq::App(x, y) => match x.as_bytes().first().copied() {
                    Some(b'K') => cur_v = Some(x[1..].into()),
                    Some(b'P') => {
                        let (r, y2) = (x[1..].to_string(), y.clone());
                        trail.push(q); stk.push(UFrame::P1(r)); cur_q = Some(UReq::R(y2));
                    }
                    Some(c) if x.len() == 1 => match up_tidx(c) {
                        Some(i) => cur_v = Some(format!("{}{y}", blocks[i])),
                        None => return URes::Stuck(Some(q)),
                    },
                    _ => return URes::Stuck(Some(q)),
                },
                UReq::R(y) => match y.as_bytes().first().copied() {
                    Some(b'K') => cur_v = Some(y[1..].into()),
                    Some(b'P') => {
                        let (t, y2) = (y[1..].to_string(), y.clone());
                        trail.push(q); stk.push(UFrame::Rp1(t.clone())); cur_q = Some(UReq::App(y2, t));
                    }
                    Some(c) if y.len() == 1 => match up_tidx(c) {
                        Some(i) if i < 12 => cur_v = Some(format!("{}{}", blocks[i], (b'a' + i as u8 + 1) as char)),
                        _ => return URes::Stuck(Some(q)),
                    },
                    _ => return URes::Stuck(Some(q)),
                },
            }
        } else if let Some(v) = cur_v.take() {
            let Some(fr) = stk.pop() else { return URes::Val(v); };
            match fr {
                UFrame::P1(r) => { trail.pop(); cur_q = Some(UReq::App(v, r)); }
                UFrame::Rp1(t) => { stk.push(UFrame::Rp2(format!("P{t}"), t.clone())); cur_q = Some(UReq::App(v, t)); }
                UFrame::Rp2(y, t) => { stk.push(UFrame::Rp3(t)); cur_q = Some(UReq::App(y, v)); }
                UFrame::Rp3(t) => { stk.push(UFrame::Rp4(t)); cur_q = Some(UReq::R(v)); }
                UFrame::Rp4(t) => { stk.push(UFrame::Rp5(t.clone())); cur_q = Some(UReq::App(v, t)); }
                UFrame::Rp5(t) => { trail.pop(); cur_q = Some(UReq::App(v, t)); }
            }
        } else { return URes::Stuck(None); }
    }
    URes::Stuck(None)
}

fn up_induction(blocks: &[String], seed: &str, block: &str) -> Option<String> {
    if seed.is_empty() || block.is_empty() || !block.bytes().all(|c| c == b'P' || c == b'K') { return None; }
    let empty = HashMap::new();
    let URes::Val(ans) = up_eval(blocks, &empty, None, None, 200, UReq::R(seed.into())) else { return None };
    if ans.len() != 1 || up_tidx(ans.as_bytes()[0]).is_none() { return None; }
    let mut order = vec![UReq::R("?".into())];
    let mut facts = HashMap::from([(UReq::R("?".into()), ans)]);
    let (bq, stop_c, stop_e) = (format!("{block}?"), UReq::R(format!("P{block}?")), UReq::R(format!("P{seed}")));
    for _ in 0..4 {
        let mut missing = None;
        for q in &order {
            match up_eval(blocks, &facts, None, None, 800, up_sub(q, &bq)) {
                URes::Val(v) if v == facts[q] => {}
                URes::Stuck(Some(m)) => { missing = Some(m); break; }
                _ => return None,
            }
        }
        if missing.is_none() {
            match up_eval(blocks, &facts, Some(&stop_c), None, 15_000, UReq::R("P?".into())) {
                URes::Hit => {}
                URes::Stuck(Some(m)) => missing = Some(m),
                _ => return None,
            }
        }
        if let Some(m) = missing {
            let ok = match &m { UReq::R(w) => w == "?", UReq::App(a, _) => a == "?" };
            if !ok || facts.contains_key(&m) { return None; }
            let URes::Val(actual) = up_eval(blocks, &empty, None, None, 500, up_sub(&m, seed)) else { return None };
            facts.insert(m.clone(), actual);
            order.push(m);
            continue;
        }
        if !matches!(up_eval(blocks, &empty, Some(&stop_e), None, 25_000, UReq::App("Pa".into(), "a".into())), URes::Hit) {
            return None;
        }
        return Some(order.iter().map(|q| match q {
            UReq::R(w) => format!("R:{w}={}", facts[q]),
            UReq::App(a, b) => format!("{a},{b}={}", facts[q]),
        }).collect::<Vec<_>>().join(";"));
    }
    None
}

fn find_up(t: &SchemeTerm) -> Option<WordMachineCert> {
    let rhs = app(Var(0), app(Var(0), lam(Var(2))));
    for (cut, u) in walk_head_trace(t, 8) {
        let (f, args) = split_apps(&u);
        if args.len() < 2 || args[0] != f || args[1] != f || !closed(0, f) { continue; }
        for (outer, v) in walk_head_trace(&app(app(f.clone(), Var(1)), Var(0)), 8).into_iter().skip(1) {
            let App(v1, x1) = &v else { continue };
            let App(x0, g0) = v1.as_ref() else { continue };
            if x0.as_ref() != &Var(0) || x1.as_ref() != &Var(1) || !closed(1, g0) { continue; }
            if let Some((inner, _)) = walk_head_trace(&app(g0.as_ref().clone(), Var(1)), 8).into_iter().skip(1).find(|(_, w)| w == &rhs) {
                let (blocks, empty) = (up_blocks(), HashMap::new());
                let (mut tried, mut found) = (HashSet::new(), None);
                let mut obs = |q: &UReq, trail: &[UReq]| -> bool {
                    let UReq::R(qs) = q else { return false };
                    if !qs.starts_with('P') || qs.len() > 64 { return false; }
                    for old in trail.iter().rev() {
                        let UReq::R(os) = old else { continue };
                        if !os.starts_with('P') { continue; }
                        let seed = &os[1..];
                        if seed.is_empty() || seed.len() + 1 >= qs.len() || !qs.ends_with(seed) { continue; }
                        let block = &qs[1..qs.len() - seed.len()];
                        if block.len() > 24 || !tried.insert((seed.to_string(), block.to_string())) { continue; }
                        if let Some(facts) = up_induction(&blocks, seed, block) {
                            found = Some((seed.to_string(), block.to_string(), facts));
                            return true;
                        }
                    }
                    false
                };
                let _ = up_eval(&blocks, &empty, None, Some(&mut obs), 25_000, UReq::App("Pa".into(), "a".into()));
                if let Some((seed, block, facts)) = found {
                    return Some(WordMachineCert::UP { cut, outer, inner, seed, block, facts });
                }
            }
        }
    }
    None
}

// ============================================================================
// Mode `DC` — DemandCycle (Note 49; exact match with `WordMachinesDC*.lean`)
// ============================================================================

#[derive(Clone, PartialEq, Eq, Hash)]
enum DAct { F, Q, H(Vec<DAct>), K(Vec<DAct>), B(Vec<DAct>) }
#[derive(Clone, PartialEq, Eq, Hash)]
struct DFrame { pref: Vec<DAct>, act: DAct, arg: Vec<DAct> }
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum DNode { X, Q, F, H(usize), H1(usize, usize), K(usize), App(usize, usize) }

fn dc_is_delayed(w: &[DAct]) -> bool {
    matches!(w.first(), Some(DAct::H(u)) if u.as_slice() == [DAct::F])
        && w.len() > 1 && w[1..].iter().all(|c| matches!(c, DAct::B(_)))
}
fn dc_peel_k2(c: &DAct) -> Option<&[DAct]> {
    if let DAct::B(w1) = c {
        if let [DAct::K(w2)] = w1.as_slice() {
            if let [DAct::K(t)] = w2.as_slice() { return Some(t.as_slice()); }
        }
    }
    None
}

fn dc_spine(init_w: &[DAct], init_x: &[DAct]) -> Option<Vec<DFrame>> {
    enum Cont { Next(Vec<DAct>, Vec<DAct>, DFrame), BSecond(Vec<DAct>, Vec<DAct>, Vec<DAct>, DFrame) }
    let (mut stk, mut outside, mut rem) = (Vec::new(), Vec::new(), init_w.to_vec());
    let (mut x, mut ret, mut budget) = (init_x.to_vec(), false, 320usize);
    for _ in 0..4000 {
        if ret {
            match stk.pop()? {
                Cont::Next(o, rw, _) => { outside = o; rem = rw; ret = false; }
                Cont::BSecond(o, rw, bx, fr) => {
                    rem = bx; outside = Vec::new(); stk.push(Cont::Next(o, rw, fr)); ret = false;
                }
            }
        } else if let Some(mut c) = rem.pop() {
            if matches!(c, DAct::B(_)) && dc_is_delayed(&x) {
                if let Some(t) = rem.last().and_then(dc_peel_k2).map(|s| s.to_vec()) {
                    x = t; rem.pop(); c = DAct::F;
                }
            }
            let mut pref = outside.clone();
            pref.extend(rem.iter().cloned());
            let fr = DFrame { pref, act: c.clone(), arg: x.clone() };
            if budget == 0 || x.len() > 100 || matches!(c, DAct::Q) {
                let mut path: Vec<DFrame> = stk.into_iter().map(|k| match k {
                    Cont::Next(_, _, f) | Cont::BSecond(_, _, _, f) => f,
                }).collect();
                path.push(fr);
                return Some(path);
            }
            budget -= 1;
            match c {
                DAct::F => {
                    let hx = vec![DAct::H(x.clone())];
                    stk.push(Cont::Next(outside, rem, fr));
                    outside = Vec::new(); rem = x; x = hx;
                }
                DAct::H(mut u) => { u.push(DAct::B(x)); x = u; }
                DAct::K(u) => { x = u; }
                DAct::B(y) => {
                    if let [DAct::K(u)] = x.as_slice() { x = u.clone(); }
                    else {
                        let bx = x.clone();
                        stk.push(Cont::BSecond(outside, rem, bx.clone(), fr));
                        outside = bx.clone(); rem = bx; x = vec![DAct::K(y)];
                    }
                }
                DAct::Q => unreachable!(),
            }
        } else { ret = true; }
    }
    None
}

struct DcDag { nodes: Vec<DNode>, intern: HashMap<DNode, usize>, done: HashMap<usize, usize> }

impl DcDag {
    fn new() -> Self { Self { nodes: Vec::new(), intern: HashMap::new(), done: HashMap::new() } }
    fn mk(&mut self, nd: DNode) -> usize {
        if let Some(&id) = self.intern.get(&nd) { return id; }
        let id = self.nodes.len(); self.nodes.push(nd); self.intern.insert(nd, id); id
    }
    fn read_val(&mut self, w: &[DAct]) -> Option<usize> {
        let mut acc = match w.first()? {
            DAct::F => self.mk(DNode::F), DAct::Q => self.mk(DNode::Q),
            DAct::H(u) => { let id = self.read_val(u)?; self.mk(DNode::H(id)) }
            DAct::K(u) => { let id = self.read_val(u)?; self.mk(DNode::K(id)) }
            DAct::B(_) => return None,
        };
        for c in &w[1..] {
            let DAct::B(y) = c else { return None };
            let yid = self.read_val(y)?;
            acc = self.mk(DNode::H1(acc, yid));
        }
        Some(acc)
    }
    fn read_ctx(&mut self, w: &[DAct], mut arg: usize) -> Option<usize> {
        for c in w.iter().rev() {
            arg = match c {
                DAct::F => { let f = self.mk(DNode::F); self.mk(DNode::App(f, arg)) }
                DAct::Q => { let q = self.mk(DNode::Q); self.mk(DNode::App(q, arg)) }
                DAct::H(u) => { let id = self.read_val(u)?; let h = self.mk(DNode::H(id)); self.mk(DNode::App(h, arg)) }
                DAct::K(u) => { let id = self.read_val(u)?; let k = self.mk(DNode::K(id)); self.mk(DNode::App(k, arg)) }
                DAct::B(y) => {
                    let yid = self.read_val(y)?; let k = self.mk(DNode::K(yid));
                    let a1 = self.mk(DNode::App(arg, k)); self.mk(DNode::App(arg, a1))
                }
            };
        }
        Some(arg)
    }
    fn probe_loop(&mut self, mut t: usize, fuel: usize) -> bool {
        let mut stk: Vec<(usize, Option<usize>)> = Vec::new();
        for _ in 0..fuel {
            match self.nodes[t] {
                DNode::X => return true, DNode::Q => return false,
                DNode::App(a, b) => if let Some(&r) = self.done.get(&t) { t = r; } else { stk.push((t, Some(b))); t = a; },
                nd => {
                    let Some((src, arg_opt)) = stk.pop() else { return false };
                    let Some(y) = arg_opt else { self.done.insert(src, t); continue; };
                    stk.push((src, None));
                    t = match nd {
                        DNode::F => { let hy = self.mk(DNode::H(y)); self.mk(DNode::App(y, hy)) }
                        DNode::H(a) => self.mk(DNode::H1(a, y)),
                        DNode::H1(a, b) => {
                            let kb = self.mk(DNode::K(b)); let yk = self.mk(DNode::App(y, kb));
                            let yyk = self.mk(DNode::App(y, yk)); self.mk(DNode::App(a, yyk))
                        }
                        DNode::K(a) => a, _ => return false,
                    };
                }
            }
        }
        false
    }
}

fn dc_probe(w: &[DAct], strict: bool, fuel: usize) -> bool {
    let mut dag = DcDag::new();
    let xid = dag.mk(DNode::X);
    let start = if strict {
        let Some((DAct::F, rest)) = w.split_first() else { return false };
        let Some(rid) = dag.read_ctx(rest, xid) else { return false };
        let hrid = dag.mk(DNode::H(rid)); dag.mk(DNode::App(rid, hrid))
    } else {
        let Some(root) = dag.read_ctx(w, xid) else { return false };
        root
    };
    dag.probe_loop(start, fuel)
}

fn dc_prefs(path: &[DFrame]) -> Vec<DAct> { path.iter().flat_map(|fr| fr.pref.iter().cloned()).collect() }

fn find_dc(t: &SchemeTerm) -> Option<WordMachineCert> {
    let rhs = app(Var(0), app(Var(2), app(Var(2), lam(Var(2)))));
    for (cut, u) in walk_head_trace(t, 8) {
        let (f, args) = split_apps(&u);
        if !closed(0, f) || !matches!(args.first(), Some(App(a, b)) if a.as_ref() == f && b.as_ref() == f) { continue; }
        for (outer, v) in walk_head_trace(&app(f.clone(), Var(0)), 8).into_iter().skip(1) {
            let App(x0, h0) = &v else { continue };
            if x0.as_ref() != &Var(0) || !closed(1, h0) { continue; }
            let lhs = app(app(h0.as_ref().clone(), Var(1)), Var(2));
            if let Some((inner, _)) = walk_head_trace(&lhs, 8).into_iter().skip(1).find(|(_, w)| w == &rhs) {
                let cw = dc_prefs(&dc_spine(&[DAct::F, DAct::F], &[DAct::F])?);
                for pref_n in 1..cw.len().saturating_sub(2) {
                    let seg = &cw[pref_n..pref_n + 3];
                    if !matches!(seg, [DAct::B(_), DAct::H(_), DAct::H(_)]) { continue; }
                    let Some(path2) = dc_spine(seg, &[DAct::Q]) else { continue };
                    let mut seen: HashMap<DFrame, usize> = HashMap::new();
                    for (end_j, fr) in path2.iter().enumerate() {
                        if let Some(&start_i) = seen.get(fr) {
                            let loop_w = dc_prefs(&path2[start_i..end_j]);
                            if !matches!(loop_w.first(), Some(DAct::F)) { continue; }
                            if !dc_probe(&loop_w, true, 50_000) { break; }
                            if !dc_probe(&dc_prefs(&path2[..start_i]), false, 50_000) { break; }
                            if dc_probe(&cw[..pref_n], false, 250_000) {
                                return Some(WordMachineCert::DC { cut, outer, inner, pref_n, start_i, end_j });
                            }
                            break;
                        }
                        seen.insert(fr.clone(), end_j);
                    }
                }
            }
        }
    }
    None
}
