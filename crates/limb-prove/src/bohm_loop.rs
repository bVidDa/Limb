//! Pure-beta `BohmLoop` divergence searchers & `BBL` certificate emitter.
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, zero external deps,
//! deterministic, zero per-LID/BLC hardcoding. Supports all 4 modes verified by
//! `lean/Theory/BohmLoop.lean` and `lean/Theory/BohmLoopWeak.lean`:
//! - `IF`   (`GenIterF`: erasing-safe Church-`iterF` K-cancellation via `Height.Stops`)
//! - `IF2`  (`GenIterF2`: erasing `p = 2, K(b (K c))` K-tower via `Recurrence.endless`)
//! - `RB1A` (`GenRB-1A`: erasing-safe RigidBranch variant A via `Recurrence.endless`)
//! - `RB1B` (`GenRB-1B`: erasing-safe RigidBranch variant B via `Recurrence.endless`)
//! - `PL`   (`PairLoop`: general 1-way pure-beta `lambda-I` self-embedding via `LambdaI.SN`)
//! - `MPL`  (`MultiHolePairLoop(K)`: multi-hole context `PairLoop` via `BohmLoopMulti`)

#[path = "bohm_loop_multi.rs"]
mod multi;

use crate::schemes::{nodes_to_scheme_term, SchemeTerm};
use limb_codec::{blc, lid, Node};
use std::cmp::Ordering;
use std::collections::HashSet;
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

const MAX_HEAD_STEPS: usize = 16;
const MAX_RB_NL: usize = 4;
const MAX_RB_RIGID: usize = 8;
const MAX_RB_POP: usize = 12;
const MAX_W_SIZE: usize = 150;
const MAX_TERM_SIZE: usize = 4_096;
const MAX_PL_FUEL1: usize = 150;
const MAX_PL_FUEL2: usize = 60;

/// Verified `BohmLoop` divergence certificate checkable by `Limb.Theory.BohmLoop`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BohmLoopCert {
    IterF {
        cut: usize,
        outer: usize,
        inner: usize,
    },
    IterF2 {
        cut: usize,
        outer: usize,
        inner: usize,
    },
    Rb1A {
        nl: usize,
        cut: usize,
        outer: usize,
        rigid: usize,
        inner: usize,
        pop: usize,
    },
    Rb1B {
        nl: usize,
        cut: usize,
        outer: usize,
        inner: usize,
        pop: usize,
    },
    PairLoop {
        lam_idx: usize,
        fuel1: usize,
        fuel2: usize,
    },
    MultiPairLoop {
        pre_in: bool,
        pre_steps: usize,
        sub_path: String,
        skip_ro: bool,
        skip_steps: usize,
        law_in: bool,
        law_steps: usize,
        k_bits: String,
    },
}

impl BohmLoopCert {
    /// Wire mode tag (`IF`, `IF2`, `RB1A`, `RB1B`, `PL`, `MPL`).
    pub fn mode(&self) -> &'static str {
        match self {
            Self::IterF { .. } => "IF",
            Self::IterF2 { .. } => "IF2",
            Self::Rb1A { .. } => "RB1A",
            Self::Rb1B { .. } => "RB1B",
            Self::PairLoop { .. } => "PL",
            Self::MultiPairLoop { .. } => "MPL",
        }
    }

    /// Format into the canonical `BBL` wire line for `Limb.Theory.BohmLoop.verifyBlcBohmLoopLine`.
    pub fn format_blc(&self, bits: &str) -> String {
        match self {
            Self::IterF { cut, outer, inner } => format!("BBL IF {bits} {cut} {outer} {inner}"),
            Self::IterF2 { cut, outer, inner } => format!("BBL IF2 {bits} {cut} {outer} {inner}"),
            Self::Rb1A {
                nl,
                cut,
                outer,
                rigid,
                inner,
                pop,
            } => format!("BBL RB1A {bits} {nl} {cut} {outer} {rigid} {inner} {pop}"),
            Self::Rb1B {
                nl,
                cut,
                outer,
                inner,
                pop,
            } => format!("BBL RB1B {bits} {nl} {cut} {outer} {inner} {pop}"),
            Self::PairLoop {
                lam_idx,
                fuel1,
                fuel2,
            } => format!("BBL PL {bits} {lam_idx} {fuel1} {fuel2}"),
            Self::MultiPairLoop {
                pre_in,
                pre_steps,
                sub_path,
                skip_ro,
                skip_steps,
                law_in,
                law_steps,
                k_bits,
            } => format!(
                "BBL MPL {bits} {} {pre_steps} {sub_path} {} {skip_steps} {} {law_steps} {k_bits}",
                usize::from(*pre_in),
                usize::from(*skip_ro),
                usize::from(*law_in),
            ),
        }
    }
}

/// Fast `< 0.1 ms` erasing `BBL` search (`IF`, `IF2`, `RB1A`, `RB1B`) safe for `--fast` mode.
pub fn find_bohm_loop_fast_nodes(nodes: &[Node]) -> Option<BohmLoopCert> {
    let t = nodes_to_scheme_term(nodes)?;
    find_iter_f(&t)
        .or_else(|| find_iter_f2(&t))
        .or_else(|| find_rb(&t))
}

/// Search for any `BBL` divergence proof (`IF`, `IF2`, `RB1A`, `RB1B`, `PL`, `MPL`) on a `Node` tape.
pub fn find_bohm_loop_nodes(nodes: &[Node]) -> Option<BohmLoopCert> {
    let t = nodes_to_scheme_term(nodes)?;
    find_iter_f(&t)
        .or_else(|| find_iter_f2(&t))
        .or_else(|| find_rb(&t))
        .or_else(|| find_pair_loop(&t))
        .or_else(|| multi::find_multi_pair_loop(&t))
}

/// Search for a `BBL` certificate directly from a BLC bitstring.
pub fn find_bohm_loop_blc(bits: &str) -> Option<BohmLoopCert> {
    find_bohm_loop_nodes(&blc::parse_blc(bits)?)
}

/// Search for a `BBL` certificate directly from a `nuevo-lambda` LID.
pub fn find_bohm_loop_lid(id: u64) -> Option<BohmLoopCert> {
    let mut nodes = Vec::new();
    lid::decode(id, 0, &mut nodes)?;
    find_bohm_loop_nodes(&nodes)
}

// ============================================================================
// Core De Bruijn primitives (1:1 with `BohmLoop.lean` & `BohmLoopWeak.lean`)
// ============================================================================

fn lam(b: SchemeTerm) -> SchemeTerm {
    Lam(Arc::new(b))
}

fn app(f: SchemeTerm, a: SchemeTerm) -> SchemeTerm {
    App(Arc::new(f), Arc::new(a))
}

fn lift_by(c: usize, d: usize, t: &SchemeTerm) -> SchemeTerm {
    if d == 0 {
        return t.clone();
    }
    match t {
        Var(i) => Var(if *i < c { *i } else { *i + d }),
        Lam(b) => lam(lift_by(c + 1, d, b)),
        App(f, a) => app(lift_by(c, d, f), lift_by(c, d, a)),
    }
}

fn lift(c: usize, t: &SchemeTerm) -> SchemeTerm {
    lift_by(c, 1, t)
}

fn lift_n(n: usize, t: &SchemeTerm) -> SchemeTerm {
    lift_by(0, n, t)
}

fn unlift(dd: usize, c: usize, t: &SchemeTerm) -> Option<SchemeTerm> {
    if dd == 0 {
        return Some(t.clone());
    }
    match t {
        Var(i) => {
            if *i < c {
                Some(Var(*i))
            } else if *i < c + dd {
                None
            } else {
                Some(Var(*i - dd))
            }
        }
        Lam(b) => Some(lam(unlift(dd, c + 1, b)?)),
        App(f, a) => Some(app(unlift(dd, c, f)?, unlift(dd, c, a)?)),
    }
}

fn subst(j: usize, v: &SchemeTerm, t: &SchemeTerm) -> SchemeTerm {
    match t {
        Var(i) => match i.cmp(&j) {
            Ordering::Less => Var(*i),
            Ordering::Equal => v.clone(),
            Ordering::Greater => Var(*i - 1),
        },
        Lam(b) => lam(subst(j + 1, &lift(0, v), b)),
        App(f, a) => app(subst(j, v, f), subst(j, v, a)),
    }
}

fn closed(d: usize, t: &SchemeTerm) -> bool {
    match t {
        Var(i) => *i < d,
        Lam(b) => closed(d + 1, b),
        App(f, a) => closed(d, f) && closed(d, a),
    }
}

fn has_var(k: usize, t: &SchemeTerm) -> bool {
    match t {
        Var(i) => *i == k,
        Lam(b) => has_var(k + 1, b),
        App(f, a) => has_var(k, f) || has_var(k, a),
    }
}

fn is_lambda_i(t: &SchemeTerm) -> bool {
    match t {
        Var(_) => true,
        Lam(b) => has_var(0, b) && is_lambda_i(b),
        App(f, a) => is_lambda_i(f) && is_lambda_i(a),
    }
}

fn term_size_within(t: &SchemeTerm, max_nodes: usize) -> bool {
    let mut stack = vec![t];
    let mut count = 0usize;
    while let Some(cur) = stack.pop() {
        count += 1;
        if count > max_nodes {
            return false;
        }
        match cur {
            Var(_) => {}
            Lam(b) => stack.push(b),
            App(f, a) => {
                stack.push(a);
                stack.push(f);
            }
        }
    }
    true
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

fn split_apps(mut t: &SchemeTerm) -> (&SchemeTerm, Vec<&SchemeTerm>) {
    let mut args = Vec::new();
    while let App(f, a) = t {
        args.push(a.as_ref());
        t = f.as_ref();
    }
    args.reverse();
    (t, args)
}

fn strip_lams(n: usize, mut t: &SchemeTerm) -> Option<&SchemeTerm> {
    for _ in 0..n {
        match t {
            Lam(b) => t = b.as_ref(),
            _ => return None,
        }
    }
    Some(t)
}

fn strip_all_lams(mut t: &SchemeTerm) -> &SchemeTerm {
    while let Lam(b) = t {
        t = b.as_ref();
    }
    t
}

fn is_rigid_head(bound: usize, mut t: &SchemeTerm) -> bool {
    while let App(f, _) = t {
        t = f.as_ref();
    }
    matches!(t, Var(i) if *i < bound)
}

// ============================================================================
// Prover 1: `GenIterF` (`IF`) — Erasing-Safe Church-`iterF` K-Cancellation
// ============================================================================

fn count_app_var0(mut t: &SchemeTerm) -> (usize, &SchemeTerm) {
    let mut k = 0usize;
    while let App(f, rest) = t {
        if **f == Var(0) {
            k += 1;
            t = rest.as_ref();
        } else {
            break;
        }
    }
    (k, t)
}

fn ok_iter_f_entry(f: &SchemeTerm, args: &[&SchemeTerm]) -> bool {
    if args.len() >= 2 && args[0] == f && args[1] == f {
        return true;
    }
    if args.len() == 1 {
        if let App(f1, f2) = args[0] {
            return f1.as_ref() == f && f2.as_ref() == f;
        }
    }
    false
}

fn find_iter_f(t: &SchemeTerm) -> Option<BohmLoopCert> {
    let k_var2 = lam(Var(3));
    let mut u = t.clone();
    for cut in 0..=MAX_HEAD_STEPS {
        let (f, args) = split_apps(&u);
        if closed(0, f) && ok_iter_f_entry(f, &args) {
            let mut v = app(f.clone(), Var(0));
            for outer in 1..=MAX_HEAD_STEPS {
                v = head_step(&v)?;
                if !term_size_within(&v, MAX_TERM_SIZE) {
                    break;
                }
                if let App(v1, h0) = &v {
                    if **v1 == Var(0) && closed(1, h0) {
                        let mut rhs = app(app(h0.as_ref().clone(), Var(1)), Var(2));
                        for inner in 1..=MAX_HEAD_STEPS {
                            rhs = match head_step(&rhs) {
                                Some(nr) if term_size_within(&nr, MAX_TERM_SIZE) => nr,
                                _ => break,
                            };
                            let (p, tail) = count_app_var0(&rhs);
                            if p >= 3 && *tail == k_var2 {
                                return Some(BohmLoopCert::IterF { cut, outer, inner });
                            }
                        }
                    }
                }
            }
        }
        u = match head_step(&u) {
            Some(nu) if term_size_within(&nu, MAX_TERM_SIZE) => nu,
            _ => break,
        };
    }
    None
}

fn find_iter_f2(t: &SchemeTerm) -> Option<BohmLoopCert> {
    let target_rhs = lam(app(
        Var(1),
        app(Var(1), lam(app(Var(3), lam(Var(2))))),
    ));
    let mut u = t.clone();
    for cut in 0..=MAX_HEAD_STEPS {
        let (f, args) = split_apps(&u);
        let ok_entry = (args.len() == 2 && args[0] == f && args[1] == f)
            || (args.len() == 1
                && matches!(args[0], App(f1, f2) if f1.as_ref() == f && f2.as_ref() == f));
        if closed(0, f) && ok_entry {
            let mut v = app(f.clone(), Var(0));
            for outer in 1..=MAX_HEAD_STEPS {
                v = match head_step(&v) {
                    Some(nv) if term_size_within(&nv, MAX_TERM_SIZE) => nv,
                    _ => break,
                };
                if let App(v1, h0) = &v {
                    if **v1 == Var(0) && closed(1, h0) {
                        let mut w = app(h0.as_ref().clone(), Var(1));
                        for inner in 1..=MAX_HEAD_STEPS {
                            w = match head_step(&w) {
                                Some(nw) if term_size_within(&nw, MAX_TERM_SIZE) => nw,
                                _ => break,
                            };
                            if w == target_rhs {
                                return Some(BohmLoopCert::IterF2 { cut, outer, inner });
                            }
                        }
                    }
                }
            }
        }
        u = match head_step(&u) {
            Some(nu) if term_size_within(&nu, MAX_TERM_SIZE) => nu,
            _ => break,
        };
    }
    None
}

// ============================================================================
// Prover 2: `GenRB-1A` & `GenRB-1B` (`RB1A`, `RB1B`) — Generalized RigidBranch
// ============================================================================

fn find_pop_to(p01: &SchemeTerm, nl: usize) -> Option<usize> {
    let target = Var(nl + 1);
    let mut cur = app(p01.clone(), Var(nl + 2));
    for pop in 1..=MAX_RB_POP {
        cur = head_step(&cur)?;
        if !term_size_within(&cur, MAX_TERM_SIZE) {
            return None;
        }
        if cur == target {
            return Some(pop);
        }
    }
    None
}

fn find_rb(t: &SchemeTerm) -> Option<BohmLoopCert> {
    for nl in 1..=MAX_RB_NL {
        let Some(body) = strip_lams(nl, t) else {
            break;
        };
        let expected_pad = app(Var(nl), Var(nl + 1));
        let mut u = body.clone();
        for cut in 0..=MAX_HEAD_STEPS {
            if let App(f1, f2) = &u {
                if f1 == f2 && closed(nl, f1) {
                    let mut v = app(f1.as_ref().clone(), Var(nl));
                    for outer in 1..=MAX_HEAD_STEPS {
                        v = match head_step(&v) {
                            Some(nv) if term_size_within(&nv, MAX_TERM_SIZE) => nv,
                            _ => break,
                        };
                        // Variant 1A: `walkHead outer (f (var nl)) = (var nl) h0 a0`
                        if let App(v1, a0) = &v {
                            if let App(x0, h0) = v1.as_ref() {
                                if **x0 == Var(nl) && closed(nl + 1, h0) && closed(nl + 1, a0) {
                                    let mut ar = a0.as_ref().clone();
                                    let mut rigid_opt = None;
                                    for r in 0..=MAX_RB_RIGID {
                                        if is_rigid_head(nl, &ar) {
                                            rigid_opt = Some(r);
                                            break;
                                        }
                                        ar = match head_step(&ar) {
                                            Some(na) if term_size_within(&na, MAX_TERM_SIZE) => na,
                                            _ => break,
                                        };
                                    }
                                    if let Some(rigid) = rigid_opt {
                                        let mut w = app(h0.as_ref().clone(), Var(nl + 1));
                                        for inner in 1..=MAX_HEAD_STEPS {
                                            w = match head_step(&w) {
                                                Some(nw)
                                                    if term_size_within(&nw, MAX_TERM_SIZE) =>
                                                {
                                                    nw
                                                }
                                                _ => break,
                                            };
                                            if let App(w1, pad) = &w {
                                                if let App(x1, p01) = w1.as_ref() {
                                                    if **x1 == Var(nl)
                                                        && **pad == expected_pad
                                                        && closed(nl + 2, p01)
                                                    {
                                                        if let Some(pop) = find_pop_to(p01, nl) {
                                                            return Some(BohmLoopCert::Rb1A {
                                                                nl,
                                                                cut,
                                                                outer,
                                                                rigid,
                                                                inner,
                                                                pop,
                                                            });
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        // Variant 1B: `walkHead outer (f (var nl)) = (var nl) h0`
                        if let App(x0, h0) = &v {
                            if **x0 == Var(nl) && closed(nl + 1, h0) {
                                let mut w = app(h0.as_ref().clone(), Var(nl + 1));
                                for inner in 1..=MAX_HEAD_STEPS {
                                    w = match head_step(&w) {
                                        Some(nw) if term_size_within(&nw, MAX_TERM_SIZE) => nw,
                                        _ => break,
                                    };
                                    if let App(w1, rig) = &w {
                                        if let App(w2, pad) = w1.as_ref() {
                                            if let App(x1, p01) = w2.as_ref() {
                                                if **x1 == Var(nl)
                                                    && **pad == expected_pad
                                                    && closed(nl + 2, p01)
                                                    && closed(nl + 2, rig)
                                                    && is_rigid_head(nl, rig)
                                                {
                                                    if let Some(pop) = find_pop_to(p01, nl) {
                                                        return Some(BohmLoopCert::Rb1B {
                                                            nl,
                                                            cut,
                                                            outer,
                                                            inner,
                                                            pop,
                                                        });
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            u = match head_step(&u) {
                Some(nu) if term_size_within(&nu, MAX_TERM_SIZE) => nu,
                _ => break,
            };
        }
    }
    None
}

// ============================================================================
// Prover 3: `PairLoop` (`PL`) — Pure-Beta 1-Way `lambda-I` Self-Embedding
// ============================================================================

fn step_lo(t: &SchemeTerm) -> Option<SchemeTerm> {
    match t {
        App(f, a) => match f.as_ref() {
            Lam(b) => Some(subst(0, a, b)),
            _ => match step_lo(f) {
                Some(f2) => Some(app(f2, a.as_ref().clone())),
                None => step_lo(a).map(|a2| app(f.as_ref().clone(), a2)),
            },
        },
        Lam(b) => step_lo(b).map(lam),
        Var(_) => None,
    }
}

fn get_lift(lifts: &mut Vec<SchemeTerm>, d: usize) -> &SchemeTerm {
    while lifts.len() <= d {
        let next = lift(0, lifts.last().expect("non-empty lifts"));
        lifts.push(next);
    }
    &lifts[d]
}

fn step_skip(lifts: &mut Vec<SchemeTerm>, d: usize, t: &SchemeTerm) -> Option<SchemeTerm> {
    if t == get_lift(lifts, d) {
        return None;
    }
    match t {
        App(f, a) => match f.as_ref() {
            Lam(b) => {
                if f.as_ref() == get_lift(lifts, d) {
                    step_skip(lifts, d, a).map(|a2| app(f.as_ref().clone(), a2))
                } else {
                    Some(subst(0, a, b))
                }
            }
            _ => match step_skip(lifts, d, f) {
                Some(f2) => Some(app(f2, a.as_ref().clone())),
                None => step_skip(lifts, d, a).map(|a2| app(f.as_ref().clone(), a2)),
            },
        },
        Lam(b) => step_skip(lifts, d + 1, b).map(lam),
        Var(_) => None,
    }
}

fn find_app_vars(v1: usize, v0: usize, d: usize, t: &SchemeTerm) -> bool {
    match t {
        App(f, a) => {
            (**f == Var(v1 + d) && **a == Var(v0 + d))
                || find_app_vars(v1, v0, d, f)
                || find_app_vars(v1, v0, d, a)
        }
        Lam(b) => find_app_vars(v1, v0, d + 1, b),
        Var(_) => false,
    }
}

fn find_inner_pair(w: &SchemeTerm, d: usize, t: &SchemeTerm) -> bool {
    match t {
        App(f, a) => {
            if let Lam(b) = a.as_ref() {
                if **f == lift_n(d + 1, w) && find_app_vars(d + 1, 0, 0, b) {
                    return true;
                }
            }
            find_inner_pair(w, d, f) || find_inner_pair(w, d, a)
        }
        Lam(b) => find_inner_pair(w, d + 1, b),
        Var(_) => false,
    }
}

fn find_w_law(dw: usize, t: &SchemeTerm) -> bool {
    match t {
        App(f, a) => {
            if let Lam(b) = a.as_ref() {
                if **f == Var(dw) && find_inner_pair(&Var(dw), 0, b) {
                    return true;
                }
            }
            find_w_law(dw, f) || find_w_law(dw, a)
        }
        Lam(b) => find_w_law(dw + 1, b),
        Var(_) => false,
    }
}

fn find_pair_sub(lifts: &mut Vec<SchemeTerm>, d: usize, t: &SchemeTerm) -> bool {
    match t {
        App(f, a) => {
            if let Lam(b) = a.as_ref() {
                let lw = get_lift(lifts, d).clone();
                if **f == lw && find_inner_pair(&lw, 0, b) {
                    return true;
                }
            }
            find_pair_sub(lifts, d, f) || find_pair_sub(lifts, d, a)
        }
        Lam(b) => find_pair_sub(lifts, d + 1, b),
        Var(_) => false,
    }
}

fn collect_lams<'a>(d: usize, t: &'a SchemeTerm, out: &mut Vec<(usize, &'a SchemeTerm)>) {
    match t {
        Lam(b) => {
            out.push((d, t));
            collect_lams(d + 1, b, out);
        }
        App(f, a) => {
            collect_lams(d, f, out);
            collect_lams(d, a, out);
        }
        Var(_) => {}
    }
}

fn find_pair_loop(t: &SchemeTerm) -> Option<BohmLoopCert> {
    if !is_lambda_i(t) {
        return None;
    }
    let body = strip_all_lams(t);
    let mut lams = Vec::new();
    collect_lams(0, body, &mut lams);
    let mut seen: HashSet<SchemeTerm> = HashSet::new();

    for (lam_idx, &(d, lam_t)) in lams.iter().enumerate() {
        let Some(w) = unlift(d, 0, lam_t) else {
            continue;
        };
        if !term_size_within(&w, MAX_W_SIZE) || !seen.insert(w.clone()) {
            continue;
        }
        let mut rw = app(lift(0, &w), Var(0));
        let mut hit_fuel2 = None;
        for f2 in 1..=MAX_PL_FUEL2 {
            rw = match step_lo(&rw) {
                Some(nr) if term_size_within(&nr, MAX_TERM_SIZE) => nr,
                _ => break,
            };
            if find_w_law(0, &rw) {
                hit_fuel2 = Some(f2);
                break;
            }
        }
        let Some(fuel2) = hit_fuel2 else {
            continue;
        };

        let mut lifts = vec![w];
        let mut cur = body.clone();
        for fuel1 in 0..=MAX_PL_FUEL1 {
            if find_pair_sub(&mut lifts, 0, &cur) {
                return Some(BohmLoopCert::PairLoop {
                    lam_idx,
                    fuel1,
                    fuel2,
                });
            }
            cur = match step_skip(&mut lifts, 0, &cur) {
                Some(nc) if term_size_within(&nc, MAX_TERM_SIZE) => nc,
                _ => break,
            };
        }
    }
    None
}
