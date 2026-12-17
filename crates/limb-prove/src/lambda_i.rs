//! Church-Klop Lambda-I Strong Normalization & Non-Erasing Under-Lambda Divergence Prover.
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, deterministic, zero per-LID/BLC
//! hardcoding. Emits `BLI <R|W|C|T> <blc> ...` and `<R|W|C|T> <lid> ...` certificates
//! independently verified by `lean/Theory/NonErasing.lean` via `lean/Theory/LambdaI.lean`.

use crate::schemes::{contract, nodes_to_scheme_term, SchemeTerm};
use limb_codec::{Node, APP};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

const MAX_TERM_SIZE_FAST: usize = 6_000;
const MAX_TERM_SIZE_DEEP: usize = 20_000;
const WORK_BUDGET_FAST: usize = 45_000;
const WORK_BUDGET_DEEP: usize = 420_000;
const MAX_ACTION_LAYERS: usize = 16;
const MAX_LAW_STEPS: usize = 10;
const MAX_FOCUSED_SUB_SIZE: usize = 120;

/// Non-erasing lambda-I divergence witness kind matching `lean/Theory/NonErasing.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LambdaIKind {
    /// Direct arbitrary-subterm recurrence (`R`): `s ->+ v >=sub s`.
    SubRec {
        loop_steps: Vec<String>,
        ret_site: String,
    },
    /// Action wrapper chain (`W`): `Y (D Y)` with `Y = S_1 (... (S_n D))`.
    ActionChain {
        layers: usize,
        d_steps: Vec<String>,
        d_ret: String,
        wits: Vec<(Vec<String>, String)>,
    },
    /// 3-class `(U, V, P)` composition grammar (`C`).
    CompGrammar {
        b_term: String,
        b_steps: Vec<String>,
        k_term: String,
        f_steps: Vec<String>,
        f_ret: String,
        fk_steps: Vec<String>,
    },
    /// Turn stack (`T`): `T_n T_{n+1}` with odd `width >= 1`.
    TurnStack {
        layers: usize,
        width: usize,
        h_term: String,
        h_steps: Vec<String>,
        f_steps: Vec<String>,
    },
}

/// Verified lambda-I non-erasing divergence certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LambdaICert {
    pub pre: Vec<String>,
    pub site: String,
    pub kind: LambdaIKind,
}

fn join_steps(steps: &[String]) -> String {
    if steps.is_empty() {
        "-".into()
    } else {
        steps.join(",")
    }
}

impl LambdaICert {
    fn tag(&self) -> &'static str {
        match self.kind {
            LambdaIKind::SubRec { .. } => "R",
            LambdaIKind::ActionChain { .. } => "W",
            LambdaIKind::CompGrammar { .. } => "C",
            LambdaIKind::TurnStack { .. } => "T",
        }
    }

    fn fmt_body(&self) -> String {
        let pre = join_steps(&self.pre);
        let site = &self.site;
        match &self.kind {
            LambdaIKind::SubRec {
                loop_steps,
                ret_site,
            } => {
                format!("{pre} {site} {} {ret_site}", join_steps(loop_steps))
            }
            LambdaIKind::ActionChain {
                layers,
                d_steps,
                d_ret,
                wits,
            } => {
                let mut out = format!("{pre} {site} {layers} {} {d_ret}", join_steps(d_steps));
                for (st, rp) in wits {
                    out.push_str(&format!(" {} {rp}", join_steps(st)));
                }
                out
            }
            LambdaIKind::CompGrammar {
                b_term,
                b_steps,
                k_term,
                f_steps,
                f_ret,
                fk_steps,
            } => {
                format!(
                    "{pre} {site} {b_term} {} {k_term} {} {f_ret} {}",
                    join_steps(b_steps),
                    join_steps(f_steps),
                    join_steps(fk_steps)
                )
            }
            LambdaIKind::TurnStack {
                layers,
                width,
                h_term,
                h_steps,
                f_steps,
            } => {
                format!(
                    "{pre} {site} {layers} {width} {h_term} {} {}",
                    join_steps(h_steps),
                    join_steps(f_steps)
                )
            }
        }
    }

    /// Format as a `Limb.Theory.NonErasing.checkLine` LID wire line (`<R|W|C|T> <lid> ...`).
    pub fn format_lean(&self, lid: u64) -> String {
        format!("{} {lid} {}", self.tag(), self.fmt_body())
    }

    /// Format as a `BLI <R|W|C|T> <blc> ...` line for `verifyBlcLambdaILine` / `BlcVerify.lean`.
    pub fn format_blc(&self, blc: &str) -> String {
        format!("BLI {} {blc} {}", self.tag(), self.fmt_body())
    }
}

/// Fast `< 1 us` lambda-I check directly on compressed preorder `Node` slices.
///
/// Returns `true` iff `tree` is a well-formed closed term where every lambda binder
/// occurs at least once in its body (matching `Limb.Theory.LambdaI.isLambdaI`).
pub fn is_lambda_i_nodes(tree: &[Node]) -> bool {
    if tree.is_empty() {
        return false;
    }
    #[derive(Clone, Copy)]
    struct Frame {
        enter: u32,
        bind_end: u32,
        left_done: bool,
        used: u128,
    }
    let mut frames = [Frame {
        enter: 0,
        bind_end: 0,
        left_done: false,
        used: 0,
    }; 128];
    let (mut sp, mut depth) = (0usize, 0u64);
    for (i, node) in tree.iter().enumerate() {
        let Some(end) = depth.checked_add(node.k) else {
            return false;
        };
        if end > 128 || (node.v == APP && sp >= 128) {
            return is_lambda_i_nodes_wide(tree);
        }
        if node.v == APP {
            frames[sp] = Frame {
                enter: depth as u32,
                bind_end: end as u32,
                left_done: false,
                used: 0,
            };
            sp += 1;
            depth = end;
            continue;
        }
        if node.v >= end || node.k >= 2 || (node.k == 1 && node.v != depth) {
            return false;
        }
        let mut used = 1u128 << (node.v as u32);
        loop {
            if sp == 0 {
                return i + 1 == tree.len();
            }
            let top = &mut frames[sp - 1];
            if !top.left_done {
                top.left_done = true;
                top.used = used;
                depth = u64::from(top.bind_end);
                break;
            }
            let combined = top.used | used;
            if top.bind_end > top.enter {
                let w = top.bind_end - top.enter;
                let mask = if w == 128 {
                    u128::MAX
                } else {
                    ((1u128 << w) - 1) << top.enter
                };
                if (combined & mask) != mask {
                    return false;
                }
            }
            used = combined;
            sp -= 1;
        }
    }
    false
}

fn is_lambda_i_nodes_wide(tree: &[Node]) -> bool {
    let Some(term) = nodes_to_scheme_term(tree) else {
        return false;
    };
    fn uses(t: &SchemeTerm, idx: usize) -> bool {
        match t {
            Var(v) => *v == idx,
            Lam(b) => uses(b, idx + 1),
            App(f, a) => uses(f, idx) || uses(a, idx),
        }
    }
    fn check(t: &SchemeTerm) -> bool {
        match t {
            Var(_) => true,
            Lam(b) => uses(b, 0) && check(b),
            App(f, a) => check(f) && check(a),
        }
    }
    check(&term)
}

// ============================================================================
// Merkle hashing, term helpers, and reduction strategies
// ============================================================================

#[inline]
fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}
#[inline]
fn h_var(i: usize) -> u64 {
    mix64((i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1111_2222_3333_4444)
}
#[inline]
fn h_lam(bh: u64) -> u64 {
    mix64(bh.wrapping_add(0x5555_6666_7777_8888))
}
#[inline]
fn h_app(fh: u64, ah: u64) -> u64 {
    mix64(fh.wrapping_mul(0x517c_c1b7_2722_0a95) ^ ah.rotate_left(29) ^ 0x9999_aaaa_bbbb_cccc)
}

fn merkle_hash(t: &SchemeTerm) -> u64 {
    match t {
        Var(i) => h_var(*i),
        Lam(b) => h_lam(merkle_hash(b)),
        App(f, a) => h_app(merkle_hash(f), merkle_hash(a)),
    }
}

fn format_prefix(t: &SchemeTerm) -> String {
    match t {
        Var(i) => format!("v{i}"),
        Lam(b) => format!("l{}", format_prefix(b)),
        App(f, a) => format!("a{}{}", format_prefix(f), format_prefix(a)),
    }
}

fn is_closed(t: &SchemeTerm, d: usize) -> bool {
    match t {
        Var(i) => *i < d,
        Lam(b) => is_closed(b, d + 1),
        App(f, a) => is_closed(f, d) && is_closed(a, d),
    }
}

fn lift_term(t: &SchemeTerm, shift: usize, cut: usize) -> SchemeTerm {
    match t {
        Var(i) => Var(if *i >= cut { i + shift } else { *i }),
        Lam(b) => Lam(Arc::new(lift_term(b, shift, cut + 1))),
        App(f, a) => app_node(lift_term(f, shift, cut), lift_term(a, shift, cut)),
    }
}

fn app_node(f: SchemeTerm, a: SchemeTerm) -> SchemeTerm {
    App(Arc::new(f), Arc::new(a))
}

fn app_h(n: usize, x: SchemeTerm, h: &SchemeTerm) -> SchemeTerm {
    (0..n).fold(x, |acc, _| app_node(acc, h.clone()))
}

fn head_redex_path(mut cur: &SchemeTerm) -> Option<String> {
    let mut path = String::from("r");
    while let App(f, _) = cur {
        match f.as_ref() {
            Lam(_) => return Some(path),
            App(_, _) => {
                path.push('0');
                cur = f;
            }
            Var(_) => return None,
        }
    }
    None
}

fn lam_arity(mut t: &SchemeTerm) -> usize {
    let mut n = 0;
    while let Lam(b) = t {
        n += 1;
        t = b;
    }
    n
}

#[derive(Clone, Copy)]
enum RedexOrder {
    Normal,
    SatOuter,
    SatRight,
}

fn find_redex(t: &SchemeTerm, order: RedexOrder, budget: &mut usize) -> Option<String> {
    fn go(
        t: &SchemeTerm,
        sp: usize,
        order: RedexOrder,
        path: &mut String,
        budget: &mut usize,
    ) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        let try_child =
            |c: char, sub: &SchemeTerm, nsp: usize, p: &mut String, b: &mut usize| -> bool {
                p.push(c);
                if go(sub, nsp, order, p, b) {
                    return true;
                }
                p.pop();
                false
            };
        match t {
            Var(_) => false,
            Lam(b) => try_child('0', b, 0, path, budget),
            App(f, a) => {
                let head_ok = matches!(f.as_ref(), Lam(_))
                    && (matches!(order, RedexOrder::Normal) || lam_arity(f) <= sp + 1);
                match order {
                    RedexOrder::SatRight => {
                        try_child('1', a, 0, path, budget)
                            || head_ok
                            || try_child('0', f, sp + 1, path, budget)
                    }
                    RedexOrder::SatOuter | RedexOrder::Normal => {
                        head_ok
                            || try_child('0', f, sp + 1, path, budget)
                            || try_child('1', a, 0, path, budget)
                    }
                }
            }
        }
    }
    let mut path = String::from("r");
    go(t, 0, order, &mut path, budget).then_some(path)
}

fn next_sat_outer(t: &SchemeTerm, budget: &mut usize) -> Option<String> {
    find_redex(t, RedexOrder::SatOuter, budget)
        .or_else(|| find_redex(t, RedexOrder::Normal, budget))
}

fn next_sat_right(t: &SchemeTerm, budget: &mut usize) -> Option<String> {
    find_redex(t, RedexOrder::SatRight, budget)
        .or_else(|| find_redex(t, RedexOrder::Normal, budget))
}

fn head_reduce_until<T>(
    start: SchemeTerm,
    allow_zero: bool,
    max_steps: usize,
    size_cap: usize,
    mut check: impl FnMut(&SchemeTerm) -> Option<T>,
) -> Option<(Vec<String>, T)> {
    let mut cur = start;
    let mut steps = Vec::new();
    if allow_zero {
        if let Some(v) = check(&cur) {
            return Some((steps, v));
        }
    }
    for _ in 0..max_steps {
        let p = head_redex_path(&cur)?;
        cur = contract(&cur, &p)?;
        if !cur.fits_budget(size_cap) {
            return None;
        }
        steps.push(p);
        if let Some(v) = check(&cur) {
            return Some((steps, v));
        }
    }
    None
}

fn find_subterm_app(root: &SchemeTerm, target: &SchemeTerm) -> Option<String> {
    fn go(t: &SchemeTerm, target: &SchemeTerm, path: &mut String, budget: &mut usize) -> bool {
        if *budget == 0 {
            return false;
        }
        *budget -= 1;
        if t == target {
            return true;
        }
        let App(f, a) = t else { return false };
        for (bit, sub) in [('0', f.as_ref()), ('1', a.as_ref())] {
            path.push(bit);
            if go(sub, target, path, budget) {
                return true;
            }
            path.pop();
        }
        false
    }
    let mut path = String::from("r");
    let mut budget = 3_000usize;
    go(root, target, &mut path, &mut budget).then_some(path)
}

// ============================================================================
// Structural lambda-I witness detectors (`T`, `W`, `C`)
// ============================================================================

fn try_turn_stack(s: &SchemeTerm) -> Option<LambdaIKind> {
    let App(left, right) = s else { return None };
    let App(h_left, h_r) = right.as_ref() else {
        return None;
    };
    let App(h_l, inner) = h_left.as_ref() else {
        return None;
    };
    if h_l != h_r || inner != left || !is_closed(h_l, 0) {
        return None;
    }
    let h = h_l.as_ref();
    let (mut cur, mut layers) = (left.as_ref(), 0usize);
    while let App(hl, hr) = cur {
        let App(h1, prev) = hl.as_ref() else { break };
        if h1.as_ref() == h && hr.as_ref() == h {
            layers += 1;
            cur = prev.as_ref();
        } else {
            break;
        }
    }
    if layers == 0 || !is_closed(cur, 0) {
        return None;
    }
    let h_goal = app_node(Var(0), app_node(app_node(Var(2), Var(0)), Var(1)));
    let h_start = app_node(app_node(app_node(h.clone(), Var(2)), Var(1)), Var(0));
    let (h_steps, ()) = head_reduce_until(h_start, true, MAX_LAW_STEPS, 1_000, |t| {
        (t == &h_goal).then_some(())
    })?;
    let (f_steps, width) = head_reduce_until(
        app_node(cur.clone(), Var(0)),
        false,
        MAX_LAW_STEPS,
        1_000,
        |t| {
            let App(lhs, rhs) = t else { return None };
            if rhs.as_ref() != &Var(0) {
                return None;
            }
            let (mut w, mut sp) = (0usize, lhs.as_ref());
            while let App(sf, sa) = sp {
                if sa.as_ref() == h {
                    w += 1;
                    sp = sf.as_ref();
                } else {
                    break;
                }
            }
            (w > 0 && w % 2 == 1 && sp == &Var(0) && *t == app_node(app_h(w, Var(0), h), Var(0)))
                .then_some(w)
        },
    )?;
    Some(LambdaIKind::TurnStack {
        layers,
        width,
        h_term: format_prefix(h),
        h_steps,
        f_steps,
    })
}

fn find_action_witness(s: &SchemeTerm) -> Option<(Vec<String>, String)> {
    let target = app_node(Var(0), app_node(Var(1), Var(0)));
    let probe = app_node(app_node(lift_term(s, 2, 0), Var(1)), Var(0));
    head_reduce_until(probe, false, MAX_LAW_STEPS, 2_000, |t| {
        find_subterm_app(t, &target)
    })
}

fn try_action_chain(
    s: &SchemeTerm,
    action_cache: &mut HashMap<u64, Option<(Vec<String>, String)>>,
) -> Option<LambdaIKind> {
    let App(y, rhs) = s else { return None };
    let App(d, y2) = rhs.as_ref() else {
        return None;
    };
    if y != y2 {
        return None;
    }
    let (mut cur, mut ss) = (y.as_ref(), Vec::new());
    while cur != d.as_ref() {
        if ss.len() >= MAX_ACTION_LAYERS {
            return None;
        }
        let App(si, rest) = cur else { return None };
        ss.push(si.as_ref());
        cur = rest.as_ref();
    }
    if ss.is_empty() {
        return None;
    }
    let mut check = |a: &SchemeTerm| {
        let h = merkle_hash(a);
        action_cache
            .entry(h)
            .or_insert_with(|| find_action_witness(a))
            .clone()
    };
    let (d_steps, d_ret) = check(d.as_ref())?;
    let wits: Option<Vec<_>> = ss.into_iter().map(check).collect();
    let wits = wits?;
    Some(LambdaIKind::ActionChain {
        layers: wits.len(),
        d_steps,
        d_ret,
        wits,
    })
}

fn check_uv_term(b: &SchemeTerm, is_v: bool, t: &SchemeTerm) -> bool {
    let App(f, right) = t else { return false };
    if let App(b1, mid) = f.as_ref() {
        if b1.as_ref() == b
            && ((!is_v && mid.as_ref() == b && right.as_ref() == b)
                || (check_uv_term(b, is_v, mid) && check_uv_term(b, is_v, right)))
        {
            return true;
        }
    }
    f.as_ref() == b && check_uv_term(b, !is_v, right)
}

fn check_p_term(b: &SchemeTerm, f_term: &SchemeTerm, t: &SchemeTerm) -> bool {
    if t == f_term {
        return true;
    }
    let App(bu, p) = t else { return false };
    let App(b1, u) = bu.as_ref() else {
        return false;
    };
    b1.as_ref() == b && check_uv_term(b, false, u) && check_p_term(b, f_term, p)
}

fn collect_payloads(t: &SchemeTerm, path: &mut String, out: &mut Vec<(String, SchemeTerm)>) {
    let App(a, b) = t else { return };
    if let (Var(0), App(xk, x2)) = (a.as_ref(), b.as_ref()) {
        if let (Var(0), App(x1, k)) = (x2.as_ref(), xk.as_ref()) {
            if x1.as_ref() == &Var(0) && is_closed(k, 0) {
                out.push((path.clone(), k.as_ref().clone()));
            }
        }
    }
    for (bit, sub) in [('0', a.as_ref()), ('1', b.as_ref())] {
        path.push(bit);
        collect_payloads(sub, path, out);
        path.pop();
    }
}

fn collect_closed_lams(t: &SchemeTerm, out: &mut Vec<SchemeTerm>) {
    let mut stack = vec![t];
    while let Some(cur) = stack.pop() {
        if out.len() >= 12 {
            break;
        }
        if matches!(cur, Lam(_)) && is_closed(cur, 0) && !out.contains(cur) {
            out.push(cur.clone());
        }
        match cur {
            Var(_) => {}
            Lam(b) => stack.push(b),
            App(f, a) => stack.extend([a.as_ref(), f.as_ref()]),
        }
    }
}

fn try_comp_grammar(s: &SchemeTerm) -> Option<LambdaIKind> {
    let App(f, p) = s else { return None };
    if !matches!(f.as_ref(), Lam(_)) || !is_closed(f, 0) {
        return None;
    }
    let (f_steps, payloads) = head_reduce_until(
        app_node(f.as_ref().clone(), Var(0)),
        false,
        MAX_LAW_STEPS,
        1_500,
        |t| {
            let (mut ps, mut pbuf) = (Vec::new(), String::from("r"));
            collect_payloads(t, &mut pbuf, &mut ps);
            (!ps.is_empty()).then_some(ps)
        },
    )?;
    let mut b_cands: Vec<SchemeTerm> = Vec::new();
    for (_, k) in &payloads {
        if !b_cands.contains(k) {
            b_cands.push(k.clone());
        }
    }
    collect_closed_lams(f, &mut b_cands);
    collect_closed_lams(p, &mut b_cands);
    let b_goal = app_node(Var(2), app_node(Var(1), Var(0)));
    for b in &b_cands {
        if !is_closed(b, 0) || !check_p_term(b, f, p) {
            continue;
        }
        let b_start = app_node(app_node(app_node(b.clone(), Var(2)), Var(1)), Var(0));
        let Some((b_steps, ())) = head_reduce_until(b_start, true, MAX_LAW_STEPS, 1_000, |t| {
            (t == &b_goal).then_some(())
        }) else {
            continue;
        };
        for (f_ret, k) in &payloads {
            let fk = app_node(f.as_ref().clone(), k.clone());
            if let Some((fk_steps, ())) = head_reduce_until(fk, true, MAX_LAW_STEPS, 1_500, |t| {
                check_uv_term(b, true, t).then_some(())
            }) {
                return Some(LambdaIKind::CompGrammar {
                    b_term: format_prefix(b),
                    b_steps,
                    k_term: format_prefix(k),
                    f_steps,
                    f_ret: f_ret.clone(),
                    fk_steps,
                });
            }
        }
    }
    None
}

// ============================================================================
// Single-pass Merkle scan + trace driver (`SubRec`, `C`, `T`, `W`)
// ============================================================================

struct TraceState {
    checked_comp_f: HashSet<u64>,
    action_cache: HashMap<u64, Option<(Vec<String>, String)>>,
    closed_subs: Vec<(Vec<String>, String, SchemeTerm)>,
    seen_closed: HashSet<u64>,
    max_closed: usize,
}

#[derive(Clone, Copy)]
struct NodeInfo {
    hash: u64,
    size: usize,
    max_free: usize,
    child_hashes: (u64, u64),
}

fn merkle_scan(
    t: &SchemeTerm,
    pre: &[String],
    root_by_hash: &HashMap<u64, Vec<(usize, SchemeTerm)>>,
    st: &mut TraceState,
    path: &mut String,
    budget: &mut usize,
) -> Result<NodeInfo, Box<LambdaICert>> {
    if *budget == 0 {
        return Ok(NodeInfo {
            hash: 0,
            size: 1,
            max_free: 1,
            child_hashes: (0, 0),
        });
    }
    *budget -= 1;
    let cert_err = |site: &str, kind| {
        Err(Box::new(LambdaICert {
            pre: pre.to_vec(),
            site: site.to_string(),
            kind,
        }))
    };

    let info = match t {
        Var(i) => NodeInfo {
            hash: h_var(*i),
            size: 1,
            max_free: i + 1,
            child_hashes: (0, 0),
        },
        Lam(b) => {
            path.push('0');
            let bi = merkle_scan(b, pre, root_by_hash, st, path, budget)?;
            path.pop();
            NodeInfo {
                hash: h_lam(bi.hash),
                size: 1 + bi.size,
                max_free: bi.max_free.saturating_sub(1),
                child_hashes: (0, 0),
            }
        }
        App(f, a) => {
            path.push('0');
            let fi = merkle_scan(f, pre, root_by_hash, st, path, budget)?;
            path.pop();
            path.push('1');
            let ai = merkle_scan(a, pre, root_by_hash, st, path, budget)?;
            path.pop();
            let (h, sz, mf) = (
                h_app(fi.hash, ai.hash),
                1 + fi.size + ai.size,
                fi.max_free.max(ai.max_free),
            );
            if matches!(f.as_ref(), Lam(_))
                && fi.max_free == 0
                && fi.size <= 64
                && st.checked_comp_f.insert(h)
            {
                if let Some(kind) = try_comp_grammar(t) {
                    return cert_err(path, kind);
                }
            }
            if matches!(a.as_ref(), App(_, _)) && fi.hash == ai.child_hashes.1 {
                if let Some(kind) = try_action_chain(t, &mut st.action_cache) {
                    return cert_err(path, kind);
                }
            }
            if let App(hl, _) = a.as_ref() {
                if matches!(hl.as_ref(), App(_, _)) {
                    if let Some(kind) = try_turn_stack(t) {
                        return cert_err(path, kind);
                    }
                }
            }
            if mf == 0
                && sz <= MAX_FOCUSED_SUB_SIZE
                && st.closed_subs.len() < st.max_closed
                && st.seen_closed.insert(h)
            {
                st.closed_subs.push((pre.to_vec(), path.clone(), t.clone()));
            }
            NodeInfo {
                hash: h,
                size: sz,
                max_free: mf,
                child_hashes: (fi.hash, ai.hash),
            }
        }
    };

    if let Some(cands) = root_by_hash.get(&info.hash) {
        for (start_i, orig) in cands {
            if *start_i < pre.len() && orig == t {
                return Err(Box::new(LambdaICert {
                    pre: pre[..*start_i].to_vec(),
                    site: "r".into(),
                    kind: LambdaIKind::SubRec {
                        loop_steps: pre[*start_i..].to_vec(),
                        ret_site: path.clone(),
                    },
                }));
            }
        }
    }
    Ok(info)
}

fn find_by_hash(
    t: &SchemeTerm,
    target_hash: u64,
    target: &SchemeTerm,
    path: &mut String,
    budget: &mut usize,
) -> Result<u64, String> {
    if *budget == 0 {
        return Ok(0);
    }
    *budget -= 1;
    let h = match t {
        Var(i) => h_var(*i),
        Lam(b) => {
            path.push('0');
            let bh = find_by_hash(b, target_hash, target, path, budget)?;
            path.pop();
            h_lam(bh)
        }
        App(f, a) => {
            path.push('0');
            let fh = find_by_hash(f, target_hash, target, path, budget)?;
            path.pop();
            path.push('1');
            let ah = find_by_hash(a, target_hash, target, path, budget)?;
            path.pop();
            h_app(fh, ah)
        }
    };
    if h == target_hash && t == target {
        return Err(path.clone());
    }
    Ok(h)
}

fn run_trace(
    start: &SchemeTerm,
    step_fn: fn(&SchemeTerm, &mut usize) -> Option<String>,
    max_steps: usize,
    max_size: usize,
    st: &mut TraceState,
    budget: &mut usize,
) -> Option<LambdaICert> {
    let mut cur = start.clone();
    let mut paths: Vec<String> = Vec::with_capacity(max_steps);
    let mut root_by_hash: HashMap<u64, Vec<(usize, SchemeTerm)>> = HashMap::new();
    let mut pbuf = String::from("r");
    match merkle_scan(&cur, &paths, &root_by_hash, st, &mut pbuf, budget) {
        Err(cert) => return Some(*cert),
        Ok(info) => root_by_hash
            .entry(info.hash)
            .or_default()
            .push((0, cur.clone())),
    }
    for step_idx in 0..max_steps {
        if *budget == 0 {
            break;
        }
        let Some(p) = step_fn(&cur, budget) else {
            break;
        };
        let Some(next) = contract(&cur, &p) else {
            break;
        };
        if !next.fits_budget(max_size) {
            break;
        }
        paths.push(p);
        cur = next;
        pbuf.clear();
        pbuf.push('r');
        match merkle_scan(&cur, &paths, &root_by_hash, st, &mut pbuf, budget) {
            Err(cert) => return Some(*cert),
            Ok(info) if info.size <= 1_200 => {
                root_by_hash
                    .entry(info.hash)
                    .or_default()
                    .push((step_idx + 1, cur.clone()));
            }
            Ok(_) => {}
        }
    }
    None
}

fn try_focused_subrec(
    pre: Vec<String>,
    site: String,
    sub: &SchemeTerm,
    max_steps: usize,
    budget: &mut usize,
) -> Option<LambdaICert> {
    let target_hash = merkle_hash(sub);
    let mut cur = sub.clone();
    let mut loop_steps = Vec::with_capacity(max_steps);
    for _ in 0..max_steps {
        if *budget == 0 {
            return None;
        }
        let p = next_sat_outer(&cur, budget)?;
        let next = contract(&cur, &p)?;
        if !next.fits_budget(1_500) {
            return None;
        }
        loop_steps.push(p);
        cur = next;
        let mut pbuf = String::from("r");
        if let Err(ret_site) = find_by_hash(&cur, target_hash, sub, &mut pbuf, budget) {
            return Some(LambdaICert {
                pre,
                site,
                kind: LambdaIKind::SubRec {
                    loop_steps,
                    ret_site,
                },
            });
        }
    }
    None
}

/// Search for a Lean-verifiable lambda-I non-erasing divergence certificate (`R`, `W`, `C`, `T`)
/// on a closed preorder `Node` slice.
///
/// Rejects non-lambda-I terms in `< 1 us`. Hard-capped at `< 2 ms` (`deep = false`) /
/// `< 15 ms` (`deep = true`) on stubborn terms.
pub fn find_lambda_i_nodes(tree: &[Node], deep: bool) -> Option<LambdaICert> {
    if !is_lambda_i_nodes(tree) {
        return None;
    }
    let root = nodes_to_scheme_term(tree)?;
    let (sat_outer_steps, sat_right_steps, max_size, max_closed, sub_steps, mut budget) = if deep {
        (40, 75, MAX_TERM_SIZE_DEEP, 36, 30, WORK_BUDGET_DEEP)
    } else {
        (30, 55, MAX_TERM_SIZE_FAST, 16, 25, WORK_BUDGET_FAST)
    };
    let mut st = TraceState {
        checked_comp_f: HashSet::new(),
        action_cache: HashMap::new(),
        closed_subs: Vec::new(),
        seen_closed: HashSet::new(),
        max_closed,
    };

    for (step_fn, steps, frac_num, frac_den) in [
        (
            next_sat_outer as fn(&SchemeTerm, &mut usize) -> Option<String>,
            sat_outer_steps,
            1,
            4,
        ),
        (
            next_sat_right as fn(&SchemeTerm, &mut usize) -> Option<String>,
            sat_right_steps,
            3,
            4,
        ),
    ] {
        let alloc = (budget * frac_num) / frac_den;
        let mut b = alloc;
        if let Some(c) = run_trace(&root, step_fn, steps, max_size, &mut st, &mut b) {
            return Some(c);
        }
        budget = budget.saturating_sub(alloc - b);
    }

    for (pre, site, sub) in st.closed_subs {
        if budget == 0 {
            break;
        }
        let mut sub_budget = budget.min(if deep { 10_000 } else { 4_000 });
        let before = sub_budget;
        if let Some(c) = try_focused_subrec(pre, site, &sub, sub_steps, &mut sub_budget) {
            return Some(c);
        }
        budget = budget.saturating_sub(before - sub_budget);
    }
    None
}
