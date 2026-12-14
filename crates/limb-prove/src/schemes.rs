//! Native parametric divergence scheme prover (`H` and `R`).
//!
//! Discovers closed-head parametric families `P[w_0, ..., w_{m-1}]` (`1 <= m <= 4` holes,
//! `k <= 8` phases) whose symbolic contraction returns to `P[b_0, ..., b_{m-1}]` along the
//! left spine (`H`, head descent) or strictly inside a mandatory rigid position (`R`,
//! structural recurrence). Every emitted [`SchemeCert`] formats into the exact ASCII wire
//! line independently verified by `lean/Theory/Schemes.lean`.

use limb_codec::{lid, Node, APP};
use std::collections::HashSet;
use std::sync::Arc;

const MAX_BINDER_RUN: u64 = 256;
const MAX_TERM_DEPTH: usize = 180;
const MAX_HOLES: usize = 4;
const MAX_PHASES: usize = 8;
const MULTIPHASE_BUDGET: usize = 256;

/// Parametric divergence scheme mode verified by `Limb.Theory.Schemes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SchemeMode {
    /// Head-step descent (`H`): `P ->_head u ->* P[b] A_1 ... A_m`.
    H,
    /// Structural recurrence (`R`): `P ->* C[P[b]]` at a strictly deeper required position.
    R,
}

/// Additional phase in a multi-phase parametric divergence cycle (`lean/Theory/Schemes.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemePhase {
    pub pattern: String,
    pub steps: Vec<String>,
    pub ret: String,
    pub next: String,
}

/// Parametric divergence certificate checkable by `Limb.Theory.Schemes.checkLine`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SchemeCert {
    pub mode: SchemeMode,
    pub lid: u64,
    pub prefix: Vec<String>,
    pub required: String,
    pub spine: String,
    pub pattern: String,
    pub initial: String,
    pub steps: Vec<String>,
    pub ret: String,
    pub next: String,
    pub rest: Vec<SchemePhase>,
}

fn join_or_dash(xs: &[String]) -> String {
    if xs.is_empty() {
        "-".into()
    } else {
        xs.join(",")
    }
}

impl SchemeCert {
    /// Format into the canonical ASCII wire line for `lean/Theory/Schemes.lean`:
    /// `<H|R> <lid> <pre|-> <required> <spine> <pattern> <initial> <steps> <ret> <next> [pat steps ret next ...]`.
    pub fn format_lean(&self) -> String {
        let tag = if self.mode == SchemeMode::H { "H" } else { "R" };
        let mut out = format!(
            "{tag} {} {} {} {} {} {} {} {} {}",
            self.lid,
            join_or_dash(&self.prefix),
            self.required,
            self.spine,
            self.pattern,
            self.initial,
            join_or_dash(&self.steps),
            self.ret,
            self.next
        );
        for ph in &self.rest {
            out.push_str(&format!(
                " {} {} {} {}",
                ph.pattern,
                join_or_dash(&ph.steps),
                ph.ret,
                ph.next
            ));
        }
        out
    }
}

/// Format a slice of parametric scheme certificates into a newline-terminated Lean batch.
pub fn format_scheme_batch(certs: &[SchemeCert]) -> String {
    certs
        .iter()
        .map(|c| format!("{}\n", c.format_lean()))
        .collect()
}

/// Immutable, structurally shared De Bruijn term (`Var`, unary `Lam`, `App`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SchemeTerm {
    Var(usize),
    Lam(Arc<SchemeTerm>),
    App(Arc<SchemeTerm>, Arc<SchemeTerm>),
}

use SchemeTerm::{App, Lam, Var};

fn lam(b: SchemeTerm) -> SchemeTerm {
    Lam(Arc::new(b))
}
fn app(f: SchemeTerm, a: SchemeTerm) -> SchemeTerm {
    App(Arc::new(f), Arc::new(a))
}

impl SchemeTerm {
    pub(crate) fn fits_budget(&self, mut limit: usize) -> bool {
        let mut stack = vec![(self, 0usize)];
        while let Some((u, d)) = stack.pop() {
            if d > MAX_TERM_DEPTH || limit == 0 {
                return false;
            }
            limit -= 1;
            match u {
                Var(_) => {}
                Lam(b) => stack.push((b, d + 1)),
                App(f, a) => stack.extend([(f.as_ref(), d + 1), (a.as_ref(), d + 1)]),
            }
        }
        true
    }

    fn in_scope(&self, d: usize) -> bool {
        match self {
            Var(i) => *i < d,
            Lam(b) => b.in_scope(d + 1),
            App(f, a) => f.in_scope(d) && a.in_scope(d),
        }
    }

    fn size(&self) -> usize {
        match self {
            Var(_) => 1,
            Lam(b) => 1 + b.size(),
            App(f, a) => 1 + f.size() + a.size(),
        }
    }

    fn uses(&self, i: usize) -> bool {
        match self {
            Var(v) => *v == i,
            Lam(b) => b.uses(i + 1),
            App(f, a) => f.uses(i) || a.uses(i),
        }
    }

    fn lift(&self, shift: usize, cut: usize) -> Self {
        if shift == 0 {
            return self.clone();
        }
        match self {
            Var(i) => Var(if *i >= cut { i + shift } else { *i }),
            Lam(b) => lam(b.lift(shift, cut + 1)),
            App(f, a) => app(f.lift(shift, cut), a.lift(shift, cut)),
        }
    }

    pub(crate) fn subst(&self, arg: &Self, d: usize) -> Self {
        match self {
            Var(i) if *i == d => arg.lift(d, 0),
            Var(i) if *i > d => Var(i - 1),
            Var(_) => self.clone(),
            Lam(b) => lam(b.subst(arg, d + 1)),
            App(f, a) => app(f.subst(arg, d), a.subst(arg, d)),
        }
    }

    /// Simultaneous `m`-hole substitution matching Lean `Schemes.plug (envOf args)`.
    pub(crate) fn plug(&self, args: &[Self], d: usize) -> Self {
        match self {
            Var(i) if *i >= d && *i < d + args.len() => args[*i - d].lift(d, 0),
            Var(_) => self.clone(),
            Lam(b) => lam(b.plug(args, d + 1)),
            App(f, a) => app(f.plug(args, d), a.plug(args, d)),
        }
    }

    fn lower(&self, shift: usize, cut: usize) -> Result<Self, ()> {
        if shift == 0 {
            return Ok(self.clone());
        }
        match self {
            Var(i) if *i < cut => Ok(self.clone()),
            Var(i) if *i < cut + shift => Err(()),
            Var(i) => Ok(Var(i - shift)),
            Lam(b) => Ok(lam(b.lower(shift, cut + 1)?)),
            App(f, a) => Ok(app(f.lower(shift, cut)?, a.lower(shift, cut)?)),
        }
    }

    fn replace_closed(&self, target: &Self, d: usize) -> Self {
        if self == target {
            return Var(d);
        }
        match self {
            Var(_) => self.clone(),
            Lam(b) => lam(b.replace_closed(target, d + 1)),
            App(f, a) => app(f.replace_closed(target, d), a.replace_closed(target, d)),
        }
    }

    fn format_prefix(&self) -> String {
        match self {
            Var(i) => format!("v{i}"),
            Lam(b) => format!("l{}", b.format_prefix()),
            App(f, a) => format!("a{}{}", f.format_prefix(), a.format_prefix()),
        }
    }
}

fn fmt_terms(xs: &[SchemeTerm]) -> String {
    xs.iter()
        .map(SchemeTerm::format_prefix)
        .collect::<Vec<_>>()
        .join(",")
}

/// Convert a closed preorder `Node` slice into a [`SchemeTerm`], rejecting binder runs > 256.
pub(crate) fn nodes_to_scheme_term(tree: &[Node]) -> Option<SchemeTerm> {
    let mut frames: Vec<(u64, u64, Option<SchemeTerm>)> = Vec::new();
    let mut depth = 0u64;
    for (i, node) in tree.iter().enumerate() {
        if node.k > MAX_BINDER_RUN {
            return None;
        }
        depth = depth.checked_add(node.k)?;
        if node.v == APP {
            frames.push((depth, node.k, None));
            continue;
        }
        let idx = usize::try_from(depth.checked_sub(node.v)?.checked_sub(1)?).ok()?;
        let mut cur = Var(idx);
        let mut binders = node.k;
        loop {
            for _ in 0..binders {
                cur = lam(cur);
            }
            match frames.last_mut() {
                None => return (i + 1 == tree.len()).then_some(cur),
                Some((d, k, slot)) => match slot.take() {
                    None => {
                        *slot = Some(cur);
                        depth = *d;
                        break;
                    }
                    Some(f) => {
                        binders = *k;
                        frames.pop();
                        cur = app(f, cur);
                    }
                },
            }
        }
    }
    None
}

/// Decode a closed natural-rank LID into a [`SchemeTerm`], rejecting binder runs > 256.
pub(crate) fn decode_term(lid_rank: u64) -> Option<SchemeTerm> {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree)?;
    nodes_to_scheme_term(&tree)
}

/// Contract the unitary-lambda redex at path `r[01]*`.
pub(crate) fn contract(t: &SchemeTerm, path: &str) -> Option<SchemeTerm> {
    fn at(t: &SchemeTerm, bits: &[u8]) -> Option<SchemeTerm> {
        let Some((&bit, rest)) = bits.split_first() else {
            let App(f, a) = t else { return None };
            let Lam(body) = f.as_ref() else { return None };
            return Some(body.subst(a, 0));
        };
        match (bit, t) {
            (b'0', Lam(b)) => Some(lam(at(b, rest)?)),
            (b'0', App(f, a)) => Some(App(Arc::new(at(f, rest)?), Arc::clone(a))),
            (b'1', App(f, a)) => Some(App(Arc::clone(f), Arc::new(at(a, rest)?))),
            _ => None,
        }
    }
    at(t, path.as_bytes().strip_prefix(b"r")?)
}

type FocusSite = (String, SchemeTerm, Vec<SchemeTerm>);

/// Leftmost demanded head application, counting every unary lambda in the path.
fn focus(t: &SchemeTerm, path: &mut String) -> Option<FocusSite> {
    match t {
        Var(_) => None,
        Lam(b) => {
            path.push('0');
            let res = focus(b, path);
            path.pop();
            res
        }
        App(_, _) => {
            let (mut cur, mut args_rev) = (t, Vec::new());
            while let App(f, a) = cur {
                args_rev.push(a.as_ref().clone());
                cur = f;
            }
            if !matches!(cur, Var(_)) {
                args_rev.reverse();
                return Some((path.clone(), cur.clone(), args_rev));
            }
            let base = path.len();
            for j in (0..args_rev.len()).rev() {
                path.truncate(base);
                path.push_str(&"0".repeat(j));
                path.push('1');
                if let Some(found) = focus(&args_rev[j], path) {
                    path.truncate(base);
                    return Some(found);
                }
            }
            path.truncate(base);
            None
        }
    }
}

/// Strip mandatory constructors (`R`) or project along the left spine (`H`).
fn project(t: &SchemeTerm, route: &str, mode: SchemeMode) -> Option<(SchemeTerm, usize)> {
    let (mut cur, mut depth) = (t, 0usize);
    for &bit in route.as_bytes().strip_prefix(b"r")? {
        match (mode, cur, bit) {
            (SchemeMode::H, App(f, _), b'0') => cur = f,
            (SchemeMode::R, Lam(b), b'0') => {
                depth += 1;
                cur = b;
            }
            (SchemeMode::R, App(f, a), b'0' | b'1') => {
                let mut h = cur;
                while let App(hf, _) = h {
                    h = hf;
                }
                if !matches!(h, Var(idx) if *idx < depth) {
                    return None;
                }
                cur = if bit == b'0' { f } else { a };
            }
            _ => return None,
        }
    }
    Some((cur.clone(), depth))
}

fn closed_subterms(t: &SchemeTerm) -> Vec<SchemeTerm> {
    let mut pending = match t {
        Var(_) => return Vec::new(),
        Lam(b) => vec![b.as_ref().clone()],
        App(f, a) => vec![f.as_ref().clone(), a.as_ref().clone()],
    };
    let (mut seen, mut out) = (HashSet::new(), Vec::new());
    while let Some(w) = pending.pop() {
        if !matches!(w, Var(_)) && seen.insert(w.clone()) {
            if w.in_scope(0) {
                out.push(w.clone());
            }
            match &w {
                Lam(b) => pending.push(b.as_ref().clone()),
                App(f, a) => pending.extend([f.as_ref().clone(), a.as_ref().clone()]),
                Var(_) => {}
            }
        }
    }
    out
}

fn diff_multi(
    x: &SchemeTerm,
    y: &SchemeTerm,
    d: usize,
    diffs: &mut Vec<(SchemeTerm, SchemeTerm)>,
) -> Result<SchemeTerm, ()> {
    if x == y {
        return Ok(x.clone());
    }
    match (x, y) {
        (Lam(a), Lam(b)) => return Ok(lam(diff_multi(a, b, d + 1, diffs)?)),
        (App(a0, a1), App(b0, b1)) => {
            let mut copy = diffs.clone();
            if let Ok(p0) = diff_multi(a0, b0, d, &mut copy) {
                if let Ok(p1) = diff_multi(a1, b1, d, &mut copy) {
                    *diffs = copy;
                    return Ok(app(p0, p1));
                }
            }
        }
        _ => {}
    }
    let pair = (x.lower(d, 0)?, y.lower(d, 0)?);
    if let Some(h) = diffs.iter().position(|p| p == &pair) {
        return Ok(Var(d + h));
    }
    if diffs.len() >= MAX_HOLES {
        return Err(());
    }
    let h = diffs.len();
    diffs.push(pair);
    Ok(Var(d + h))
}

fn extract_multi(pat: &SchemeTerm, tgt: &SchemeTerm, m: usize) -> Option<Vec<SchemeTerm>> {
    fn go(
        pat: &SchemeTerm,
        tgt: &SchemeTerm,
        m: usize,
        d: usize,
        slots: &mut [Option<SchemeTerm>],
    ) -> Result<(), ()> {
        match (pat, tgt) {
            (Var(p), _) if *p >= d && *p < d + m => {
                let (val, h) = (tgt.lower(d, 0)?, *p - d);
                if slots[h].as_ref().is_some_and(|prev| prev != &val) {
                    return Err(());
                }
                slots[h] = Some(val);
                Ok(())
            }
            (Var(p), Var(q)) if p == q => Ok(()),
            (Lam(pb), Lam(tb)) => go(pb, tb, m, d + 1, slots),
            (App(pf, pa), App(tf, ta)) => {
                go(pf, tf, m, d, slots)?;
                go(pa, ta, m, d, slots)
            }
            _ => Err(()),
        }
    }
    let mut slots = vec![None; m];
    go(pat, tgt, m, 0, &mut slots).ok()?;
    slots.into_iter().collect()
}

fn valid_pattern(pat: &SchemeTerm, m: usize) -> bool {
    (1..=MAX_HOLES).contains(&m) && pat.in_scope(m) && (m > 1 || pat.uses(0))
}

fn valid_growth(next: &[SchemeTerm], depth: usize, allow_fixed: bool) -> bool {
    allow_fixed
        || next
            .iter()
            .enumerate()
            .any(|(h, t)| !matches!(t, Var(_)) && t.uses(depth + h))
}

fn is_head_step(t: &SchemeTerm, path: &str) -> bool {
    let Some(bits) = path.as_bytes().strip_prefix(b"r") else {
        return false;
    };
    let mut cur = t;
    for &bit in bits {
        let App(f, _) = cur else { return false };
        if bit != b'0' {
            return false;
        }
        cur = f;
    }
    matches!(cur, App(f, _) if matches!(f.as_ref(), Lam(_)))
}

fn left_spine_len(mut t: &SchemeTerm) -> usize {
    let mut n = 0;
    while let App(f, _) = t {
        n += 1;
        t = f;
    }
    n
}

fn contract_all(pat: &SchemeTerm, locals: &[String]) -> Option<SchemeTerm> {
    let mut u = pat.clone();
    for r in locals {
        u = contract(&u, r)?;
    }
    Some(u)
}

fn strip_locals(steps: &[String], focus_path: &str) -> Option<Vec<String>> {
    steps
        .iter()
        .map(|r| Some(format!("r{}", r.strip_prefix(focus_path)?)))
        .collect()
}

fn sub_diff_candidate(
    pat: &SchemeTerm,
    w: &SchemeTerm,
    nuevo: &SchemeTerm,
    allow_fixed: bool,
) -> Option<(SchemeTerm, Vec<SchemeTerm>)> {
    let mut sub_diffs = Vec::new();
    let common = diff_multi(w, nuevo, 0, &mut sub_diffs).ok()?;
    let sm = sub_diffs.len();
    let sub_init: Vec<SchemeTerm> = sub_diffs.iter().map(|(u, _)| u.clone()).collect();
    let ok = sm >= 1
        && !matches!(common, Var(_))
        && common.in_scope(sm)
        && common.plug(&sub_init, 0) == *w
        && (allow_fixed || sub_diffs.iter().any(|(u, v)| v.size() > u.size()));
    ok.then(|| (pat.subst(&common, 0), sub_init))
}

fn push_hole(
    pat: SchemeTerm,
    x: &SchemeTerm,
    y: &SchemeTerm,
    diffs: &mut Vec<(SchemeTerm, SchemeTerm)>,
) -> Option<SchemeTerm> {
    if x != y || !x.in_scope(0) {
        let h = if let Some(idx) = diffs.iter().position(|(dx, dy)| dx == x && dy == y) {
            idx
        } else if diffs.len() < MAX_HOLES {
            diffs.push((x.clone(), y.clone()));
            diffs.len() - 1
        } else {
            return None;
        };
        Some(app(pat, Var(h)))
    } else {
        Some(app(pat, x.clone()))
    }
}

fn step_locals_and_contract(
    mode: SchemeMode,
    pat: &SchemeTerm,
    steps: &[String],
    focus_path: &str,
) -> Option<(Vec<String>, SchemeTerm)> {
    let locals = strip_locals(steps, focus_path)?;
    if mode == SchemeMode::H && (locals.is_empty() || !is_head_step(pat, &locals[0])) {
        return None;
    }
    let u = contract_all(pat, &locals)?;
    Some((locals, u))
}

fn make_cert(
    mode: SchemeMode,
    lid: u64,
    ctx: (&[String], &str, &str),
    init: &[SchemeTerm],
    first: RawPhase,
    rest: Vec<SchemePhase>,
) -> SchemeCert {
    let ((prefix, required, sz), (p0, steps, ret, next)) = (ctx, first);
    SchemeCert {
        mode,
        lid,
        prefix: prefix.to_vec(),
        required: required.to_owned(),
        spine: format!("r{sz}"),
        pattern: p0.format_prefix(),
        initial: fmt_terms(init),
        steps,
        ret,
        next: fmt_terms(&next),
        rest,
    }
}

fn symbolic(
    lid: u64,
    prefix: &[String],
    (p, f, a): &FocusSite,
    (q, g, b): &FocusSite,
    steps: &[String],
    allow_fixed: bool,
) -> Option<SchemeCert> {
    let q_rel = q.strip_prefix(p.as_str())?;
    let mode = if q_rel.is_empty() {
        SchemeMode::H
    } else {
        SchemeMode::R
    };
    if f != g
        || (mode == SchemeMode::R && a.len() != b.len())
        || !steps.iter().all(|r| r.starts_with(p.as_str()))
    {
        return None;
    }
    let min_args = if mode == SchemeMode::H {
        a.len()
            .saturating_sub(steps.iter().map(|r| r.len() - p.len()).min()?)
            .max(1)
    } else {
        a.len()
    };
    if min_args > b.len() || !f.in_scope(0) {
        return None;
    }

    let check = |pat: SchemeTerm, init: Vec<SchemeTerm>, sz: &str, rt: &str, chg: bool| {
        let m = init.len();
        if !valid_pattern(&pat, m) {
            return None;
        }
        let (locals, u) = step_locals_and_contract(mode, &pat, steps, &format!("{p}{sz}"))?;
        let ret = format!("r{rt}");
        let (v, depth) = project(&u, &ret, mode)?;
        let next = if chg {
            extract_multi(&pat, &v, m)?
        } else {
            (0..m).map(|h| Var(depth + h)).collect()
        };
        if !next.iter().all(|t| t.in_scope(depth + m)) || !valid_growth(&next, depth, allow_fixed) {
            return None;
        }
        (pat.plug(&next, 0) == v).then(|| {
            make_cert(
                mode,
                lid,
                (prefix, p, sz),
                &init,
                (pat, locals, ret, next),
                Vec::new(),
            )
        })
    };

    let (mut diffs, mut pat) = (Vec::new(), f.clone());
    for (i, (x, y)) in a.iter().zip(b.iter()).enumerate() {
        let prev = pat.clone();
        let Some(next_pat) = push_hole(pat, x, y, &mut diffs) else {
            break;
        };
        pat = next_pat;
        if i + 1 < min_args {
            continue;
        }
        let sz = "0".repeat(a.len() - 1 - i);
        let rt = format!("{q_rel}{}", "0".repeat(b.len() - 1 - i));
        if !diffs.is_empty() {
            let grows = allow_fixed
                || diffs
                    .iter()
                    .any(|(w, n)| !matches!(n, Var(_)) && n.size() > w.size());
            if grows {
                let init: Vec<SchemeTerm> = diffs.iter().map(|(w, _)| w.clone()).collect();
                if let Some(c) = check(pat.clone(), init, &sz, &rt, true) {
                    return Some(c);
                }
                if diffs.len() == 1 {
                    if let Some((sp, si)) =
                        sub_diff_candidate(&pat, &diffs[0].0, &diffs[0].1, allow_fixed)
                    {
                        if let Some(c) = check(sp, si, &sz, &rt, true) {
                            return Some(c);
                        }
                    }
                }
            }
            continue;
        }
        if allow_fixed {
            if let Some(c) = check(app(prev, Var(0)), vec![x.clone()], &sz, &rt, true) {
                return Some(c);
            }
            for c in closed_subterms(&pat) {
                if let Some(cert) = check(pat.replace_closed(&c, 0), vec![c], &sz, &rt, false) {
                    return Some(cert);
                }
            }
            if i + 1 > min_args {
                break;
            }
        }
    }
    None
}

type RawPhase = (SchemeTerm, Vec<String>, String, Vec<SchemeTerm>);

struct DfsCtx<'a> {
    mode: SchemeMode,
    history: &'a [FocusSite],
    routes: &'a [String],
    q: &'a str,
    pat0: &'a SchemeTerm,
    m0: usize,
    allow_fixed: bool,
    budget: usize,
}

fn ret_candidates(mode: SchemeMode, u: &SchemeTerm, target: &str, cur_focus: &str) -> Vec<String> {
    match mode {
        SchemeMode::H => (0..=left_spine_len(u))
            .map(|d| format!("r{}", "0".repeat(d)))
            .collect(),
        SchemeMode::R => target
            .strip_prefix(cur_focus)
            .filter(|rel| !rel.is_empty())
            .map(|rel| vec![format!("r{rel}")])
            .unwrap_or_default(),
    }
}

fn multiphase_dfs(
    ctx: &mut DfsCtx<'_>,
    start_idx: usize,
    cur_pat: &SchemeTerm,
    cur_m: usize,
    cur_focus: &str,
    depth: usize,
    out: &mut Vec<RawPhase>,
) -> bool {
    if ctx.budget == 0 || depth >= MAX_PHASES {
        return false;
    }
    ctx.budget -= 1;

    // 1. Try closing the cycle directly from `start_idx` back to `pat0` (depth >= 1).
    if depth >= 1 {
        if let Some((locals, u)) =
            step_locals_and_contract(ctx.mode, cur_pat, &ctx.routes[start_idx..], cur_focus)
        {
            for ret in ret_candidates(ctx.mode, &u, ctx.q, cur_focus) {
                let Some((v, pd)) = project(&u, &ret, ctx.mode) else {
                    continue;
                };
                let Some(next_args) = extract_multi(ctx.pat0, &v, ctx.m0) else {
                    continue;
                };
                if next_args.iter().all(|a| a.in_scope(pd + cur_m))
                    && ctx.pat0.plug(&next_args, 0) == v
                    && valid_growth(&next_args, pd, ctx.allow_fixed)
                {
                    out.push((cur_pat.clone(), locals, ret, next_args));
                    return true;
                }
            }
        }
    }

    if depth + 1 >= MAX_PHASES || ctx.budget == 0 {
        return false;
    }

    // 2. Try splitting at intermediate step `mid` (`start_idx < mid < history.len()`).
    for mid in (start_idx + 1)..ctx.history.len() {
        if ctx.budget == 0 {
            return false;
        }
        let mid_p = ctx.history[mid].0.as_str();
        if ctx.mode == SchemeMode::R
            && (mid_p.len() <= cur_focus.len()
                || !mid_p.starts_with(cur_focus)
                || !ctx.q.starts_with(mid_p))
        {
            continue;
        }
        let Some((locals, u)) =
            step_locals_and_contract(ctx.mode, cur_pat, &ctx.routes[start_idx..mid], cur_focus)
        else {
            continue;
        };
        for ret in ret_candidates(ctx.mode, &u, mid_p, cur_focus) {
            if ctx.budget == 0 {
                return false;
            }
            let Some((v, pd)) = project(&u, &ret, ctx.mode) else {
                continue;
            };
            let next_pat = if pd == 0 {
                v.clone()
            } else if let Ok(lowered) = v.lower(pd, 0) {
                lowered
            } else {
                continue;
            };
            let next_args: Vec<SchemeTerm> = (0..cur_m).map(|h| Var(pd + h)).collect();
            if !valid_pattern(&next_pat, cur_m)
                || !next_args.iter().all(|a| a.in_scope(pd + cur_m))
                || next_pat.plug(&next_args, 0) != v
            {
                continue;
            }
            let next_focus = match ctx.mode {
                SchemeMode::H => format!("{cur_focus}{}", &ret[1..]),
                SchemeMode::R => mid_p.to_owned(),
            };
            out.push((cur_pat.clone(), locals.clone(), ret, next_args));
            if multiphase_dfs(ctx, mid, &next_pat, cur_m, &next_focus, depth + 1, out) {
                return true;
            }
            out.pop();
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn symbolic_multiphase(
    lid: u64,
    prefix: &[String],
    history: &[FocusSite],
    i: usize,
    cur: &FocusSite,
    routes: &[String],
    allow_fixed: bool,
) -> Option<SchemeCert> {
    let ((p, f, a), (q, g, b)) = (&history[i], cur);
    let q_rel = q.strip_prefix(p.as_str())?;
    let mode = if q_rel.is_empty() {
        SchemeMode::H
    } else {
        SchemeMode::R
    };
    if f != g
        || !f.in_scope(0)
        || (mode == SchemeMode::R && a.len() != b.len())
        || routes[i..].len() < 2
        || !routes[i..].iter().all(|r| r.starts_with(p.as_str()))
    {
        return None;
    }

    let (mut candidates, mut diffs, mut pat) = (Vec::new(), Vec::new(), f.clone());
    for (idx, (x, y)) in a.iter().zip(b.iter()).enumerate() {
        let prev = pat.clone();
        let Some(next_pat) = push_hole(pat, x, y, &mut diffs) else {
            break;
        };
        pat = next_pat;
        let sz = "0".repeat(a.len() - 1 - idx);
        if !diffs.is_empty() {
            if valid_pattern(&pat, diffs.len()) {
                let init: Vec<SchemeTerm> = diffs.iter().map(|(w, _)| w.clone()).collect();
                candidates.push((pat.clone(), init, sz.clone()));
                if diffs.len() == 1 {
                    if let Some((sp, si)) = sub_diff_candidate(&pat, &diffs[0].0, &diffs[0].1, true)
                    {
                        if valid_pattern(&sp, si.len()) {
                            candidates.push((sp, si, sz));
                        }
                    }
                }
            }
        } else if allow_fixed {
            let p1 = app(prev, Var(0));
            if valid_pattern(&p1, 1) {
                candidates.push((p1, vec![x.clone()], sz));
            }
        }
    }

    for (pat0, init0, sz0) in candidates {
        let m0 = init0.len();
        let f0 = format!("{p}{sz0}");
        let mut ctx = DfsCtx {
            mode,
            history,
            routes,
            q,
            pat0: &pat0,
            m0,
            allow_fixed,
            budget: MULTIPHASE_BUDGET,
        };
        let mut phases = Vec::with_capacity(MAX_PHASES);
        if multiphase_dfs(&mut ctx, i, &pat0, m0, &f0, 0, &mut phases) && phases.len() >= 2 {
            let mut it = phases.into_iter();
            let first = it.next()?;
            let rest = it
                .map(|(pp, ss, rr, nn)| SchemePhase {
                    pattern: pp.format_prefix(),
                    steps: ss,
                    ret: rr,
                    next: fmt_terms(&nn),
                })
                .collect();
            return Some(make_cert(mode, lid, (prefix, p, &sz0), &init0, first, rest));
        }
    }
    None
}

pub(crate) fn find_scheme_from_term_opts(
    lid_rank: u64,
    mut term: SchemeTerm,
    max_steps: usize,
    max_nodes: usize,
    allow_fixed: bool,
    multiphase: bool,
) -> Option<SchemeCert> {
    let (mut history, mut routes, mut pbuf) =
        (Vec::<FocusSite>::new(), Vec::new(), String::from("r"));
    for k in 0..=max_steps {
        if !term.fits_budget(max_nodes) {
            break;
        }
        pbuf.clear();
        pbuf.push('r');
        let cur = focus(&term, &mut pbuf)?;
        for i in (0..k).rev().filter(|&i| history[i].1 == cur.1) {
            if let Some(c) = symbolic(
                lid_rank,
                &routes[..i],
                &history[i],
                &cur,
                &routes[i..],
                allow_fixed,
            ) {
                return Some(c);
            }
            if multiphase {
                if let Some(c) = symbolic_multiphase(
                    lid_rank,
                    &routes[..i],
                    &history,
                    i,
                    &cur,
                    &routes,
                    allow_fixed,
                ) {
                    return Some(c);
                }
            }
        }
        if k == max_steps {
            break;
        }
        let step = format!("{}{}", cur.0, "0".repeat(cur.2.len().saturating_sub(1)));
        history.push(cur);
        term = contract(&term, &step)?;
        routes.push(step);
    }
    None
}

/// Search for a parametric divergence scheme (`H` or `R`) for closed natural rank `lid`,
/// allowing both growing and fixed-parameter schemes.
pub fn find_scheme(lid: u64, max_steps: usize, max_nodes: usize) -> Option<SchemeCert> {
    find_scheme_with_opts(lid, max_steps, max_nodes, true)
}

/// Search for a single- or multi-phase parametric divergence scheme (`H` or `R`)
/// matching `lean/Theory/Schemes.lean`.
pub fn find_scheme_multiphase(lid: u64, max_steps: usize, max_nodes: usize) -> Option<SchemeCert> {
    find_scheme_from_term_opts(lid, decode_term(lid)?, max_steps, max_nodes, true, true)
}

/// Search for a parametric divergence scheme for closed natural rank `lid`.
/// When `allow_fixed` is `false`, requires strict parameter growth under constructors.
pub fn find_scheme_with_opts(
    lid: u64,
    max_steps: usize,
    max_nodes: usize,
    allow_fixed: bool,
) -> Option<SchemeCert> {
    let term = decode_term(lid)?;
    find_scheme_from_term_opts(lid, term, max_steps, max_nodes, allow_fixed, false)
}

/// Search for a parametric divergence scheme (`H` or `R`) directly on a closed preorder `Node`
/// slice without LID encoding (stamping `lid: 0`; enables multi-phase cycles when `deep` is true).
pub fn find_scheme_nodes(
    tree: &[Node],
    limit: usize,
    cap: usize,
    deep: bool,
) -> Option<SchemeCert> {
    find_scheme_from_term_opts(0, nodes_to_scheme_term(tree)?, limit, cap, true, deep)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_two_hole_swap_head_and_recurrence_schemes() {
        let cert_h = find_scheme(345_419_854_223_927, 16, 512).expect("2-hole swap H scheme");
        assert_eq!(cert_h.mode, SchemeMode::H);
        assert_eq!(
            cert_h.format_lean(),
            "H 345419854223927 - r r aaalllaaav2v2v0v1lllaaav2v2v0v1v0v1 lv0,llv1 r00,r0,r r v1,v0"
        );

        let cert_r = find_scheme(110_343_699_673_458_935, 16, 512).expect("2-hole swap R scheme");
        assert_eq!(cert_r.mode, SchemeMode::R);
        assert_eq!(
            cert_r.format_lean(),
            "R 110343699673458935 - r r aaallllaaav3v3v1v2llllaaav3v3v1v2v0v1 lv0,llv1 r00,r0,r r0 v2,v1"
        );
    }
}
