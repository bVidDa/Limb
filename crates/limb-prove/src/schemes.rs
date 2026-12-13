//! Native parametric divergence scheme prover (`H` and `R`).
//!
//! Discovers closed-head parametric families `P[w]` whose symbolic contraction
//! returns to `P[b]` along the left spine (`H`, head descent) or strictly inside
//! a mandatory rigid position (`R`, structural recurrence). Every emitted
//! [`SchemeCert`] formats into the exact 10-field ASCII line independently
//! verified by `lean/Theory/Schemes.lean`.

use limb_codec::{lid, APP};
use std::collections::HashSet;
use std::sync::Arc;

const MAX_BINDER_RUN: u64 = 128;
const MAX_TERM_DEPTH: usize = 180;

/// Parametric divergence scheme mode verified by `Limb.Theory.Schemes`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SchemeMode {
    /// Head-step descent (`H`): `P ->_head u ->* P[b] A_1 ... A_m`.
    H,
    /// Structural recurrence (`R`): `P ->* C[P[b]]` at a strictly deeper required position.
    R,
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
}

impl SchemeCert {
    /// Format into the canonical 10-field ASCII wire line for `lean/Theory/Schemes.lean`:
    /// `<H|R> <lid> <pre|-> <required> <spine> <pattern> <initial> <steps> <ret> <next>`.
    pub fn format_lean(&self) -> String {
        let tag = if self.mode == SchemeMode::H { "H" } else { "R" };
        let pre = if self.prefix.is_empty() {
            "-".into()
        } else {
            self.prefix.join(",")
        };
        let steps = if self.steps.is_empty() {
            "-".into()
        } else {
            self.steps.join(",")
        };
        format!(
            "{tag} {} {pre} {} {} {} {} {steps} {} {}",
            self.lid, self.required, self.spine, self.pattern, self.initial, self.ret, self.next
        )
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

    fn subst(&self, arg: &Self, d: usize) -> Self {
        match self {
            Var(i) if *i == d => arg.lift(d, 0),
            Var(i) if *i > d => Var(i - 1),
            Var(_) => self.clone(),
            Lam(b) => lam(b.subst(arg, d + 1)),
            App(f, a) => app(f.subst(arg, d), a.subst(arg, d)),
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

/// Decode a closed natural-rank LID into a [`SchemeTerm`], rejecting binder runs > 128.
pub(crate) fn decode_term(lid_rank: u64) -> Option<SchemeTerm> {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree)?;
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
            let mut cur = t;
            let mut args_rev = Vec::new();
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
    let mut cur = t;
    let mut depth = 0usize;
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
                let Var(idx) = h else { return None };
                if *idx >= depth {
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
    let mut pending = Vec::new();
    match t {
        Var(_) => return pending,
        Lam(b) => pending.push(b.as_ref().clone()),
        App(f, a) => pending.extend([f.as_ref().clone(), a.as_ref().clone()]),
    }
    let mut seen = HashSet::new();
    let mut out = Vec::new();
    while let Some(w) = pending.pop() {
        if !matches!(w, Var(_)) && seen.insert(w.clone()) {
            if w.in_scope(0) {
                out.push(w.clone());
            }
            if let Lam(b) = &w {
                pending.push(b.as_ref().clone());
            } else if let App(f, a) = &w {
                pending.extend([f.as_ref().clone(), a.as_ref().clone()]);
            }
        }
    }
    out
}

type DiffPair = Option<(SchemeTerm, SchemeTerm)>;

fn difference(x: &SchemeTerm, y: &SchemeTerm, d: usize) -> Result<(SchemeTerm, DiffPair), ()> {
    if x == y {
        return Ok((x.clone(), None));
    }
    match (x, y) {
        (Lam(a), Lam(b)) => {
            let (p, diff) = difference(a, b, d + 1)?;
            return Ok((lam(p), diff));
        }
        (App(a0, a1), App(b0, b1)) => {
            let (p0, c0) = difference(a0, b0, d)?;
            let (p1, c1) = difference(a1, b1, d)?;
            if !matches!((&c0, &c1), (Some(d0), Some(d1)) if d0 != d1) {
                return Ok((app(p0, p1), c0.or(c1)));
            }
        }
        _ => {}
    }
    Ok((Var(d), Some((x.lower(d, 0)?, y.lower(d, 0)?))))
}

fn extract(pat: &SchemeTerm, tgt: &SchemeTerm, d: usize) -> Result<Option<SchemeTerm>, ()> {
    match (pat, tgt) {
        (Var(p), _) if *p == d => Ok(Some(tgt.lower(d, 0)?)),
        (Lam(pb), Lam(tb)) => extract(pb, tb, d + 1),
        (App(pf, pa), App(tf, ta)) => match extract(pf, tf, d)? {
            Some(b) => Ok(Some(b)),
            None => extract(pa, ta, d),
        },
        _ => Ok(None),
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

    let check = |pat: SchemeTerm, init: SchemeTerm, sz: &str, rt: &str, chg: bool| {
        let focus_path = format!("{p}{sz}");
        let mut locals = Vec::with_capacity(steps.len());
        for r in steps {
            locals.push(format!("r{}", r.strip_prefix(&focus_path)?));
        }
        let mut u = pat.clone();
        for route in &locals {
            u = contract(&u, route)?;
        }
        let ret = format!("r{rt}");
        let (v, depth) = project(&u, &ret, mode)?;
        let next = if chg {
            extract(&pat, &v, 0).ok()??
        } else {
            Var(depth)
        };
        if !allow_fixed && (matches!(next, Var(_)) || !next.uses(depth)) {
            return None;
        }
        (pat.subst(&next, 0) == v).then(|| SchemeCert {
            mode,
            lid,
            prefix: prefix.to_vec(),
            required: p.clone(),
            spine: format!("r{sz}"),
            pattern: pat.format_prefix(),
            initial: init.format_prefix(),
            steps: locals,
            ret,
            next: next.format_prefix(),
        })
    };

    let mut diff: Option<(&SchemeTerm, &SchemeTerm)> = None;
    let mut pat = f.clone();
    for (i, (x, y)) in a.iter().zip(b.iter()).enumerate() {
        let prev = pat.clone();
        if x != y {
            if *diff.get_or_insert((x, y)) != (x, y) {
                break;
            }
            pat = app(pat, Var(0));
        } else if x.in_scope(0) {
            pat = app(pat, x.clone());
        } else {
            break;
        }
        if i + 1 < min_args {
            continue;
        }
        let sz = "0".repeat(a.len() - 1 - i);
        let rt = format!("{q_rel}{}", "0".repeat(b.len() - 1 - i));
        if let Some((w, nuevo)) = diff {
            if allow_fixed || (!matches!(nuevo, Var(_)) && nuevo.size() > w.size()) {
                if let Some(c) = check(pat.clone(), w.clone(), &sz, &rt, true) {
                    return Some(c);
                }
                if let Ok((common, Some((u, v)))) = difference(w, nuevo, 0) {
                    if !matches!(common, Var(_))
                        && (allow_fixed || v.size() > u.size())
                        && common.in_scope(1)
                        && common.subst(&u, 0) == *w
                    {
                        return check(pat.subst(&common, 0), u, &sz, &rt, true);
                    }
                }
            }
            break;
        }
        if allow_fixed {
            if let Some(c) = check(app(prev, Var(0)), x.clone(), &sz, &rt, true) {
                return Some(c);
            }
            for c in closed_subterms(&pat) {
                if let Some(cert) = check(pat.replace_closed(&c, 0), c, &sz, &rt, false) {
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

pub(crate) fn find_scheme_from_term(
    lid_rank: u64,
    mut term: SchemeTerm,
    max_steps: usize,
    max_nodes: usize,
    allow_fixed: bool,
) -> Option<SchemeCert> {
    let mut history: Vec<FocusSite> = Vec::new();
    let mut routes: Vec<String> = Vec::new();
    let mut path_buf = String::from("r");

    for k in 0..=max_steps {
        if !term.fits_budget(max_nodes) {
            break;
        }
        path_buf.clear();
        path_buf.push('r');
        let cur = focus(&term, &mut path_buf)?;
        for i in (0..k).rev() {
            if history[i].1 == cur.1 {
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
                if cur.0.starts_with(history[i].0.as_str()) && history[i].2 == cur.2 {
                    return None;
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

/// Search for a parametric divergence scheme for closed natural rank `lid`.
/// When `allow_fixed` is `false`, requires the returned argument to strictly contain
/// the previous parameter under constructors.
pub fn find_scheme_with_opts(
    lid: u64,
    max_steps: usize,
    max_nodes: usize,
    allow_fixed: bool,
) -> Option<SchemeCert> {
    find_scheme_from_term(lid, decode_term(lid)?, max_steps, max_nodes, allow_fixed)
}
