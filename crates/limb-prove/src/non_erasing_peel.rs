//! Generalized Parametric Reachable-λI Subterm-Peel Synthesizer (`BLIP`).
//!
//! Pure Rust, zero floats, `wasm32-unknown-unknown` compatible.
//! Covers both `Mode P` (`ParityIter`) and `Mode N` (`NestPeel`) with zero hardcoded LIDs.
//! Emits the exact wire format verified by `lean/Theory/NonErasingPeel.lean`.

use limb_codec::{Node, APP};
use std::collections::{HashSet, VecDeque};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Tm {
    Var(usize),
    Lam(Box<Tm>),
    App(Box<Tm>, Box<Tm>),
}

impl Tm {
    fn from_nodes(tree: &[Node]) -> Option<Self> {
        fn go(tree: &[Node], idx: &mut usize, depth: u64) -> Option<Tm> {
            let n = *tree.get(*idx)?;
            *idx += 1;
            let d = depth.checked_add(n.k)?;
            let mut body = if n.v == APP {
                let f = go(tree, idx, d)?;
                if *idx != n.right {
                    return None;
                }
                Tm::App(Box::new(f), Box::new(go(tree, idx, d)?))
            } else {
                if n.v >= d {
                    return None;
                }
                Tm::Var((d - 1 - n.v) as usize)
            };
            for _ in 0..n.k {
                body = Tm::Lam(Box::new(body));
            }
            Some(body)
        }
        if tree.is_empty() {
            return None;
        }
        let mut idx = 0;
        let t = go(tree, &mut idx, 0)?;
        (idx == tree.len()).then_some(t)
    }
    fn to_blc(&self, out: &mut String) {
        match self {
            Tm::Var(i) => {
                for _ in 0..=*i {
                    out.push('1');
                }
                out.push('0');
            }
            Tm::Lam(b) => {
                out.push_str("00");
                b.to_blc(out);
            }
            Tm::App(f, a) => {
                out.push_str("01");
                f.to_blc(out);
                a.to_blc(out);
            }
        }
    }
    fn blc_string(&self) -> String {
        let mut s = String::new();
        self.to_blc(&mut s);
        s
    }
    fn size(&self) -> usize {
        match self {
            Tm::Lam(b) => 1 + b.size(),
            Tm::App(f, a) => 1 + f.size() + a.size(),
            Tm::Var(_) => 1,
        }
    }
    fn uses(&self, k: usize) -> usize {
        match self {
            Tm::Var(i) => usize::from(*i == k),
            Tm::Lam(b) => b.uses(k + 1),
            Tm::App(f, a) => f.uses(k) + a.uses(k),
        }
    }
    fn is_lambda_i(&self) -> bool {
        match self {
            Tm::Var(_) => true,
            Tm::Lam(b) => b.uses(0) > 0 && b.is_lambda_i(),
            Tm::App(f, a) => f.is_lambda_i() && a.is_lambda_i(),
        }
    }
    fn is_closed_at(&self, d: usize) -> bool {
        match self {
            Tm::Var(i) => *i < d,
            Tm::Lam(b) => b.is_closed_at(d + 1),
            Tm::App(f, a) => f.is_closed_at(d) && a.is_closed_at(d),
        }
    }
    fn lift(&self, cut: usize) -> Tm {
        match self {
            Tm::Var(i) => Tm::Var(if *i < cut { *i } else { *i + 1 }),
            Tm::Lam(b) => Tm::Lam(Box::new(b.lift(cut + 1))),
            Tm::App(f, a) => Tm::App(Box::new(f.lift(cut)), Box::new(a.lift(cut))),
        }
    }
    fn lift_n(&self, d: usize) -> Tm {
        (0..d).fold(self.clone(), |c, _| c.lift(0))
    }
    fn subst(&self, k: usize, u: &Tm) -> Tm {
        match self {
            Tm::Var(i) => {
                if *i < k {
                    Tm::Var(*i)
                } else if *i == k {
                    u.clone()
                } else {
                    Tm::Var(*i - 1)
                }
            }
            Tm::Lam(b) => Tm::Lam(Box::new(b.subst(k + 1, &u.lift(0)))),
            Tm::App(f, a) => Tm::App(Box::new(f.subst(k, u)), Box::new(a.subst(k, u))),
        }
    }
}

fn app(f: Tm, a: Tm) -> Tm {
    Tm::App(Box::new(f), Box::new(a))
}
fn lam(b: Tm) -> Tm {
    Tm::Lam(Box::new(b))
}
fn var(i: usize) -> Tm {
    Tm::Var(i)
}

fn beta_at(t: &Tm, path: &[bool]) -> Option<Tm> {
    match (path, t) {
        ([], Tm::App(f, a)) => {
            if let Tm::Lam(b) = f.as_ref() {
                Some(b.subst(0, a))
            } else {
                None
            }
        }
        ([false, r @ ..], Tm::Lam(b)) => beta_at(b, r).map(lam),
        ([false, r @ ..], Tm::App(f, a)) => beta_at(f, r).map(|f2| app(f2, (**a).clone())),
        ([true, r @ ..], Tm::App(f, a)) => beta_at(a, r).map(|a2| app((**f).clone(), a2)),
        _ => None,
    }
}
fn path_to_str(p: &[bool]) -> String {
    if p.is_empty() {
        "-".to_string()
    } else {
        p.iter().map(|&b| if b { '1' } else { '0' }).collect()
    }
}
fn fmt_paths(ps: &[String]) -> String {
    if ps.is_empty() {
        ".".to_string()
    } else {
        ps.join(",")
    }
}

fn first_redex(t: &Tm, pref: &mut Vec<bool>) -> Option<Vec<bool>> {
    match t {
        Tm::App(f, a) => {
            if matches!(f.as_ref(), Tm::Lam(_)) {
                return Some(pref.clone());
            }
            pref.push(false);
            if let Some(p) = first_redex(f, pref) {
                return Some(p);
            }
            pref.pop();
            pref.push(true);
            let r = first_redex(a, pref);
            pref.pop();
            r
        }
        Tm::Lam(b) => {
            pref.push(false);
            let r = first_redex(b, pref);
            pref.pop();
            r
        }
        Tm::Var(_) => None,
    }
}
fn collect_redexes(t: &Tm, pref: &mut Vec<bool>, out: &mut Vec<(Vec<bool>, usize)>) {
    match t {
        Tm::App(f, a) => {
            if matches!(f.as_ref(), Tm::Lam(_)) {
                out.push((pref.clone(), t.size()));
            }
            pref.push(false);
            collect_redexes(f, pref, out);
            pref.pop();
            pref.push(true);
            collect_redexes(a, pref, out);
            pref.pop();
        }
        Tm::Lam(b) => {
            pref.push(false);
            collect_redexes(b, pref, out);
            pref.pop();
        }
        Tm::Var(_) => {}
    }
}
fn pick_inner_spine_redex(t: &Tm, pref: &mut Vec<bool>) -> Option<Vec<bool>> {
    match t {
        Tm::App(f, a) => {
            if !matches!(f.as_ref(), Tm::Lam(_)) {
                pref.push(false);
                if let Some(p) = pick_inner_spine_redex(f, pref) {
                    return Some(p);
                }
                pref.pop();
            }
            if matches!(f.as_ref(), Tm::Lam(_)) && !matches!(a.as_ref(), Tm::Lam(_) | Tm::Var(_)) {
                pref.push(true);
                if let Some(p) = pick_inner_spine_redex(a, pref) {
                    return Some(p);
                }
                pref.pop();
            }
            if matches!(f.as_ref(), Tm::Lam(_)) {
                return Some(pref.clone());
            }
            pref.push(true);
            let r = pick_inner_spine_redex(a, pref);
            pref.pop();
            r
        }
        Tm::Lam(b) => {
            pref.push(false);
            let r = pick_inner_spine_redex(b, pref);
            pref.pop();
            r
        }
        Tm::Var(_) => None,
    }
}
fn k_count(t: &Tm) -> usize {
    match t {
        Tm::Var(_) => 0,
        Tm::Lam(b) => usize::from(b.uses(0) == 0) + k_count(b),
        Tm::App(f, a) => k_count(f) + k_count(a),
    }
}
fn is_parity_m(t: &Tm) -> bool {
    t.is_closed_at(0)
        && *t
            == lam(app(
                var(0),
                lam(lam(app(var(2), app(app(var(2), var(0)), var(1))))),
            ))
}
fn is_nest_m(t: &Tm) -> bool {
    t.is_closed_at(0)
        && *t
            == lam(app(
                var(0),
                app(
                    var(0),
                    lam(lam(lam(app(var(3), app(app(var(2), var(0)), var(1)))))),
                ),
            ))
}
fn collect_matching_m(t: &Tm, pred: fn(&Tm) -> bool, out: &mut Vec<Tm>) {
    if pred(t) && !out.contains(t) {
        out.push(t.clone());
    }
    match t {
        Tm::Lam(b) => collect_matching_m(b, pred, out),
        Tm::App(f, a) => {
            collect_matching_m(f, pred, out);
            collect_matching_m(a, pred, out);
        }
        Tm::Var(_) => {}
    }
}

fn find_lambda_i_prefix(t: &Tm, max_steps: usize) -> Option<(Tm, Vec<String>)> {
    if t.is_lambda_i() {
        return Some((t.clone(), Vec::new()));
    }
    for mode in 0..3 {
        let (mut cur, mut paths) = (t.clone(), Vec::new());
        for _ in 0..max_steps {
            let p = match mode {
                0 => {
                    let mut rp = Vec::new();
                    pick_inner_spine_redex(&cur, &mut rp)
                }
                1 => {
                    let mut rp = Vec::new();
                    first_redex(&cur, &mut rp)
                }
                _ => {
                    let (mut rdx, mut rp) = (Vec::new(), Vec::new());
                    collect_redexes(&cur, &mut rp, &mut rdx);
                    let cur_k = k_count(&cur);
                    rdx.into_iter()
                        .filter_map(|(p, sz)| {
                            let nxt = beta_at(&cur, &p)?;
                            if nxt.size() > 1024 {
                                return None;
                            }
                            let nk = k_count(&nxt);
                            let rank = if nk < cur_k {
                                0u8
                            } else if nk == cur_k {
                                1u8
                            } else {
                                2u8
                            };
                            Some(((rank, nk, sz), p))
                        })
                        .min_by_key(|(k, _)| *k)
                        .map(|(_, p)| p)
                }
            };
            let Some(p) = p else { break };
            let Some(nxt) = beta_at(&cur, &p) else { break };
            if nxt.size() > 1024 {
                break;
            }
            paths.push(path_to_str(&p));
            cur = nxt;
            if cur.is_lambda_i() {
                return Some((cur, paths));
            }
        }
    }
    None
}

// ============================================================================
// Mode P (`ParityIter`)
// ============================================================================

fn mk_ap(x: &Tm) -> Tm {
    let lx = x.lift_n(2);
    lam(lam(app(lx.clone(), app(app(lx, var(0)), var(1)))))
}
fn find_parity_subterm(
    t: &Tm,
    m: &Tm,
    fns: &[Tm],
    pref: &mut Vec<bool>,
) -> Option<(usize, usize, Vec<bool>)> {
    if let Tm::App(l, r) = t {
        if let Tm::App(lm, arg1) = l.as_ref() {
            if lm.as_ref() == m {
                if let (Some(a), Some(b)) = (
                    fns.iter().position(|f| f == arg1.as_ref()),
                    fns.iter().position(|f| f == r.as_ref()),
                ) {
                    if a >= 1 && b >= 1 {
                        return Some((a, b, pref.clone()));
                    }
                }
            }
        }
    }
    match t {
        Tm::Lam(b) => {
            pref.push(false);
            let r = find_parity_subterm(b, m, fns, pref);
            pref.pop();
            r
        }
        Tm::App(f, a) => {
            pref.push(false);
            if let Some(r) = find_parity_subterm(f, m, fns, pref) {
                pref.pop();
                return Some(r);
            }
            pref.pop();
            pref.push(true);
            let r = find_parity_subterm(a, m, fns, pref);
            pref.pop();
            r
        }
        Tm::Var(_) => None,
    }
}
fn find_parity_step(tm: &Tm, pref: &mut Vec<bool>) -> Option<Vec<bool>> {
    match tm {
        Tm::App(f, a) => {
            if matches!(a.as_ref(), Tm::App(_, _)) {
                pref.push(true);
                if let Some(p) = find_parity_step(a, pref) {
                    return Some(p);
                }
                pref.pop();
            }
            if matches!(f.as_ref(), Tm::App(_, _)) {
                pref.push(false);
                if let Some(p) = find_parity_step(f, pref) {
                    return Some(p);
                }
                pref.pop();
            }
            if let Tm::App(ff, _) = f.as_ref() {
                if matches!(ff.as_ref(), Tm::Lam(lb) if matches!(lb.as_ref(), Tm::Lam(_))) {
                    pref.push(false);
                    let r = pref.clone();
                    pref.pop();
                    return Some(r);
                }
            }
            if let Tm::Lam(lb) = f.as_ref() {
                if !matches!(lb.as_ref(), Tm::Lam(_)) {
                    return Some(pref.clone());
                }
            }
            None
        }
        Tm::Lam(b) => {
            pref.push(false);
            let r = find_parity_step(b, pref);
            pref.pop();
            r
        }
        Tm::Var(_) => None,
    }
}
fn synth_parity(t: &Tm, m: &Tm) -> Option<NonErasingPeelCert> {
    let (mid, pre_paths) = find_lambda_i_prefix(t, 24)?;
    let mut fns = vec![m.clone()];
    for _ in 0..6 {
        fns.push(mk_ap(fns.last()?));
    }
    let mut pref = Vec::new();
    if let Some((a0, b0, sub)) = find_parity_subterm(&mid, m, &fns, &mut pref) {
        return Some(NonErasingPeelCert::Parity {
            m_blc: m.blc_string(),
            a0,
            b0,
            pre_paths,
            mid_paths: Vec::new(),
            sub_path: path_to_str(&sub),
        });
    }
    let (mut cur, mut paths) = (mid, Vec::new());
    for _ in 0..40 {
        let mut rp = Vec::new();
        let p = find_parity_step(&cur, &mut rp).or_else(|| {
            let mut q = Vec::new();
            first_redex(&cur, &mut q)
        })?;
        let nxt = beta_at(&cur, &p)?;
        if nxt.size() > 16_000 {
            break;
        }
        paths.push(path_to_str(&p));
        cur = nxt;
        let mut sp = Vec::new();
        if let Some((a0, b0, sub)) = find_parity_subterm(&cur, m, &fns, &mut sp) {
            return Some(NonErasingPeelCert::Parity {
                m_blc: m.blc_string(),
                a0,
                b0,
                pre_paths,
                mid_paths: paths,
                sub_path: path_to_str(&sub),
            });
        }
    }
    None
}

// ============================================================================
// Mode N (`NestPeel`)
// ============================================================================

fn mk_an(x: &Tm) -> Tm {
    lam(lam(lam(app(x.lift_n(3), app(app(var(2), var(0)), var(1))))))
}
fn mk_a1n(x: &Tm, y: &Tm) -> Tm {
    lam(lam(app(x.lift_n(2), app(app(y.lift_n(2), var(0)), var(1)))))
}
fn mk_a2n(x: &Tm, y: &Tm, z: &Tm) -> Tm {
    lam(app(x.lift(0), app(app(y.lift(0), var(0)), z.lift(0))))
}

struct NestParts {
    f1: Tm,
    x0: Tm,
}

fn build_nest_parts(m: &Tm) -> NestParts {
    let f1 = mk_an(m);
    let f2 = mk_an(&f1);
    let f1_f2 = mk_a1n(m, &f2);
    let term_c = mk_a1n(m, &f1_f2);
    NestParts {
        x0: mk_a2n(m, &f1_f2, &mk_an(&term_c)),
        f1,
    }
}
fn match_nest_seed(t: &Tm, parts: &NestParts) -> Option<Tm> {
    let Tm::App(g, b) = t else { return None };
    let Tm::Lam(gb) = g.as_ref() else { return None };
    let Tm::App(gf, ga) = gb.as_ref() else {
        return None;
    };
    if gf.as_ref() != &parts.f1.lift(0) {
        return None;
    }
    let Tm::App(ga1, ga2) = ga.as_ref() else {
        return None;
    };
    let Tm::App(gax, gav) = ga1.as_ref() else {
        return None;
    };
    if gax.as_ref() != &parts.x0.lift(0) || gav.as_ref() != &var(0) || ga2.uses(0) != 0 {
        return None;
    }
    fn try_unlift(e: &Tm, cut: usize) -> Option<Tm> {
        match e {
            Tm::Var(i) if *i == cut => None,
            Tm::Var(i) => Some(var(if *i < cut { *i } else { *i - 1 })),
            Tm::Lam(b) => Some(lam(try_unlift(b, cut + 1)?)),
            Tm::App(f, a) => Some(app(try_unlift(f, cut)?, try_unlift(a, cut)?)),
        }
    }
    let r0 = try_unlift(ga2, 0)?;
    let g0 = mk_a2n(&parts.f1, &parts.x0, &r0);
    (g.as_ref() == &g0 && b.as_ref() == &mk_an(&g0)).then_some(r0)
}
fn find_nest_subterm(t: &Tm, parts: &NestParts, pref: &mut Vec<bool>) -> Option<(Tm, Vec<bool>)> {
    if let Some(r0) = match_nest_seed(t, parts) {
        return Some((r0, pref.clone()));
    }
    match t {
        Tm::Lam(b) => {
            pref.push(false);
            let r = find_nest_subterm(b, parts, pref);
            pref.pop();
            r
        }
        Tm::App(f, a) => {
            pref.push(false);
            if let Some(r) = find_nest_subterm(f, parts, pref) {
                pref.pop();
                return Some(r);
            }
            pref.pop();
            pref.push(true);
            let r = find_nest_subterm(a, parts, pref);
            pref.pop();
            r
        }
        Tm::Var(_) => None,
    }
}
fn synth_nest(t: &Tm, m: &Tm) -> Option<NonErasingPeelCert> {
    let (mid, pre_paths) = find_lambda_i_prefix(t, 24)?;
    let parts = build_nest_parts(m);
    let mut pref = Vec::new();
    if let Some((r0, sub)) = find_nest_subterm(&mid, &parts, &mut pref) {
        return Some(NonErasingPeelCert::Nest {
            m_blc: m.blc_string(),
            r0_blc: r0.blc_string(),
            pre_paths,
            mid_paths: Vec::new(),
            sub_path: path_to_str(&sub),
        });
    }
    let (mut cur, mut paths) = (mid.clone(), Vec::new());
    for _ in 0..32 {
        let mut rp = Vec::new();
        let Some(p) = pick_inner_spine_redex(&cur, &mut rp) else {
            break;
        };
        let Some(nxt) = beta_at(&cur, &p) else { break };
        if nxt.size() > 16_000 {
            break;
        }
        paths.push(path_to_str(&p));
        cur = nxt;
        let mut sp = Vec::new();
        if let Some((r0, sub)) = find_nest_subterm(&cur, &parts, &mut sp) {
            return Some(NonErasingPeelCert::Nest {
                m_blc: m.blc_string(),
                r0_blc: r0.blc_string(),
                pre_paths,
                mid_paths: paths,
                sub_path: path_to_str(&sub),
            });
        }
    }
    let (mut visited, mut queue, mut exp) = (
        HashSet::from([mid.clone()]),
        VecDeque::from([(mid, Vec::<String>::new())]),
        0usize,
    );
    while let Some((c, ps)) = queue.pop_front() {
        if ps.len() >= 20 || exp >= 250 {
            continue;
        }
        exp += 1;
        let (mut rdx, mut rp) = (Vec::new(), Vec::new());
        collect_redexes(&c, &mut rp, &mut rdx);
        rdx.sort_by_key(|(p, sz)| (*sz, p.len()));
        for (p, _) in rdx.into_iter().take(4) {
            let Some(nxt) = beta_at(&c, &p) else { continue };
            if nxt.size() > 16_000 || !visited.insert(nxt.clone()) {
                continue;
            }
            let mut np = ps.clone();
            np.push(path_to_str(&p));
            let mut sp = Vec::new();
            if let Some((r0, sub)) = find_nest_subterm(&nxt, &parts, &mut sp) {
                return Some(NonErasingPeelCert::Nest {
                    m_blc: m.blc_string(),
                    r0_blc: r0.blc_string(),
                    pre_paths,
                    mid_paths: np,
                    sub_path: path_to_str(&sub),
                });
            }
            queue.push_back((nxt, np));
        }
    }
    None
}

// ============================================================================
// Public API
// ============================================================================

/// Verified `BLIP` certificate (Mode `P` or Mode `N`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NonErasingPeelCert {
    Parity {
        m_blc: String,
        a0: usize,
        b0: usize,
        pre_paths: Vec<String>,
        mid_paths: Vec<String>,
        sub_path: String,
    },
    Nest {
        m_blc: String,
        r0_blc: String,
        pre_paths: Vec<String>,
        mid_paths: Vec<String>,
        sub_path: String,
    },
}

impl NonErasingPeelCert {
    /// Emit exact wire line consumed by `Limb.Theory.NonErasingPeel.verifyBlcNonErasingPeelLine`.
    pub fn format_blc(&self, bits: &str) -> String {
        match self {
            NonErasingPeelCert::Parity {
                m_blc,
                a0,
                b0,
                pre_paths,
                mid_paths,
                sub_path,
            } => format!(
                "BLIP P {bits} {m_blc} {a0} {b0} {} {} {sub_path}",
                fmt_paths(pre_paths),
                fmt_paths(mid_paths)
            ),
            NonErasingPeelCert::Nest {
                m_blc,
                r0_blc,
                pre_paths,
                mid_paths,
                sub_path,
            } => format!(
                "BLIP N {bits} {m_blc} {r0_blc} {} {} {sub_path}",
                fmt_paths(pre_paths),
                fmt_paths(mid_paths)
            ),
        }
    }
}

/// Synthesize a verified `BLIP` (`ParityIter` or `NestPeel`) certificate for `tree`.
pub fn find_non_erasing_peel_nodes(tree: &[Node]) -> Option<NonErasingPeelCert> {
    let t = Tm::from_nodes(tree)?;
    let mut pm = Vec::new();
    collect_matching_m(&t, is_parity_m, &mut pm);
    if let Some(c) = pm.iter().find_map(|m| synth_parity(&t, m)) {
        return Some(c);
    }
    let mut nm = Vec::new();
    collect_matching_m(&t, is_nest_m, &mut nm);
    nm.iter().find_map(|m| synth_nest(&t, m))
}
