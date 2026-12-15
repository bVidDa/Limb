//! Wave 3 Towers2 safe marking provers matching `lean/Theory/Towers2.lean`:
//! - `Tag M` (`MaxDrop`): tropical affine safe marking (`MaxDropRule p q`, `evalMD`).
//! - `Tag F` (`Flip-GR2`): unified 5-constructor flip rate-guard evaluator (`evalF`).
//! - `Tag C` (`CFMark` / `CompFlip-GR2`): 6-constructor compositional flip evaluator (`evalCF`).
//!
//! Pure Rust, `wasm32`-clean, deterministic, zero per-LID hacks, `< 1 ms`/term.

use crate::rates::nodes_to_term;
use crate::schemes::{contract, decode_term, SchemeTerm};
use limb_codec::Node;
use SchemeTerm::{App, Lam, Var};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Towers2Kind {
    MaxDrop { p: usize, q: usize },
    Flip,
    CompFlip,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Towers2Cert {
    pub lid: u64,
    pub pre: Vec<String>,
    pub lams: usize,
    pub extra: usize,
    pub kind: Towers2Kind,
}

impl Towers2Cert {
    fn tag(&self) -> &'static str {
        match self.kind {
            Towers2Kind::MaxDrop { .. } => "M",
            Towers2Kind::Flip => "F",
            Towers2Kind::CompFlip => "C",
        }
    }

    fn fmt_with(&self, head: &str) -> String {
        let pre = if self.pre.is_empty() {
            "-".into()
        } else {
            self.pre.join(",")
        };
        let tail = match self.kind {
            Towers2Kind::MaxDrop { p, q } => format!("{p} {q}"),
            Towers2Kind::Flip => "flip".into(),
            Towers2Kind::CompFlip => "cf".into(),
        };
        format!("{head} {pre} {} {} {tail}", self.lams, self.extra)
    }

    pub fn format_lean(&self) -> String {
        self.fmt_with(&format!("{} {}", self.tag(), self.lid))
    }

    pub fn format_blc(&self, blc: &str) -> String {
        self.fmt_with(&format!("BT2 {} {blc}", self.tag()))
    }
}

pub fn format_towers2_batch(certs: &[Towers2Cert]) -> String {
    certs
        .iter()
        .map(|c| format!("{}\n", c.format_lean()))
        .collect()
}

// ============================================================================
// Shared `RLin` (exact mirror of `CounterMarks.RLin` + `IndexedMarks.subConst`)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct RLin {
    c: usize,
    vs: Vec<usize>,
}

impl RLin {
    fn c(n: usize) -> Self {
        Self { c: n, vs: vec![] }
    }

    fn add(&self, o: &Self) -> Self {
        let mut vs = self.vs.clone();
        vs.extend_from_slice(&o.vs);
        Self {
            c: self.c + o.c,
            vs,
        }
    }

    fn scale2(&self) -> Self {
        let mut vs = self.vs.clone();
        vs.extend_from_slice(&self.vs);
        Self { c: 2 * self.c, vs }
    }

    fn scale3(&self) -> Self {
        self.scale2().add(self)
    }

    fn pred(&self) -> Self {
        Self {
            c: self.c.saturating_sub(1),
            vs: self.vs.clone(),
        }
    }

    fn sub_const(&self, k: usize) -> Self {
        Self {
            c: self.c.saturating_sub(k),
            vs: self.vs.clone(),
        }
    }

    fn add_const(&self, k: usize) -> Self {
        Self {
            c: self.c + k,
            vs: self.vs.clone(),
        }
    }
}

fn dedup<T: PartialEq>(xs: Vec<T>) -> Vec<T> {
    let mut out = Vec::with_capacity(xs.len());
    for x in xs {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

// ============================================================================
// Part 1 (`Tag M`): `MaxDrop` Tropical Affine Evaluator
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MDAtom {
    C(usize),
    V(usize, usize, usize),
}

impl MDAtom {
    fn sub_c(self, d: usize) -> Self {
        match self {
            Self::C(n) => Self::C(n.saturating_sub(d)),
            Self::V(id, a, s) => Self::V(id, a, s + d),
        }
    }

    fn add_c(self, d: usize) -> Self {
        match self {
            Self::C(n) => Self::C(n + d),
            Self::V(id, a, s) => Self::V(id, a + d, s),
        }
    }

    fn pos(self) -> bool {
        match self {
            Self::C(n) => n >= 1,
            Self::V(_, a, s) => s < a,
        }
    }

    fn le(self, other: Self) -> bool {
        match (self, other) {
            (Self::C(0), _) => true,
            (Self::C(n), Self::C(m)) => n <= m,
            (Self::V(i, a1, s1), Self::V(j, a2, s2)) => i == j && a1 + s2 <= a2 + s1,
            _ => false,
        }
    }

    fn has_var(self, vid: usize) -> bool {
        matches!(self, Self::V(id, _, _) if id == vid)
    }
}

fn eval_md(
    p: usize,
    q: usize,
    fuel: usize,
    env: &[Option<Vec<MDAtom>>],
    t: &SchemeTerm,
    nvid: usize,
) -> Option<Vec<MDAtom>> {
    if fuel == 0 {
        return None;
    }
    match t {
        Var(i) => env.get(*i).and_then(|o| o.clone()),
        App(f, a) => {
            let xs = eval_md(p, q, fuel - 1, env, f, nvid)?;
            if xs.iter().all(|x| *x == MDAtom::C(0)) {
                Some(vec![MDAtom::C(0)])
            } else {
                let ys = eval_md(p, q, fuel - 1, env, a, nvid)?;
                let mut out: Vec<MDAtom> = xs.into_iter().map(|x| x.sub_c(p)).collect();
                out.extend(ys.into_iter().map(|y| y.sub_c(q)));
                Some(out)
            }
        }
        Lam(body) => {
            let mut env0 = Vec::with_capacity(env.len() + 1);
            env0.push(None);
            env0.extend_from_slice(env);
            let z0 = eval_md(p, q, fuel - 1, &env0, body, nvid)
                .is_some_and(|xs| xs.iter().all(|x| *x == MDAtom::C(0)));
            if z0 {
                return Some(vec![MDAtom::C(0)]);
            }
            env0[0] = Some(vec![MDAtom::V(nvid, 0, 0)]);
            let res = eval_md(p, q, fuel - 1, &env0, body, nvid + 1)?;
            let (vs, rest): (Vec<_>, Vec<_>) = res.into_iter().partition(|a| a.has_var(nvid));
            if vs.iter().all(|a| a.le(MDAtom::V(nvid, 0, q))) {
                let mut lifted: Vec<MDAtom> = rest.into_iter().map(|a| a.add_c(p)).collect();
                if !lifted.iter().any(|a| a.pos()) {
                    lifted.insert(0, MDAtom::C(1));
                }
                Some(lifted)
            } else {
                None
            }
        }
    }
}

fn verify_m(w: &SchemeTerm, p: usize, q: usize) -> bool {
    eval_md(p, q, 48, &[], w, 0).is_some_and(|xs| xs.iter().all(|x| *x == MDAtom::C(0)))
}

// ============================================================================
// Part 2 (`Tag F`): Unified `Flip-GR2` Evaluator
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum FVal {
    Bad,
    AppB,
    F0,
    C(RLin, usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum FArg {
    Bad,
    F0,
    Fixed(RLin, usize),
    SymC(usize),
    SymCSub1,
    SymFlip(RLin),
}

fn eval_f_arg(
    fuel: usize,
    k_pos: bool,
    d: usize,
    env: &[Option<FVal>],
    t: &SchemeTerm,
) -> Option<FArg> {
    if fuel == 0 {
        return None;
    }
    match t {
        Var(i) => {
            if *i == d {
                Some(FArg::SymC(0))
            } else if *i < d {
                None
            } else {
                match env.get(*i - d - 1).and_then(|o| o.as_ref()) {
                    Some(FVal::Bad) => Some(FArg::Bad),
                    Some(FVal::F0) => Some(FArg::F0),
                    Some(FVal::C(r, k)) => Some(FArg::Fixed(r.clone(), *k)),
                    _ => None,
                }
            }
        }
        Lam(b) => {
            if let App(f1, a1) = b.as_ref() {
                if matches!(f1.as_ref(), Var(0)) {
                    return match eval_f_arg(fuel - 1, k_pos, d + 1, env, a1) {
                        Some(FArg::Bad | FArg::F0) => Some(FArg::F0),
                        Some(FArg::SymC(0)) => Some(FArg::SymFlip(RLin::c(0))),
                        Some(FArg::SymCSub1) if k_pos => Some(FArg::SymFlip(RLin::c(1))),
                        _ => None,
                    };
                }
            }
            match eval_f_arg(fuel - 1, k_pos, d + 1, env, b) {
                Some(FArg::Bad) => Some(FArg::Bad),
                Some(FArg::F0) => Some(FArg::Fixed(RLin::c(0), 1)),
                Some(FArg::Fixed(r, k)) => Some(FArg::Fixed(r, k + 1)),
                Some(FArg::SymC(p)) => Some(FArg::SymC(p + 1)),
                _ => None,
            }
        }
        App(f, a) => match eval_f_arg(fuel - 1, k_pos, d, env, f) {
            Some(FArg::Bad) => Some(FArg::Bad),
            Some(FArg::Fixed(r, k)) if k >= 1 => Some(FArg::Fixed(r, k - 1)),
            Some(FArg::SymC(p)) if p >= 1 => Some(FArg::SymC(p - 1)),
            Some(FArg::SymC(0)) if k_pos => Some(FArg::SymCSub1),
            Some(FArg::Fixed(r, 0)) if r.c >= 1 => match eval_f_arg(fuel - 1, k_pos, d, env, a) {
                Some(FArg::Bad | FArg::F0) => Some(FArg::F0),
                Some(FArg::SymC(p)) if p <= r.c => Some(FArg::SymFlip(r.sub_const(p))),
                _ => None,
            },
            Some(FArg::SymFlip(m)) => match eval_f_arg(fuel - 1, k_pos, d, env, a) {
                Some(FArg::Fixed(r, 0)) if r.c >= 1 => Some(FArg::SymFlip(m.add(&r))),
                _ => None,
            },
            _ => None,
        },
    }
}

fn eval_f(fuel: usize, nvid: usize, env: &[Option<FVal>], t: &SchemeTerm) -> Option<FVal> {
    if fuel == 0 {
        return None;
    }
    match t {
        Var(i) => env.get(*i).and_then(|o| o.clone()),
        App(f, a) => match eval_f(fuel - 1, nvid, env, f) {
            Some(FVal::Bad) => Some(FVal::Bad),
            Some(FVal::C(r, k)) if k >= 1 => {
                if r == RLin::c(0) && k == 1 {
                    Some(FVal::F0)
                } else {
                    Some(FVal::C(r, k - 1))
                }
            }
            Some(FVal::F0) => match eval_f(fuel - 1, nvid, env, a) {
                Some(FVal::Bad) => Some(FVal::Bad),
                Some(FVal::F0 | FVal::AppB) => Some(FVal::F0),
                Some(FVal::C(r, 1)) if r.c == 0 && r.vs.is_empty() => Some(FVal::F0),
                Some(FVal::C(r, 0)) if r.c >= 1 => Some(FVal::F0),
                _ => None,
            },
            Some(FVal::C(r, 0)) if r.c >= 1 => match eval_f(fuel - 1, nvid, env, a) {
                Some(FVal::Bad | FVal::F0) => Some(FVal::F0),
                Some(FVal::C(ra, 0)) if ra.c >= 1 => Some(FVal::F0),
                _ => None,
            },
            _ => None,
        },
        Lam(body) => {
            let mut env1 = Vec::with_capacity(env.len() + 1);
            env1.push(None);
            env1.extend_from_slice(env);
            if let App(f1, a1) = body.as_ref() {
                if matches!(f1.as_ref(), Var(0)) {
                    return match eval_f(fuel - 1, nvid, &env1, a1) {
                        Some(FVal::Bad | FVal::F0) => Some(FVal::F0),
                        _ => None,
                    };
                }
            }
            match eval_f(fuel - 1, nvid, &env1, body) {
                Some(FVal::Bad) => return Some(FVal::Bad),
                Some(FVal::F0) => return Some(FVal::C(RLin::c(0), 1)),
                Some(FVal::C(r, k)) => return Some(FVal::C(r, k + 1)),
                _ => {}
            }
            env1[0] = Some(FVal::Bad);
            let rb = eval_f(fuel - 1, nvid, &env1, body);
            env1[0] = Some(FVal::F0);
            let rf0 = eval_f(fuel - 1, nvid, &env1, body);
            if rb == Some(FVal::Bad) && rf0 == Some(FVal::F0) {
                return Some(FVal::AppB);
            }
            if rb != Some(FVal::F0) {
                return None;
            }
            let mut cands = vec![RLin::c(1), RLin::c(2)];
            for o in env {
                if let Some(FVal::C(r, 0)) = o {
                    let r3 = r.scale3();
                    cands.push(r.clone());
                    cands.push(r3.clone());
                    cands.push(r3.pred());
                }
            }
            let cands = dedup(cands);
            let farg_false = eval_f_arg(fuel - 1, false, 0, env, body);
            let mut cs_ok: Option<bool> = None;
            let mut farg_true: Option<Option<FArg>> = None;
            for big_r in cands {
                if big_r.c < 1 || !big_r.vs.iter().all(|&x| x < nvid) {
                    continue;
                }
                if farg_false.as_ref() == Some(&FArg::SymFlip(big_r.clone())) {
                    return Some(FVal::C(big_r, 0));
                }
                if rf0 == Some(FVal::F0) {
                    let ok_cs = *cs_ok.get_or_insert_with(|| {
                        env1[0] = Some(FVal::C(
                            RLin {
                                c: 1,
                                vs: vec![nvid],
                            },
                            0,
                        ));
                        eval_f(fuel - 1, nvid + 1, &env1, body) == Some(FVal::F0)
                    });
                    if ok_cs {
                        let ft = farg_true
                            .get_or_insert_with(|| eval_f_arg(fuel - 1, true, 0, env, body));
                        if ft.as_ref() == Some(&FArg::SymFlip(big_r.clone())) {
                            return Some(FVal::C(big_r, 0));
                        }
                    }
                }
            }
            None
        }
    }
}

fn verify_f(w: &SchemeTerm, extra: usize) -> bool {
    match eval_f(32, 0, &[], w) {
        Some(FVal::Bad) => true,
        Some(FVal::F0) => extra == 0,
        _ => false,
    }
}

// ============================================================================
// Part 3 (`Tag C`): `CFMark` / `CompFlip-GR2` Evaluator
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum CFVal {
    Bad,
    C(RLin),
    R(RLin),
    K(usize, Box<CFVal>),
    Drop(RLin, usize),
    CF2(RLin, Box<CFVal>),
}

impl CFVal {
    fn mk_k(d: usize, v: Self) -> Self {
        if d == 0 {
            v
        } else if let Self::K(d2, inner) = v {
            Self::K(d + d2, inner)
        } else {
            Self::K(d, Box::new(v))
        }
    }

    fn no_r(&self) -> bool {
        match self {
            Self::R(_) => false,
            Self::Bad | Self::C(_) | Self::Drop(_, _) => true,
            Self::K(_, v) | Self::CF2(_, v) => v.no_r(),
        }
    }
}

fn cf_drop_val(n: &RLin, v: &CFVal) -> Option<CFVal> {
    if n.c == 0 && n.vs.is_empty() {
        return Some(v.clone());
    }
    match v {
        CFVal::Bad | CFVal::C(_) | CFVal::R(_) => (n.c >= 1).then_some(CFVal::Bad),
        CFVal::Drop(m, id) => Some(CFVal::Drop(m.add(n), *id)),
        CFVal::K(0, inner) => cf_drop_val(n, inner),
        CFVal::K(d, inner) => {
            if n.c >= 1 {
                cf_drop_val(&n.sub_const(1), &CFVal::K(d - 1, inner.clone()))
            } else {
                None
            }
        }
        CFVal::CF2(r, m) => {
            if n.c >= 1 && r.c >= 1 {
                cf_drop_val(&n.sub_const(1).add(&r.scale3()), m)
            } else {
                None
            }
        }
    }
}

fn eval_cf(
    fuel: usize,
    nvid: usize,
    nmid: usize,
    env: &[Option<CFVal>],
    t: &SchemeTerm,
) -> Option<CFVal> {
    if fuel == 0 {
        return None;
    }
    match t {
        Var(i) => env.get(*i).and_then(|o| o.clone()),
        App(f, a) => match eval_cf(fuel - 1, nvid, nmid, env, f) {
            Some(CFVal::Bad) => Some(CFVal::Bad),
            Some(CFVal::K(d, v)) if d >= 1 && v.no_r() => Some(CFVal::mk_k(d - 1, *v)),
            Some(CFVal::C(r)) if r.c >= 1 => {
                let va = eval_cf(fuel - 1, nvid, nmid, env, a)?;
                if va.no_r() {
                    cf_drop_val(&r, &va)
                } else {
                    None
                }
            }
            Some(CFVal::R(p)) if p.c >= 2 => match eval_cf(fuel - 1, nvid, nmid, env, a) {
                Some(CFVal::Bad) => Some(CFVal::Bad),
                Some(CFVal::K(d, v)) if d >= 2 && v.no_r() => {
                    cf_drop_val(&p.sub_const(2), &CFVal::mk_k(d - 2, *v))
                }
                _ => None,
            },
            Some(CFVal::CF2(r, m)) if r.c >= 1 && m.no_r() => {
                match eval_cf(fuel - 1, nvid, nmid, env, a) {
                    Some(CFVal::Bad) => Some(CFVal::Bad),
                    Some(CFVal::K(d, v)) if d >= 1 && v.no_r() => {
                        cf_drop_val(&r, &CFVal::mk_k(d - 1, *v))
                    }
                    Some(CFVal::C(s)) if s.c >= 1 => {
                        cf_drop_val(&r.add(&s), &CFVal::mk_k(2, (*m).clone()))
                    }
                    Some(CFVal::R(p)) if p.c >= 2 => {
                        cf_drop_val(&r.add(&p), &CFVal::mk_k(2, (*m).clone()))
                    }
                    _ => None,
                }
            }
            _ => None,
        },
        Lam(body) => {
            let mut env1 = Vec::with_capacity(env.len() + 1);
            env1.push(None);
            env1.extend_from_slice(env);
            if let App(f1, a1) = body.as_ref() {
                if let App(f2, arg) = a1.as_ref() {
                    if matches!(f2.as_ref(), Var(0)) {
                        match (
                            eval_cf(fuel - 1, nvid, nmid, &env1, f1),
                            eval_cf(fuel - 1, nvid, nmid, &env1, arg),
                        ) {
                            (Some(CFVal::C(r)), Some(CFVal::Bad)) if r.c >= 1 => {
                                return Some(CFVal::CF2(r, Box::new(CFVal::Bad)));
                            }
                            (Some(CFVal::C(r)), Some(CFVal::K(d, m)))
                                if r.c >= 1 && d >= 2 && m.no_r() =>
                            {
                                return Some(CFVal::CF2(r, Box::new(CFVal::mk_k(d - 2, *m))));
                            }
                            _ => {}
                        }
                    }
                }
            }
            if let Some(v) = eval_cf(fuel - 1, nvid, nmid, &env1, body) {
                return match v {
                    CFVal::Bad => Some(CFVal::Bad),
                    v if v.no_r() => Some(CFVal::mk_k(1, v)),
                    _ => None,
                };
            }
            let rs: Vec<RLin> = env
                .iter()
                .filter_map(|o| match o {
                    Some(CFVal::C(r) | CFVal::CF2(r, _)) => Some(r.clone()),
                    _ => None,
                })
                .collect();
            env1[0] = Some(CFVal::Bad);
            let bad_ok = eval_cf(fuel - 1, nvid, nmid, &env1, body) == Some(CFVal::Bad);
            if !bad_ok {
                return None;
            }
            if !rs.is_empty() {
                env1[0] = Some(CFVal::K(2, Box::new(CFVal::Drop(RLin::c(0), nmid))));
                let rk2 = eval_cf(fuel - 1, nvid, nmid + 1, &env1, body);
                for r in &rs {
                    let p = r.add_const(2);
                    if p.c >= 2
                        && p.vs.iter().all(|&x| x < nvid)
                        && rk2 == Some(CFVal::Drop(p.sub_const(2), nmid))
                    {
                        return Some(CFVal::R(p));
                    }
                }
            }
            let mut c_cands = vec![RLin::c(1), RLin::c(2)];
            for r in &rs {
                let r4 = r.scale2().scale2();
                c_cands.push(r.clone());
                c_cands.push(r4.sub_const(2));
            }
            let c_cands = dedup(c_cands);
            env1[0] = Some(CFVal::K(1, Box::new(CFVal::Drop(RLin::c(0), nmid))));
            let rk1 = eval_cf(fuel - 1, nvid, nmid + 1, &env1, body);
            env1[0] = Some(CFVal::C(RLin {
                c: 1,
                vs: vec![nvid],
            }));
            let rc_bad = eval_cf(fuel - 1, nvid + 1, nmid, &env1, body) == Some(CFVal::Bad);
            if !rc_bad {
                return None;
            }
            env1[0] = Some(CFVal::CF2(
                RLin {
                    c: 1,
                    vs: vec![nvid],
                },
                Box::new(CFVal::Drop(RLin::c(0), nmid)),
            ));
            let rcf = eval_cf(fuel - 1, nvid + 1, nmid + 1, &env1, body);
            let sc3 = RLin {
                c: 1,
                vs: vec![nvid],
            }
            .scale3();
            for big_r in c_cands {
                if big_r.c < 1 || !big_r.vs.iter().all(|&x| x < nvid) {
                    continue;
                }
                let rsub = big_r.sub_const(1);
                if rk1 != Some(CFVal::Drop(rsub.clone(), nmid)) {
                    continue;
                }
                if rcf == Some(CFVal::Bad) || rcf == Some(CFVal::Drop(rsub.add(&sc3), nmid)) {
                    return Some(CFVal::C(big_r));
                }
            }
            None
        }
    }
}

fn verify_c(w: &SchemeTerm) -> bool {
    eval_cf(32, 0, 0, &[], w) == Some(CFVal::Bad)
}

// ============================================================================
// Unified Deterministic Search Driver
// ============================================================================

fn term_size(t: &SchemeTerm) -> usize {
    match t {
        Var(_) => 1,
        Lam(b) => 1 + term_size(b),
        App(f, a) => 1 + term_size(f) + term_size(a),
    }
}

fn leftmost_path(t: &SchemeTerm) -> Option<String> {
    match t {
        Var(_) => None,
        Lam(b) => leftmost_path(b).map(|p| format!("b{p}")),
        App(f, a) => {
            if matches!(f.as_ref(), Lam(_)) {
                return Some("r".into());
            }
            if let Some(p) = leftmost_path(f) {
                return Some(format!("l{p}"));
            }
            leftmost_path(a).map(|p| format!("a{p}"))
        }
    }
}

fn pre_chain(
    root: &SchemeTerm,
    max_steps: usize,
    max_size: usize,
) -> Vec<(Vec<String>, SchemeTerm)> {
    let mut out = vec![(vec![], root.clone())];
    let (mut cur, mut pre) = (root.clone(), Vec::new());
    for _ in 0..max_steps {
        let Some(p) = leftmost_path(&cur) else {
            break;
        };
        let Some(next) = contract(&cur, &p) else {
            break;
        };
        if term_size(&next) > max_size {
            break;
        }
        pre.push(p);
        out.push((pre.clone(), next.clone()));
        cur = next;
    }
    out
}

fn strip_term(mut t: &SchemeTerm, lams: usize, extra: usize) -> Option<&SchemeTerm> {
    for _ in 0..lams {
        match t {
            Lam(b) => t = b,
            _ => return None,
        }
    }
    for _ in 0..extra {
        match t {
            App(f, _) => t = f,
            _ => return None,
        }
    }
    Some(t)
}

const MD_PARAMS: &[(usize, usize)] = &[(1, 1), (1, 2), (2, 1), (2, 2)];

fn find_t2(lid: u64, root: &SchemeTerm) -> Option<Towers2Cert> {
    let chain = pre_chain(root, 4, 96);
    for (pre, cur) in &chain {
        for lams in 0..=4 {
            for extra in 0..=4 {
                let Some(w) = strip_term(cur, lams, extra) else {
                    break;
                };
                for &(p, q) in MD_PARAMS {
                    if verify_m(w, p, q) {
                        return Some(Towers2Cert {
                            lid,
                            pre: pre.clone(),
                            lams,
                            extra,
                            kind: Towers2Kind::MaxDrop { p, q },
                        });
                    }
                }
                if verify_f(w, extra) {
                    return Some(Towers2Cert {
                        lid,
                        pre: pre.clone(),
                        lams,
                        extra,
                        kind: Towers2Kind::Flip,
                    });
                }
                if verify_c(w) {
                    return Some(Towers2Cert {
                        lid,
                        pre: pre.clone(),
                        lams,
                        extra,
                        kind: Towers2Kind::CompFlip,
                    });
                }
            }
        }
    }
    None
}

pub fn find_towers2_nodes(nodes: &[Node]) -> Option<Towers2Cert> {
    let term = nodes_to_term(nodes)?;
    find_t2(0, &term)
}

pub fn find_towers2(lid: u64) -> Option<Towers2Cert> {
    let term = decode_term(lid)?;
    find_t2(lid, &term)
}
