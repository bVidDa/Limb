//! Relay (`IdRates`, tag `L`) and Delay-Rate (`DelayRates`, tag `D`) safe-marking provers
//! matching `lean/Theory/Relay.lean`.
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floating-point arithmetic.
//! Mirrors `evalIdR` and `evalDelayR` exactly over `0..=4` leftmost beta steps (with
//! lambda-descent) and `0..=4` outer lambdas / extra spine arguments. Every emitted
//! [`RelayCert`] is independently verifiable by `Limb.Theory.Relay.verifyRelayTerm`.

use crate::rates::nodes_to_term;
use crate::schemes::{decode_term, SchemeTerm};
use limb_codec::Node;
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

const MAX_PRE_STEPS: usize = 4;
const MAX_LAMS: usize = 4;
const MAX_EXTRA: usize = 4;
const MAX_TERM_NODES: usize = 512;
const EVAL_FUEL: usize = 24;
const EVAL_CALL_BUDGET: usize = 2_048;

/// Which Relay safe-marking algebra proved divergence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelayKind {
    /// 8-rule `IdRates` algebra (`Tag L`).
    IdRates,
    /// Guarded `DelayRates` algebra (`Tag D`, `rate <= 2 * s + k`).
    DelayRates,
}

impl RelayKind {
    pub fn tag(self) -> &'static str {
        match self {
            Self::IdRates => "L",
            Self::DelayRates => "D",
        }
    }
}

/// Divergence certificate checkable by `lean/Theory/Relay.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelayCert {
    pub kind: RelayKind,
    pub pre: Vec<String>,
    pub lams: usize,
    pub extra: usize,
}

impl RelayCert {
    fn pre_str(&self) -> String {
        if self.pre.is_empty() {
            "-".to_string()
        } else {
            self.pre
                .iter()
                .map(|p| if p.is_empty() { "r" } else { p.as_str() })
                .collect::<Vec<_>>()
                .join(",")
        }
    }

    /// Format as `<L|D> <lid> <pre|-> <lams> <extra>`.
    pub fn format_lean(&self, lid: u64) -> String {
        format!(
            "{} {} {} {} {}",
            self.kind.tag(),
            lid,
            self.pre_str(),
            self.lams,
            self.extra
        )
    }

    /// Format as `BRy <L|D> <bits> <pre|-> <lams> <extra>`.
    pub fn format_blc(&self, blc: &str) -> String {
        format!(
            "BRy {} {} {} {} {}",
            self.kind.tag(),
            blc,
            self.pre_str(),
            self.lams,
            self.extra
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct RLin {
    c: usize,
    vs: Vec<usize>,
}

impl RLin {
    fn constant(c: usize) -> Self {
        Self { c, vs: Vec::new() }
    }
    fn add(&self, other: &Self) -> Self {
        let mut vs = Vec::with_capacity(self.vs.len() + other.vs.len());
        vs.extend_from_slice(&self.vs);
        vs.extend_from_slice(&other.vs);
        Self {
            c: self.c + other.c,
            vs,
        }
    }
    fn scale2(&self) -> Self {
        let mut vs = Vec::with_capacity(self.vs.len() * 2);
        vs.extend_from_slice(&self.vs);
        vs.extend_from_slice(&self.vs);
        Self { c: self.c * 2, vs }
    }
    fn sub_const(&self, d: usize) -> Self {
        Self {
            c: self.c.saturating_sub(d),
            vs: self.vs.clone(),
        }
    }
}

fn dedup_rlin(items: Vec<RLin>) -> Vec<RLin> {
    let mut out: Vec<RLin> = Vec::with_capacity(items.len());
    for item in items {
        if !out.contains(&item) {
            out.push(item);
        }
    }
    out
}

fn list_sub(xs: &[usize], ys: &[usize]) -> bool {
    let mut rem = ys.to_vec();
    for &x in xs {
        if let Some(pos) = rem.iter().position(|&y| y == x) {
            rem.remove(pos);
        } else {
            return false;
        }
    }
    true
}

fn le_rlin(a: &RLin, b: &RLin) -> bool {
    a.c <= b.c && list_sub(&a.vs, &b.vs)
}

// ============================================================================
// Part 1: `IdRates` (`Tag L`) — exact mirror of `evalIdR`
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum IVal {
    Bad,
    IdW(usize),
    C0,
    C(RLin, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IdMVal {
    Id0,
    SymM(usize),
}

fn eval_id_m(d: usize, env: &[Option<IVal>], t: &SchemeTerm) -> Option<IdMVal> {
    match t {
        Var(i) => {
            if *i == d {
                Some(IdMVal::SymM(0))
            } else if *i < d {
                None
            } else {
                match env.get(*i - d - 1) {
                    Some(Some(IVal::IdW(0))) => Some(IdMVal::Id0),
                    _ => None,
                }
            }
        }
        Lam(b) => match eval_id_m(d + 1, env, b) {
            Some(IdMVal::SymM(p)) => Some(IdMVal::SymM(p + 1)),
            _ => None,
        },
        App(f, a) => match eval_id_m(d, env, f) {
            Some(IdMVal::Id0) => eval_id_m(d, env, a),
            Some(IdMVal::SymM(p)) if p > 0 => Some(IdMVal::SymM(p - 1)),
            _ => None,
        },
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum IdKVal {
    Fixed(IVal),
    IdSub(usize, RLin),
    IdLe(RLin),
}

fn id_sub_eq(v: Option<IdKVal>, r: &RLin) -> bool {
    match v {
        Some(IdKVal::IdSub(add, sub)) => add <= sub.c && &sub.sub_const(add) == r,
        _ => false,
    }
}

fn pad_env<T: Clone>(d: usize, env: &[Option<T>]) -> Vec<Option<T>> {
    let mut out = vec![None; d + 1];
    out.extend_from_slice(env);
    out
}

fn eval_id_k(
    fuel: usize,
    nvid: usize,
    min_k: usize,
    d: usize,
    env: &[Option<IVal>],
    t: &SchemeTerm,
    budget: &mut usize,
) -> Option<IdKVal> {
    match t {
        Var(i) => {
            if *i == d {
                Some(IdKVal::IdSub(0, RLin::constant(0)))
            } else if *i < d {
                None
            } else {
                env.get(*i - d - 1)?.clone().map(IdKVal::Fixed)
            }
        }
        Lam(b) => match eval_id_k(fuel, nvid, min_k, d + 1, env, b, budget) {
            Some(IdKVal::IdSub(add, sub)) => {
                (sub == RLin::constant(0)).then_some(IdKVal::IdSub(add + 1, sub))
            }
            _ => eval_id_r(fuel, nvid, &pad_env(d, env), t, budget).map(IdKVal::Fixed),
        },
        App(f, a) => match eval_id_k(fuel, nvid, min_k, d, env, f, budget)? {
            IdKVal::IdSub(add, sub) => {
                if sub.vs.is_empty() && sub.c < min_k + add {
                    Some(IdKVal::IdSub(add, sub.add(&RLin::constant(1))))
                } else {
                    match eval_id_k(fuel, nvid, min_k, d, env, a, budget)? {
                        IdKVal::Fixed(IVal::IdW(0)) if add == 0 => {
                            Some(IdKVal::IdSub(0, sub.add(&RLin::constant(1))))
                        }
                        IdKVal::IdSub(add2, sub2) if add > 0 => {
                            let add_prev = add - 1;
                            if add2 == 0 && sub2 == sub {
                                Some(IdKVal::IdSub(add_prev, sub))
                            } else if add_prev == 0
                                && add2 == 0
                                && sub2 == RLin::constant(0)
                                && sub.c >= 1
                            {
                                Some(IdKVal::IdLe(sub))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }
                }
            }
            IdKVal::Fixed(IVal::C(r, 0)) => {
                match eval_id_k(fuel, nvid, min_k, d, env, a, budget)? {
                    IdKVal::IdSub(add, sub) => {
                        if r.c >= 2
                            || (r == RLin::constant(1) && sub.vs.is_empty() && sub.c < min_k + add)
                        {
                            Some(IdKVal::IdSub(add, sub.add(&r)))
                        } else {
                            None
                        }
                    }
                    IdKVal::IdLe(sub) if r.c >= 2 && r == sub => {
                        Some(IdKVal::IdSub(0, sub.add(&r)))
                    }
                    _ => None,
                }
            }
            _ => None,
        },
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum IdCVal {
    Fixed(IVal),
    CSub(usize, RLin),
    CLe(RLin),
}

fn eval_id_c(
    fuel: usize,
    nvid: usize,
    d: usize,
    env: &[Option<IVal>],
    t: &SchemeTerm,
    budget: &mut usize,
) -> Option<IdCVal> {
    match t {
        Var(i) => {
            if *i == d {
                Some(IdCVal::CSub(0, RLin::constant(0)))
            } else if *i < d {
                None
            } else {
                env.get(*i - d - 1)?.clone().map(IdCVal::Fixed)
            }
        }
        Lam(b) => match eval_id_c(fuel, nvid, d + 1, env, b, budget) {
            Some(IdCVal::CSub(add, sub)) => {
                (sub == RLin::constant(0)).then_some(IdCVal::CSub(add + 1, sub))
            }
            _ => eval_id_r(fuel, nvid, &pad_env(d, env), t, budget).map(IdCVal::Fixed),
        },
        App(f, a) => match eval_id_c(fuel, nvid, d, env, f, budget)? {
            IdCVal::Fixed(IVal::C(r, 0)) if r.c >= 1 => {
                match eval_id_c(fuel, nvid, d, env, a, budget)? {
                    IdCVal::CSub(add, sub) if r.c >= 2 || sub == RLin::constant(0) => {
                        Some(IdCVal::CSub(add, sub.add(&r)))
                    }
                    IdCVal::CLe(sub) if r == sub => Some(IdCVal::CSub(0, sub.add(&r))),
                    _ => None,
                }
            }
            IdCVal::CSub(add, sub) => {
                if add == 0 && sub == RLin::constant(0) {
                    Some(IdCVal::CSub(0, RLin::constant(1)))
                } else {
                    match eval_id_c(fuel, nvid, d, env, a, budget)? {
                        IdCVal::Fixed(IVal::IdW(0)) if add == 0 => {
                            Some(IdCVal::CSub(0, sub.add(&RLin::constant(1))))
                        }
                        IdCVal::CSub(add2, sub2) if add > 0 => {
                            let add_prev = add - 1;
                            if add2 == 0 && sub2 == sub {
                                Some(IdCVal::CSub(add_prev, sub))
                            } else if add_prev == 0
                                && add2 == 0
                                && sub2 == RLin::constant(0)
                                && sub.c >= 1
                            {
                                Some(IdCVal::CLe(sub))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }
                }
            }
            _ => None,
        },
    }
}

fn prepend<T: Clone>(head: Option<T>, env: &[Option<T>]) -> Vec<Option<T>> {
    let mut out = Vec::with_capacity(env.len() + 1);
    out.push(head);
    out.extend_from_slice(env);
    out
}

fn eval_id_r(
    fuel: usize,
    nvid: usize,
    env: &[Option<IVal>],
    t: &SchemeTerm,
    budget: &mut usize,
) -> Option<IVal> {
    if fuel == 0 || *budget == 0 {
        return None;
    }
    *budget -= 1;
    let nf = fuel - 1;
    match t {
        Var(i) => env.get(*i)?.clone(),
        App(f, a) => match eval_id_r(nf, nvid, env, f, budget)? {
            IVal::Bad => Some(IVal::Bad),
            IVal::IdW(0) => eval_id_r(nf, nvid, env, a, budget),
            IVal::IdW(k) => Some(IVal::IdW(k - 1)),
            IVal::C(r, k) if k > 0 => Some(IVal::C(r, k - 1)),
            IVal::C0 => match eval_id_r(nf, nvid, env, a, budget)? {
                IVal::IdW(0) => Some(IVal::IdW(0)),
                _ => None,
            },
            IVal::C(r, 0) if r.c >= 1 => match eval_id_r(nf, nvid, env, a, budget)? {
                IVal::Bad => Some(IVal::Bad),
                IVal::IdW(k) => {
                    if r == RLin::constant(1) && k == 0 {
                        Some(IVal::C0)
                    } else if r.c >= 2 && k < r.c {
                        Some(IVal::IdW(0))
                    } else if r.vs.is_empty() {
                        Some(IVal::IdW(k.saturating_sub(r.c)))
                    } else {
                        None
                    }
                }
                IVal::C(ra, 0) if ra.c >= 2 => Some(IVal::Bad),
                IVal::C(ra, ka) if ka > 0 => {
                    if ra.c >= 2 && r.vs.is_empty() && r.c <= ka {
                        Some(IVal::C(ra, ka - r.c))
                    } else if ra.c >= 2 && ka < r.c {
                        Some(IVal::IdW(0))
                    } else {
                        None
                    }
                }
                _ => None,
            },
            _ => None,
        },
        Lam(body) => {
            match eval_id_r(nf, nvid, &prepend(None, env), body, budget) {
                Some(IVal::Bad) => return Some(IVal::Bad),
                Some(IVal::IdW(k)) => return Some(IVal::IdW(k + 1)),
                Some(IVal::C(r, k)) => return Some(IVal::C(r, k + 1)),
                _ => {}
            }
            if eval_id_m(0, env, body) == Some(IdMVal::SymM(0)) {
                return Some(IVal::IdW(0));
            }
            if let Some(IdCVal::CSub(0, cand)) = eval_id_c(nf, nvid, 0, env, body, budget) {
                let mut raw = vec![RLin::constant(1), RLin::constant(2), RLin::constant(3)];
                for slot in env {
                    if let Some(IVal::C(r, 0)) = slot {
                        raw.push(r.clone());
                        raw.push(r.add(&RLin::constant(1)));
                        let r2 = r.scale2();
                        raw.push(r2.clone());
                        raw.push(r2.add(&RLin::constant(1)));
                    }
                }
                if cand.c >= 1
                    && cand.vs.iter().all(|&v| v < nvid)
                    && raw.contains(&cand)
                    && eval_id_r(nf, nvid, &prepend(Some(IVal::Bad), env), body, budget)
                        == Some(IVal::Bad)
                    && eval_id_r(
                        nf,
                        nvid + 1,
                        &prepend(
                            Some(IVal::C(
                                RLin {
                                    c: 2,
                                    vs: vec![nvid],
                                },
                                0,
                            )),
                            env,
                        ),
                        body,
                        budget,
                    ) == Some(IVal::Bad)
                {
                    let id_ok = if cand.vs.is_empty() {
                        let small_ok = (0..cand.c).all(|j| {
                            let expected = if cand.c == 1 && j == 0 {
                                IVal::C0
                            } else {
                                IVal::IdW(0)
                            };
                            eval_id_r(nf, nvid, &prepend(Some(IVal::IdW(j)), env), body, budget)
                                == Some(expected)
                        });
                        small_ok
                            && id_sub_eq(eval_id_k(nf, nvid, cand.c, 0, env, body, budget), &cand)
                    } else {
                        cand.c >= 2
                            && id_sub_eq(eval_id_k(nf, nvid, 0, 0, env, body, budget), &cand)
                    };
                    if id_ok {
                        return Some(IVal::C(cand, 0));
                    }
                }
            }
            if eval_id_r(nf, nvid, &prepend(Some(IVal::IdW(0)), env), body, budget)
                == Some(IVal::IdW(0))
            {
                Some(IVal::C0)
            } else {
                None
            }
        }
    }
}

// ============================================================================
// Part 2: `DelayRates` (`Tag D`) — exact mirror of `evalDelayR`
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
enum DArgVal {
    Quiet,
    Fixed(RLin, usize),
    Sym(usize, RLin),
}

fn eval_d_arg(
    k_pos: bool,
    big_r: &RLin,
    d: usize,
    env: &[Option<(RLin, usize)>],
    t: &SchemeTerm,
) -> Option<DArgVal> {
    match t {
        Var(i) => {
            if *i == d {
                Some(DArgVal::Sym(0, RLin::constant(0)))
            } else if *i < d {
                None
            } else {
                let (r, j) = env.get(*i - d - 1)?.clone()?;
                if r == RLin::constant(0) && j == 0 {
                    Some(DArgVal::Quiet)
                } else {
                    Some(DArgVal::Fixed(r, j))
                }
            }
        }
        Lam(b) => match eval_d_arg(k_pos, big_r, d + 1, env, b)? {
            DArgVal::Quiet => Some(DArgVal::Quiet),
            DArgVal::Fixed(r, j) => Some(DArgVal::Fixed(r, j + 1)),
            DArgVal::Sym(p, m) => {
                if m == RLin::constant(0) {
                    Some(DArgVal::Sym(p + 1, m))
                } else if k_pos && p == 0 && m == RLin::constant(1) {
                    Some(DArgVal::Sym(0, RLin::constant(0)))
                } else {
                    None
                }
            }
        },
        App(f, a) => match eval_d_arg(k_pos, big_r, d, env, f)? {
            DArgVal::Quiet => Some(DArgVal::Quiet),
            DArgVal::Fixed(r, j) if j > 0 => Some(DArgVal::Fixed(r, j - 1)),
            DArgVal::Sym(0, m) => {
                (k_pos && m == RLin::constant(0)).then_some(DArgVal::Sym(0, RLin::constant(1)))
            }
            DArgVal::Sym(p, m) => {
                (m == RLin::constant(0)).then_some(DArgVal::Sym(p - 1, RLin::constant(0)))
            }
            DArgVal::Fixed(r, 0) if r.c >= 1 => match eval_d_arg(k_pos, big_r, d, env, a)? {
                DArgVal::Quiet => Some(DArgVal::Quiet),
                DArgVal::Sym(p, m) => {
                    let mr = m.add(&r);
                    if p == 0 && le_rlin(&mr, big_r) {
                        Some(DArgVal::Sym(0, mr))
                    } else if p == 1 && m == RLin::constant(0) && le_rlin(&r.sub_const(1), big_r) {
                        Some(DArgVal::Sym(0, r.sub_const(1)))
                    } else {
                        None
                    }
                }
                _ => None,
            },
            _ => None,
        },
    }
}

fn eval_delay_r(
    fuel: usize,
    nvid: usize,
    env: &[Option<(RLin, usize)>],
    t: &SchemeTerm,
    budget: &mut usize,
) -> Option<(RLin, usize)> {
    if fuel == 0 || *budget == 0 {
        return None;
    }
    *budget -= 1;
    let nf = fuel - 1;
    let quiet = (RLin::constant(0), 0);
    match t {
        Var(i) => env.get(*i)?.clone(),
        App(f, a) => {
            let (rf, kf) = eval_delay_r(nf, nvid, env, f, budget)?;
            if rf == RLin::constant(0) && kf == 0 {
                return Some(quiet);
            }
            if kf > 0 {
                return Some((rf, kf - 1));
            }
            if rf.c == 0 {
                return None;
            }
            let (ra, ka) = eval_delay_r(nf, nvid, env, a, budget)?;
            if ra == RLin::constant(0) && ka == 0 {
                return Some(quiet);
            }
            if le_rlin(&rf, &ra.scale2().add(&RLin::constant(ka))) && ka == 0 {
                Some(quiet)
            } else {
                None
            }
        }
        Lam(body) => {
            if let Some((r, k)) = eval_delay_r(nf, nvid, &prepend(None, env), body, budget) {
                return if r == RLin::constant(0) && k == 0 {
                    Some(quiet)
                } else {
                    Some((r, k + 1))
                };
            }
            let rs: Vec<&RLin> = env
                .iter()
                .filter_map(|o| match o {
                    Some((r, 0)) if r.c >= 1 => Some(r),
                    _ => None,
                })
                .collect();
            let mut raw = vec![RLin::constant(1)];
            for r in &rs {
                raw.push(r.scale2().add(&RLin::constant(1)));
                raw.push(r.sub_const(1));
            }
            let mut raw_lbs = vec![RLin::constant(1)];
            for r in &rs {
                raw_lbs.push(r.add(&RLin::constant(1)));
            }
            let lbs = dedup_rlin(raw_lbs);
            let mut quiet_ok: Option<bool> = None;
            for cand in dedup_rlin(raw) {
                if cand.c == 0 || !cand.vs.iter().all(|&v| v < nvid) {
                    continue;
                }
                if eval_d_arg(false, &cand, 0, env, body) == Some(DArgVal::Sym(0, cand.clone())) {
                    return Some((cand, 0));
                }
                if eval_d_arg(true, &cand, 0, env, body) != Some(DArgVal::Sym(0, cand.clone())) {
                    continue;
                }
                let q_ok = *quiet_ok.get_or_insert_with(|| {
                    eval_delay_r(nf, nvid, &prepend(Some(quiet.clone()), env), body, budget)
                        == Some(quiet.clone())
                });
                if !q_ok {
                    continue;
                }
                let cand_p1 = cand.add(&RLin::constant(1));
                let ok = lbs.iter().any(|lb| {
                    lb.c >= 1
                        && lb.vs.iter().all(|&v| v < nvid)
                        && le_rlin(&lb.scale2(), &cand_p1)
                        && eval_delay_r(
                            nf,
                            nvid + 1,
                            &prepend(
                                Some((
                                    lb.add(&RLin {
                                        c: 0,
                                        vs: vec![nvid],
                                    }),
                                    0,
                                )),
                                env,
                            ),
                            body,
                            budget,
                        ) == Some(quiet.clone())
                });
                if ok {
                    return Some((cand, 0));
                }
            }
            None
        }
    }
}

// ============================================================================
// Part 3: Search over `0..=4` leftmost steps + `lams`/`extra`
// ============================================================================

fn leftmost_step(t: &SchemeTerm, path: &mut String) -> Option<SchemeTerm> {
    match t {
        Var(_) => None,
        Lam(b) => {
            path.push('0');
            Some(Lam(Arc::new(leftmost_step(b, path)?)))
        }
        App(f, a) => {
            if let Lam(body) = f.as_ref() {
                return Some(body.subst(a, 0));
            }
            let saved = path.len();
            path.push('0');
            if let Some(f2) = leftmost_step(f, path) {
                return Some(App(Arc::new(f2), Arc::clone(a)));
            }
            path.truncate(saved);
            path.push('1');
            if let Some(a2) = leftmost_step(a, path) {
                return Some(App(Arc::clone(f), Arc::new(a2)));
            }
            path.truncate(saved);
            None
        }
    }
}

fn try_relay_at(term: &SchemeTerm, pre: &[String]) -> Option<RelayCert> {
    let mut u = term;
    for lams in 0..=MAX_LAMS {
        let mut w = u;
        for extra in 0..=MAX_EXTRA {
            let mut id_budget = EVAL_CALL_BUDGET;
            if eval_id_r(EVAL_FUEL, 0, &[], w, &mut id_budget) == Some(IVal::Bad) {
                return Some(RelayCert {
                    kind: RelayKind::IdRates,
                    pre: pre.to_vec(),
                    lams,
                    extra,
                });
            }
            let mut delay_budget = EVAL_CALL_BUDGET;
            if eval_delay_r(EVAL_FUEL, 0, &[], w, &mut delay_budget) == Some((RLin::constant(0), 0))
            {
                return Some(RelayCert {
                    kind: RelayKind::DelayRates,
                    pre: pre.to_vec(),
                    lams,
                    extra,
                });
            }
            match w {
                App(f, _) => w = f,
                _ => break,
            }
        }
        match u {
            Lam(b) => u = b,
            _ => break,
        }
    }
    None
}

fn find_relay_term(start: &SchemeTerm) -> Option<RelayCert> {
    let mut cur = start.clone();
    let mut pre = Vec::new();
    for step in 0..=MAX_PRE_STEPS {
        if let Some(cert) = try_relay_at(&cur, &pre) {
            return Some(cert);
        }
        if step == MAX_PRE_STEPS || !cur.fits_budget(MAX_TERM_NODES) {
            break;
        }
        let mut path = String::new();
        let next = leftmost_step(&cur, &mut path)?;
        pre.push(path);
        cur = next;
    }
    None
}

/// Attempt to prove a closed preorder `Node` term diverges via `IdRates` (`L`) or `DelayRates` (`D`).
pub fn find_relay_nodes(tree: &[Node]) -> Option<RelayCert> {
    let term = nodes_to_term(tree)?;
    find_relay_term(&term)
}

/// Decode a Limb LID and attempt to prove divergence via `IdRates` (`L`) or `DelayRates` (`D`).
pub fn find_relay(lid: u64) -> Option<RelayCert> {
    let term = decode_term(lid)?;
    find_relay_term(&term)
}
