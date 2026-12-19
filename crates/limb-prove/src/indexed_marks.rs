//! Generalized indexed safe marking provers matching `lean/Theory/IndexedMarks.lean`
//! (`Tag R` rate-guard evaluator `GR2` + `Tag I` 2-variable indexed safe marking automata).
//! Pure Rust, `wasm32`-clean, zero floats, zero new crates, explicit budgets on every search.

mod gfp;
mod peel_gfp;
mod rate_guard;
pub mod sat;
mod templates;

use crate::rates::nodes_to_term;
use crate::schemes::{contract, decode_term, SchemeTerm};
use gfp::{synth_finite_deep, synth_finite_fast};
use limb_codec::Node;
use peel_gfp::synth_peel_gfp;
use rate_guard::verify_r;
use std::collections::{HashMap, HashSet};
use templates::synth_templates;
use IExpr::{C, V0, V1};
use Policy2::{MidClamp, MidClamp2, ParityClamp, PlainSub, Sum1_2, SumShift};
use SchemeTerm::{App, Lam, Var};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Policy2 {
    PlainSub,
    SumShift(usize),
    Sum1_2,
    MidClamp,
    MidClamp2,
    ParityClamp,
}

impl Policy2 {
    pub(crate) fn is_sub(self) -> bool {
        matches!(self, PlainSub | SumShift(_) | Sum1_2)
    }

    fn label(self) -> &'static str {
        match self {
            PlainSub => "plain",
            MidClamp => "mid",
            MidClamp2 => "mid2",
            ParityClamp => "parity",
            SumShift(1) => "sum1",
            SumShift(2) => "sum2",
            SumShift(_) => "sum0",
            Sum1_2 => "sum1_2",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IExpr {
    C(usize),
    V0(usize),
    V1(usize),
}

impl IExpr {
    fn can_zero(self) -> bool {
        matches!(self, C(0) | V0(0) | V1(0))
    }

    fn is_zero_when(self, ke: Self) -> bool {
        matches!((self, ke), (_, C(0)) | (V0(0), V0(0)) | (V1(0), V1(0)))
    }

    fn inst(self, e0: SE, e1: SE) -> SE {
        match self {
            C(k) => SE::C(k),
            V0(k) => e0.add(k),
            V1(k) => e1.add(k),
        }
    }

    fn fmt_ie(self) -> String {
        match self {
            C(k) => format!("c{k}"),
            V0(k) => format!("x{k}"),
            V1(k) => format!("y{k}"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IRule {
    pub qf: usize,
    pub kf: IExpr,
    pub arg: Option<(usize, IExpr)>,
    pub qb: usize,
    pub kb: IExpr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IndexedMarkKind {
    RateGuard(Policy2),
    Indexed {
        q_states: usize,
        bad_qs: Vec<usize>,
        abs_q: Option<usize>,
        nz_qs: Vec<usize>,
        target_q: usize,
        rules: Vec<IRule>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndexedMarkCert {
    pub lid: u64,
    pub pre: Vec<String>,
    pub lams: usize,
    pub extra: usize,
    pub kind: IndexedMarkKind,
}

fn fmt_nats(xs: &[usize]) -> String {
    if xs.is_empty() {
        "-".into()
    } else {
        xs.iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
}

impl IndexedMarkCert {
    fn tag(&self) -> &'static str {
        if matches!(self.kind, IndexedMarkKind::RateGuard(_)) {
            "R"
        } else {
            "I"
        }
    }

    fn fmt_with(&self, head: &str) -> String {
        let pre = if self.pre.is_empty() {
            "-".into()
        } else {
            self.pre.join(",")
        };
        let tail = match &self.kind {
            IndexedMarkKind::RateGuard(p) => p.label().into(),
            IndexedMarkKind::Indexed {
                q_states,
                bad_qs,
                abs_q,
                nz_qs,
                target_q,
                rules,
            } => {
                let abs_s = abs_q.map_or_else(|| "-".into(), |q| q.to_string());
                let rs = if rules.is_empty() {
                    "-".into()
                } else {
                    rules
                        .iter()
                        .map(|r| {
                            let a = r
                                .arg
                                .map_or_else(|| "-".into(), |(q, k)| format!("{q}:{}", k.fmt_ie()));
                            format!("{},{},{a},{},{}", r.qf, r.kf.fmt_ie(), r.qb, r.kb.fmt_ie())
                        })
                        .collect::<Vec<_>>()
                        .join(";")
                };
                format!(
                    "{q_states} {} {abs_s} {} {target_q} {rs}",
                    fmt_nats(bad_qs),
                    fmt_nats(nz_qs)
                )
            }
        };
        format!("{head} {pre} {} {} {tail}", self.lams, self.extra)
    }

    pub fn format_lean(&self) -> String {
        self.fmt_with(&format!("{} {}", self.tag(), self.lid))
    }

    pub fn format_blc(&self, blc: &str) -> String {
        self.fmt_with(&format!("BIx {} {blc}", self.tag()))
    }
}

pub fn format_indexed_mark_batch(certs: &[IndexedMarkCert]) -> String {
    certs
        .iter()
        .map(|c| format!("{}\n", c.format_lean()))
        .collect()
}

// ============================================================================
// Exact Rust Mirror of `Tag I` (`isSafeI` + `checkSymI` + `verifyI`)
// ============================================================================
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum SE {
    C(usize),
    V(usize, usize),
}

impl SE {
    fn add(self, k: usize) -> Self {
        match self {
            Self::C(m) => Self::C(m + k),
            Self::V(i, o) => Self::V(i, o + k),
        }
    }

    fn sub(self, vid: usize, rep: Self) -> Self {
        match (self, rep) {
            (Self::V(i, o), Self::C(k)) if i == vid => Self::C(k + o),
            (Self::V(i, o), Self::V(ni, no)) if i == vid => Self::V(ni, no + o),
            _ => self,
        }
    }
}

type PEnv = Vec<Option<(usize, SE)>>;
type SymKey = (usize, usize, PEnv, usize, SE);

fn psub(env: &[Option<(usize, SE)>], v: usize, rp: SE) -> PEnv {
    env.iter()
        .map(|o| o.map(|(q, s)| (q, s.sub(v, rp))))
        .collect()
}

type UniRes = (SE, SE, Option<(usize, SE)>, usize);

fn unify_i(kf: IExpr, sm: SE, nv: usize) -> Option<UniRes> {
    match (kf, sm) {
        (C(a), SE::C(b)) if a == b => Some((SE::V(nv, 0), SE::V(nv + 1, 0), None, nv + 2)),
        (C(a), SE::V(v, b)) if b <= a => Some((
            SE::V(nv, 0),
            SE::V(nv + 1, 0),
            Some((v, SE::C(a - b))),
            nv + 2,
        )),
        (V0(a), SE::C(b)) if a <= b => Some((SE::C(b - a), SE::V(nv, 0), None, nv + 1)),
        (V0(a), SE::V(v, b)) if a <= b => Some((SE::V(v, b - a), SE::V(nv, 0), None, nv + 1)),
        (V0(a), SE::V(v, b)) => Some((
            SE::V(nv, 0),
            SE::V(nv + 1, 0),
            Some((v, SE::V(nv, a - b))),
            nv + 2,
        )),
        (V1(a), SE::C(b)) if a <= b => Some((SE::V(nv, 0), SE::C(b - a), None, nv + 1)),
        (V1(a), SE::V(v, b)) if a <= b => Some((SE::V(nv, 0), SE::V(v, b - a), None, nv + 1)),
        (V1(a), SE::V(v, b)) => Some((
            SE::V(nv + 1, 0),
            SE::V(nv, 0),
            Some((v, SE::V(nv, a - b))),
            nv + 2,
        )),
        _ => None,
    }
}

fn match_rhs(r: &IRule, sm: SE, exprs: &[SE]) -> Vec<(SE, SE)> {
    let has = |v1: bool| {
        let p = |e: IExpr| {
            if v1 {
                matches!(e, V1(_))
            } else {
                matches!(e, V0(_))
            }
        };
        p(r.kf) || p(r.kb) || r.arg.is_some_and(|(_, k)| p(k))
    };
    let c0 = if has(false) { exprs } else { &[SE::C(0)] };
    let c1 = if has(true) { exprs } else { &[SE::C(0)] };
    match (r.kb, sm) {
        (C(k), SE::C(k2)) if k == k2 => c0
            .iter()
            .flat_map(|&e0| c1.iter().map(move |&e1| (e0, e1)))
            .collect(),
        (V0(k), SE::C(k2)) if k <= k2 => c1.iter().map(|&e1| (SE::C(k2 - k), e1)).collect(),
        (V0(k), SE::V(i, k2)) if k <= k2 => c1.iter().map(|&e1| (SE::V(i, k2 - k), e1)).collect(),
        (V1(k), SE::C(k2)) if k <= k2 => c0.iter().map(|&e0| (e0, SE::C(k2 - k))).collect(),
        (V1(k), SE::V(i, k2)) if k <= k2 => c0.iter().map(|&e0| (e0, SE::V(i, k2 - k))).collect(),
        _ => Vec::new(),
    }
}

#[derive(Clone, Copy)]
struct IAuto<'a> {
    q: usize,
    bad_qs: &'a [usize],
    abs_q: Option<usize>,
    nz_qs: &'a [usize],
    target_q: usize,
    rs: &'a [IRule],
}

fn env_vars(env: &[Option<(usize, SE)>], sm: SE) -> Vec<usize> {
    let mut out = Vec::new();
    for s in std::iter::once(sm).chain(env.iter().flatten().map(|x| x.1)) {
        if let SE::V(i, _) = s {
            if !out.contains(&i) {
                out.push(i);
            }
        }
    }
    out
}

fn app_exprs(env: &[Option<(usize, SE)>], sm: SE) -> Vec<SE> {
    let mut exprs = vec![SE::C(0), SE::C(1), SE::C(2), sm];
    for x in env
        .iter()
        .flatten()
        .map(|p| p.1)
        .chain(env_vars(env, sm).into_iter().map(|v| SE::V(v, 0)))
    {
        if !exprs.contains(&x) {
            exprs.push(x);
        }
    }
    exprs
}

fn match_rhs_fast(r: &IRule, sm: SE, env: &[Option<(usize, SE)>]) -> Vec<(SE, SE)> {
    let has_v = |v1: bool| {
        let p = |e: IExpr| {
            if v1 {
                matches!(e, V1(_))
            } else {
                matches!(e, V0(_))
            }
        };
        p(r.kf) || p(r.kb) || r.arg.is_some_and(|(_, k)| p(k))
    };
    let (h0, h1) = (has_v(false), has_v(true));
    if !h0 && !h1 {
        return match (r.kb, sm) {
            (C(k), SE::C(k2)) if k == k2 => vec![(SE::C(0), SE::C(0))],
            _ => Vec::new(),
        };
    }
    let exprs = app_exprs(env, sm);
    match_rhs(r, sm, &exprs)
}

fn lam_env(
    r: &IRule,
    e0: SE,
    e1: SE,
    vs: Option<(usize, SE)>,
    env: &[Option<(usize, SE)>],
) -> PEnv {
    let mut nx = vec![r.arg.map(|(qa, ka)| (qa, ka.inst(e0, e1)))];
    nx.extend(vs.map_or_else(|| env.to_vec(), |(v, rp)| psub(env, v, rp)));
    nx
}

impl IAuto<'_> {
    fn is_safe(&self) -> bool {
        let (q, bqs, rs) = (self.q, self.bad_qs, self.rs);
        q >= 2
            && !bqs.is_empty()
            && bqs.iter().all(|&b| b != 0 && b < q)
            && bqs.iter().all(|&b| {
                rs.iter().any(|r| {
                    r.qf == b
                        && r.kf.can_zero()
                        && r.arg.is_none_or(|(qa, ka)| qa == 0 && ka.can_zero())
                        && bqs.contains(&r.qb)
                        && r.kb.can_zero()
                })
            })
            && rs.iter().all(|r| {
                r.qf < q
                    && r.qb < q
                    && r.arg.is_none_or(|(qa, _)| qa < q)
                    && (!(r.qf == 0 && r.kf.can_zero())
                        || (r.qb == 0 && r.kf.is_zero_when(r.kb))
                        || r.arg
                            .is_some_and(|(qa, ka)| bqs.contains(&qa) && r.kf.is_zero_when(ka)))
            })
            && self.abs_q.is_none_or(|qa| {
                qa != 0
                    && qa < q
                    && bqs.contains(&qa)
                    && rs.iter().any(|r| {
                        r.qf == qa
                            && r.kf.can_zero()
                            && r.arg.is_none()
                            && r.qb == qa
                            && r.kb.can_zero()
                    })
                    && self.nz_qs.iter().all(|&x| x != 0 && x < q)
                    && rs.iter().all(|r| {
                        !self.nz_qs.contains(&r.qf)
                            || self.nz_qs.contains(&r.qb)
                            || (r.qb == qa && r.kb == C(0))
                    })
            })
    }

    fn var_ok(&self, env: &[Option<(usize, SE)>], i: usize, qm: usize, sm: SE) -> bool {
        matches!(
            env.get(i),
            Some(Some((qv, sv)))
                if (*qv == qm && *sv == sm)
                    || self.abs_q.is_some_and(|qa| {
                        *qv == qa && *sv == SE::C(0) && self.nz_qs.contains(&qm)
                    })
        )
    }

    fn can_abs(&self, qm: usize, sm: SE) -> Option<usize> {
        self.abs_q
            .filter(|&qa| self.nz_qs.contains(&qm) && !(qm == qa && sm == SE::C(0)))
    }

    fn verify_meta(&self, extra: usize) -> bool {
        self.is_safe()
            && self.bad_qs.contains(&self.target_q)
            && (extra == 0
                || self.rs.iter().any(|r| {
                    r.qf == self.target_q
                        && r.kf.can_zero()
                        && r.arg.is_none()
                        && r.qb == self.target_q
                        && r.kb.can_zero()
                }))
    }

    fn verify(&self, lams: usize, extra: usize, w: &SchemeTerm) -> bool {
        if !self.verify_meta(extra) {
            return false;
        }
        let init = vec![Some((0, SE::C(0))); lams];
        [0, 4].into_iter().any(|sb| {
            let mut ctx = SymCtxI::new(self, 60_000, false);
            ctx.chk(48, sb, &init, w, (self.target_q, SE::C(0)), 0)
        })
    }

    fn with_rs<'b>(&'b self, rs: &'b [IRule]) -> IAuto<'b> {
        IAuto { rs, ..*self }
    }

    fn verify_lean_fast(&self, lams: usize, extra: usize, w: &SchemeTerm) -> bool {
        if !self.verify_meta(extra) {
            return false;
        }
        let init = vec![Some((0, SE::C(0))); lams];
        let mut ctx = SymCtxI::new(self, 500_000, true);
        ctx.chk(48, 4, &init, w, (self.target_q, SE::C(0)), 0)
    }

    fn trace_rules(
        &self,
        lams: usize,
        extra: usize,
        w: &SchemeTerm,
    ) -> Option<(Vec<bool>, Vec<usize>)> {
        if !self.verify_meta(extra) {
            return None;
        }
        let init = vec![Some((0, SE::C(0))); lams];
        for sb in [0, 4] {
            let mut ctx = SymCtxI::new(self, 60_000, false);
            if ctx.chk(48, sb, &init, w, (self.target_q, SE::C(0)), 0) {
                let mut st = TraceSt {
                    used: vec![false; self.rs.len()],
                    hits: vec![0; self.rs.len()],
                    vis: HashSet::new(),
                };
                ctx.trace(48, sb, &init, w, (self.target_q, SE::C(0)), 0, &mut st);
                for &b in self.bad_qs {
                    if let Some(i) = self.rs.iter().position(|r| {
                        r.qf == b
                            && r.kf.can_zero()
                            && r.arg.is_none_or(|(qa, ka)| qa == 0 && ka.can_zero())
                            && self.bad_qs.contains(&r.qb)
                            && r.kb.can_zero()
                    }) {
                        st.used[i] = true;
                    }
                }
                for qn in self
                    .abs_q
                    .into_iter()
                    .chain((extra > 0).then_some(self.target_q))
                {
                    if let Some(i) = self.rs.iter().position(|r| {
                        r.qf == qn
                            && r.kf.can_zero()
                            && r.arg.is_none()
                            && r.qb == qn
                            && r.kb.can_zero()
                    }) {
                        st.used[i] = true;
                    }
                }
                return Some((st.used, st.hits));
            }
        }
        None
    }

    fn prune_and_check(
        &self,
        mut rules: Vec<IRule>,
        lams: usize,
        extra: usize,
        w: &SchemeTerm,
    ) -> Option<Vec<IRule>> {
        if !self.with_rs(&rules).verify(lams, extra, w) {
            return None;
        }
        while let Some((used, _)) = self.with_rs(&rules).trace_rules(lams, extra, w) {
            let next: Vec<IRule> = rules
                .iter()
                .zip(used.iter())
                .filter_map(|(&r, &u)| u.then_some(r))
                .collect();
            if next.len() < rules.len() && self.with_rs(&next).verify(lams, extra, w) {
                rules = next;
            } else {
                break;
            }
        }
        let pick = |rs: Vec<IRule>| -> Option<Vec<IRule>> {
            let sorted = if let Some((_, hits)) = self.with_rs(&rs).trace_rules(lams, extra, w) {
                let mut ps: Vec<(usize, IRule)> =
                    hits.into_iter().zip(rs.iter().copied()).collect();
                ps.sort_by_key(|(h, r)| {
                    (*h == 0, std::cmp::Reverse(*h), r.arg.is_some(), r.qf, r.qb)
                });
                ps.into_iter().map(|(_, r)| r).collect()
            } else {
                rs.clone()
            };
            if self.with_rs(&sorted).verify_lean_fast(lams, extra, w) {
                Some(sorted)
            } else if self.with_rs(&rs).verify_lean_fast(lams, extra, w) {
                Some(rs)
            } else {
                None
            }
        };
        let orig = rules.clone();
        if rules.len() <= 32 {
            let mut i = 0;
            while i < rules.len() {
                let rm = rules.remove(i);
                if !self.with_rs(&rules).verify(lams, extra, w) {
                    rules.insert(i, rm);
                    i += 1;
                }
            }
            return pick(rules).or_else(|| {
                self.with_rs(&orig)
                    .verify_lean_fast(lams, extra, w)
                    .then_some(orig)
            });
        }
        if let Some(res) = pick(rules.clone()) {
            return Some(res);
        }
        if rules.len() <= 256 {
            let step = (rules.len() / 8).max(8);
            let mut i = 0;
            while i < rules.len() {
                let end = (i + step).min(rules.len());
                let mut cand = rules.clone();
                cand.drain(i..end);
                if self.with_rs(&cand).verify(lams, extra, w) {
                    rules = cand;
                } else {
                    i = end;
                }
            }
            return pick(rules);
        }
        None
    }
}

struct TraceSt {
    used: Vec<bool>,
    hits: Vec<usize>,
    vis: HashSet<SymKey>,
}

struct SymCtxI<'a> {
    a: &'a IAuto<'a>,
    memo: HashMap<SymKey, bool>,
    bud: usize,
    /// When true, mirrors Lean 4's unmemoized `checkSymI` with eager `tryAbs`.
    exact: bool,
}

impl<'a> SymCtxI<'a> {
    fn new(a: &'a IAuto<'a>, bud: usize, exact: bool) -> Self {
        Self {
            a,
            memo: HashMap::new(),
            bud,
            exact,
        }
    }

    fn chk(
        &mut self,
        fl: usize,
        sb: usize,
        env: &[Option<(usize, SE)>],
        t: &SchemeTerm,
        tgt: (usize, SE),
        nv: usize,
    ) -> bool {
        let (qm, sm) = tgt;
        if fl == 0 || self.bud == 0 {
            return false;
        }
        self.bud -= 1;
        let key =
            (!self.exact).then(|| (t as *const SchemeTerm as usize, sb, env.to_vec(), qm, sm));
        if let Some(k) = &key {
            if let Some(&c) = self.memo.get(k) {
                return c;
            }
        }
        let can_abs = self.a.can_abs(qm, sm);
        let eager_abs = self.exact
            && can_abs.is_some_and(|qa| self.chk(fl - 1, sb, env, t, (qa, SE::C(0)), nv));
        let ans = match t {
            Var(i) => self.a.var_ok(env, *i, qm, sm),
            Lam(body) => {
                let dir = !(qm == 0 && matches!(sm, SE::C(0) | SE::V(_, 0)))
                    && self.a.rs.iter().all(|r| {
                        (r.qf != qm)
                            || unify_i(r.kf, sm, nv).is_none_or(|(e0, e1, vs, nv2)| {
                                let nx = lam_env(r, e0, e1, vs, env);
                                self.chk(fl - 1, sb, &nx, body, (r.qb, r.kb.inst(e0, e1)), nv2)
                            })
                    });
                dir || eager_abs
                    || (!self.exact
                        && can_abs
                            .is_some_and(|qa| self.chk(fl - 1, sb, env, t, (qa, SE::C(0)), nv)))
            }
            App(f, a) => {
                let dir = self.a.rs.iter().any(|r| {
                    r.qb == qm
                        && match_rhs_fast(r, sm, env).into_iter().any(|(e0, e1)| {
                            self.chk(fl - 1, sb, env, f, (r.qf, r.kf.inst(e0, e1)), nv)
                                && r.arg.is_none_or(|(qa, ka)| {
                                    self.chk(fl - 1, sb, env, a, (qa, ka.inst(e0, e1)), nv)
                                })
                        })
                });
                dir || eager_abs
                    || (!self.exact
                        && can_abs
                            .is_some_and(|qa| self.chk(fl - 1, sb, env, t, (qa, SE::C(0)), nv)))
                    || (sb > 0
                        && env_vars(env, sm).into_iter().any(|v| {
                            [SE::C(0), SE::V(v, 1)].into_iter().all(|rp| {
                                let nx = psub(env, v, rp);
                                self.chk(fl - 1, sb - 1, &nx, t, (qm, sm.sub(v, rp)), nv)
                            })
                        }))
            }
        };
        if let Some(k) = key {
            if self.memo.len() < 16_384 {
                self.memo.insert(k, ans);
            }
        }
        ans
    }

    #[allow(clippy::too_many_arguments)]
    fn trace(
        &mut self,
        fl: usize,
        sb: usize,
        env: &[Option<(usize, SE)>],
        t: &SchemeTerm,
        tgt: (usize, SE),
        nv: usize,
        st: &mut TraceSt,
    ) {
        let (qm, sm) = tgt;
        if fl == 0
            || !st
                .vis
                .insert((t as *const SchemeTerm as usize, sb, env.to_vec(), qm, sm))
        {
            return;
        }
        let can_abs = self.a.can_abs(qm, sm);
        match t {
            Var(_) => {}
            Lam(body) => {
                let dir = !(qm == 0 && matches!(sm, SE::C(0) | SE::V(_, 0)))
                    && self.a.rs.iter().all(|r| {
                        (r.qf != qm)
                            || unify_i(r.kf, sm, nv).is_none_or(|(e0, e1, vs, nv2)| {
                                let nx = lam_env(r, e0, e1, vs, env);
                                self.chk(fl - 1, sb, &nx, body, (r.qb, r.kb.inst(e0, e1)), nv2)
                            })
                    });
                if dir {
                    for (idx, r) in self.a.rs.iter().enumerate() {
                        if r.qf == qm {
                            if let Some((e0, e1, vs, nv2)) = unify_i(r.kf, sm, nv) {
                                st.used[idx] = true;
                                let nx = lam_env(r, e0, e1, vs, env);
                                self.trace(
                                    fl - 1,
                                    sb,
                                    &nx,
                                    body,
                                    (r.qb, r.kb.inst(e0, e1)),
                                    nv2,
                                    st,
                                );
                            }
                        }
                    }
                } else if let Some(qa) = can_abs {
                    self.trace(fl - 1, sb, env, t, (qa, SE::C(0)), nv, st);
                }
            }
            App(f, a) => {
                let exprs = app_exprs(env, sm);
                for (idx, r) in self.a.rs.iter().enumerate() {
                    if r.qb != qm {
                        continue;
                    }
                    for (e0, e1) in match_rhs(r, sm, &exprs) {
                        if self.chk(fl - 1, sb, env, f, (r.qf, r.kf.inst(e0, e1)), nv)
                            && r.arg.is_none_or(|(qa, ka)| {
                                self.chk(fl - 1, sb, env, a, (qa, ka.inst(e0, e1)), nv)
                            })
                        {
                            st.used[idx] = true;
                            st.hits[idx] += 1;
                            self.trace(fl - 1, sb, env, f, (r.qf, r.kf.inst(e0, e1)), nv, st);
                            if let Some((qa, ka)) = r.arg {
                                self.trace(fl - 1, sb, env, a, (qa, ka.inst(e0, e1)), nv, st);
                            }
                            return;
                        }
                    }
                }
                if let Some(qa) = can_abs {
                    if self.chk(fl - 1, sb, env, t, (qa, SE::C(0)), nv) {
                        self.trace(fl - 1, sb, env, t, (qa, SE::C(0)), nv, st);
                        return;
                    }
                }
                if sb > 0 {
                    for v in env_vars(env, sm) {
                        if [SE::C(0), SE::V(v, 1)].into_iter().all(|rp| {
                            let nx = psub(env, v, rp);
                            self.chk(fl - 1, sb - 1, &nx, t, (qm, sm.sub(v, rp)), nv)
                        }) {
                            for rp in [SE::C(0), SE::V(v, 1)] {
                                let nx = psub(env, v, rp);
                                self.trace(fl - 1, sb - 1, &nx, t, (qm, sm.sub(v, rp)), nv, st);
                            }
                            return;
                        }
                    }
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_i(
    q: usize,
    bad_qs: Vec<usize>,
    abs_q: Option<usize>,
    nz_qs: Vec<usize>,
    target_q: usize,
    rules: Vec<IRule>,
    lams: usize,
    extra: usize,
    w: &SchemeTerm,
) -> Option<IndexedMarkKind> {
    let base = IAuto {
        q,
        bad_qs: &bad_qs,
        abs_q,
        nz_qs: &nz_qs,
        target_q,
        rs: &[],
    };
    if let Some(rs) = base.prune_and_check(rules.clone(), lams, extra, w) {
        return Some(IndexedMarkKind::Indexed {
            q_states: q,
            bad_qs,
            abs_q,
            nz_qs,
            target_q,
            rules: rs,
        });
    }
    if abs_q.is_some() {
        let no_abs = IAuto {
            abs_q: None,
            nz_qs: &[],
            ..base
        };
        if let Some(rs) = no_abs.prune_and_check(rules, lams, extra, w) {
            return Some(IndexedMarkKind::Indexed {
                q_states: q,
                bad_qs,
                abs_q: None,
                nz_qs: Vec::new(),
                target_q,
                rules: rs,
            });
        }
    }
    None
}

// ============================================================================
// Unified Search Orchestration (`find_indexed_mark_nodes` / `find_indexed_mark`)
// ============================================================================
fn collect_redexes(t: &SchemeTerm, cur: &mut String, out: &mut Vec<String>) {
    if out.len() >= 16 {
        return;
    }
    let kids: &[(char, &SchemeTerm)] = match t {
        Var(_) => &[],
        Lam(b) => &[('0', b)],
        App(f, a) => {
            if matches!(f.as_ref(), Lam(_)) {
                out.push(cur.clone());
            }
            &[('0', f), ('1', a)]
        }
    };
    for &(ch, s) in kids {
        cur.push(ch);
        collect_redexes(s, cur, out);
        cur.pop();
    }
}

fn leftmost_step(cur: &SchemeTerm) -> Option<(String, SchemeTerm)> {
    let (mut h, mut p) = (cur, String::from("r"));
    while let Lam(b) | App(b, _) = h {
        if matches!(h, App(f, _) if matches!(f.as_ref(), Lam(_))) {
            break;
        }
        p.push('0');
        h = b;
    }
    let next = contract(cur, &p)?;
    next.fits_budget(256).then_some((p, next))
}

fn try_strip(
    lid: u64,
    cur: &SchemeTerm,
    pre: &[String],
    ml: usize,
    me: usize,
    mut f: impl FnMut(&SchemeTerm, usize, usize) -> Option<IndexedMarkKind>,
) -> Option<IndexedMarkCert> {
    let mut cl = cur;
    for lams in 0..=ml {
        let mut ce = cl;
        for extra in 0..=me {
            if let Some(kind) = f(ce, lams, extra) {
                return Some(IndexedMarkCert {
                    lid,
                    pre: pre.to_vec(),
                    lams,
                    extra,
                    kind,
                });
            }
            let App(g, _) = ce else { break };
            ce = g;
        }
        let Lam(b) = cl else { break };
        cl = b;
    }
    None
}

const RATE_POLS: [Policy2; 8] = [
    PlainSub,
    MidClamp,
    MidClamp2,
    ParityClamp,
    SumShift(0),
    SumShift(1),
    SumShift(2),
    Sum1_2,
];

fn try_rate_on(lid: u64, cur: &SchemeTerm, pre: &[String], m: usize) -> Option<IndexedMarkCert> {
    try_strip(lid, cur, pre, m, m, |ce, _, _| {
        RATE_POLS
            .iter()
            .find(|&&p| verify_r(p, ce))
            .map(|&p| IndexedMarkKind::RateGuard(p))
    })
}

fn find_im(lid: u64, root: SchemeTerm, deep: bool) -> Option<IndexedMarkCert> {
    let (mut chain, mut cur, mut pre) =
        (vec![(Vec::new(), root.clone())], root.clone(), Vec::new());
    for _ in 0..6 {
        if let Some(c) = try_rate_on(lid, &cur, &pre, 4) {
            return Some(c);
        }
        let Some((p, nxt)) = leftmost_step(&cur) else {
            break;
        };
        pre.push(p);
        cur = nxt;
        chain.push((pre.clone(), cur.clone()));
    }
    if let Some(c) = try_rate_on(lid, &cur, &pre, 4) {
        return Some(c);
    }
    for (pre, cur) in chain.iter().take(3) {
        if let Some(c) = try_strip(lid, cur, pre, 1, 0, synth_templates) {
            return Some(c);
        }
    }
    type SynthFn = fn(&SchemeTerm, usize, usize) -> Option<IndexedMarkKind>;
    let engines: &[SynthFn] = if deep {
        &[synth_finite_fast, synth_finite_deep, synth_peel_gfp]
    } else {
        &[synth_finite_fast]
    };
    let idxs = [1usize, 0, 2];
    for &f in engines {
        for (k, &idx) in idxs.iter().enumerate() {
            if let Some((pre, cur)) = chain.get(idx) {
                if idxs[..k]
                    .iter()
                    .any(|&j| chain.get(j).is_some_and(|(_, p)| p == cur))
                {
                    continue;
                }
                if let Some(c) = try_strip(lid, cur, pre, 1, 0, f) {
                    return Some(c);
                }
            }
        }
    }
    if !root.fits_budget(256) {
        return None;
    }
    let (mut vis, mut paths, mut buf) =
        (HashSet::from([root.clone()]), Vec::new(), String::from("r"));
    collect_redexes(&root, &mut buf, &mut paths);
    for p in paths.into_iter().take(12) {
        let Some(next) = contract(&root, &p).filter(|n| n.fits_budget(256)) else {
            continue;
        };
        if vis.insert(next.clone()) {
            if let Some(c) = try_rate_on(lid, &next, &[p], 3) {
                return Some(c);
            }
        }
    }
    None
}

/// Search for a `Tag R` or `Tag I` indexed-mark divergence certificate on a closed `Node` slice.
pub fn find_indexed_mark_nodes(tree: &[Node]) -> Option<IndexedMarkCert> {
    find_im(0, nodes_to_term(tree)?, true)
}

/// Fast `Tag R` or `Tag I` search on `&[Node]` (rate-guard + templates + `synth_finite_fast`).
pub fn find_indexed_mark_fast_nodes(tree: &[Node]) -> Option<IndexedMarkCert> {
    find_im(0, nodes_to_term(tree)?, false)
}

/// Search for a `Tag R` or `Tag I` indexed-mark divergence certificate for closed natural rank `lid`.
pub fn find_indexed_mark(lid: u64) -> Option<IndexedMarkCert> {
    find_im(lid, decode_term(lid)?, true)
}

/// Fast `Tag R` or `Tag I` search for closed natural rank `lid` (skips deep GFP and peel GFP).
pub fn find_indexed_mark_fast(lid: u64) -> Option<IndexedMarkCert> {
    find_im(lid, decode_term(lid)?, false)
}
