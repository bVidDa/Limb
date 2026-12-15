//! Generalized indexed safe marking provers matching `lean/Theory/IndexedMarks.lean`
//! (`Tag R` rate-guard evaluator `GR2` + `Tag I` 2-variable indexed safe marking automata).
//! Pure Rust, `wasm32`-clean, zero floats, zero new crates, explicit budgets on every search.

mod gfp;
mod rate_guard;

use crate::rates::nodes_to_term;
use crate::schemes::{contract, decode_term, SchemeTerm};
use gfp::synth_finite;
use limb_codec::Node;
use rate_guard::verify_r;
use std::collections::{HashMap, HashSet};
use IExpr::{C, V0, V1};
use Policy2::{MidClamp, ParityClamp, PlainSub, SumShift};
use SchemeTerm::{App, Lam, Var};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Policy2 {
    PlainSub,
    SumShift(usize),
    MidClamp,
    ParityClamp,
}

impl Policy2 {
    pub(crate) fn is_sub(self) -> bool {
        matches!(self, PlainSub | SumShift(_))
    }

    fn label(self) -> &'static str {
        match self {
            PlainSub => "plain",
            MidClamp => "mid",
            ParityClamp => "parity",
            SumShift(1) => "sum1",
            SumShift(2) => "sum2",
            SumShift(_) => "sum0",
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

struct IAuto<'a> {
    q: usize,
    bad_qs: &'a [usize],
    abs_q: Option<usize>,
    nz_qs: &'a [usize],
    target_q: usize,
    rs: &'a [IRule],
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

    fn verify(&self, lams: usize, extra: usize, w: &SchemeTerm) -> bool {
        let ok = self.is_safe()
            && self.bad_qs.contains(&self.target_q)
            && (extra == 0
                || self.rs.iter().any(|r| {
                    r.qf == self.target_q
                        && r.kf.can_zero()
                        && r.arg.is_none()
                        && r.qb == self.target_q
                        && r.kb.can_zero()
                }));
        if !ok {
            return false;
        }
        let init = vec![Some((0, SE::C(0))); lams];
        [0, 4].into_iter().any(|sb| {
            let mut ctx = SymCtxI {
                a: self,
                memo: HashMap::new(),
                bud: 60_000,
            };
            ctx.chk(48, sb, &init, w, (self.target_q, SE::C(0)), 0)
        })
    }
}

struct SymCtxI<'a> {
    a: &'a IAuto<'a>,
    memo: HashMap<SymKey, bool>,
    bud: usize,
}

impl SymCtxI<'_> {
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
        let key: SymKey = (t as *const SchemeTerm as usize, sb, env.to_vec(), qm, sm);
        if let Some(&c) = self.memo.get(&key) {
            return c;
        }
        let can_abs = self
            .a
            .abs_q
            .filter(|&qa| self.a.nz_qs.contains(&qm) && !(qm == qa && sm == SE::C(0)));
        let vars = || {
            std::iter::once(sm)
                .chain(env.iter().flatten().map(|x| x.1))
                .filter_map(|s| match s {
                    SE::V(i, _) => Some(i),
                    _ => None,
                })
        };
        let ans = match t {
            Var(i) => matches!(
                env.get(*i),
                Some(Some((qv, sv)))
                    if (*qv == qm && *sv == sm)
                        || self.a.abs_q.is_some_and(|qa| {
                            *qv == qa && *sv == SE::C(0) && self.a.nz_qs.contains(&qm)
                        })
            ),
            Lam(body) => {
                let dir = !(qm == 0 && matches!(sm, SE::C(0) | SE::V(_, 0)))
                    && self.a.rs.iter().all(|r| {
                        (r.qf != qm)
                            || unify_i(r.kf, sm, nv).is_none_or(|(e0, e1, vs, nv2)| {
                                let mut nx = vec![r.arg.map(|(qa, ka)| (qa, ka.inst(e0, e1)))];
                                nx.extend(
                                    vs.map_or_else(|| env.to_vec(), |(v, rp)| psub(env, v, rp)),
                                );
                                self.chk(fl - 1, sb, &nx, body, (r.qb, r.kb.inst(e0, e1)), nv2)
                            })
                    });
                dir || can_abs.is_some_and(|qa| self.chk(fl - 1, sb, env, t, (qa, SE::C(0)), nv))
            }
            App(f, a) => {
                let mut exprs = vec![SE::C(0), SE::C(1), SE::C(2), sm];
                for x in env
                    .iter()
                    .flatten()
                    .map(|p| p.1)
                    .chain(vars().map(|v| SE::V(v, 0)))
                {
                    if !exprs.contains(&x) {
                        exprs.push(x);
                    }
                }
                let dir = self.a.rs.iter().any(|r| {
                    r.qb == qm
                        && match_rhs(r, sm, &exprs).into_iter().any(|(e0, e1)| {
                            self.chk(fl - 1, sb, env, f, (r.qf, r.kf.inst(e0, e1)), nv)
                                && r.arg.is_none_or(|(qa, ka)| {
                                    self.chk(fl - 1, sb, env, a, (qa, ka.inst(e0, e1)), nv)
                                })
                        })
                });
                dir || can_abs.is_some_and(|qa| self.chk(fl - 1, sb, env, t, (qa, SE::C(0)), nv))
                    || (sb > 0
                        && vars().any(|v| {
                            [SE::C(0), SE::V(v, 1)].into_iter().all(|rp| {
                                self.chk(
                                    fl - 1,
                                    sb - 1,
                                    &psub(env, v, rp),
                                    t,
                                    (qm, sm.sub(v, rp)),
                                    nv,
                                )
                            })
                        }))
            }
        };
        if self.memo.len() < 16_384 {
            self.memo.insert(key, ans);
        }
        ans
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_i(
    q: usize,
    bad_qs: Vec<usize>,
    abs_q: Option<usize>,
    nz_qs: Vec<usize>,
    target_q: usize,
    mut rules: Vec<IRule>,
    lams: usize,
    extra: usize,
    w: &SchemeTerm,
) -> Option<IndexedMarkKind> {
    let chk = |rs: &[IRule]| {
        IAuto {
            q,
            bad_qs: &bad_qs,
            abs_q,
            nz_qs: &nz_qs,
            target_q,
            rs,
        }
        .verify(lams, extra, w)
    };
    if !chk(&rules) {
        return None;
    }
    if rules.len() <= 24 {
        let mut i = 0;
        while i < rules.len() {
            let rm = rules.remove(i);
            if !chk(&rules) {
                rules.insert(i, rm);
                i += 1;
            }
        }
    }
    Some(IndexedMarkKind::Indexed {
        q_states: q,
        bad_qs,
        abs_q,
        nz_qs,
        target_q,
        rules,
    })
}

// ============================================================================
// Engine 3 (`Tag I`): 2-Variable Counter-Closure Templates
// ============================================================================
fn parse_ie(s: &str) -> IExpr {
    let n = s[1..].parse().unwrap();
    match &s[..1] {
        "c" => C(n),
        "x" => V0(n),
        _ => V1(n),
    }
}

fn parse_rules(s: &str) -> Vec<IRule> {
    s.split(';')
        .map(|r| {
            let p: Vec<_> = r.split(',').collect();
            let arg = (p[2] != "-").then(|| {
                let (q, k) = p[2].split_once(':').unwrap();
                (q.parse().unwrap(), parse_ie(k))
            });
            IRule {
                qf: p[0].parse().unwrap(),
                kf: parse_ie(p[1]),
                arg,
                qb: p[3].parse().unwrap(),
                kb: parse_ie(p[4]),
            }
        })
        .collect()
}

const PEEL_R: &str =
    "1,c0,0:c0,1,c0;1,c0,-,1,c0;2,x1,-,2,x0;2,c0,2:c0,1,c0;2,c0,1:c0,1,c0;2,c0,2:x1,2,x0";
const POLY_K_R: &str = "1,c0,0:c0,1,c0;1,c0,-,1,c0;3,x0,-,2,x0;4,c0,3:x0,2,x0;2,y0,3:x0,2,x0;2,c0,1:c0,1,c0;2,c0,2:c0,1,c0;2,c0,2:x1,2,x0;2,x1,4:c0,2,x0;2,x1,2:x0,2,x0";
const NEUT_R: &str = concat!(
    "0,c0,-,0,c0;0,c0,1:c0,1,c0;0,c1,-,0,c0;1,c0,0:c0,1,c0;1,c0,-,1,c0;8,c0,0:c0,1,c0;",
    "2,c0,1:c0,1,c0;2,c0,0:c0,0,c0;2,c0,0:c1,0,c0;2,c0,2:c0,8,c0;2,c0,5:c0,8,c0;2,c0,4:c0,1,c0;",
    "2,c0,5:c2,1,c0;2,c0,3:x0,1,c0;2,c0,6:x0,1,c0;2,x1,-,6,x0;5,c0,1:c0,1,c0;5,c0,0:c0,9,c0;",
    "5,c0,5:c1,8,c0;5,c0,5:c4,1,c0;5,c0,4:x1,1,c0;5,c0,2:x1,1,c0;5,c1,0:c0,4,c0;4,c0,1:c0,1,c0;",
    "4,c0,5:c2,1,c0;4,c0,3:x0,1,c0;4,c0,6:x0,1,c0;4,c0,-,9,c0;4,x1,-,3,x0;5,c2,1:c0,1,c0;",
    "5,c2,5:c3,1,c0;5,c2,4:x1,1,c0;5,c2,2:x1,1,c0;5,c2,0:c0,9,c1;5,c3,9:c0,3,c1;5,c4,-,5,c2;",
    "3,x0,1:c0,1,c0;3,x0,3:x1,1,c0;3,x0,3:y0,1,c0;3,x0,6:y0,1,c0;3,x0,-,9,x0;6,x0,1:c0,1,c0;",
    "6,x0,7:x0,1,c0;6,x0,4:y1,1,c0;6,x0,2:y1,1,c0;6,x0,0:c0,9,x1;6,x0,9:y0,9,x1;7,x0,9:x0,3,x1;",
    "9,c0,1:c0,1,c0;9,c0,-,0,c0;9,x1,1:c0,1,c0;9,x1,-,9,x0"
);

fn synth_templates(w: &SchemeTerm, lams: usize, extra: usize) -> Option<IndexedMarkKind> {
    let peel = parse_rules(PEEL_R);
    let mut peel_v = peel.clone();
    peel_v.extend(parse_rules("0,c0,-,0,c0;0,c0,1:c0,1,c0"));
    let poly_k = parse_rules(POLY_K_R);
    let templates = [
        (3, vec![1], Some(1), vec![1, 2], 1, peel),
        (3, vec![1], Some(1), vec![1, 2], 1, peel_v),
        (5, vec![1], None, vec![], 1, poly_k.clone()),
        (5, vec![1], Some(1), vec![1, 2, 3, 4], 1, poly_k),
    ];
    for (q, bq, aq, nz, tq, rs) in templates {
        if let Some(k) = finalize_i(q, bq, aq, nz, tq, rs, lams, extra, w) {
            return Some(k);
        }
    }
    if lams == 0
        && extra == 0
        && matches!(w, App(f, a) if matches!(f.as_ref(), Lam(_)) && matches!(a.as_ref(), Lam(_)))
    {
        return finalize_i(
            10,
            vec![1, 8],
            None,
            vec![],
            8,
            parse_rules(NEUT_R),
            lams,
            extra,
            w,
        );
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
    while let App(f, _) = h {
        if matches!(f.as_ref(), Lam(_)) {
            break;
        }
        p.push('0');
        h = f;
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

fn try_rate_on(
    lid: u64,
    cur: &SchemeTerm,
    pre: &[String],
    ml: usize,
    me: usize,
) -> Option<IndexedMarkCert> {
    const POLS: [Policy2; 6] = [
        PlainSub,
        MidClamp,
        ParityClamp,
        SumShift(0),
        SumShift(1),
        SumShift(2),
    ];
    try_strip(lid, cur, pre, ml, me, |ce, _, _| {
        POLS.iter()
            .find(|&&p| verify_r(p, ce))
            .map(|&p| IndexedMarkKind::RateGuard(p))
    })
}

fn find_im(lid: u64, root: SchemeTerm) -> Option<IndexedMarkCert> {
    let mut chain = vec![(Vec::new(), root.clone())];
    {
        let (mut cur, mut pre) = (root.clone(), Vec::new());
        for _ in 0..6 {
            if let Some(c) = try_rate_on(lid, &cur, &pre, 4, 4) {
                return Some(c);
            }
            let Some((p, nxt)) = leftmost_step(&cur) else {
                break;
            };
            pre.push(p);
            cur = nxt;
            chain.push((pre.clone(), cur.clone()));
        }
        if let Some(c) = try_rate_on(lid, &cur, &pre, 4, 4) {
            return Some(c);
        }
    }
    for (pre, cur) in chain.iter().take(3) {
        if let Some(c) = try_strip(lid, cur, pre, 1, 0, synth_templates) {
            return Some(c);
        }
    }
    if let Some((pre, cur)) = chain.get(1).or_else(|| chain.first()) {
        if let Some(c) = try_strip(lid, cur, pre, 0, 0, synth_finite) {
            return Some(c);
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
            if let Some(c) = try_rate_on(lid, &next, &[p], 3, 3) {
                return Some(c);
            }
        }
    }
    None
}

/// Search for a `Tag R` or `Tag I` indexed-mark divergence certificate on a closed `Node` slice.
pub fn find_indexed_mark_nodes(tree: &[Node]) -> Option<IndexedMarkCert> {
    find_im(0, nodes_to_term(tree)?)
}

/// Search for a `Tag R` or `Tag I` indexed-mark divergence certificate for closed natural rank `lid`.
pub fn find_indexed_mark(lid: u64) -> Option<IndexedMarkCert> {
    find_im(lid, decode_term(lid)?)
}
