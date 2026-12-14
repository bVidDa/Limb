//! Counter-closure safe marking provers matching `lean/Theory/CounterMarks.lean` (`Tag G` + `Tag P`).
//! Pure Rust, `wasm32`-clean, zero floats, zero new crates.

use crate::rates::nodes_to_term;
use crate::schemes::{contract, decode_term, SchemeTerm};
use limb_codec::Node;
use std::collections::{HashMap, HashSet, VecDeque};
use CExpr::{C, S};
use RateGuardPolicy::{MidClamp, Plain, SumGuard};
use SchemeTerm::{App, Lam, Var};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RateGuardPolicy {
    Plain,
    SumGuard,
    MidClamp,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CExpr {
    C(usize),
    S(usize),
}

impl CExpr {
    fn inst(self, n: SE) -> SE {
        match (self, n) {
            (C(k), _) => SE::C(k),
            (S(k), SE::C(m)) => SE::C(m + k),
            (S(k), SE::V(i, o)) => SE::V(i, o + k),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CounterRule {
    pub qf: usize,
    pub kf: CExpr,
    pub arg: Option<(usize, CExpr)>,
    pub qb: usize,
    pub kb: CExpr,
}
type CArg = Option<(usize, CExpr)>;
const fn rl(qf: usize, kf: CExpr, arg: CArg, qb: usize, kb: CExpr) -> CounterRule {
    CounterRule {
        qf,
        kf,
        arg,
        qb,
        kb,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CounterMarkKind {
    RateGuard(RateGuardPolicy),
    MaxDepth,
    Pushdown {
        q_states: usize,
        rules: Vec<CounterRule>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CounterMarkCert {
    pub lid: u64,
    pub pre: Vec<String>,
    pub lams: usize,
    pub extra: usize,
    pub kind: CounterMarkKind,
}

impl CounterMarkCert {
    fn fmt_with(&self, head: &str) -> String {
        let pre = if self.pre.is_empty() {
            "-".into()
        } else {
            self.pre.join(",")
        };
        let (l, e) = (self.lams, self.extra);
        let ce = |x: CExpr| match x {
            C(k) => format!("c{k}"),
            S(k) => format!("s{k}"),
        };
        let tail = match &self.kind {
            CounterMarkKind::RateGuard(Plain) => "plain".into(),
            CounterMarkKind::RateGuard(SumGuard) => "sum".into(),
            CounterMarkKind::RateGuard(MidClamp) => "mid".into(),
            CounterMarkKind::MaxDepth => "max".into(),
            CounterMarkKind::Pushdown { q_states, rules } => {
                let s = if rules.is_empty() {
                    "-".into()
                } else {
                    rules
                        .iter()
                        .map(|r| {
                            let a = r
                                .arg
                                .map_or_else(|| "-".into(), |(q, k)| format!("{q}:{}", ce(k)));
                            format!("{},{},{a},{},{}", r.qf, ce(r.kf), r.qb, ce(r.kb))
                        })
                        .collect::<Vec<_>>()
                        .join(";")
                };
                format!("{q_states} {s}")
            }
        };
        format!("{head} {pre} {l} {e} {tail}")
    }
    pub fn format_lean(&self) -> String {
        let t = if matches!(self.kind, CounterMarkKind::RateGuard(_)) {
            "G"
        } else {
            "P"
        };
        self.fmt_with(&format!("{t} {}", self.lid))
    }
    pub fn format_blc(&self, blc: &str) -> String {
        let t = if matches!(self.kind, CounterMarkKind::RateGuard(_)) {
            "G"
        } else {
            "P"
        };
        self.fmt_with(&format!("BC {t} {blc}"))
    }
}
pub fn format_counter_mark_batch(certs: &[CounterMarkCert]) -> String {
    certs
        .iter()
        .map(|c| format!("{}\n", c.format_lean()))
        .collect()
}

#[derive(Clone, PartialEq, Eq)]
struct RLin(usize, Vec<usize>);
const fn rc(c: usize) -> RLin {
    RLin(c, Vec::new())
}
fn radd(a: &RLin, b: &RLin) -> RLin {
    RLin(a.0 + b.0, [a.1.as_slice(), b.1.as_slice()].concat())
}
#[derive(Clone, PartialEq, Eq)]
enum GArg {
    Quiet,
    Fixed(RLin, usize),
    Sym(usize, RLin),
}
struct GCtx<'a>(RateGuardPolicy, &'a [RLin]);
impl GCtx<'_> {
    fn le(&self, lhs: &RLin, rhs: &RLin) -> bool {
        let mut cur = rhs.clone();
        for _ in 0..=self.1.len() * 3 + 2 {
            let mut rem = cur.1.clone();
            if lhs.0 <= cur.0
                && lhs.1.iter().all(|x| {
                    rem.iter()
                        .position(|y| y == x)
                        .map(|i| rem.remove(i))
                        .is_some()
                })
            {
                return true;
            }
            let pick = cur
                .1
                .iter()
                .find(|&&v| !lhs.1.contains(&v) && v < self.1.len())
                .or_else(|| cur.1.iter().find(|&&v| v < self.1.len()));
            let Some(&v) = pick else { return false };
            let mut nxt = rc(cur.0);
            for w in cur.1 {
                if w == v {
                    nxt = radd(&nxt, &self.1[v]);
                } else {
                    nxt.1.push(w);
                }
            }
            cur = nxt;
        }
        false
    }

    fn arg(
        &self,
        lim: &RLin,
        d: usize,
        env: &[Option<(RLin, usize)>],
        t: &SchemeTerm,
    ) -> Option<GArg> {
        use GArg::{Fixed, Quiet, Sym};
        let (z, one, mc) = (rc(0), rc(1), self.0 == MidClamp);
        match t {
            Var(i) if *i == d => Some(Sym(0, z)),
            Var(i) if *i < d => None,
            Var(i) => {
                let (rv, k) = env.get(i - d - 1)?.as_ref()?;
                Some(if *rv == z && *k == 0 {
                    Quiet
                } else {
                    Fixed(rv.clone(), *k)
                })
            }
            Lam(b) => match self.arg(lim, d + 1, env, b)? {
                Quiet => Some(Quiet),
                Fixed(rv, k) => Some(Fixed(rv, k + 1)),
                Sym(p, m) if m == z => Some(Sym(p + 1, z)),
                Sym(0, m) if m == one => Some(Sym(0, z)),
                Sym(..) => None,
            },
            App(f, a) => match self.arg(lim, d, env, f)? {
                Quiet => Some(Quiet),
                Fixed(rv, k) if k > 0 => Some(Fixed(rv, k - 1)),
                Sym(p, m) if p > 0 && m == z => Some(Sym(p - 1, z)),
                Sym(0, m) if m == z => self.le(&one, lim).then_some(Sym(0, one)),
                Sym(0, m) if mc => match self.arg(lim, d, env, a)? {
                    Sym(1, ma) if ma == z && self.le(&one, &m) => {
                        let m1 = RLin(m.0 + 1, m.1);
                        self.le(&m1, lim).then_some(Sym(0, m1))
                    }
                    _ => None,
                },
                Fixed(rv, 0) if self.le(&one, &rv) => match self.arg(lim, d, env, a)? {
                    Quiet => Some(Quiet),
                    Sym(0, m) if m == z && self.le(&rv, lim) => Some(Sym(0, rv)),
                    Sym(1, m) if m == z && !mc && rv.0 >= 1 => {
                        let pr = RLin(rv.0 - 1, rv.1.clone());
                        (self.le(&one, &pr) && self.le(&rv, &RLin(lim.0 + 1, lim.1.clone())))
                            .then_some(Sym(0, pr))
                    }
                    Sym(0, m) if m != z && !mc => {
                        let mr = radd(&m, &rv);
                        self.le(&mr, lim).then_some(Sym(0, mr))
                    }
                    _ => None,
                },
                _ => None,
            },
        }
    }

    fn eval(
        &self,
        fuel: usize,
        env: &[Option<(RLin, usize)>],
        t: &SchemeTerm,
    ) -> Option<(RLin, usize)> {
        let (z, one) = (rc(0), rc(1));
        if fuel == 0 {
            return None;
        }
        match t {
            Var(i) => env.get(*i)?.clone(),
            Lam(body) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                if let Some((rv, k)) = self.eval(fuel - 1, &nx, body) {
                    return Some(if rv == z && k == 0 {
                        (z, 0)
                    } else {
                        (rv, k + 1)
                    });
                }
                let mut cs = vec![one.clone()];
                for RLin(c, vs) in env.iter().flatten().map(|o| &o.0) {
                    let r = RLin(*c, vs.clone());
                    cs.extend([
                        r.clone(),
                        RLin(c + 1, vs.clone()),
                        radd(&r, &r),
                        RLin(c.saturating_sub(1), vs.clone()),
                    ]);
                }
                cs.into_iter().find_map(|rv| {
                    let valid = rv.1.iter().all(|&v| v < self.1.len()) && self.le(&one, &rv);
                    nx[0] = Some((rc(0), 0));
                    if !valid || self.eval(fuel - 1, &nx, body) != Some((rc(0), 0)) {
                        return None;
                    }
                    let mut lbs2 = self.1.to_vec();
                    let lb = match (self.0, rv.0) {
                        (SumGuard, c) if c >= 1 => RLin(c - 1, rv.1.clone()),
                        (SumGuard, _) => rv.clone(),
                        (_, c) => rc(usize::from(c == 0)),
                    };
                    lbs2.push(lb);
                    nx[0] = Some((RLin(usize::from(rv.0 >= 1), vec![self.1.len()]), 0));
                    let ok = GCtx(self.0, &lbs2).eval(fuel - 1, &nx, body) == Some((rc(0), 0));
                    (ok && self.arg(&rv, 0, env, body) == Some(GArg::Sym(0, rv.clone())))
                        .then_some((rv, 0))
                })
            }
            App(f, a) => {
                let (rf, kf) = self.eval(fuel - 1, env, f)?;
                if rf == z && kf == 0 {
                    return Some((z, 0));
                }
                if kf > 0 {
                    return Some((rf, kf - 1));
                }
                self.le(&one, &rf).then_some(())?;
                let (ra, ka) = self.eval(fuel - 1, env, a)?;
                if ra == z && ka == 0 {
                    return Some((z, 0));
                }
                let ok = match self.0 {
                    Plain => true,
                    SumGuard => ra == z || self.le(&rf, &RLin(ra.0 + ka, ra.1.clone())),
                    MidClamp => {
                        ka == 0 || ra == z || self.le(&rf, &rc(ka)) || self.le(&rc(ka + 1), &ra)
                    }
                };
                if !ok {
                    return None;
                }
                match (ka, self.le(&rc(ka + 1), &rf), self.0) {
                    (0, _, _) => Some((z, 0)),
                    (_, true, MidClamp) if ra == z => Some((z, 0)),
                    (_, true, MidClamp) | (1, false, MidClamp) if self.le(&one, &ra) => {
                        Some((ra, 0))
                    }
                    (_, true, MidClamp) => None,
                    (_, true, _) => Some((z, 0)),
                    (_, false, _) if rf.1.is_empty() && rf.0 <= ka => Some((ra, ka - rf.0)),
                    _ => None,
                }
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MA {
    C(usize),
    V(usize, usize, usize),
}
#[derive(Clone, PartialEq, Eq)]
enum MV {
    Div,
    M(Vec<MA>),
}
fn ma_dec(a: MA) -> MA {
    match a {
        MA::C(n) => MA::C(n.saturating_sub(1)),
        MA::V(i, p, m) => MA::V(i, p, m + 1),
    }
}
fn ma_pos(a: MA) -> bool {
    matches!(a, MA::C(n) if n > 0) || matches!(a, MA::V(_, p, m) if m < p)
}
fn ma_le(a: MA, b: MA) -> bool {
    match (a, b) {
        (MA::C(x), MA::C(y)) => x <= y,
        (MA::C(0), MA::V(..)) => true,
        (MA::C(x), MA::V(_, p, m)) => x + m <= p,
        (MA::V(i, p, m), MA::V(j, q, n)) => i == j && p + n <= q + m,
        _ => false,
    }
}
fn chk_lam_max(fuel: usize, env: &[Option<MV>], body: &SchemeTerm, nv: usize, ts: &[MA]) -> bool {
    let mut e = vec![Some(MV::M(vec![MA::C(0)]))];
    e.extend_from_slice(env);
    let dec: Vec<_> = ts.iter().copied().map(ma_dec).collect();
    let ok0 = if ts.iter().copied().any(ma_pos) {
        eval_max(fuel, &e, body, Some(&MV::M(dec.clone())), nv).is_some()
    } else {
        ts.iter().all(|a| *a == MA::C(0)) && eval_max(fuel, &e, body, Some(&MV::Div), nv).is_some()
    };
    let (mut t1, va, mut t2) = (dec.clone(), MA::V(nv, 2, 0), dec);
    t1.push(MA::C(0));
    t2.push(ma_dec(va));
    let mut run = |v: MV, t: MV, n: usize| {
        e[0] = Some(v);
        eval_max(fuel, &e, body, Some(&t), n).is_some()
    };
    ok0 && run(MV::M(vec![MA::C(1)]), MV::M(t1), nv) && run(MV::M(vec![va]), MV::M(t2), nv + 1)
}

fn eval_max(
    fuel: usize,
    env: &[Option<MV>],
    t: &SchemeTerm,
    tgt: Option<&MV>,
    nv: usize,
) -> Option<MV> {
    let fin = |v: MV| match (tgt, &v) {
        (None, _) => Some(v),
        (Some(u), MV::Div) => Some(u.clone()),
        (Some(MV::M(ys)), MV::M(xs)) if xs.iter().all(|&x| ys.iter().any(|&y| ma_le(x, y))) => {
            Some(MV::M(ys.clone()))
        }
        _ => None,
    };
    match (fuel, t) {
        (0, _) => None,
        (_, Var(i)) => fin(env.get(*i)?.clone()?),
        (_, Lam(body)) => match tgt {
            Some(MV::Div) => None,
            Some(MV::M(ts)) => chk_lam_max(fuel - 1, env, body, nv, ts).then(|| MV::M(ts.clone())),
            None => {
                let mut e = vec![None];
                e.extend_from_slice(env);
                let mut cand = Vec::new();
                if let Some(MV::M(xs)) = eval_max(fuel - 1, &e, body, None, nv) {
                    cand.push(if xs.is_empty() {
                        vec![MA::C(1)]
                    } else {
                        xs.into_iter()
                            .map(|a| match a {
                                MA::C(n) => MA::C(n + 1),
                                MA::V(i, p, 0) => MA::V(i, p + 1, 0),
                                MA::V(i, p, m) => MA::V(i, p, m - 1),
                            })
                            .collect()
                    });
                }
                cand.extend((0..=2).map(|c| vec![MA::C(c)]));
                cand.into_iter()
                    .find(|ts| chk_lam_max(fuel - 1, env, body, nv, ts))
                    .map(MV::M)
            }
        },
        (_, App(f, a)) => match eval_max(fuel - 1, env, f, None, nv)? {
            MV::Div => fin(MV::Div),
            MV::M(mut xs) => {
                match eval_max(fuel - 1, env, a, None, nv)? {
                    MV::Div => xs.push(MA::C(0)),
                    MV::M(ys) => xs.extend(ys),
                }
                if xs.iter().all(|x| *x == MA::C(0)) {
                    fin(MV::Div)
                } else if xs.iter().copied().any(ma_pos) {
                    fin(MV::M(xs.into_iter().map(ma_dec).collect()))
                } else {
                    None
                }
            }
        },
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum SE {
    C(usize),
    V(usize, usize),
}
impl SE {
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
struct SymCtx<'a>(&'a [CounterRule], HashMap<SymKey, bool>);
impl SymCtx<'_> {
    fn chk(
        &mut self,
        fuel: usize,
        sb: usize,
        env: &[Option<(usize, SE)>],
        t: &SchemeTerm,
        tgt: (usize, SE),
        nv: usize,
    ) -> bool {
        let (qm, sm) = tgt;
        if fuel == 0 {
            return false;
        }
        let key: SymKey = (t as *const SchemeTerm as usize, sb, env.to_vec(), qm, sm);
        if let Some(&c) = self.1.get(&key) {
            return c;
        }
        let vars = || {
            std::iter::once(sm)
                .chain(env.iter().flatten().map(|x| x.1))
                .filter_map(|s| match s {
                    SE::V(i, _) => Some(i),
                    _ => None,
                })
        };
        let ans = match t {
            Var(i) => matches!(env.get(*i), Some(Some((qv, sv))) if *qv == qm && *sv == sm),
            Lam(body) => {
                !(qm == 0 && matches!(sm, SE::C(0) | SE::V(_, 0)))
                    && self.0.iter().all(|r| {
                        let uni = match (r.qf == qm, r.kf, sm) {
                            (true, C(a), SE::C(b)) if a == b => Some((SE::V(nv, 0), None, nv + 1)),
                            (true, C(a), SE::V(v, b)) if b <= a => {
                                Some((SE::V(nv, 0), Some((v, SE::C(a - b))), nv + 1))
                            }
                            (true, S(a), SE::C(b)) if a <= b => Some((SE::C(b - a), None, nv)),
                            (true, S(a), SE::V(v, b)) if a <= b => {
                                Some((SE::V(v, b - a), None, nv))
                            }
                            (true, S(a), SE::V(v, b)) => {
                                Some((SE::V(nv, 0), Some((v, SE::V(nv, a - b))), nv + 1))
                            }
                            _ => None,
                        };
                        uni.is_none_or(|(ne, vs, nv2)| {
                            let mut nx = vec![r.arg.map(|(qa, ka)| (qa, ka.inst(ne)))];
                            nx.extend(vs.map_or_else(|| env.to_vec(), |(v, rp)| psub(env, v, rp)));
                            self.chk(fuel - 1, sb, &nx, body, (r.qb, r.kb.inst(ne)), nv2)
                        })
                    })
            }
            App(f, a) => {
                let dir = self.0.iter().any(|r| {
                    let nes: Vec<_> = match (r.qb == qm, r.kb, sm) {
                        (true, C(x), SE::C(y)) if x == y => [SE::C(0), SE::C(1), SE::C(2)]
                            .into_iter()
                            .chain(vars().map(|i| SE::V(i, 0)))
                            .collect(),
                        (true, S(x), SE::C(y)) if x <= y => vec![SE::C(y - x)],
                        (true, S(x), SE::V(i, y)) if x <= y => vec![SE::V(i, y - x)],
                        _ => vec![],
                    };
                    nes.into_iter().any(|ne| {
                        self.chk(fuel - 1, sb, env, f, (r.qf, r.kf.inst(ne)), nv)
                            && r.arg.is_none_or(|(qa, ka)| {
                                self.chk(fuel - 1, sb, env, a, (qa, ka.inst(ne)), nv)
                            })
                    })
                });
                dir || (sb > 0
                    && vars().any(|v| {
                        [SE::C(0), SE::V(v, 1)].into_iter().all(|rp| {
                            self.chk(
                                fuel - 1,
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
        if self.1.len() < 32_768 {
            self.1.insert(key, ans);
        }
        ans
    }
}

fn verify_p(q: usize, rs: &[CounterRule], lams: usize, extra: usize, w: &SchemeTerm) -> bool {
    let safe = q >= 2
        && rs.contains(&rl(1, C(0), Some((0, C(0))), 1, C(0)))
        && (extra == 0 || rs.contains(&rl(1, C(0), None, 1, C(0))))
        && rs.iter().all(|r| {
            r.qf < q
                && r.qb < q
                && r.arg.is_none_or(|(qa, _)| qa < q)
                && (!(r.qf == 0 && matches!(r.kf, C(0) | S(0)))
                    || (r.qb == 0 && (r.kb == C(0) || (r.kf == S(0) && r.kb == S(0))))
                    || r.arg == Some((1, C(0))))
        });
    let init = vec![Some((0, SE::C(0))); lams];
    safe && [0, 4]
        .into_iter()
        .any(|sb| SymCtx(rs, HashMap::new()).chk(48, sb, &init, w, (1, SE::C(0)), 0))
}

fn var_pred(t: &SchemeTerm, d: usize, closed: bool) -> bool {
    match t {
        Var(i) => (closed && *i < d) || (!closed && *i == d),
        Lam(b) => var_pred(b, d + 1, closed),
        App(f, a) if closed => var_pred(f, d, true) && var_pred(a, d, true),
        App(f, a) => var_pred(f, d, false) || var_pred(a, d, false),
    }
}

fn collect_sites(t: &SchemeTerm, out: &mut Vec<(SchemeTerm, Option<SchemeTerm>)>) {
    match t {
        Var(_) => {}
        App(f, a) => {
            collect_sites(f, out);
            collect_sites(a, out);
        }
        Lam(b) => {
            if var_pred(b, 0, false) && var_pred(t, 0, true) {
                let inn = match b.as_ref() {
                    Lam(ib) if var_pred(ib, 0, false) => Some(ib.as_ref().clone()),
                    _ => None,
                };
                if !out.iter().any(|p| p.0 == **b) {
                    out.push((b.as_ref().clone(), inn));
                }
            }
            collect_sites(b, out);
        }
    }
}

fn mce(ce: CExpr, s: SE) -> Option<Option<SE>> {
    match (ce, s) {
        (C(a), SE::C(b)) if a == b => Some(None),
        (S(a), SE::C(b)) if a <= b => Some(Some(SE::C(b - a))),
        (S(a), SE::V(i, o)) if a <= o => Some(Some(SE::V(i, o - a))),
        _ => None,
    }
}

type PRes = HashMap<(usize, SE), Vec<usize>>;
struct EvCtx<'a>(&'a [CounterRule], &'a [usize], Option<&'a SchemeTerm>);
impl EvCtx<'_> {
    fn eval(&self, env: &[Option<(usize, SE)>], t: &SchemeTerm) -> PRes {
        let mut res: PRes = HashMap::new();
        let mut put = |m, u: Vec<usize>| {
            let e = res.entry(m).or_insert_with(|| u.clone());
            if u.len() < e.len() {
                *e = u;
            }
        };
        match t {
            Var(i) => {
                if let Some(&Some(m)) = env.get(*i) {
                    put(m, vec![]);
                }
            }
            Lam(b) if !var_pred(b, 0, false) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                for ((q, s), u) in self.eval(&nx, b) {
                    if q == 1 && s == SE::C(0) {
                        put((1, SE::C(0)), u.clone());
                    }
                    if self.1.contains(&q) {
                        put(
                            (
                                q,
                                match s {
                                    SE::C(k) => SE::C(k + 1),
                                    SE::V(i, o) => SE::V(i, o + 1),
                                },
                            ),
                            u,
                        );
                    }
                }
            }
            Lam(b) if self.2 == Some(b.as_ref()) => put((2, SE::C(0)), vec![]),
            Lam(_) => {}
            App(f, a) => {
                let fs = self.eval(env, f);
                if fs.is_empty() {
                    return res;
                }
                let as_ = self.eval(env, a);
                for ((qf, sf), uf) in &fs {
                    for (ri, r) in self.0.iter().enumerate().filter(|x| x.1.qf == *qf) {
                        let Some(nf) = mce(r.kf, *sf) else { continue };
                        let mut add = |ua: &[usize], ne: SE| {
                            let mut u = uf.clone();
                            u.extend_from_slice(ua);
                            u.push(ri);
                            put((r.qb, r.kb.inst(ne)), u);
                        };
                        let Some((qa, ka)) = r.arg else {
                            add(&[], nf.unwrap_or(SE::C(0)));
                            continue;
                        };
                        for ((_, sa), ua) in as_.iter().filter(|x| x.0 .0 == qa) {
                            match (nf, mce(ka, *sa)) {
                                (Some(x), Some(Some(y))) if x == y => add(ua, x),
                                (Some(x), Some(None)) | (None, Some(Some(x))) => add(ua, x),
                                (None, Some(None)) => add(ua, SE::C(0)),
                                _ => {}
                            }
                        }
                    }
                }
            }
        }
        res
    }
    fn used(
        &self,
        outer: Option<(usize, SE)>,
        body: &SchemeTerm,
        r: CounterRule,
    ) -> Option<Vec<usize>> {
        let ne = SE::V(0, 0);
        let mut env = vec![r.arg.map(|(qa, ka)| (qa, ka.inst(ne)))];
        env.extend(outer.map(Some));
        self.eval(&env, body).remove(&(r.qb, r.kb.inst(ne)))
    }
}

fn finalize_p(
    q: usize,
    mut rs: Vec<CounterRule>,
    l: usize,
    e: usize,
    w: &SchemeTerm,
) -> Option<(usize, Vec<CounterRule>)> {
    verify_p(q, &rs, l, e, w).then(|| {
        let mut i = 0;
        while i < rs.len() {
            let rm = rs.remove(i);
            if !verify_p(q, &rs, l, e, w) {
                rs.insert(i, rm);
                i += 1;
            }
        }
        (q, rs)
    })
}

fn synth_p(w: &SchemeTerm, lams: usize, extra: usize) -> Option<(usize, Vec<CounterRule>)> {
    let mut sites = vec![];
    collect_sites(w, &mut sites);
    if sites.is_empty() || sites.len() > 2 {
        return None;
    }
    let base = [
        rl(1, C(0), Some((0, C(0))), 1, C(0)),
        rl(1, C(0), None, 1, C(0)),
        rl(0, C(0), Some((1, C(0))), 1, C(0)),
    ];
    let fix = |rs: &mut Vec<CounterRule>, f: &dyn Fn(&[CounterRule], CounterRule) -> bool| {
        for _ in 0..10 {
            let (n, snap) = (rs.len(), rs.clone());
            rs.retain(|&r| f(&snap, r));
            if rs.len() == n {
                break;
            }
        }
    };
    for (body, _) in &sites {
        let mut rs = [base.as_slice(), &[rl(2, S(1), None, 2, S(0))]].concat();
        for a in [(1, C(0)), (2, C(0)), (2, C(1)), (2, S(1))] {
            for (qb, kb) in [(1, C(0)), (2, C(0)), (2, S(0))] {
                if !matches!(kb, S(_)) || matches!(a.1, S(_)) {
                    rs.push(rl(2, C(0), Some(a), qb, kb));
                }
            }
        }
        fix(&mut rs, &|s, r| {
            r.qf != 2 || r.kf != C(0) || EvCtx(s, &[2], None).used(None, body, r).is_some()
        });
        if let Some(ans) = finalize_p(3, rs, lams, extra, w) {
            return Some(ans);
        }
    }
    let ks = [2, 4];
    type StRow = (usize, usize, &'static [(usize, SE)]);
    let st: [StRow; 5] = [
        (3, 0, &[(2, SE::C(0))]),
        (3, 1, &[(2, SE::C(1))]),
        (3, 2, &[(2, SE::C(2))]),
        (4, 0, &[(1, SE::C(0)), (4, SE::C(0))]),
        (5, 0, &[(4, SE::C(1))]),
    ];
    let st_for = |r: CounterRule| {
        st.iter()
            .find(|x| r.qf == x.0 && r.kf == C(x.1))
            .map(|x| x.2)
    };
    for (outer, inner) in sites.iter().filter_map(|(o, i)| i.as_ref().map(|x| (o, x))) {
        let mut rs = base.to_vec();
        rs.extend(ks.map(|k| rl(k, S(1), None, k, S(0))));
        rs.extend((0..3).map(|k| rl(2, C(0), Some((2, C(k))), 3, C(k))));
        for (a, k, b) in [(1, 0, 4), (4, 0, 4), (4, 1, 5)] {
            rs.push(rl(2, C(0), Some((a, C(k))), b, C(0)));
        }
        for &(qf, kf, _) in &st {
            for (qa, ka) in [(1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (4, 0), (5, 0)] {
                rs.extend([1, 4].map(|qb| rl(qf, C(kf), Some((qa, C(ka))), qb, C(0))));
            }
            rs.extend(ks.map(|k| rl(qf, C(kf), Some((k, S(1))), k, S(0))));
        }
        fix(&mut rs, &|s, r| {
            st_for(r).is_none_or(|xs| {
                xs.iter()
                    .all(|&x| EvCtx(s, &ks, None).used(Some(x), inner, r).is_some())
            })
        });
        let init = vec![Some((0, SE::C(0))); lams];
        let Some(ru) = EvCtx(&rs, &ks, Some(outer))
            .eval(&init, w)
            .remove(&(1, SE::C(0)))
        else {
            continue;
        };
        let ev = EvCtx(&rs, &ks, None);
        let mut keep: Vec<bool> = rs
            .iter()
            .map(|r| r.qf <= 2 || matches!(r.kf, S(_)))
            .collect();
        let mut work: VecDeque<usize> = ru.into_iter().collect();
        while let Some(ri) = work.pop_front() {
            keep[ri] = true;
            for &xb in st_for(rs[ri]).unwrap_or(&[]) {
                for d in ev.used(Some(xb), inner, rs[ri]).into_iter().flatten() {
                    if !keep[d] {
                        keep[d] = true;
                        work.push_back(d);
                    }
                }
            }
        }
        let cl: Vec<_> = rs
            .iter()
            .zip(keep)
            .filter_map(|(&r, k)| k.then_some(r))
            .collect();
        if let Some(ans) = finalize_p(6, cl, lams, extra, w) {
            return Some(ans);
        }
    }
    None
}

fn collect_redexes(t: &SchemeTerm, cur: &mut String, out: &mut Vec<String>) {
    if out.len() >= 20 {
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

fn search_chain(
    lid: u64,
    start: &SchemeTerm,
    base_pre: &[String],
    rem: usize,
    pd: bool,
) -> Option<CounterMarkCert> {
    let (mut cur, mut pre, (ml, me)) = (
        start.clone(),
        base_pre.to_vec(),
        if pd { (3, 2) } else { (6, 6) },
    );
    for step in 0..=rem {
        let mut cl = &cur;
        for lams in 0..=ml {
            let mut ce = cl;
            for extra in 0..=me {
                let kind = if pd {
                    synth_p(ce, lams, extra).map(|(q, r)| CounterMarkKind::Pushdown {
                        q_states: q,
                        rules: r,
                    })
                } else {
                    [SumGuard, MidClamp, Plain]
                        .into_iter()
                        .find(|&p| GCtx(p, &[]).eval(32, &[], ce) == Some((rc(0), 0)))
                        .map(CounterMarkKind::RateGuard)
                        .or_else(|| {
                            eval_max(48, &[], ce, Some(&MV::Div), 0)
                                .map(|_| CounterMarkKind::MaxDepth)
                        })
                };
                if let Some(kind) = kind {
                    return Some(CounterMarkCert {
                        lid,
                        pre,
                        lams,
                        extra,
                        kind,
                    });
                }
                let App(f, _) = ce else { break };
                ce = f;
            }
            let Lam(b) = cl else { break };
            cl = b;
        }
        if step == rem || !cur.fits_budget(512) {
            break;
        }
        let (mut h, mut p) = (&cur, String::from("r"));
        while let App(f, _) = h {
            if matches!(f.as_ref(), Lam(_)) {
                break;
            }
            p.push('0');
            h = f;
        }
        cur = contract(&cur, &p)?;
        pre.push(p);
    }
    None
}

fn find_cm(lid: u64, root: SchemeTerm) -> Option<CounterMarkCert> {
    let try2 = |t: &SchemeTerm, p: &[String], r, pr| {
        search_chain(lid, t, p, r, false).or_else(|| search_chain(lid, t, p, pr, true))
    };
    if let Some(c) = try2(&root, &[], 10, 8) {
        return Some(c);
    }
    if !root.fits_budget(512) {
        return None;
    }
    let (mut vis, mut q) = (
        HashSet::from([root.clone()]),
        VecDeque::from([(root, vec![])]),
    );
    let (mut buf, mut paths) = (String::new(), vec![]);
    while let Some((cur, pre)) = q.pop_front() {
        if pre.len() >= 2 {
            continue;
        }
        paths.clear();
        buf.replace_range(.., "r");
        collect_redexes(&cur, &mut buf, &mut paths);
        for p in &paths {
            let Some(next) = contract(&cur, p) else {
                continue;
            };
            if !next.fits_budget(512) || !vis.insert(next.clone()) {
                continue;
            }
            let npre = [pre.as_slice(), std::slice::from_ref(p)].concat();
            let rem = 10usize.saturating_sub(npre.len());
            if let Some(c) = try2(&next, &npre, rem, rem.min(4)) {
                return Some(c);
            }
            if npre.len() < 2 && vis.len() < 48 {
                q.push_back((next, npre));
            }
        }
    }
    None
}

/// Search for a `Tag G` or `Tag P` counter-mark divergence certificate on a closed `Node` slice.
pub fn find_counter_mark_nodes(tree: &[Node]) -> Option<CounterMarkCert> {
    find_cm(0, nodes_to_term(tree)?)
}

/// Search for a `Tag G` or `Tag P` counter-mark divergence certificate for closed natural rank `lid`.
pub fn find_counter_mark(lid: u64) -> Option<CounterMarkCert> {
    find_cm(lid, decode_term(lid)?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_five_open_counter_mark_lids_automatically() {
        for (lid, line) in [
            (25_618_473u64, "G 25618473 - 0 0 sum"),
            (57_957_561, "G 57957561 - 0 0 mid"),
            (48_622_065, "P 48622065 r 0 0 max"),
            (64_829_493, "P 64829493 - 0 0 max"),
        ] {
            assert_eq!(find_counter_mark(lid).unwrap().format_lean(), line);
        }
        let c5 = find_counter_mark(84_157_737).unwrap();
        assert!(
            matches!(c5.kind, CounterMarkKind::Pushdown { .. })
                && c5.format_blc("0010").starts_with("BC P 0010 ")
        );
        let mut tree = Vec::new();
        limb_codec::lid::decode(57_957_561, 0, &mut tree).unwrap();
        assert_eq!(
            find_counter_mark_nodes(&tree).unwrap().format_blc("0010"),
            "BC G 0010 - 0 0 mid"
        );
        for n in [0u64, 1, 2, 13, 17, 21_185, 951_705] {
            assert!(find_counter_mark(n).is_none(), "must reject LID {n}");
        }
    }
}
