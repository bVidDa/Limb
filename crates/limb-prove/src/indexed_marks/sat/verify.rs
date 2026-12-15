//! Standalone De Bruijn term helpers, hash-consed DAG arena, and exact Rust mirror of
//! `lean/Theory/IndexedMarks.lean` (`isSafeI` + `checkSymI`) with greedy rule minimization.

use crate::indexed_marks::{IExpr, IRule};
use limb_codec::{lid, Node, APP};
use std::collections::HashMap;
use std::sync::Arc;
use IExpr::{C, V0, V1};

pub(super) const MAX_TERM_NODES: usize = 140;
pub(super) const MAX_SLOTS: usize = 36;
pub(super) const MAX_G: usize = 2;
pub(super) const V_DEPTH: usize = 4;
pub(super) const TAG_NONE: u8 = u8::MAX;

pub(super) struct Layout {
    pub(super) q: usize,
    pub(super) k_cnt: usize,
    pub(super) num_slots: usize,
    pub(super) g: [[u8; MAX_G + 1]; 8],
    vx: [[u8; V_DEPTH]; 8],
    vy: [[u8; V_DEPTH]; 8],
    pub(super) info: [(u8, u8, u8); MAX_SLOTS],
}

impl Layout {
    pub(super) fn new(q: usize, k_cnt: usize) -> Self {
        let (mut g, mut vx, mut vy, mut info, mut s) = (
            [[TAG_NONE; MAX_G + 1]; 8],
            [[TAG_NONE; V_DEPTH]; 8],
            [[TAG_NONE; V_DEPTH]; 8],
            [(0, 0, 0); MAX_SLOTS],
            0usize,
        );
        for (st, row) in g.iter_mut().enumerate().take(q) {
            let lim = if st >= 2 && st < 2 + k_cnt { MAX_G } else { 0 };
            for (d, cell) in row.iter_mut().enumerate().take(lim + 1) {
                *cell = s as u8;
                info[s] = (st as u8, 0, d as u8);
                s += 1;
            }
        }
        for (kind, tbl) in [(1u8, &mut vx), (2u8, &mut vy)] {
            for (st, row) in tbl.iter_mut().enumerate().skip(2).take(k_cnt) {
                for (off, cell) in row.iter_mut().enumerate().take(V_DEPTH) {
                    *cell = s as u8;
                    info[s] = (st as u8, kind, off as u8);
                    s += 1;
                }
            }
        }
        Self {
            q,
            k_cnt,
            num_slots: s,
            g,
            vx,
            vy,
            info,
        }
    }

    #[inline]
    pub(super) fn gs(&self, st: usize, d: usize) -> usize {
        self.g[st][d] as usize
    }

    #[inline]
    pub(super) fn vs(&self, var: u8, st: usize, off: usize) -> usize {
        (if var == 1 {
            self.vx[st][off]
        } else {
            self.vy[st][off]
        }) as usize
    }

    #[inline]
    pub(super) fn var_of(&self, slot: u8) -> u8 {
        if (slot as usize) < self.num_slots {
            self.info[slot as usize].1
        } else {
            0
        }
    }

    pub(super) fn subst_var(&self, env: &[u8], var: u8, to_zero: bool) -> Vec<u8> {
        env.iter()
            .map(|&t| {
                if (t as usize) >= self.num_slots {
                    return TAG_NONE;
                }
                let (st, k, off) = self.info[t as usize];
                if k != var {
                    t
                } else if to_zero {
                    if (off as usize) <= MAX_G {
                        self.g[st as usize][off as usize]
                    } else {
                        TAG_NONE
                    }
                } else if (off as usize) + 1 < V_DEPTH {
                    self.vs(var, st as usize, off as usize + 1) as u8
                } else {
                    TAG_NONE
                }
            })
            .collect()
    }

    pub(super) fn fresh_var_env(&self, short: &[u8], protect: u8) -> (u8, Vec<u8>) {
        let has_x = short.iter().any(|&t| self.var_of(t) == 1);
        let has_y = short.iter().any(|&t| self.var_of(t) == 2);
        let chosen = if protect != 1 && !has_x {
            1
        } else if (protect != 2 && !has_y) || protect == 1 {
            2
        } else {
            1
        };
        let mut base = Vec::with_capacity(short.len() + 1);
        base.push(TAG_NONE);
        base.extend(short.iter().map(|&t| {
            if self.var_of(t) == chosen {
                TAG_NONE
            } else {
                t
            }
        }));
        (chosen, base)
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) enum Term {
    Var(usize),
    Lam(Arc<Term>),
    App(Arc<Term>, Arc<Term>),
}

impl Term {
    pub(super) fn fits(&self, mut lim: usize) -> bool {
        let mut st = vec![(self, 0usize)];
        while let Some((u, d)) = st.pop() {
            if d > 180 || lim == 0 {
                return false;
            }
            lim -= 1;
            match u {
                Self::Var(_) => {}
                Self::Lam(b) => st.push((b, d + 1)),
                Self::App(f, a) => st.extend([(f.as_ref(), d + 1), (a.as_ref(), d + 1)]),
            }
        }
        true
    }

    fn lift(&self, sh: usize, cut: usize) -> Self {
        if sh == 0 {
            return self.clone();
        }
        match self {
            Self::Var(i) => Self::Var(if *i >= cut { i + sh } else { *i }),
            Self::Lam(b) => Self::Lam(Arc::new(b.lift(sh, cut + 1))),
            Self::App(f, a) => Self::App(Arc::new(f.lift(sh, cut)), Arc::new(a.lift(sh, cut))),
        }
    }

    fn subst(&self, arg: &Self, d: usize) -> Self {
        match self {
            Self::Var(i) if *i == d => arg.lift(d, 0),
            Self::Var(i) if *i > d => Self::Var(i - 1),
            Self::Var(_) => self.clone(),
            Self::Lam(b) => Self::Lam(Arc::new(b.subst(arg, d + 1))),
            Self::App(f, a) => Self::App(Arc::new(f.subst(arg, d)), Arc::new(a.subst(arg, d))),
        }
    }
}

pub(super) fn nodes_to_term(tree: &[Node]) -> Option<Term> {
    let (mut frames, mut depth) = (Vec::<(u64, u64, Option<Term>)>::new(), 0u64);
    for (i, node) in tree.iter().enumerate() {
        if node.k > 256 {
            return None;
        }
        depth = depth.checked_add(node.k)?;
        if node.v == APP {
            frames.push((depth, node.k, None));
            continue;
        }
        let idx = usize::try_from(depth.checked_sub(node.v)?.checked_sub(1)?).ok()?;
        let (mut cur, mut binders) = (Term::Var(idx), node.k);
        loop {
            for _ in 0..binders {
                cur = Term::Lam(Arc::new(cur));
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
                        cur = Term::App(Arc::new(f), Arc::new(cur));
                    }
                },
            }
        }
    }
    None
}

pub(super) fn decode_term(lid_rank: u64) -> Option<Term> {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree)?;
    nodes_to_term(&tree)
}

pub(super) fn contract(t: &Term, path: &str) -> Option<Term> {
    fn at(t: &Term, bits: &[u8]) -> Option<Term> {
        let Some((&bit, rest)) = bits.split_first() else {
            let Term::App(f, a) = t else { return None };
            let Term::Lam(body) = f.as_ref() else {
                return None;
            };
            return Some(body.subst(a, 0));
        };
        match (bit, t) {
            (b'0', Term::Lam(b)) => Some(Term::Lam(Arc::new(at(b, rest)?))),
            (b'0', Term::App(f, a)) => Some(Term::App(Arc::new(at(f, rest)?), Arc::clone(a))),
            (b'1', Term::App(f, a)) => Some(Term::App(Arc::clone(f), Arc::new(at(a, rest)?))),
            _ => None,
        }
    }
    at(t, path.as_bytes().strip_prefix(b"r")?)
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Nk {
    Var(u8),
    Lam(u16),
    App(u16, u16),
}

pub(super) struct Arena {
    pub(super) nodes: Vec<Nk>,
    pub(super) free: Vec<u64>,
    intern: HashMap<Nk, u16>,
}

impl Arena {
    pub(super) fn from_term(t: &Term) -> Option<(Self, u16)> {
        let mut a = Self {
            nodes: Vec::new(),
            free: Vec::new(),
            intern: HashMap::new(),
        };
        let r = a.build(t)?;
        Some((a, r))
    }

    fn build(&mut self, t: &Term) -> Option<u16> {
        let (kind, mask) = match t {
            Term::Var(i) => {
                let v = u8::try_from(*i).ok().filter(|&x| x < 60)?;
                (Nk::Var(v), 1u64 << v)
            }
            Term::Lam(b) => {
                let bi = self.build(b)?;
                (Nk::Lam(bi), self.free[bi as usize] >> 1)
            }
            Term::App(f, x) => {
                let (fi, xi) = (self.build(f)?, self.build(x)?);
                (
                    Nk::App(fi, xi),
                    self.free[fi as usize] | self.free[xi as usize],
                )
            }
        };
        if let Some(&id) = self.intern.get(&kind) {
            return Some(id);
        }
        if self.nodes.len() >= MAX_TERM_NODES {
            return None;
        }
        let id = self.nodes.len() as u16;
        self.nodes.push(kind);
        self.free.push(mask);
        self.intern.insert(kind, id);
        Some(id)
    }
}

#[inline]
pub(super) fn ir(qf: usize, kf: IExpr, arg: Option<(usize, IExpr)>, qb: usize, kb: IExpr) -> IRule {
    IRule {
        qf,
        kf,
        arg,
        qb,
        kb,
    }
}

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

fn ie_cz(e: IExpr) -> bool {
    matches!(e, C(0) | V0(0) | V1(0))
}
fn ie_zw(kf: IExpr, ke: IExpr) -> bool {
    matches!((kf, ke), (_, C(0)) | (V0(0), V0(0)) | (V1(0), V1(0)))
}
fn ie_inst(e: IExpr, e0: SE, e1: SE) -> SE {
    match e {
        C(k) => SE::C(k),
        V0(k) => e0.add(k),
        V1(k) => e1.add(k),
    }
}

type PEnv = Vec<Option<(usize, SE)>>;
type SymKey = (usize, usize, PEnv, usize, SE);
type UniRes = (SE, SE, Option<(usize, SE)>, usize);

fn psub(env: &[Option<(usize, SE)>], v: usize, rp: SE) -> PEnv {
    env.iter()
        .map(|o| o.map(|(q, s)| (q, s.sub(v, rp))))
        .collect()
}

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
    let (c0, c1) = (
        if has(false) { exprs } else { &[SE::C(0)] },
        if has(true) { exprs } else { &[SE::C(0)] },
    );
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

pub(super) struct IAuto<'a> {
    pub(super) q: usize,
    pub(super) bad_qs: &'a [usize],
    pub(super) abs_q: Option<usize>,
    pub(super) nz_qs: &'a [usize],
    pub(super) target_q: usize,
    pub(super) rs: &'a [IRule],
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
                        && ie_cz(r.kf)
                        && r.arg.is_none_or(|(qa, ka)| qa == 0 && ie_cz(ka))
                        && bqs.contains(&r.qb)
                        && ie_cz(r.kb)
                })
            })
            && rs.iter().all(|r| {
                r.qf < q
                    && r.qb < q
                    && r.arg.is_none_or(|(qa, _)| qa < q)
                    && (!(r.qf == 0 && ie_cz(r.kf))
                        || (r.qb == 0 && ie_zw(r.kf, r.kb))
                        || r.arg
                            .is_some_and(|(qa, ka)| bqs.contains(&qa) && ie_zw(r.kf, ka)))
            })
            && self.abs_q.is_none_or(|qa| {
                qa != 0
                    && qa < q
                    && bqs.contains(&qa)
                    && rs.iter().any(|r| {
                        r.qf == qa && ie_cz(r.kf) && r.arg.is_none() && r.qb == qa && ie_cz(r.kb)
                    })
                    && self.nz_qs.iter().all(|&x| x != 0 && x < q)
                    && rs.iter().all(|r| {
                        !self.nz_qs.contains(&r.qf)
                            || self.nz_qs.contains(&r.qb)
                            || (r.qb == qa && r.kb == C(0))
                    })
            })
    }

    pub(super) fn verify(&self, lams: usize, w: &Term) -> bool {
        if !self.is_safe() || !self.bad_qs.contains(&self.target_q) {
            return false;
        }
        let init = vec![Some((0, SE::C(0))); lams];
        [0, 4].into_iter().any(|sb| {
            let mut ctx = SymCtxI {
                a: self,
                memo: HashMap::new(),
                bud: 200_000,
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
        t: &Term,
        tgt: (usize, SE),
        nv: usize,
    ) -> bool {
        let (qm, sm) = tgt;
        if fl == 0 || self.bud == 0 {
            return false;
        }
        self.bud -= 1;
        let key: SymKey = (t as *const Term as usize, sb, env.to_vec(), qm, sm);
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
            Term::Var(i) => matches!(
                env.get(*i),
                Some(Some((qv, sv)))
                    if (*qv == qm && *sv == sm)
                        || self.a.abs_q.is_some_and(|qa| {
                            *qv == qa && *sv == SE::C(0) && self.a.nz_qs.contains(&qm)
                        })
            ),
            Term::Lam(body) => {
                let dir = !(qm == 0 && matches!(sm, SE::C(0) | SE::V(_, 0)))
                    && self.a.rs.iter().all(|r| {
                        r.qf != qm
                            || unify_i(r.kf, sm, nv).is_none_or(|(e0, e1, vs, nv2)| {
                                let mut nx = vec![r.arg.map(|(qa, ka)| (qa, ie_inst(ka, e0, e1)))];
                                nx.extend(
                                    vs.map_or_else(|| env.to_vec(), |(v, rp)| psub(env, v, rp)),
                                );
                                self.chk(fl - 1, sb, &nx, body, (r.qb, ie_inst(r.kb, e0, e1)), nv2)
                            })
                    });
                dir || can_abs.is_some_and(|qa| self.chk(fl - 1, sb, env, t, (qa, SE::C(0)), nv))
            }
            Term::App(f, a) => {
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
                            self.chk(fl - 1, sb, env, f, (r.qf, ie_inst(r.kf, e0, e1)), nv)
                                && r.arg.is_none_or(|(qa, ka)| {
                                    self.chk(fl - 1, sb, env, a, (qa, ie_inst(ka, e0, e1)), nv)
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

pub(super) fn minimize_i(
    q: usize,
    abs_q: Option<usize>,
    nz_qs: &[usize],
    mut rs: Vec<IRule>,
    lams: usize,
    w: &Term,
) -> Vec<IRule> {
    let bad_qs = [1usize];
    let chk = |cur: &[IRule]| {
        IAuto {
            q,
            bad_qs: &bad_qs,
            abs_q,
            nz_qs,
            target_q: 1,
            rs: cur,
        }
        .verify(lams, w)
    };
    for step in [if rs.len() > 24 { 4 } else { 1 }, 1] {
        let mut i = rs.len();
        while i > 0 {
            let lo = i.saturating_sub(step);
            let rm: Vec<_> = rs.drain(lo..i).collect();
            if !chk(&rs) {
                rs.splice(lo..lo, rm);
            }
            i = lo;
        }
    }
    rs
}
