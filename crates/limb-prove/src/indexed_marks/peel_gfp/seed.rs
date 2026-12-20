//! 256-bit bitset, site metadata, and CBV + call-by-need + discovery pin seeder for `PeelGfp-256`.

use crate::schemes::SchemeTerm::{self, App, Lam, Var};
use crate::synth_safe::FxMap;
use std::collections::VecDeque;

pub(super) type Mark = (usize, usize);
pub(super) type PeelCls = (usize, Vec<Mark>);

// ============================================================================
// 256-bit BitSet
// ============================================================================
#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub(super) struct B256([u64; 4]);

impl B256 {
    pub(super) const ZERO: Self = Self([0; 4]);

    #[inline]
    pub(super) fn is_zero(self) -> bool {
        (self.0[0] | self.0[1] | self.0[2] | self.0[3]) == 0
    }

    #[inline]
    pub(super) fn bit(i: usize) -> Self {
        let mut a = [0u64; 4];
        a[i >> 6] = 1u64 << (i & 63);
        Self(a)
    }

    #[inline]
    pub(super) fn low(n: usize) -> Self {
        let mut a = [0u64; 4];
        for (w, slot) in a.iter_mut().enumerate() {
            let start = w * 64;
            if n >= start + 64 {
                *slot = u64::MAX;
            } else if n > start {
                *slot = (1u64 << (n - start)) - 1;
            }
        }
        Self(a)
    }

    #[inline]
    pub(super) fn get(self, i: usize) -> bool {
        ((self.0[i >> 6] >> (i & 63)) & 1) != 0
    }

    #[inline]
    pub(super) fn set(&mut self, i: usize) {
        self.0[i >> 6] |= 1u64 << (i & 63);
    }

    #[inline]
    pub(super) fn clear(&mut self, i: usize) {
        self.0[i >> 6] &= !(1u64 << (i & 63));
    }

    #[inline]
    pub(super) fn or(self, o: Self) -> Self {
        Self([
            self.0[0] | o.0[0],
            self.0[1] | o.0[1],
            self.0[2] | o.0[2],
            self.0[3] | o.0[3],
        ])
    }

    #[inline]
    pub(super) fn and(self, o: Self) -> Self {
        Self([
            self.0[0] & o.0[0],
            self.0[1] & o.0[1],
            self.0[2] & o.0[2],
            self.0[3] & o.0[3],
        ])
    }

    #[inline]
    pub(super) fn andnot(self, o: Self) -> Self {
        Self([
            self.0[0] & !o.0[0],
            self.0[1] & !o.0[1],
            self.0[2] & !o.0[2],
            self.0[3] & !o.0[3],
        ])
    }

    #[inline]
    pub(super) fn or_assign(&mut self, o: Self) {
        for i in 0..4 {
            self.0[i] |= o.0[i];
        }
    }

    #[inline]
    pub(super) fn and_assign(&mut self, o: Self) {
        for i in 0..4 {
            self.0[i] &= o.0[i];
        }
    }

    #[inline]
    pub(super) fn iter(self) -> B256Iter {
        B256Iter { a: self.0, w: 0 }
    }
}

pub(super) struct B256Iter {
    a: [u64; 4],
    w: usize,
}

impl Iterator for B256Iter {
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        while self.w < 4 {
            let v = self.a[self.w];
            if v != 0 {
                let tz = v.trailing_zeros() as usize;
                self.a[self.w] = v & (v - 1);
                return Some(self.w * 64 + tz);
            }
            self.w += 1;
        }
        None
    }
}

// ============================================================================
// Site metadata & seeding (CBV + call-by-need + discovery)
// ============================================================================
pub(super) fn uses_var(t: &SchemeTerm, d: usize) -> bool {
    match t {
        Var(i) => *i == d,
        Lam(b) => uses_var(b, d + 1),
        App(f, a) => uses_var(f, d) || uses_var(a, d),
    }
}

fn collect_sites(t: &SchemeTerm, include_const: bool, out: &mut Vec<SchemeTerm>) {
    match t {
        Var(_) => {}
        App(f, a) => {
            collect_sites(f, include_const, out);
            collect_sites(a, include_const, out);
        }
        Lam(b) => {
            if (include_const || uses_var(b, 0)) && !out.contains(b.as_ref()) {
                out.push(b.as_ref().clone());
            }
            collect_sites(b, include_const, out);
        }
    }
}

fn fvs_of(t: &SchemeTerm, d: usize, out: &mut Vec<usize>) {
    match t {
        Var(i) if *i >= d && !out.contains(&(*i - d)) => out.push(*i - d),
        Var(_) => {}
        Lam(b) => fvs_of(b, d + 1, out),
        App(f, a) => {
            fvs_of(f, d, out);
            fvs_of(a, d, out);
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum PNode {
    Var(u16),
    Lam {
        body: u16,
        is_const: bool,
        sid: Option<u8>,
    },
    App(u16, u16),
}

pub(super) struct PeelMeta {
    pub(super) sites: Vec<SchemeTerm>,
    pub(super) fvs: Vec<Vec<usize>>,
    pub(super) is_const: Vec<bool>,
    pub(super) nodes: Vec<PNode>,
    pub(super) root: u16,
    pub(super) site_roots: Vec<u16>,
    pub(super) has_const: bool,
}

fn compile_pnode(t: &SchemeTerm, sites: &[SchemeTerm], nodes: &mut Vec<PNode>) -> Option<u16> {
    let node = match t {
        Var(i) => PNode::Var(u16::try_from(*i).ok()?),
        Lam(b) => {
            let body = compile_pnode(b, sites, nodes)?;
            let is_const = !uses_var(b, 0);
            let sid = sites.iter().position(|s| s == b.as_ref()).map(|i| i as u8);
            PNode::Lam {
                body,
                is_const,
                sid,
            }
        }
        App(f, a) => {
            let fl = compile_pnode(f, sites, nodes)?;
            let al = compile_pnode(a, sites, nodes)?;
            PNode::App(fl, al)
        }
    };
    let id = u16::try_from(nodes.len()).ok()?;
    nodes.push(node);
    Some(id)
}

impl PeelMeta {
    pub(super) fn of(w: &SchemeTerm, include_const: bool) -> Option<Self> {
        let mut sites = Vec::new();
        collect_sites(w, include_const, &mut sites);
        if sites.is_empty() || sites.len() > 20 {
            return None;
        }
        let fvs = sites
            .iter()
            .map(|b| {
                let mut v = Vec::new();
                fvs_of(b, 1, &mut v);
                v.sort_unstable();
                v
            })
            .collect();
        let is_const = sites.iter().map(|b| !uses_var(b, 0)).collect();
        let mut nodes = Vec::with_capacity(64);
        let root = compile_pnode(w, &sites, &mut nodes)?;
        let mut site_roots = Vec::with_capacity(sites.len());
        for s in &sites {
            site_roots.push(compile_pnode(s, &sites, &mut nodes)?);
        }
        let has_const = nodes
            .iter()
            .any(|n| matches!(n, PNode::Lam { is_const: true, .. }));
        Some(Self {
            sites,
            fvs,
            is_const,
            nodes,
            root,
            site_roots,
            has_const,
        })
    }

    #[inline]
    pub(super) fn fill_rev_env(
        &self,
        sid: usize,
        pe: &[Mark],
        arg: Option<Mark>,
        buf: &mut Vec<Option<Mark>>,
    ) {
        let fvs = &self.fvs[sid];
        let len = fvs.last().copied().map_or(1, |m| m + 2);
        buf.clear();
        buf.resize(len, None);
        buf[len - 1] = arg;
        for (&fv, &v) in fvs.iter().zip(pe.iter()) {
            buf[len - 2 - fv] = Some(v);
        }
    }

    pub(super) fn full_env(&self, sid: usize, pe: &[Mark], arg: Option<Mark>) -> Vec<Option<Mark>> {
        let mut fe = vec![None; self.fvs[sid].iter().copied().max().map_or(0, |m| m + 1) + 1];
        fe[0] = arg;
        for (&fv, &v) in self.fvs[sid].iter().zip(pe.iter()) {
            fe[fv + 1] = Some(v);
        }
        fe
    }

    pub(super) fn closure(&self, env: &[Option<Mark>], b: &SchemeTerm) -> Option<PeelCls> {
        let sid = self.sites.iter().position(|s| s == b)?;
        let mut pe = Vec::with_capacity(self.fvs[sid].len());
        for &fv in &self.fvs[sid] {
            pe.push((*env.get(fv)?)?);
        }
        Some((sid, pe))
    }
}

#[derive(Clone)]
enum NeedM {
    Pin(Mark),
    Cls(usize, Vec<NeedM>),
    KWrap(Box<NeedM>),
    Thunk(usize),
}

type NeedSlot = (Vec<Option<NeedM>>, SchemeTerm, Option<NeedM>, bool);

struct Seeder<'a> {
    m: &'a PeelMeta,
    max_q: usize,
    max_k: usize,
    stride: usize,
    pin: Vec<PeelCls>,
    map: FxMap<PeelCls, usize>,
    approx: Vec<Vec<B256>>,
    seen_p: Vec<Vec<bool>>,
    work: VecDeque<(usize, Mark)>,
    bud: usize,
}

impl Seeder<'_> {
    fn intern(&mut self, c: PeelCls) -> Option<usize> {
        if let Some(&q) = self.map.get(&c) {
            return Some(q);
        }
        if self.pin.len() >= self.max_q {
            return None;
        }
        let q = self.pin.len();
        self.pin.push(c.clone());
        self.map.insert(c, q);
        Some(q)
    }

    fn whnf_cbv(
        &mut self,
        env: &[Option<Mark>],
        t: &SchemeTerm,
        depth: usize,
        st: &mut usize,
    ) -> Option<Mark> {
        if *st == 0 || depth > 120 {
            return None;
        }
        *st -= 1;
        match t {
            Var(i) => *env.get(*i)?,
            Lam(b) if self.max_k > 0 && !uses_var(b, 0) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                let (q, k) = self.whnf_cbv(&nx, b, depth + 1, st)?;
                Some((q, (k + 1).min(self.max_k)))
            }
            Lam(b) => {
                let c = self.m.closure(env, b)?;
                Some((self.intern(c)?, 0))
            }
            App(f, a) => {
                let (qf, kf) = self.whnf_cbv(env, f, depth + 1, st)?;
                if kf > 0 {
                    return Some((qf, kf - 1));
                }
                if qf < 2 || qf >= self.pin.len() {
                    return Some((qf, 0));
                }
                let (sid, pe) = self.pin[qf].clone();
                let arg = if self.m.is_const[sid] {
                    None
                } else {
                    let qa = self.whnf_cbv(env, a, depth + 1, st)?;
                    Some(qa)
                };
                let fe = self.m.full_env(sid, &pe, arg);
                self.whnf_cbv(&fe, &self.m.sites[sid], depth + 1, st)
            }
        }
    }

    fn whnf_need(
        &mut self,
        env: &[Option<NeedM>],
        t: &SchemeTerm,
        th: &mut Vec<NeedSlot>,
        depth: usize,
        st: &mut usize,
    ) -> Option<NeedM> {
        if *st == 0 || depth > 120 {
            return None;
        }
        *st -= 1;
        match t {
            Var(i) => match env.get(*i)?.as_ref()?.clone() {
                NeedM::Thunk(ti) => {
                    if let Some(v) = th[ti].2.clone() {
                        return Some(v);
                    }
                    if th[ti].3 {
                        return None;
                    }
                    th[ti].3 = true;
                    let (te, tt) = (th[ti].0.clone(), th[ti].1.clone());
                    let res = self.whnf_need(&te, &tt, th, depth + 1, st);
                    th[ti].3 = false;
                    th[ti].2 = res.clone();
                    res
                }
                v => Some(v),
            },
            Lam(b) if self.max_k > 0 && !uses_var(b, 0) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                let inner = self.whnf_need(&nx, b, th, depth + 1, st)?;
                match inner {
                    NeedM::Pin((q, k)) => Some(NeedM::Pin((q, (k + 1).min(self.max_k)))),
                    other => Some(NeedM::KWrap(Box::new(other))),
                }
            }
            Lam(b) => {
                let sid = self.m.sites.iter().position(|s| s == b.as_ref())?;
                let mut pe = Vec::with_capacity(self.m.fvs[sid].len());
                let mut pins = Some(Vec::with_capacity(self.m.fvs[sid].len()));
                for &fv in &self.m.fvs[sid] {
                    let v = match env.get(fv)?.as_ref()?.clone() {
                        NeedM::Thunk(ti) => th[ti].2.clone().unwrap_or(NeedM::Thunk(ti)),
                        other => other,
                    };
                    match (&mut pins, &v) {
                        (Some(ps), NeedM::Pin(mk)) => ps.push(*mk),
                        _ => pins = None,
                    }
                    pe.push(v);
                }
                if let Some(q) = pins.and_then(|ps| self.intern((sid, ps))) {
                    return Some(NeedM::Pin((q, 0)));
                }
                Some(NeedM::Cls(sid, pe))
            }
            App(f, a) => {
                let vf = self.whnf_need(env, f, th, depth + 1, st)?;
                let (sid, pe) = match vf {
                    NeedM::KWrap(inner) => return Some(*inner),
                    NeedM::Pin((q, k)) if k > 0 => return Some(NeedM::Pin((q, k - 1))),
                    NeedM::Pin((q, _)) if q < 2 => return Some(NeedM::Pin((q, 0))),
                    NeedM::Pin((q, _)) => {
                        let (s, pm) = self.pin[q].clone();
                        (s, pm.into_iter().map(NeedM::Pin).collect())
                    }
                    NeedM::Cls(s, p) => (s, p),
                    NeedM::Thunk(_) => return None,
                };
                if th.len() >= 1024 {
                    return None;
                }
                th.push((env.to_vec(), a.as_ref().clone(), None, false));
                let ti = th.len() - 1;
                let max_fv = self.m.fvs[sid].iter().copied().max().map_or(0, |x| x + 1);
                let mut fe = vec![None; max_fv + 1];
                fe[0] = Some(NeedM::Thunk(ti));
                for (&fv, v) in self.m.fvs[sid].iter().zip(pe) {
                    fe[fv + 1] = Some(v);
                }
                self.whnf_need(&fe, &self.m.sites[sid], th, depth + 1, st)
            }
        }
    }

    fn disc(&mut self, env: &[Option<Mark>], t: &SchemeTerm, fallback: Option<&[B256]>) -> B256 {
        if self.bud == 0 {
            return B256::ZERO;
        }
        self.bud -= 1;
        let stride = self.stride;
        match t {
            Var(i) => env
                .get(*i)
                .copied()
                .flatten()
                .map_or(B256::ZERO, |(q, k)| B256::bit(q * stride + k)),
            Lam(b) if self.max_k > 0 && !uses_var(b, 0) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                let inner = self.disc(&nx, b, fallback);
                let mut out = B256::ZERO;
                for idx in inner.iter() {
                    let (q, k) = (idx / stride, idx % stride);
                    if k < self.max_k {
                        out.set(q * stride + k + 1);
                    }
                }
                out
            }
            Lam(b) => self.m.closure(env, b).map_or(B256::ZERO, |c| {
                let sid = c.0;
                if let Some(q) = self.intern(c) {
                    B256::bit(q * stride)
                } else if let Some(sm) = fallback {
                    sm[sid]
                } else {
                    B256::ZERO
                }
            }),
            App(f, a) => {
                let (mf, ma) = (self.disc(env, f, fallback), self.disc(env, a, fallback));
                let mut out = B256::ZERO;
                for fi in mf.iter() {
                    let (qf, kf) = (fi / stride, fi % stride);
                    if kf > 0 {
                        out.set(qf * stride + kf - 1);
                    } else if qf < 2 {
                        out.set(qf * stride);
                    } else {
                        out.or_assign(self.approx[qf][self.max_q * stride]);
                        for ai in ma.iter() {
                            if !self.seen_p[qf][ai] {
                                self.seen_p[qf][ai] = true;
                                self.work.push_back((qf, (ai / stride, ai % stride)));
                            }
                            out.or_assign(self.approx[qf][ai]);
                        }
                    }
                }
                out
            }
        }
    }
}

pub(super) fn seed_peel_pins(
    meta: &PeelMeta,
    w: &SchemeTerm,
    lams: usize,
    max_q: usize,
    max_k: usize,
    az: bool,
) -> Vec<PeelCls> {
    let stride = max_k + 1;
    let mut s = Seeder {
        m: meta,
        max_q,
        max_k,
        stride,
        pin: vec![(usize::MAX, vec![]); 2],
        map: FxMap::default(),
        approx: vec![vec![B256::ZERO; max_q * stride + 1]; max_q],
        seen_p: vec![vec![false; max_q * stride]; max_q],
        work: VecDeque::new(),
        bud: 25_000,
    };
    let init_need: Vec<Option<NeedM>> = vec![Some(NeedM::Pin((0, 0))); lams];
    let _ = s.whnf_need(&init_need, w, &mut Vec::new(), 0, &mut 1_500);
    let init_cbv = vec![Some((0usize, 0usize)); lams];
    let _ = s.whnf_cbv(&init_cbv, w, 0, &mut 1_500);

    let mut site_mask = vec![B256::ZERO; meta.sites.len()];
    for round in 0..10 {
        if s.bud == 0 {
            break;
        }
        let fb = if round >= 2 {
            site_mask.fill(B256::ZERO);
            for (q, (sid, _)) in s.pin.iter().enumerate().skip(2) {
                site_mask[*sid].set(q * stride);
            }
            Some(site_mask.as_slice())
        } else {
            None
        };
        let (bc, mut achg) = (s.pin.len(), false);
        s.disc(&init_cbv, w, fb);
        for qf in 2..s.pin.len() {
            let (sid, pe) = s.pin[qf].clone();
            if meta.is_const[sid] {
                let fe = meta.full_env(sid, &pe, None);
                let res = s.disc(&fe, &meta.sites[sid], fb);
                let prev = s.approx[qf][max_q * stride];
                s.approx[qf][max_q * stride].or_assign(res);
                achg |= s.approx[qf][max_q * stride] != prev;
            } else {
                if az && !s.seen_p[qf][0] {
                    s.seen_p[qf][0] = true;
                    s.work.push_back((qf, (0, 0)));
                }
                for ai in 0..s.pin.len() * stride {
                    if s.seen_p[qf][ai] {
                        s.work.push_back((qf, (ai / stride, ai % stride)));
                    }
                }
            }
        }
        while let Some((qf, am)) = s.work.pop_front() {
            if s.bud == 0 {
                break;
            }
            let (sid, pe) = s.pin[qf].clone();
            let fe = meta.full_env(sid, &pe, Some(am));
            let res = s.disc(&fe, &meta.sites[sid], fb);
            let ai = am.0 * stride + am.1;
            let prev = s.approx[qf][ai];
            s.approx[qf][ai].or_assign(res);
            achg |= s.approx[qf][ai] != prev;
        }
        if round >= 3 && !achg && s.pin.len() == bc && s.work.is_empty() {
            break;
        }
    }
    s.pin
}
