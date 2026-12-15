//! Engine 2b (`Tag I`): Constant-lambda peel-lifted GFP synthesizer.
//!
//! Lifts any constant lambda `\_. M` (`!uses_var(M, 0)`) by `(q, k) -> (q, k + 1)` without
//! allocating new finite states, and emits standard `Tag I` peel rules `(q, x+1) -none-> (q, x)`.

use super::{
    finalize_i,
    IExpr::{C, V0},
    IRule, IndexedMarkKind,
};
use crate::schemes::SchemeTerm::{self, App, Lam, Var};
use std::collections::{HashMap, HashSet, VecDeque};

const MAX_K: usize = 2;
const STRIDE: usize = MAX_K + 1;
const MAX_Q: usize = 36;

type Mark = (usize, usize);

#[inline]
fn idx(q: usize, k: usize) -> usize {
    q * STRIDE + k
}

#[inline]
fn bit(q: usize, k: usize) -> u128 {
    1u128 << idx(q, k)
}

struct Bits(u128);

impl Iterator for Bits {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        (self.0 != 0).then(|| {
            let i = self.0.trailing_zeros() as usize;
            self.0 &= self.0 - 1;
            i
        })
    }
}

fn uses_var(t: &SchemeTerm, d: usize) -> bool {
    match t {
        Var(i) => *i == d,
        Lam(b) => uses_var(b, d + 1),
        App(f, a) => uses_var(f, d) || uses_var(a, d),
    }
}

fn collect_nonconst_sites(t: &SchemeTerm, out: &mut Vec<SchemeTerm>) {
    match t {
        Var(_) => {}
        App(f, a) => {
            collect_nonconst_sites(f, out);
            collect_nonconst_sites(a, out);
        }
        Lam(b) => {
            if uses_var(b, 0) && !out.contains(b.as_ref()) {
                out.push(b.as_ref().clone());
            }
            collect_nonconst_sites(b, out);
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

struct PeelMeta {
    sites: Vec<SchemeTerm>,
    fvs: Vec<Vec<usize>>,
}

impl PeelMeta {
    fn of(w: &SchemeTerm) -> Option<Self> {
        let mut sites = Vec::new();
        collect_nonconst_sites(w, &mut sites);
        if sites.is_empty() || sites.len() > 10 {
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
        Some(Self { sites, fvs })
    }

    fn full_env(&self, sid: usize, pe: &[Mark], arg: Option<Mark>) -> Vec<Option<Mark>> {
        let mut fe = vec![None; self.fvs[sid].iter().copied().max().map_or(0, |m| m + 1) + 1];
        fe[0] = arg;
        for (&fv, &v) in self.fvs[sid].iter().zip(pe.iter()) {
            fe[fv + 1] = Some(v);
        }
        fe
    }

    fn closure(&self, env: &[Option<Mark>], b: &SchemeTerm) -> Option<(usize, Vec<Mark>)> {
        let sid = self.sites.iter().position(|s| s == b)?;
        let mut pe = Vec::with_capacity(self.fvs[sid].len());
        for &fv in &self.fvs[sid] {
            pe.push((*env.get(fv)?)?);
        }
        Some((sid, pe))
    }
}

struct PeelGfp<'a> {
    m: &'a PeelMeta,
    no_arg: usize,
    site_mask: Vec<u128>,
    sat: HashMap<(usize, Vec<Mark>), u128>,
    sat_cnt: Vec<usize>,
    sat_cap: usize,
    abs1: bool,
    nz_m: u128,
}

impl PeelGfp<'_> {
    fn ev(&mut self, tab: &[Vec<u128>], env: &[Option<Mark>], t: &SchemeTerm, grow: bool) -> u128 {
        match t {
            Var(i) => match env.get(*i).copied().flatten() {
                Some((1, 0)) if self.abs1 => self.nz_m,
                Some((q, k)) => bit(q, k),
                None => 0,
            },
            Lam(b) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                let inner = self.ev(tab, &nx, b, grow);
                let mut out = if (inner & bit(1, 0)) != 0 {
                    if self.abs1 {
                        self.nz_m
                    } else {
                        bit(1, 0)
                    }
                } else {
                    0
                };
                if !uses_var(b, 0) {
                    for i in Bits(inner) {
                        let (q, k) = (i / STRIDE, i % STRIDE);
                        if k < MAX_K {
                            out |= bit(q, k + 1);
                        }
                    }
                } else if let Some((sid, pe)) = self.m.closure(env, b) {
                    out |= if let Some(&v) = self.sat.get(&(sid, pe.clone())) {
                        v
                    } else if grow && self.sat_cnt[sid] < self.sat_cap {
                        self.sat_cnt[sid] += 1;
                        self.sat.insert((sid, pe), self.site_mask[sid]);
                        self.site_mask[sid]
                    } else {
                        0
                    };
                }
                out
            }
            App(f, a) => {
                let mf = self.ev(tab, env, f, grow);
                if mf == 0 {
                    return 0;
                }
                let mut out = 0u128;
                let mut ma_opt = None;
                for fi in Bits(mf) {
                    let (qf, kf) = (fi / STRIDE, fi % STRIDE);
                    if kf > 0 {
                        out |= bit(qf, kf - 1);
                    } else {
                        out |= tab[qf][self.no_arg];
                        let ma = *ma_opt.get_or_insert_with(|| self.ev(tab, env, a, grow));
                        for ai in Bits(ma) {
                            out |= tab[qf][ai];
                        }
                    }
                }
                if self.abs1 && (out & bit(1, 0)) != 0 {
                    out |= self.nz_m;
                }
                out
            }
        }
    }

    fn trace(
        &mut self,
        tab: &[Vec<u128>],
        env: &[Option<Mark>],
        t: &SchemeTerm,
        want: Mark,
        tr: &mut PeelTrace,
    ) {
        if tr.bud == 0 {
            return;
        }
        tr.bud -= 1;
        match t {
            Var(_) => {}
            Lam(b) if want == (1, 0) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                self.trace(tab, &nx, b, (1, 0), tr);
            }
            Lam(b) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                if want.1 > 0 && !uses_var(b, 0) {
                    tr.peel_qs.insert(want.0);
                    self.trace(tab, &nx, b, (want.0, want.1 - 1), tr);
                    return;
                }
                if want.1 == 0 && uses_var(b, 0) {
                    if let Some(c) = self.m.closure(env, b) {
                        if self.sat.get(&c).is_some_and(|&m| (m & bit(want.0, 0)) != 0) {
                            if !tr.used_cls[want.0].contains(&c) {
                                tr.used_cls[want.0].push(c);
                            }
                            return;
                        }
                    }
                }
                if self.abs1 && want.0 != 0 {
                    self.trace(tab, &nx, b, (1, 0), tr);
                }
            }
            App(f, a) => {
                let mf = self.ev(tab, env, f, false);
                if want.1 < MAX_K && (mf & bit(want.0, want.1 + 1)) != 0 {
                    tr.peel_qs.insert(want.0);
                    self.trace(tab, env, f, (want.0, want.1 + 1), tr);
                    return;
                }
                let pair = [want, (1, 0)];
                let tgts = if self.abs1 && want.0 != 0 && want != (1, 0) {
                    &pair[..]
                } else {
                    &pair[..1]
                };
                let mut ma_opt = None;
                for &tgt in tgts {
                    let tb = bit(tgt.0, tgt.1);
                    for fi in Bits(mf) {
                        if fi % STRIDE != 0 {
                            continue;
                        }
                        let qf = fi / STRIDE;
                        if (tab[qf][self.no_arg] & tb) != 0 {
                            if !(qf == 1 && self.abs1) {
                                tr.needed.insert((qf, None, tgt));
                            }
                            self.trace(tab, env, f, (qf, 0), tr);
                            return;
                        }
                    }
                    let ma = *ma_opt.get_or_insert_with(|| self.ev(tab, env, a, false));
                    for fi in Bits(mf) {
                        if fi % STRIDE != 0 {
                            continue;
                        }
                        let qf = fi / STRIDE;
                        for ai in Bits(ma) {
                            if (tab[qf][ai] & tb) != 0 {
                                let am = (ai / STRIDE, ai % STRIDE);
                                if !(qf == 1 && self.abs1) {
                                    tr.needed.insert((qf, Some(am), tgt));
                                }
                                if qf == 0 && am.1 == 0 && tgt.0 != 0 && tr.ub.insert(am.0) {
                                    tr.bw.push_back(am.0);
                                }
                                self.trace(tab, env, f, (qf, 0), tr);
                                self.trace(tab, env, a, am, tr);
                                return;
                            }
                        }
                    }
                }
            }
        }
    }
}

struct PeelTrace {
    needed: HashSet<(usize, Option<Mark>, Mark)>,
    peel_qs: HashSet<usize>,
    ub: HashSet<usize>,
    bw: VecDeque<usize>,
    used_cls: Vec<Vec<(usize, Vec<Mark>)>>,
    bud: usize,
}

type PeelCls = (usize, Vec<Mark>);

fn seed_pins(
    meta: &PeelMeta,
    w: &SchemeTerm,
    lams: usize,
    max_q: usize,
) -> (Vec<PeelCls>, HashMap<PeelCls, usize>) {
    fn whnf(
        m: &PeelMeta,
        env: &[Option<Mark>],
        t: &SchemeTerm,
        pin: &mut Vec<(usize, Vec<Mark>)>,
        map: &mut HashMap<(usize, Vec<Mark>), usize>,
        max_q: usize,
        st: &mut usize,
    ) -> Option<Mark> {
        if *st == 0 {
            return None;
        }
        *st -= 1;
        match t {
            Var(i) => *env.get(*i)?,
            Lam(b) if !uses_var(b, 0) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                let (q, k) = whnf(m, &nx, b, pin, map, max_q, st)?;
                Some((q, (k + 1).min(MAX_K)))
            }
            Lam(b) => {
                let c = m.closure(env, b)?;
                let q = if let Some(&q) = map.get(&c) {
                    q
                } else {
                    if pin.len() >= max_q {
                        return None;
                    }
                    let q = pin.len();
                    pin.push(c.clone());
                    map.insert(c, q);
                    q
                };
                Some((q, 0))
            }
            App(f, a) => {
                let (qf, kf) = whnf(m, env, f, pin, map, max_q, st)?;
                if kf > 0 {
                    return Some((qf, kf - 1));
                }
                if qf < 2 || qf >= pin.len() {
                    return Some((qf, 0));
                }
                let qa = whnf(m, env, a, pin, map, max_q, st)?;
                let (sid, pe) = pin[qf].clone();
                whnf(
                    m,
                    &m.full_env(sid, &pe, Some(qa)),
                    &m.sites[sid],
                    pin,
                    map,
                    max_q,
                    st,
                )
            }
        }
    }
    let mut pin = vec![(usize::MAX, vec![]); 2];
    let mut map = HashMap::new();
    let init = vec![Some((0usize, 0usize)); lams];
    let mut st = 1_500;
    let _ = whnf(meta, &init, w, &mut pin, &mut map, max_q, &mut st);
    (pin, map)
}

fn run_peel_gfp(
    w: &SchemeTerm,
    lams: usize,
    extra: usize,
    allow_zero: bool,
    abs1: bool,
    max_q: usize,
) -> Option<IndexedMarkKind> {
    let meta = PeelMeta::of(w)?;
    let (pin, map) = seed_pins(&meta, w, lams, max_q.min(MAX_Q));
    let qn = pin.len();
    if qn <= 2 || qn * STRIDE > 126 {
        return None;
    }
    let no_arg = qn * STRIDE;
    let all_m = (1u128 << no_arg) - 1;
    let q0_m = (1u128 << STRIDE) - 1;
    let nz_m = all_m & !q0_m;
    let cap_m = if abs1 { nz_m } else { all_m };
    let mut site_mask = vec![0u128; meta.sites.len()];
    for (q, (sid, _)) in pin.iter().enumerate().skip(2) {
        site_mask[*sid] |= bit(q, 0);
    }
    let mut gfp = PeelGfp {
        m: &meta,
        no_arg,
        site_mask,
        sat: HashMap::new(),
        sat_cnt: vec![0; meta.sites.len()],
        sat_cap: (qn * qn).min(2_048),
        abs1,
        nz_m,
    };
    for c in pin.iter().skip(2) {
        if gfp.sat.insert(c.clone(), gfp.site_mask[c.0]).is_none() {
            gfp.sat_cnt[c.0] += 1;
        }
    }
    let (mut tab, mut bad) = (
        vec![vec![all_m; no_arg + 1]; qn],
        ((1u128 << qn) - 1) & !1u128,
    );
    let mut gfp_bud: usize = 2_000_000;
    let mut converged = false;
    for _ in 0..120 {
        let (ot, ob, mut chg) = (tab.clone(), bad, false);
        tab[0][no_arg] = if allow_zero { bit(0, 0) } else { 0 };
        for (ai, slot) in tab[0].iter_mut().enumerate().take(no_arg) {
            let (qa, ka) = (ai / STRIDE, ai % STRIDE);
            *slot = if !allow_zero {
                0
            } else if ka == 0 && (bad >> qa) & 1 != 0 {
                all_m
            } else if ka == 0 {
                bit(0, 0)
            } else {
                0
            };
        }
        let m1 = if abs1 { nz_m } else { bit(1, 0) };
        tab[1][no_arg] = m1;
        for (ai, slot) in tab[1].iter_mut().enumerate().take(no_arg) {
            *slot = if ai == idx(0, 0) { m1 } else { 0 };
        }
        for q in 2..qn {
            let (sid, ref pe) = pin[q];
            for (ai, slot) in tab[q].iter_mut().enumerate().take(no_arg + 1) {
                if gfp_bud == 0 {
                    return None;
                }
                gfp_bud -= 1;
                let arg = (ai < no_arg).then_some((ai / STRIDE, ai % STRIDE));
                let fe = meta.full_env(sid, pe, arg);
                *slot &= gfp.ev(&ot, &fe, &meta.sites[sid], true) & cap_m;
            }
        }
        let keys: Vec<_> = gfp.sat.keys().cloned().collect();
        for c in keys {
            let (cur_m, own) = (gfp.sat[&c], map.get(&c).copied());
            if cur_m == 0 || own.is_some_and(|oq| cur_m == bit(oq, 0)) {
                continue;
            }
            let (sid, ref pe) = c;
            let mut nm = cur_m;
            for ai in (0..=no_arg).rev() {
                if !Bits(nm).any(|i| own != Some(i / STRIDE) && tab[i / STRIDE][ai] != 0) {
                    continue;
                }
                if gfp_bud == 0 {
                    return None;
                }
                gfp_bud -= 1;
                let arg = (ai < no_arg).then_some((ai / STRIDE, ai % STRIDE));
                let fe = meta.full_env(sid, pe, arg);
                let ev_a = gfp.ev(&ot, &fe, &meta.sites[sid], true);
                for i in Bits(nm) {
                    let q = i / STRIDE;
                    if own != Some(q) && (tab[q][ai] & !ev_a) != 0 {
                        nm &= !bit(q, 0);
                    }
                }
                if nm == 0 || own.is_some_and(|oq| nm == bit(oq, 0)) {
                    break;
                }
            }
            if nm != cur_m {
                gfp.sat.insert(c, nm);
                chg = true;
            }
        }
        loop {
            let bad_k0 = Bits(bad).fold(0u128, |a, q| a | bit(q, 0));
            let nb = (1..qn).fold(0u128, |acc, q| {
                if (bad >> q) & 1 != 0 && ((tab[q][no_arg] | tab[q][idx(0, 0)]) & bad_k0) != 0 {
                    acc | (1u128 << q)
                } else {
                    acc
                }
            });
            if nb == bad {
                break;
            }
            bad = nb;
        }
        if !chg && tab == ot && bad == ob {
            converged = true;
            break;
        }
    }
    if !converged {
        return None;
    }
    let init = vec![Some((0usize, 0usize)); lams];
    let ev_w = gfp.ev(&tab, &init, w, false);
    let target_q = (1..qn).find(|&q| {
        (bad >> q) & 1 != 0
            && (ev_w & bit(q, 0)) != 0
            && (extra == 0 || (tab[q][no_arg] & bit(q, 0)) != 0)
    })?;
    let mut tr = PeelTrace {
        needed: HashSet::from([(1, Some((0, 0)), (1, 0)), (1, None, (1, 0))]),
        peel_qs: HashSet::new(),
        ub: HashSet::from([1, target_q]),
        bw: VecDeque::from([1, target_q]),
        used_cls: (0..qn)
            .map(|q| if q >= 2 { vec![pin[q].clone()] } else { vec![] })
            .collect(),
        bud: 8_000,
    };
    if extra > 0 && !(target_q == 1 && abs1) {
        tr.needed.insert((target_q, None, (target_q, 0)));
    }
    gfp.trace(&tab, &init, w, (target_q, 0), &mut tr);
    let mut exp_c = HashSet::new();
    let bad_k0 = Bits(bad).fold(0u128, |a, q| a | bit(q, 0));
    while tr.bud > 0 {
        let mut progress = false;
        while let Some(bq) = tr.bw.pop_front() {
            if bq == 1 {
                continue;
            }
            let (arg, mask) = if (tab[bq][no_arg] & bad_k0) != 0 {
                (None, tab[bq][no_arg] & bad_k0)
            } else {
                (Some((0, 0)), tab[bq][idx(0, 0)] & bad_k0)
            };
            if mask != 0 {
                let r = mask.trailing_zeros() as usize / STRIDE;
                progress |= tr.needed.insert((bq, arg, (r, 0)));
                if tr.ub.insert(r) {
                    tr.bw.push_back(r);
                }
            }
        }
        for r in tr
            .needed
            .iter()
            .copied()
            .filter(|r| r.0 >= 2)
            .collect::<Vec<_>>()
        {
            for ci in 0..tr.used_cls[r.0].len() {
                if exp_c.insert((ci, r.0, r.1, r.2)) {
                    let (sid, pe) = tr.used_cls[r.0][ci].clone();
                    gfp.trace(
                        &tab,
                        &meta.full_env(sid, &pe, r.1),
                        &meta.sites[sid],
                        r.2,
                        &mut tr,
                    );
                    progress = true;
                }
            }
        }
        if !progress {
            break;
        }
    }
    let mut uq: Vec<usize> = vec![0, 1, target_q];
    for &(qf, arg, (qb, _)) in &tr.needed {
        uq.extend([qf, qb]);
        if let Some((qa, _)) = arg {
            uq.push(qa);
        }
    }
    uq.extend(tr.ub.iter().copied());
    uq.extend(tr.peel_qs.iter().copied());
    uq.sort_unstable();
    uq.dedup();
    let rm = |x: usize| uq.binary_search(&x).unwrap();
    let mut bqs: Vec<usize> = tr.ub.into_iter().map(rm).collect();
    bqs.sort_unstable();
    let mut rules: Vec<IRule> = tr
        .needed
        .into_iter()
        .map(|(qf, a, (qb, kb))| IRule {
            qf: rm(qf),
            kf: C(0),
            arg: a.map(|(qa, ka)| (rm(qa), C(ka))),
            qb: rm(qb),
            kb: C(kb),
        })
        .collect();
    for pq in tr.peel_qs {
        let q = rm(pq);
        rules.push(IRule {
            qf: q,
            kf: V0(1),
            arg: None,
            qb: q,
            kb: V0(0),
        });
    }
    if let Some(k) = finalize_i(
        uq.len(),
        bqs.clone(),
        None,
        vec![],
        rm(target_q),
        rules.clone(),
        lams,
        extra,
        w,
    ) {
        return Some(k);
    }
    if abs1 {
        return finalize_i(
            uq.len(),
            bqs,
            Some(1),
            (1..uq.len()).collect(),
            rm(target_q),
            rules,
            lams,
            extra,
            w,
        );
    }
    None
}

pub(super) fn synth_peel_gfp(w: &SchemeTerm, lams: usize, extra: usize) -> Option<IndexedMarkKind> {
    [(false, true, 24), (true, true, 32)]
        .into_iter()
        .find_map(|(az, a1, mq)| run_peel_gfp(w, lams, extra, az, a1, mq))
}
