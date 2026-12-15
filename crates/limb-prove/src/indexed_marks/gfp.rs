//! Engine 2 (`Tag I`): Site-guided co-inductive subtyping multi-bad GFP synthesizer.

use super::{finalize_i, IExpr::C, IRule, IndexedMarkKind};
use crate::schemes::SchemeTerm::{self, App, Lam, Var};
use smallvec::SmallVec;
use std::collections::{HashMap, HashSet, VecDeque};

type Pe = SmallVec<[usize; 4]>;
const MAX_FE: usize = 16;

struct Bits(u128);

impl Iterator for Bits {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        (self.0 != 0).then(|| {
            let q = self.0.trailing_zeros() as usize;
            self.0 &= self.0 - 1;
            q
        })
    }
}

fn collect_sites(t: &SchemeTerm, out: &mut Vec<SchemeTerm>) {
    match t {
        Var(_) => {}
        App(f, a) => {
            collect_sites(f, out);
            collect_sites(a, out);
        }
        Lam(b) => {
            if !out.contains(b.as_ref()) {
                out.push(b.as_ref().clone());
            }
            collect_sites(b, out);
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

fn uses_var(t: &SchemeTerm, d: usize) -> bool {
    match t {
        Var(i) => *i == d,
        Lam(b) => uses_var(b, d + 1),
        App(f, a) => uses_var(f, d) || uses_var(a, d),
    }
}

struct SiteMeta {
    sites: Vec<SchemeTerm>,
    fvs: Vec<Vec<usize>>,
    fe_len: Vec<usize>,
    is_k: Vec<bool>,
    is_const: Vec<bool>,
}

impl SiteMeta {
    fn of(w: &SchemeTerm) -> Option<Self> {
        let mut sites = Vec::new();
        collect_sites(w, &mut sites);
        if sites.is_empty() || sites.len() > 12 {
            return None;
        }
        let fvs: Vec<Vec<usize>> = sites
            .iter()
            .map(|b| {
                let mut v = Vec::new();
                fvs_of(b, 1, &mut v);
                v.sort_unstable();
                v
            })
            .collect();
        let fe_len: Vec<usize> = fvs
            .iter()
            .map(|v| v.iter().copied().max().map_or(0, |m| m + 1) + 1)
            .collect();
        if fe_len.iter().any(|&l| l > MAX_FE) {
            return None;
        }
        Some(Self {
            is_k: sites
                .iter()
                .map(|b| matches!(b, Var(i) if *i > 0))
                .collect(),
            is_const: sites.iter().map(|b| !uses_var(b, 0)).collect(),
            sites,
            fvs,
            fe_len,
        })
    }

    #[inline]
    fn fill_env<'a>(
        &self,
        sid: usize,
        pe: &[usize],
        arg: Option<usize>,
        buf: &'a mut [Option<usize>; MAX_FE],
    ) -> &'a [Option<usize>] {
        let len = self.fe_len[sid];
        buf[..len].fill(None);
        buf[0] = arg;
        for (&fv, &v) in self.fvs[sid].iter().zip(pe.iter()) {
            buf[fv + 1] = Some(v);
        }
        &buf[..len]
    }

    fn closure(&self, env: &[Option<usize>], b: &SchemeTerm) -> Option<(usize, Pe)> {
        let sid = self.sites.iter().position(|s| s == b)?;
        let mut pe = Pe::with_capacity(self.fvs[sid].len());
        for &fv in &self.fvs[sid] {
            pe.push((*env.get(fv)?)?);
        }
        Some((sid, pe))
    }
}

#[derive(Clone)]
enum NeedVal {
    Pin(usize),
    Cls(usize, Vec<NeedVal>),
    Thunk(usize),
}

type NeedSlot = (Vec<Option<NeedVal>>, SchemeTerm, Option<NeedVal>, bool);

struct PinSeed<'a> {
    m: &'a SiteMeta,
    max_q: usize,
    pin: Vec<(usize, Pe)>,
    kd: Vec<usize>,
    map: HashMap<(usize, Pe), usize>,
    approx: Vec<Vec<u128>>,
    seen_p: Vec<Vec<bool>>,
    work: VecDeque<(usize, usize)>,
    bud: usize,
}

impl PinSeed<'_> {
    fn add(&mut self, sid: usize, pe: Pe) -> Option<usize> {
        if let Some(&q) = self.map.get(&(sid, pe.clone())) {
            return Some(q);
        }
        let kd = if self.m.is_k[sid] {
            1 + pe.first().map_or(0, |&v| self.kd[v])
        } else {
            0
        };
        if kd > 6 || self.pin.len() >= self.max_q {
            return None;
        }
        let q = self.pin.len();
        self.pin.push((sid, pe.clone()));
        self.kd.push(kd);
        self.map.insert((sid, pe), q);
        Some(q)
    }

    fn whnf(
        &mut self,
        env: &[Option<usize>],
        t: &SchemeTerm,
        probe: &mut VecDeque<usize>,
        st: &mut usize,
    ) -> Option<usize> {
        *st = st.checked_sub(1)?;
        match t {
            Var(i) => *env.get(*i)?,
            Lam(b) => {
                let (sid, pe) = self.m.closure(env, b)?;
                let q = self.add(sid, pe)?;
                if probe.len() < 128 {
                    probe.push_back(q);
                }
                Some(q)
            }
            App(f, a) => {
                let qf = self.whnf(env, f, probe, st)?;
                if qf == 0 {
                    let _ = self.whnf(env, a, probe, st);
                    return Some(0);
                }
                if qf < 2 || qf >= self.pin.len() {
                    return Some(qf);
                }
                let (sid, pe) = self.pin[qf].clone();
                let mut buf = [None; MAX_FE];
                let arg = if self.m.is_const[sid] {
                    None
                } else {
                    Some(self.whnf(env, a, probe, st)?)
                };
                let fe = self.m.fill_env(sid, &pe, arg, &mut buf);
                self.whnf(fe, &self.m.sites[sid], probe, st)
            }
        }
    }

    fn whnf_need(
        &mut self,
        env: &[Option<NeedVal>],
        t: &SchemeTerm,
        th: &mut Vec<NeedSlot>,
        probe: &mut VecDeque<usize>,
        st: &mut usize,
    ) -> Option<NeedVal> {
        *st = st.checked_sub(1)?;
        match t {
            Var(i) => match env.get(*i)?.as_ref()?.clone() {
                NeedVal::Thunk(ti) => {
                    if let Some(v) = th[ti].2.clone() {
                        return Some(v);
                    }
                    if th[ti].3 {
                        return None;
                    }
                    th[ti].3 = true;
                    let (te, tt) = (th[ti].0.clone(), th[ti].1.clone());
                    let res = self.whnf_need(&te, &tt, th, probe, st);
                    (th[ti].3, th[ti].2) = (false, res.clone());
                    res
                }
                v => Some(v),
            },
            Lam(b) => {
                let sid = self.m.sites.iter().position(|s| s == b.as_ref())?;
                let mut pe = Vec::with_capacity(self.m.fvs[sid].len());
                let mut pins = Some(Pe::with_capacity(self.m.fvs[sid].len()));
                for &fv in &self.m.fvs[sid] {
                    let v = match env.get(fv)?.as_ref()?.clone() {
                        NeedVal::Thunk(ti) => th[ti].2.clone().unwrap_or(NeedVal::Thunk(ti)),
                        other => other,
                    };
                    match (&mut pins, &v) {
                        (Some(ps), NeedVal::Pin(q)) => ps.push(*q),
                        _ => pins = None,
                    }
                    pe.push(v);
                }
                if let Some(q) = pins.and_then(|ps| self.add(sid, ps)) {
                    if probe.len() < 128 {
                        probe.push_back(q);
                    }
                    return Some(NeedVal::Pin(q));
                }
                Some(NeedVal::Cls(sid, pe))
            }
            App(f, a) => {
                let vf = self.whnf_need(env, f, th, probe, st)?;
                let (sid, pe) = match vf {
                    NeedVal::Pin(q) if q < 2 => return Some(NeedVal::Pin(q)),
                    NeedVal::Pin(q) => {
                        let (s, p) = self.pin[q].clone();
                        (s, p.into_iter().map(NeedVal::Pin).collect())
                    }
                    NeedVal::Cls(s, p) => (s, p),
                    NeedVal::Thunk(_) => return None,
                };
                let arg = if self.m.is_const[sid] {
                    None
                } else if th.len() < 512 {
                    th.push((env.to_vec(), a.as_ref().clone(), None, false));
                    Some(NeedVal::Thunk(th.len() - 1))
                } else {
                    return None;
                };
                let mut fe = vec![None; self.m.fe_len[sid]];
                fe[0] = arg;
                for (&fv, v) in self.m.fvs[sid].iter().zip(pe) {
                    fe[fv + 1] = Some(v);
                }
                self.whnf_need(&fe, &self.m.sites[sid], th, probe, st)
            }
        }
    }

    fn disc(&mut self, env: &[Option<usize>], t: &SchemeTerm) -> u128 {
        if self.bud == 0 {
            return 0;
        }
        self.bud -= 1;
        match t {
            Var(i) => env.get(*i).copied().flatten().map_or(0, |q| 1u128 << q),
            Lam(b) => self
                .m
                .closure(env, b)
                .and_then(|(s, p)| self.add(s, p))
                .map_or(0, |q| 1u128 << q),
            App(f, a) => {
                let (mf, ma) = (self.disc(env, f), self.disc(env, a));
                let mut out = 0u128;
                for qf in Bits(mf) {
                    if qf < 2 {
                        out |= 1u128 << qf;
                        continue;
                    }
                    out |= self.approx[qf][self.max_q];
                    for qa in Bits(ma) {
                        if !self.seen_p[qf][qa] {
                            self.seen_p[qf][qa] = true;
                            self.work.push_back((qf, qa));
                        }
                        out |= self.approx[qf][qa];
                    }
                }
                out
            }
        }
    }
}

type SatRow = (usize, Pe, u128, Option<usize>);

struct SubGfp<'a> {
    m: &'a SiteMeta,
    qn: usize,
    site_mask: Vec<u128>,
    sat_list: Vec<SatRow>,
    sat_idx: HashMap<(usize, Pe), usize>,
    sat_cnt: Vec<usize>,
    sat_cap: usize,
    abs1: bool,
    nz_m: u128,
}

struct Trace {
    needed: HashSet<(usize, Option<usize>, usize)>,
    ub: HashSet<usize>,
    bw: VecDeque<usize>,
    used_cls: Vec<Vec<(usize, Pe)>>,
    bud: usize,
}

impl SubGfp<'_> {
    fn ev(&mut self, tab: &[Vec<u128>], env: &[Option<usize>], t: &SchemeTerm, grow: bool) -> u128 {
        match t {
            Var(i) => match env.get(*i).copied().flatten() {
                Some(1) if self.abs1 => self.nz_m,
                Some(q) => 1u128 << q,
                None => 0,
            },
            Lam(b) => {
                let mut nx = [None; MAX_FE + 1];
                let nlen = (env.len() + 1).min(MAX_FE + 1);
                nx[1..nlen].copy_from_slice(&env[..nlen - 1]);
                let mut out = if (self.ev(tab, &nx[..nlen], b, grow) & 2) != 0 {
                    if self.abs1 {
                        self.nz_m
                    } else {
                        2
                    }
                } else {
                    0
                };
                if let Some((sid, pe)) = self.m.closure(env, b) {
                    let key = (sid, pe);
                    out |= if let Some(&idx) = self.sat_idx.get(&key) {
                        self.sat_list[idx].2
                    } else if grow && self.sat_cnt[sid] < self.sat_cap {
                        self.sat_cnt[sid] += 1;
                        let (idx, mask) = (self.sat_list.len(), self.site_mask[sid]);
                        self.sat_list.push((sid, key.1.clone(), mask, None));
                        self.sat_idx.insert(key, idx);
                        mask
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
                let ma = self.ev(tab, env, a, grow);
                let mut out = 0u128;
                for qf in Bits(mf) {
                    out |= tab[qf][self.qn];
                    for qa in Bits(ma) {
                        out |= tab[qf][qa];
                    }
                }
                if self.abs1 && (out & 2) != 0 {
                    out |= self.nz_m;
                }
                out
            }
        }
    }

    fn pick_app_rule(
        &self,
        tab: &[Vec<u128>],
        mf: u128,
        ma: Option<u128>,
        tgt: usize,
        tr: &Trace,
    ) -> Option<(usize, Option<usize>)> {
        let mut fallback = None;
        for qf in Bits(mf) {
            let mut check = |arg: Option<usize>| {
                let col = arg.unwrap_or(self.qn);
                if (tab[qf][col] >> tgt) & 1 == 0 {
                    return false;
                }
                if (qf == 1 && self.abs1) || tr.needed.contains(&(qf, arg, tgt)) {
                    return true;
                }
                fallback.get_or_insert((qf, arg));
                false
            };
            match ma {
                None if check(None) => return Some((qf, None)),
                Some(mv) => {
                    for qa in Bits(mv) {
                        if check(Some(qa)) {
                            return Some((qf, Some(qa)));
                        }
                    }
                }
                _ => {}
            }
        }
        fallback
    }

    fn trace(
        &mut self,
        tab: &[Vec<u128>],
        env: &[Option<usize>],
        t: &SchemeTerm,
        want: usize,
        tr: &mut Trace,
    ) {
        if tr.bud == 0 {
            return;
        }
        tr.bud -= 1;
        match t {
            Var(_) => {}
            Lam(b) => {
                if want != 1 {
                    if let Some(c) = self.m.closure(env, b) {
                        if self
                            .sat_idx
                            .get(&c)
                            .is_some_and(|&i| (self.sat_list[i].2 >> want) & 1 != 0)
                        {
                            if !tr.used_cls[want].contains(&c) {
                                tr.used_cls[want].push(c);
                            }
                            return;
                        }
                    }
                    if !self.abs1 || want == 0 {
                        return;
                    }
                }
                let mut nx = [None; MAX_FE + 1];
                let nlen = (env.len() + 1).min(MAX_FE + 1);
                nx[1..nlen].copy_from_slice(&env[..nlen - 1]);
                self.trace(tab, &nx[..nlen], b, 1, tr);
            }
            App(f, a) => {
                let mf = self.ev(tab, env, f, false);
                let mut ma = None;
                let tgts = [want, 1];
                let slice = if self.abs1 && want > 1 {
                    &tgts[..]
                } else {
                    &tgts[..1]
                };
                for &tgt in slice {
                    let hit = self.pick_app_rule(tab, mf, None, tgt, tr).or_else(|| {
                        let mv = *ma.get_or_insert_with(|| self.ev(tab, env, a, false));
                        self.pick_app_rule(tab, mf, Some(mv), tgt, tr)
                    });
                    if let Some((qf, arg)) = hit {
                        if !(qf == 1 && self.abs1) {
                            tr.needed.insert((qf, arg, tgt));
                        }
                        if let Some(qa) = arg {
                            if qf == 0 && tgt != 0 && tr.ub.insert(qa) {
                                tr.bw.push_back(qa);
                            }
                        }
                        self.trace(tab, env, f, qf, tr);
                        if let Some(qa) = arg {
                            self.trace(tab, env, a, qa, tr);
                        }
                        return;
                    }
                }
            }
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn extract(
        &mut self,
        pin: &[(usize, Pe)],
        tab: &[Vec<u128>],
        bad: u128,
        w: &SchemeTerm,
        lams: usize,
        extra: usize,
        target_q: usize,
    ) -> Option<IndexedMarkKind> {
        let (qn, init_opt) = (self.qn, vec![Some(0usize); lams]);
        let mut tr = Trace {
            needed: HashSet::from([(1, Some(0), 1), (1, None, 1)]),
            ub: HashSet::from([1, target_q]),
            bw: VecDeque::from([1, target_q]),
            used_cls: (0..qn)
                .map(|q| (q >= 2).then(|| pin[q].clone()).into_iter().collect())
                .collect(),
            bud: 12_000,
        };
        if extra > 0 && !(target_q == 1 && self.abs1) {
            tr.needed.insert((target_q, None, target_q));
        }
        self.trace(tab, &init_opt, w, target_q, &mut tr);
        let (mut exp_c, mut buf) = (HashSet::new(), [None; MAX_FE]);
        while tr.bud > 0 {
            let mut progress = false;
            while let Some(bq) = tr.bw.pop_front() {
                if bq == 1 {
                    continue;
                }
                let (arg, mask) = if (tab[bq][qn] & bad) != 0 {
                    (None, tab[bq][qn] & bad)
                } else {
                    (Some(0), tab[bq][0] & bad)
                };
                if mask != 0 {
                    let r = mask.trailing_zeros() as usize;
                    progress |= tr.needed.insert((bq, arg, r));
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
                        let fe = self.m.fill_env(sid, &pe, r.1, &mut buf);
                        self.trace(tab, fe, &self.m.sites[sid], r.2, &mut tr);
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }
        let mut uq: Vec<usize> = vec![0, 1, target_q];
        for &(qf, arg, qb) in &tr.needed {
            uq.extend([qf, qb]);
            uq.extend(arg);
        }
        uq.extend(tr.ub.iter().copied());
        uq.sort_unstable();
        uq.dedup();
        let rm_f = |x: usize| uq.binary_search(&x).unwrap();
        let mut bqs: Vec<usize> = tr.ub.into_iter().map(rm_f).collect();
        bqs.sort_unstable();
        let mut rules: Vec<IRule> = tr
            .needed
            .into_iter()
            .map(|(qf, a, qb)| IRule {
                qf: rm_f(qf),
                kf: C(0),
                arg: a.map(|x| (rm_f(x), C(0))),
                qb: rm_f(qb),
                kb: C(0),
            })
            .collect();
        rules.sort_by_key(|r| (r.qf, r.arg.map(|a| a.0 + 1).unwrap_or(0), r.qb));
        let (tq, qn_u) = (rm_f(target_q), uq.len());
        let run = |aq, nz| finalize_i(qn_u, bqs.clone(), aq, nz, tq, rules.clone(), lams, extra, w);
        run(None, vec![]).or_else(|| {
            self.abs1
                .then(|| run(Some(1), (1..qn_u).collect()))
                .flatten()
        })
    }
}

fn sub_gfp(
    w: &SchemeTerm,
    lams: usize,
    extra: usize,
    allow_zero: bool,
    abs1: bool,
    max_q: usize,
) -> Option<IndexedMarkKind> {
    let meta = SiteMeta::of(w)?;
    let init_opt = vec![Some(0usize); lams];
    let mut seed = PinSeed {
        m: &meta,
        max_q,
        pin: vec![(usize::MAX, Pe::new()); 2],
        kd: vec![0, 0],
        map: HashMap::new(),
        approx: vec![vec![0u128; max_q + 1]; max_q],
        seen_p: vec![vec![false; max_q]; max_q],
        work: VecDeque::new(),
        bud: if max_q <= 64 { 20_000 } else { 35_000 },
    };
    let (mut probe, mut probed, mut buf) = (VecDeque::new(), HashSet::new(), [None; MAX_FE]);
    let mut st = if allow_zero { 400 } else { 2_000 };
    if seed.whnf(&init_opt, w, &mut probe, &mut st).is_none() {
        let init_need: Vec<_> = init_opt.iter().map(|o| o.map(NeedVal::Pin)).collect();
        let (mut th, mut st_n) = (Vec::new(), 600);
        let _ = seed.whnf_need(&init_need, w, &mut th, &mut probe, &mut st_n);
    }
    if allow_zero {
        while let Some(q) = probe.pop_front() {
            if !probed.insert(q) || seed.pin.len() >= max_q || q < 2 || q >= seed.pin.len() {
                continue;
            }
            let (sid, pe) = seed.pin[q].clone();
            let mut st2 = 150;
            let fe = meta.fill_env(sid, &pe, Some(0), &mut buf);
            let _ = seed.whnf(fe, &meta.sites[sid], &mut probe, &mut st2);
        }
    }
    for _ in 0..4 {
        if seed.bud == 0 || seed.pin.len() >= max_q {
            break;
        }
        let bc = seed.pin.len();
        seed.disc(&init_opt, w);
        for qf in 2..seed.pin.len() {
            let (sid, pe) = seed.pin[qf].clone();
            if meta.is_const[sid] {
                let fe = meta.fill_env(sid, &pe, None, &mut buf);
                seed.approx[qf][max_q] |= seed.disc(fe, &meta.sites[sid]);
            } else if allow_zero && !seed.seen_p[qf][0] {
                seed.seen_p[qf][0] = true;
                seed.work.push_back((qf, 0));
            }
        }
        while let Some((qf, qa)) = seed.work.pop_front() {
            if seed.bud == 0 || seed.pin.len() >= max_q {
                break;
            }
            let (sid, pe) = seed.pin[qf].clone();
            let fe = meta.fill_env(sid, &pe, Some(qa), &mut buf);
            seed.approx[qf][qa] |= seed.disc(fe, &meta.sites[sid]);
        }
        if seed.pin.len() == bc && seed.work.is_empty() {
            break;
        }
    }
    let qn = seed.pin.len();
    if qn <= 2 || qn > 126 {
        return None;
    }
    let (all_m, nz_m) = ((1u128 << qn) - 1, ((1u128 << qn) - 1) & !1u128);
    let cap_m = if abs1 { nz_m } else { all_m };
    let mut site_mask = vec![0u128; meta.sites.len()];
    for q in 2..qn {
        site_mask[seed.pin[q].0] |= 1u128 << q;
    }
    let mut gfp = SubGfp {
        m: &meta,
        qn,
        site_mask,
        sat_list: Vec::new(),
        sat_idx: HashMap::new(),
        sat_cnt: vec![0; meta.sites.len()],
        sat_cap: (qn * qn).min(4_096),
        abs1,
        nz_m,
    };
    for (q, c) in seed.pin.iter().enumerate().take(qn).skip(2) {
        let idx = gfp.sat_list.len();
        gfp.sat_list
            .push((c.0, c.1.clone(), gfp.site_mask[c.0], Some(q)));
        gfp.sat_idx.insert(c.clone(), idx);
        gfp.sat_cnt[c.0] += 1;
    }
    let (mut tab, mut bad) = (vec![vec![all_m; qn + 1]; qn], nz_m);
    let mut gfp_bud: usize = if max_q <= 64 { 20_000_000 } else { 15_000_000 };
    let (mut non_empty, mut converged, m1) =
        (vec![0u128; qn + 1], false, if abs1 { nz_m } else { 2 });
    for _ in 0..160 {
        let (ot, ob, mut chg) = (tab.clone(), bad, false);
        (tab[0][qn], tab[1][qn]) = (u128::from(allow_zero), m1);
        for qa in 0..qn {
            tab[0][qa] = if !allow_zero {
                0
            } else if (bad >> qa) & 1 != 0 {
                all_m
            } else {
                1
            };
            tab[1][qa] = if qa == 0 { m1 } else { 0 };
        }
        for q in 2..qn {
            let (sid, ref pe) = seed.pin[q];
            let qas = if meta.is_const[sid] { qn..=qn } else { 0..=qn };
            for qa in qas {
                gfp_bud = gfp_bud.checked_sub(1)?;
                let fe = meta.fill_env(sid, pe, (qa < qn).then_some(qa), &mut buf);
                let ev_v = gfp.ev(&ot, fe, &meta.sites[sid], true) & cap_m;
                if meta.is_const[sid] {
                    tab[q].iter_mut().take(qn + 1).for_each(|s| *s &= ev_v);
                } else {
                    tab[q][qa] &= ev_v;
                }
            }
        }
        non_empty.fill(0);
        for (q, row) in tab.iter().enumerate().take(qn).skip(2) {
            for (qa, &v) in row.iter().enumerate().take(qn + 1) {
                if v != 0 {
                    non_empty[qa] |= 1u128 << q;
                }
            }
        }
        for idx in 0..gfp.sat_list.len() {
            let (sid, cur_m, own) = (
                gfp.sat_list[idx].0,
                gfp.sat_list[idx].2,
                gfp.sat_list[idx].3,
            );
            let own_b = own.map_or(0u128, |oq| 1u128 << oq);
            if cur_m == 0 || cur_m == own_b {
                continue;
            }
            let (pe, mut nm) = (gfp.sat_list[idx].1.clone(), cur_m);
            let qas = if meta.is_const[sid] { qn..=qn } else { 0..=qn };
            for qa in qas.rev() {
                let check_m = (nm & !own_b) & non_empty[qa];
                if check_m == 0 {
                    continue;
                }
                gfp_bud = gfp_bud.checked_sub(1)?;
                let fe = meta.fill_env(sid, &pe, (qa < qn).then_some(qa), &mut buf);
                let ev_a = gfp.ev(&ot, fe, &meta.sites[sid], true);
                for q in Bits(check_m) {
                    if (tab[q][qa] & !ev_a) != 0 {
                        nm &= !(1u128 << q);
                    }
                }
                if nm == 0 || nm == own_b {
                    break;
                }
            }
            if nm != cur_m {
                gfp.sat_list[idx].2 = nm;
                chg = true;
            }
        }
        loop {
            let nb = (1..qn)
                .filter(|&q| (bad >> q) & 1 != 0 && ((tab[q][qn] | tab[q][0]) & bad) != 0)
                .fold(0u128, |acc, q| acc | (1u128 << q));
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
    let mut cand = gfp.ev(&tab, &init_opt, w, false) & bad;
    if extra > 0 {
        cand = Bits(cand)
            .filter(|&q| (tab[q][qn] >> q) & 1 != 0)
            .fold(0u128, |a, q| a | (1u128 << q));
    }
    Bits(cand)
        .take(3)
        .find_map(|tq| gfp.extract(&seed.pin, &tab, bad, w, lams, extra, tq))
}

pub(super) fn synth_finite_fast(
    w: &SchemeTerm,
    lams: usize,
    extra: usize,
) -> Option<IndexedMarkKind> {
    sub_gfp(w, lams, extra, false, true, 48)
}

pub(super) fn synth_finite_deep(
    w: &SchemeTerm,
    lams: usize,
    extra: usize,
) -> Option<IndexedMarkKind> {
    [(true, true, 64), (true, false, 64), (false, true, 96)]
        .into_iter()
        .find_map(|(az, a1, mq)| sub_gfp(w, lams, extra, az, a1, mq))
}
