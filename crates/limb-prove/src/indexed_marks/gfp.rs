//! Engine 2 (`Tag I`): Site-guided co-inductive subtyping multi-bad GFP synthesizer.

use super::{finalize_i, IExpr::C, IRule, IndexedMarkKind};
use crate::schemes::SchemeTerm::{self, App, Lam, Var};
use std::collections::{HashMap, HashSet, VecDeque};

struct Bits(u64);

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
    is_k: Vec<bool>,
    is_const: Vec<bool>,
}

impl SiteMeta {
    fn of(w: &SchemeTerm) -> Option<Self> {
        let mut sites = Vec::new();
        collect_sites(w, &mut sites);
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
        let is_k = sites
            .iter()
            .map(|b| matches!(b, Var(i) if *i > 0))
            .collect();
        let is_const = sites.iter().map(|b| !uses_var(b, 0)).collect();
        Some(Self {
            sites,
            fvs,
            is_k,
            is_const,
        })
    }

    fn full_env(&self, sid: usize, pe: &[usize], arg: Option<usize>) -> Vec<Option<usize>> {
        let mut fe = vec![None; self.fvs[sid].iter().copied().max().map_or(0, |m| m + 1) + 1];
        fe[0] = arg;
        for (&fv, &v) in self.fvs[sid].iter().zip(pe.iter()) {
            fe[fv + 1] = Some(v);
        }
        fe
    }

    fn closure(&self, env: &[Option<usize>], b: &SchemeTerm) -> Option<(usize, Vec<usize>)> {
        let sid = self.sites.iter().position(|s| s == b)?;
        let mut pe = Vec::with_capacity(self.fvs[sid].len());
        for &fv in &self.fvs[sid] {
            pe.push((*env.get(fv)?)?);
        }
        Some((sid, pe))
    }
}

struct PinSeed<'a> {
    m: &'a SiteMeta,
    max_q: usize,
    pin: Vec<(usize, Vec<usize>)>,
    kd: Vec<usize>,
    map: HashMap<(usize, Vec<usize>), usize>,
    approx: Vec<Vec<u64>>,
    seen_p: Vec<Vec<bool>>,
    work: VecDeque<(usize, usize)>,
    bud: usize,
}

impl PinSeed<'_> {
    fn add(&mut self, sid: usize, pe: Vec<usize>) -> Option<usize> {
        if let Some(&q) = self.map.get(&(sid, pe.clone())) {
            return Some(q);
        }
        let kd = if self.m.is_k[sid] {
            1 + pe.first().map_or(0, |&v| self.kd[v])
        } else {
            0
        };
        if kd > 3 || self.pin.len() >= self.max_q {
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
        if *st == 0 {
            return None;
        }
        *st -= 1;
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
                let qa = self.whnf(env, a, probe, st)?;
                let (sid, pe) = self.pin[qf].clone();
                self.whnf(
                    &self.m.full_env(sid, &pe, Some(qa)),
                    &self.m.sites[sid],
                    probe,
                    st,
                )
            }
        }
    }

    fn disc(&mut self, env: &[Option<usize>], t: &SchemeTerm) -> u64 {
        if self.bud == 0 {
            return 0;
        }
        self.bud -= 1;
        match t {
            Var(i) => env.get(*i).copied().flatten().map_or(0, |q| 1u64 << q),
            Lam(b) => self
                .m
                .closure(env, b)
                .and_then(|(s, p)| self.add(s, p))
                .map_or(0, |q| 1u64 << q),
            App(f, a) => {
                let (mf, ma) = (self.disc(env, f), self.disc(env, a));
                let mut out = 0u64;
                for qf in Bits(mf) {
                    if qf < 2 {
                        out |= 1u64 << qf;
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

struct SubGfp<'a> {
    m: &'a SiteMeta,
    qn: usize,
    site_mask: Vec<u64>,
    sat: HashMap<(usize, Vec<usize>), u64>,
    sat_cnt: Vec<usize>,
    abs1: bool,
    nz_m: u64,
}

struct Trace {
    needed: HashSet<(usize, Option<usize>, usize)>,
    ub: HashSet<usize>,
    bw: VecDeque<usize>,
    used_cls: Vec<Vec<(usize, Vec<usize>)>>,
    bud: usize,
}

impl SubGfp<'_> {
    fn ev(&mut self, tab: &[Vec<u64>], env: &[Option<usize>], t: &SchemeTerm, grow: bool) -> u64 {
        match t {
            Var(i) => match env.get(*i).copied().flatten() {
                Some(1) if self.abs1 => self.nz_m,
                Some(q) => 1u64 << q,
                None => 0,
            },
            Lam(b) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                let mut out = if (self.ev(tab, &nx, b, grow) & 2) != 0 {
                    if self.abs1 {
                        self.nz_m
                    } else {
                        2
                    }
                } else {
                    0
                };
                if let Some((sid, pe)) = self.m.closure(env, b) {
                    out |= if let Some(&v) = self.sat.get(&(sid, pe.clone())) {
                        v
                    } else if grow && self.sat_cnt[sid] < 350 {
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
                let ma = self.ev(tab, env, a, grow);
                let mut out = 0u64;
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

    fn trace(
        &mut self,
        tab: &[Vec<u64>],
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
            Lam(b) if want == 1 => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                self.trace(tab, &nx, b, 1, tr);
            }
            Lam(b) => {
                if let Some(c) = self.m.closure(env, b) {
                    if !tr.used_cls[want].contains(&c) {
                        tr.used_cls[want].push(c);
                    }
                }
            }
            App(f, a) => {
                let mf = self.ev(tab, env, f, false);
                for qf in Bits(mf) {
                    if (tab[qf][self.qn] >> want) & 1 != 0 {
                        if !(qf == 1 && self.abs1) {
                            tr.needed.insert((qf, None, want));
                        }
                        self.trace(tab, env, f, qf, tr);
                        return;
                    }
                }
                let ma = self.ev(tab, env, a, false);
                for qf in Bits(mf) {
                    for qa in Bits(ma) {
                        if (tab[qf][qa] >> want) & 1 != 0 {
                            if !(qf == 1 && self.abs1) {
                                tr.needed.insert((qf, Some(qa), want));
                            }
                            if qf == 0 && want != 0 && tr.ub.insert(qa) {
                                tr.bw.push_back(qa);
                            }
                            self.trace(tab, env, f, qf, tr);
                            self.trace(tab, env, a, qa, tr);
                            return;
                        }
                    }
                }
            }
        }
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
        pin: vec![(usize::MAX, vec![]); 2],
        kd: vec![0, 0],
        map: HashMap::new(),
        approx: vec![vec![0u64; max_q + 1]; max_q],
        seen_p: vec![vec![false; max_q]; max_q],
        work: VecDeque::new(),
        bud: 15_000,
    };
    let (mut probe, mut probed) = (VecDeque::new(), HashSet::new());
    let mut st = if allow_zero { 400 } else { 2_000 };
    let _ = seed.whnf(&init_opt, w, &mut probe, &mut st);
    if allow_zero {
        while let Some(q) = probe.pop_front() {
            if !probed.insert(q) || seed.pin.len() >= max_q || q < 2 || q >= seed.pin.len() {
                continue;
            }
            let (sid, pe) = seed.pin[q].clone();
            let mut st2 = 150;
            let _ = seed.whnf(
                &meta.full_env(sid, &pe, Some(0)),
                &meta.sites[sid],
                &mut probe,
                &mut st2,
            );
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
                let fe = meta.full_env(sid, &pe, None);
                seed.approx[qf][max_q] |= seed.disc(&fe, &meta.sites[sid]);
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
            let fe = meta.full_env(sid, &pe, Some(qa));
            seed.approx[qf][qa] |= seed.disc(&fe, &meta.sites[sid]);
        }
        if seed.pin.len() == bc && seed.work.is_empty() {
            break;
        }
    }
    let qn = seed.pin.len();
    if qn <= 2 || qn > 62 {
        return None;
    }
    let (all_m, nz_m) = ((1u64 << qn) - 1, ((1u64 << qn) - 1) & !1u64);
    let cap_m = if abs1 { nz_m } else { all_m };
    let mut site_mask = vec![0u64; meta.sites.len()];
    for q in 2..qn {
        site_mask[seed.pin[q].0] |= 1u64 << q;
    }
    let mut gfp = SubGfp {
        m: &meta,
        qn,
        site_mask,
        sat: HashMap::new(),
        sat_cnt: vec![0; meta.sites.len()],
        abs1,
        nz_m,
    };
    for c in seed.pin.iter().take(qn).skip(2) {
        if gfp.sat.insert(c.clone(), gfp.site_mask[c.0]).is_none() {
            gfp.sat_cnt[c.0] += 1;
        }
    }
    let (mut tab, mut bad) = (vec![vec![all_m; qn + 1]; qn], nz_m);
    for _ in 0..64 {
        let (ot, ob, mut chg) = (tab.clone(), bad, false);
        tab[0][qn] = u64::from(allow_zero);
        for (qa, slot) in tab[0].iter_mut().enumerate().take(qn) {
            *slot = if !allow_zero {
                0
            } else if (bad >> qa) & 1 != 0 {
                all_m
            } else {
                1
            };
        }
        let m1 = if abs1 { nz_m } else { 2 };
        tab[1][qn] = m1;
        for (qa, slot) in tab[1].iter_mut().enumerate().take(qn) {
            *slot = if qa == 0 { m1 } else { 0 };
        }
        for q in 2..qn {
            let (sid, ref pe) = seed.pin[q];
            for (qa, slot) in tab[q].iter_mut().enumerate().take(qn + 1) {
                let fe = meta.full_env(sid, pe, (qa < qn).then_some(qa));
                *slot &= gfp.ev(&ot, &fe, &meta.sites[sid], true) & cap_m;
            }
        }
        let keys: Vec<_> = gfp.sat.keys().cloned().collect();
        for c in keys {
            let (cur_m, own) = (gfp.sat[&c], seed.map.get(&c).copied());
            if cur_m == 0 || own.is_some_and(|oq| cur_m == (1u64 << oq)) {
                continue;
            }
            let (sid, ref pe) = c;
            let mut nm = cur_m;
            for qa in (0..=qn).rev() {
                if !Bits(nm).any(|q| own != Some(q) && tab[q][qa] != 0) {
                    continue;
                }
                let fe = meta.full_env(sid, pe, (qa < qn).then_some(qa));
                let ev_a = gfp.ev(&ot, &fe, &meta.sites[sid], true);
                for q in Bits(nm) {
                    if own != Some(q) && (tab[q][qa] & !ev_a) != 0 {
                        nm &= !(1u64 << q);
                    }
                }
                if nm == 0 || own.is_some_and(|oq| nm == (1u64 << oq)) {
                    break;
                }
            }
            if nm != cur_m {
                gfp.sat.insert(c, nm);
                chg = true;
            }
        }
        loop {
            let nb = (1..qn).fold(0u64, |acc, q| {
                if (bad >> q) & 1 != 0 && ((tab[q][qn] | tab[q][0]) & bad) != 0 {
                    acc | (1u64 << q)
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
            break;
        }
    }
    let mut cand = gfp.ev(&tab, &init_opt, w, false) & bad;
    if extra > 0 {
        cand = Bits(cand)
            .filter(|&q| (tab[q][qn] >> q) & 1 != 0)
            .fold(0u64, |a, q| a | (1u64 << q));
    }
    if cand == 0 {
        return None;
    }
    let target_q = cand.trailing_zeros() as usize;
    let mut tr = Trace {
        needed: HashSet::from([(1, Some(0), 1), (1, None, 1)]),
        ub: HashSet::from([1, target_q]),
        bw: VecDeque::from([1, target_q]),
        used_cls: (0..qn)
            .map(|q| {
                if q >= 2 {
                    vec![seed.pin[q].clone()]
                } else {
                    vec![]
                }
            })
            .collect(),
        bud: 6_000,
    };
    if extra > 0 && !(target_q == 1 && abs1) {
        tr.needed.insert((target_q, None, target_q));
    }
    gfp.trace(&tab, &init_opt, w, target_q, &mut tr);
    let mut exp_c = HashSet::new();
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
    for &(qf, arg, qb) in &tr.needed {
        uq.extend([qf, qb]);
        if let Some(qa) = arg {
            uq.push(qa);
        }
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
    if let Some(k) = finalize_i(
        uq.len(),
        bqs.clone(),
        None,
        vec![],
        rm_f(target_q),
        rules.clone(),
        lams,
        extra,
        w,
    ) {
        return Some(k);
    }
    if abs1 && !allow_zero {
        return finalize_i(
            uq.len(),
            bqs,
            Some(1),
            (1..uq.len()).collect(),
            rm_f(target_q),
            rules,
            lams,
            extra,
            w,
        );
    }
    None
}

pub(super) fn synth_finite(w: &SchemeTerm, lams: usize, extra: usize) -> Option<IndexedMarkKind> {
    [(false, true, 40), (true, false, 48)]
        .into_iter()
        .find_map(|(az, a1, mq)| sub_gfp(w, lams, extra, az, a1, mq))
}
