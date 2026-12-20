//! Engine 2b (`Tag I`): 256-state constant-lambda peel-lifted & hybrid GFP synthesizer.
//!
//! Uses `[u64; 4]` (`256` states) with `MAX_K` up to `5`, call-by-need + call-by-value +
//! discovery seeding, hybrid `!uses_var` peeling + closure lookup, and flattens `(q, k)` marks
//! to finite `c0` states (`q_{k+1},c0,-,q_k,c0`) so existing `lean/Theory/IndexedMarks.lean`
//! verifies all `BIx I` certificates unchanged.

mod seed;

use super::{finalize_i, IExpr::C, IRule, IndexedMarkKind};
use crate::schemes::SchemeTerm::{self, App, Lam, Var};
use crate::synth_safe::FxMap;
use seed::{seed_peel_pins, uses_var, Mark, PNode, PeelCls, PeelMeta, B256};
use std::collections::{HashSet, VecDeque};

struct PeelTrace {
    needed: HashSet<(usize, Option<Mark>, Mark)>,
    peel_marks: HashSet<Mark>,
    ub: HashSet<usize>,
    bw: VecDeque<usize>,
    used_cls: Vec<Vec<PeelCls>>,
    bud: usize,
}

#[derive(Clone, PartialEq, Eq, Hash)]
enum SatKey {
    Small(u8, u8, [(u8, u8); 8]),
    Big(usize, Vec<Mark>),
}

impl SatKey {
    #[inline]
    fn from_pe(sid: usize, pe: &[Mark]) -> Self {
        if pe.len() <= 8 {
            let mut arr = [(0u8, 0u8); 8];
            for (slot, &(q, k)) in arr.iter_mut().zip(pe.iter()) {
                *slot = (q as u8, k as u8);
            }
            Self::Small(sid as u8, pe.len() as u8, arr)
        } else {
            Self::Big(sid, pe.to_vec())
        }
    }

    #[inline]
    fn from_rev_env(sid: usize, fvs: &[usize], env: &[Option<Mark>]) -> Option<Self> {
        let elen = env.len();
        if fvs.len() <= 8 {
            let mut arr = [(0u8, 0u8); 8];
            for (slot, &fv) in arr.iter_mut().zip(fvs.iter()) {
                let (q, k) = env[elen.checked_sub(1 + fv)?]?;
                *slot = (q as u8, k as u8);
            }
            Some(Self::Small(sid as u8, fvs.len() as u8, arr))
        } else {
            let mut pe = Vec::with_capacity(fvs.len());
            for &fv in fvs {
                pe.push(env[elen.checked_sub(1 + fv)?]?);
            }
            Some(Self::Big(sid, pe))
        }
    }

    fn to_pe(&self) -> Vec<Mark> {
        match self {
            Self::Small(_, len, arr) => arr[..(*len as usize)]
                .iter()
                .map(|&(q, k)| (q as usize, k as usize))
                .collect(),
            Self::Big(_, pe) => pe.clone(),
        }
    }
}

type SatRow = (usize, Vec<Mark>, B256, Option<usize>);

struct PeelGfp<'a> {
    m: &'a PeelMeta,
    stride: usize,
    max_k: usize,
    no_arg: usize,
    row_len: usize,
    site_mask: Vec<B256>,
    sat_list: Vec<SatRow>,
    sat_idx: FxMap<SatKey, usize>,
    sat_cnt: Vec<usize>,
    sat_cap: usize,
    abs1: bool,
    nz_m: B256,
}

impl PeelGfp<'_> {
    #[inline]
    fn b(&self, q: usize, k: usize) -> B256 {
        B256::bit(q * self.stride + k)
    }

    #[inline]
    fn ev_fast(&mut self, tab: &[B256], env: &mut Vec<Option<Mark>>, tid: u16, grow: bool) -> B256 {
        match self.m.nodes[tid as usize] {
            PNode::Var(i) => match env
                .len()
                .checked_sub(1 + i as usize)
                .and_then(|idx| env[idx])
            {
                Some((1, 0)) if self.abs1 => self.nz_m,
                Some((q, k)) => self.b(q, k),
                None => B256::ZERO,
            },
            PNode::Lam {
                body,
                is_const,
                sid,
            } => {
                env.push(None);
                let inner = self.ev_fast(tab, env, body, grow);
                env.pop();
                let mut out = if inner.get(self.stride) {
                    if self.abs1 {
                        self.nz_m
                    } else {
                        self.b(1, 0)
                    }
                } else {
                    B256::ZERO
                };
                if self.max_k > 0 && is_const {
                    for idx in inner.iter() {
                        let (q, k) = (idx / self.stride, idx % self.stride);
                        if k < self.max_k {
                            out.set(q * self.stride + k + 1);
                        }
                    }
                }
                if let Some(sid_u8) = sid {
                    let sid = sid_u8 as usize;
                    if let Some(key) = SatKey::from_rev_env(sid, &self.m.fvs[sid], env) {
                        let v = if let Some(&idx) = self.sat_idx.get(&key) {
                            self.sat_list[idx].2
                        } else if grow && self.sat_cnt[sid] < self.sat_cap {
                            self.sat_cnt[sid] += 1;
                            let (idx, mask) = (self.sat_list.len(), self.site_mask[sid]);
                            let pe = key.to_pe();
                            self.sat_list.push((sid, pe, mask, None));
                            self.sat_idx.insert(key, idx);
                            mask
                        } else {
                            B256::ZERO
                        };
                        out.or_assign(v);
                    }
                }
                out
            }
            PNode::App(f, a) => {
                let mf = self.ev_fast(tab, env, f, grow);
                if mf.is_zero() {
                    return B256::ZERO;
                }
                let mut out = B256::ZERO;
                let mut ma_opt = None;
                let rl = self.row_len;
                for fi in mf.iter() {
                    let (qf, kf) = (fi / self.stride, fi % self.stride);
                    if kf > 0 {
                        out.set(qf * self.stride + kf - 1);
                    } else {
                        let base = qf * rl;
                        out.or_assign(tab[base + self.no_arg]);
                        let ma = *ma_opt.get_or_insert_with(|| self.ev_fast(tab, env, a, grow));
                        for ai in ma.iter() {
                            out.or_assign(tab[base + ai]);
                        }
                    }
                }
                if self.abs1 && out.get(self.stride) {
                    out.or_assign(self.nz_m);
                }
                out
            }
        }
    }

    fn ev_term(&mut self, tab: &[B256], env: &[Option<Mark>], t: &SchemeTerm) -> B256 {
        match t {
            Var(i) => match env.get(*i).copied().flatten() {
                Some((1, 0)) if self.abs1 => self.nz_m,
                Some((q, k)) => self.b(q, k),
                None => B256::ZERO,
            },
            Lam(b) => {
                let mut nx = Vec::with_capacity(env.len() + 1);
                nx.push(None);
                nx.extend_from_slice(env);
                let inner = self.ev_term(tab, &nx, b);
                let mut out = if inner.get(self.stride) {
                    if self.abs1 {
                        self.nz_m
                    } else {
                        self.b(1, 0)
                    }
                } else {
                    B256::ZERO
                };
                if self.max_k > 0 && !uses_var(b, 0) {
                    for idx in inner.iter() {
                        let (q, k) = (idx / self.stride, idx % self.stride);
                        if k < self.max_k {
                            out.set(q * self.stride + k + 1);
                        }
                    }
                }
                if let Some((sid, pe)) = self.m.closure(env, b) {
                    let key = SatKey::from_pe(sid, &pe);
                    if let Some(&idx) = self.sat_idx.get(&key) {
                        out.or_assign(self.sat_list[idx].2);
                    }
                }
                out
            }
            App(f, a) => {
                let mf = self.ev_term(tab, env, f);
                if mf.is_zero() {
                    return B256::ZERO;
                }
                let mut out = B256::ZERO;
                let mut ma_opt = None;
                let rl = self.row_len;
                for fi in mf.iter() {
                    let (qf, kf) = (fi / self.stride, fi % self.stride);
                    if kf > 0 {
                        out.set(qf * self.stride + kf - 1);
                    } else {
                        let base = qf * rl;
                        out.or_assign(tab[base + self.no_arg]);
                        let ma = *ma_opt.get_or_insert_with(|| self.ev_term(tab, env, a));
                        for ai in ma.iter() {
                            out.or_assign(tab[base + ai]);
                        }
                    }
                }
                if self.abs1 && out.get(self.stride) {
                    out.or_assign(self.nz_m);
                }
                out
            }
        }
    }

    fn trace(
        &mut self,
        tab: &[B256],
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
                    tr.peel_marks.insert(want);
                    self.trace(tab, &nx, b, (want.0, want.1 - 1), tr);
                    return;
                }
                if want.1 == 0 {
                    if let Some(c) = self.m.closure(env, b) {
                        let key = SatKey::from_pe(c.0, &c.1);
                        if self
                            .sat_idx
                            .get(&key)
                            .is_some_and(|&i| self.sat_list[i].2.get(want.0 * self.stride))
                        {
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
                let mf = self.ev_term(tab, env, f);
                if want.1 < self.max_k && mf.get(want.0 * self.stride + want.1 + 1) {
                    tr.peel_marks.insert((want.0, want.1 + 1));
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
                let rl = self.row_len;
                for &tgt in tgts {
                    let ti = tgt.0 * self.stride + tgt.1;
                    for fi in mf.iter() {
                        if fi % self.stride != 0 {
                            continue;
                        }
                        let qf = fi / self.stride;
                        if tab[qf * rl + self.no_arg].get(ti) {
                            if !(qf == 1 && self.abs1) {
                                tr.needed.insert((qf, None, tgt));
                            }
                            self.trace(tab, env, f, (qf, 0), tr);
                            return;
                        }
                    }
                    let ma = *ma_opt.get_or_insert_with(|| self.ev_term(tab, env, a));
                    for fi in mf.iter() {
                        if fi % self.stride != 0 {
                            continue;
                        }
                        let qf = fi / self.stride;
                        for ai in ma.iter() {
                            if tab[qf * rl + ai].get(ti) {
                                let am = (ai / self.stride, ai % self.stride);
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

    #[allow(clippy::too_many_arguments)]
    fn extract(
        &mut self,
        pin: &[PeelCls],
        tab: &[B256],
        bad: B256,
        w: &SchemeTerm,
        lams: usize,
        extra: usize,
        target_q: usize,
    ) -> Option<IndexedMarkKind> {
        let qn = pin.len();
        let rl = self.row_len;
        let init = vec![Some((0usize, 0usize)); lams];
        let mut tr = PeelTrace {
            needed: HashSet::from([(1, Some((0, 0)), (1, 0)), (1, None, (1, 0))]),
            peel_marks: HashSet::new(),
            ub: HashSet::from([1, target_q]),
            bw: VecDeque::from([1, target_q]),
            used_cls: (0..qn)
                .map(|q| if q >= 2 { vec![pin[q].clone()] } else { vec![] })
                .collect(),
            bud: 12_000,
        };
        if extra > 0 && !(target_q == 1 && self.abs1) {
            tr.needed.insert((target_q, None, (target_q, 0)));
        }
        self.trace(tab, &init, w, (target_q, 0), &mut tr);
        let mut exp_c = HashSet::new();
        let mut bad_k0 = B256::ZERO;
        for q in bad.iter() {
            bad_k0.set(q * self.stride);
        }
        while tr.bud > 0 {
            let mut progress = false;
            while let Some(bq) = tr.bw.pop_front() {
                if bq == 1 {
                    continue;
                }
                let base = bq * rl;
                let (arg, mask) = if !tab[base + self.no_arg].and(bad_k0).is_zero() {
                    (None, tab[base + self.no_arg].and(bad_k0))
                } else {
                    (Some((0, 0)), tab[base].and(bad_k0))
                };
                if let Some(ri) = mask.iter().next() {
                    let r = ri / self.stride;
                    progress |= tr.needed.insert((bq, arg, (r, 0)));
                    if tr.ub.insert(r) {
                        tr.bw.push_back(r);
                    }
                }
            }
            let mut nr: Vec<_> = tr.needed.iter().copied().filter(|r| r.0 >= 2).collect();
            // Deterministic (hash-order-free) trace expansion; descending order keeps BIx 25/25.
            nr.sort_unstable_by(|a, b| b.cmp(a));
            for r in nr {
                for ci in 0..tr.used_cls[r.0].len() {
                    if exp_c.insert((ci, r.0, r.1, r.2)) {
                        let (sid, pe) = tr.used_cls[r.0][ci].clone();
                        let fe = self.m.full_env(sid, &pe, r.1);
                        self.trace(tab, &fe, &self.m.sites[sid], r.2, &mut tr);
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }

        // Flatten all used (q, k) marks into finite state IDs: (0, 0) -> 0, (1, 0) -> 1.
        let mut marks: Vec<Mark> = vec![(0, 0), (1, 0), (target_q, 0)];
        for &(qf, arg, qb) in &tr.needed {
            marks.push((qf, 0));
            marks.push(qb);
            if let Some(a) = arg {
                marks.push(a);
            }
        }
        for &b in &tr.ub {
            marks.push((b, 0));
        }
        let mut max_k_for: FxMap<usize, usize> = FxMap::default();
        for &(q, k) in marks.iter().chain(tr.peel_marks.iter()) {
            if k > 0 {
                let e = max_k_for.entry(q).or_insert(0);
                if k > *e {
                    *e = k;
                }
            }
        }
        for (&q, &mk) in &max_k_for {
            for k in 0..=mk {
                marks.push((q, k));
            }
        }
        marks.sort_unstable();
        marks.dedup();
        let rm = |m: Mark| marks.binary_search(&m).unwrap();
        let q_fin = marks.len();
        let mut bqs: Vec<usize> = tr.ub.into_iter().map(|b| rm((b, 0))).collect();
        bqs.sort_unstable();
        let mut rules: Vec<IRule> = tr
            .needed
            .into_iter()
            .map(|(qf, arg, qb)| IRule {
                qf: rm((qf, 0)),
                kf: C(0),
                arg: arg.map(|a| (rm(a), C(0))),
                qb: rm(qb),
                kb: C(0),
            })
            .collect();
        for (&q, &mk) in &max_k_for {
            for k in 1..=mk {
                rules.push(IRule {
                    qf: rm((q, k)),
                    kf: C(0),
                    arg: None,
                    qb: rm((q, k - 1)),
                    kb: C(0),
                });
            }
        }
        rules.sort_by_key(|r| (r.qf, r.arg.map_or(0, |a| a.0 + 1), r.qb));
        rules.dedup();
        let tq_fin = rm((target_q, 0));
        let run = |aq, nz| {
            finalize_i(
                q_fin,
                bqs.clone(),
                aq,
                nz,
                tq_fin,
                rules.clone(),
                lams,
                extra,
                w,
            )
        };
        run(None, vec![]).or_else(|| {
            self.abs1
                .then(|| run(Some(1), (1..q_fin).collect()))
                .flatten()
        })
    }
}

#[allow(clippy::too_many_arguments)]
fn run_peel_gfp_256(
    w: &SchemeTerm,
    lams: usize,
    extra: usize,
    allow_zero: bool,
    abs1: bool,
    max_k: usize,
    include_const: bool,
    cap_q: usize,
    co_shrink: bool,
    mut gfp_bud: usize,
) -> Option<IndexedMarkKind> {
    let meta = PeelMeta::of(w, include_const)?;
    if max_k > 0 && !meta.has_const {
        return None;
    }
    let stride = max_k + 1;
    let max_q = (254 / stride).min(cap_q);
    let pin = seed_peel_pins(&meta, w, lams, max_q, max_k, allow_zero);
    let qn = pin.len();
    if qn <= 2 || qn * stride > 255 {
        return None;
    }
    let no_arg = qn * stride;
    let row_len = no_arg + 1;
    let all_m = B256::low(no_arg);
    let q0_m = B256::low(stride);
    let nz_m = all_m.andnot(q0_m);
    let cap_m = if abs1 { nz_m } else { all_m };

    let mut site_mask = vec![B256::ZERO; meta.sites.len()];
    for (q, (sid, _)) in pin.iter().enumerate().skip(2) {
        site_mask[*sid].set(q * stride);
    }

    let mut gfp = PeelGfp {
        m: &meta,
        stride,
        max_k,
        no_arg,
        row_len,
        site_mask,
        sat_list: Vec::new(),
        sat_idx: FxMap::default(),
        sat_cnt: vec![0; meta.sites.len()],
        sat_cap: (qn * qn).min(2_048),
        abs1,
        nz_m,
    };
    for (q, c) in pin.iter().enumerate().skip(2) {
        let key = SatKey::from_pe(c.0, &c.1);
        if !gfp.sat_idx.contains_key(&key) {
            gfp.sat_idx.insert(key, gfp.sat_list.len());
            gfp.sat_list
                .push((c.0, c.1.clone(), gfp.site_mask[c.0], Some(q)));
            gfp.sat_cnt[c.0] += 1;
        }
    }
    let mut tab = vec![all_m; qn * row_len];
    let mut ot = vec![B256::ZERO; qn * row_len];
    let mut env_buf: Vec<Option<Mark>> = Vec::with_capacity(16);
    let mut bad = B256::low(qn);
    bad.clear(0);
    let mut init_rev = vec![Some((0usize, 0usize)); lams];
    let mut converged = false;

    for _ in 0..140 {
        ot.copy_from_slice(&tab);
        let (ob, mut chg) = (bad, false);
        tab[no_arg] = if allow_zero { B256::bit(0) } else { B256::ZERO };
        for (ai, slot) in tab[..no_arg].iter_mut().enumerate() {
            let (qa, ka) = (ai / stride, ai % stride);
            *slot = if !allow_zero {
                B256::ZERO
            } else if ka == 0 && bad.get(qa) {
                all_m
            } else if ka == 0 {
                B256::bit(0)
            } else {
                B256::ZERO
            };
        }
        let m1 = if abs1 { nz_m } else { B256::bit(stride) };
        tab[row_len + no_arg] = m1;
        for (ai, slot) in tab[row_len..row_len + no_arg].iter_mut().enumerate() {
            *slot = if ai == 0 { m1 } else { B256::ZERO };
        }
        for (q, (sid, pe)) in pin.iter().enumerate().skip(2) {
            let sid = *sid;
            let sroot = meta.site_roots[sid];
            let base = q * row_len;
            if meta.is_const[sid] {
                gfp_bud = gfp_bud.checked_sub(1)?;
                meta.fill_rev_env(sid, pe, None, &mut env_buf);
                let ev_v = gfp.ev_fast(&ot, &mut env_buf, sroot, true).and(cap_m);
                for slot in &mut tab[base..base + row_len] {
                    slot.and_assign(ev_v);
                }
            } else {
                for ai in 0..row_len {
                    if tab[base + ai].is_zero() {
                        continue;
                    }
                    gfp_bud = gfp_bud.checked_sub(1)?;
                    let arg = (ai < no_arg).then_some((ai / stride, ai % stride));
                    meta.fill_rev_env(sid, pe, arg, &mut env_buf);
                    let ev_v = gfp.ev_fast(&ot, &mut env_buf, sroot, true).and(cap_m);
                    tab[base + ai].and_assign(ev_v);
                }
            }
        }
        if co_shrink {
            let sat_n = gfp.sat_list.len();
            for idx in 0..sat_n {
                let (sid, cur_m, own) = (
                    gfp.sat_list[idx].0,
                    gfp.sat_list[idx].2,
                    gfp.sat_list[idx].3,
                );
                if own.is_some() {
                    continue;
                }
                let mut it = cur_m.iter();
                let (Some(first), None) = (it.next(), it.next()) else {
                    continue;
                };
                let q = first / stride;
                let base = q * row_len;
                let sroot = meta.site_roots[sid];
                let pe = gfp.sat_list[idx].1.clone();
                if meta.is_const[sid] {
                    gfp_bud = gfp_bud.checked_sub(1)?;
                    meta.fill_rev_env(sid, &pe, None, &mut env_buf);
                    let ev_v = gfp.ev_fast(&ot, &mut env_buf, sroot, false).and(cap_m);
                    for slot in &mut tab[base..base + row_len] {
                        let inter = slot.and(ev_v);
                        if !inter.is_zero() {
                            *slot = inter;
                        }
                    }
                } else {
                    for ai in 0..row_len {
                        if tab[base + ai].is_zero() {
                            continue;
                        }
                        gfp_bud = gfp_bud.checked_sub(1)?;
                        let arg = (ai < no_arg).then_some((ai / stride, ai % stride));
                        meta.fill_rev_env(sid, &pe, arg, &mut env_buf);
                        let ev_v = gfp.ev_fast(&ot, &mut env_buf, sroot, false).and(cap_m);
                        let inter = tab[base + ai].and(ev_v);
                        if !inter.is_zero() {
                            tab[base + ai] = inter;
                        }
                    }
                }
            }
        }
        {
            let sat_n = gfp.sat_list.len();
            let mut new_sat: Vec<(usize, B256)> = Vec::new();
            for idx in (0..sat_n).rev() {
                let (sid, cur_m, own) = (
                    gfp.sat_list[idx].0,
                    gfp.sat_list[idx].2,
                    gfp.sat_list[idx].3,
                );
                let own_b = own.map_or(B256::ZERO, |oq| B256::bit(oq * stride));
                if cur_m.is_zero() || cur_m == own_b {
                    continue;
                }
                let sroot = meta.site_roots[sid];
                let pe = gfp.sat_list[idx].1.clone();
                let mut nm = cur_m;
                let ai_range = if meta.is_const[sid] {
                    no_arg..=no_arg
                } else {
                    0..=no_arg
                };
                for ai in ai_range.rev() {
                    if !nm.iter().any(|i| {
                        let q = i / stride;
                        own != Some(q) && !tab[q * row_len + ai].is_zero()
                    }) {
                        continue;
                    }
                    gfp_bud = gfp_bud.checked_sub(1)?;
                    let arg = (ai < no_arg).then_some((ai / stride, ai % stride));
                    meta.fill_rev_env(sid, &pe, arg, &mut env_buf);
                    let ev_a = gfp.ev_fast(&ot, &mut env_buf, sroot, true);
                    for i in nm.iter() {
                        let q = i / stride;
                        if own != Some(q) && !tab[q * row_len + ai].andnot(ev_a).is_zero() {
                            nm.clear(q * stride);
                        }
                    }
                    if nm.is_zero() || nm == own_b {
                        break;
                    }
                }
                if nm != cur_m {
                    new_sat.push((idx, nm));
                    chg = true;
                }
            }
            for (idx, nm) in new_sat {
                gfp.sat_list[idx].2 = nm;
            }
        }
        let mut bad_k0;
        loop {
            bad_k0 = B256::ZERO;
            for q in bad.iter() {
                bad_k0.set(q * stride);
            }
            let mut nb = B256::ZERO;
            for q in 1..qn {
                let base = q * row_len;
                if bad.get(q) && !tab[base + no_arg].or(tab[base]).and(bad_k0).is_zero() {
                    nb.set(q);
                }
            }
            if nb == bad {
                break;
            }
            bad = nb;
        }
        if bad.is_zero()
            || gfp
                .ev_fast(&tab, &mut init_rev, meta.root, false)
                .and(bad_k0)
                .is_zero()
        {
            return None;
        }
        if !chg && tab == ot && bad == ob {
            converged = true;
            break;
        }
    }
    if !converged {
        return None;
    }
    let ev_w = gfp.ev_fast(&tab, &mut init_rev, meta.root, false);
    let target_q = (1..qn).find(|&q| {
        bad.get(q)
            && ev_w.get(q * stride)
            && (extra == 0 || tab[q * row_len + no_arg].get(q * stride))
    })?;
    gfp.extract(&pin, &tab, bad, w, lams, extra, target_q)
}

pub(super) fn synth_peel_gfp(w: &SchemeTerm, lams: usize, extra: usize) -> Option<IndexedMarkKind> {
    // 1. Classic MAX_K=2 peel (preserves v1.2.0 coverage fast).
    // 2. PeelGfp-256 MAX_K=3..=4 (closes K_3/K_4 eraser towers like 832541769, 902712393).
    // 3. Call-by-need Sub+Peel with singleton-sat co-shrinking (closes 1700714457; `lams == 0`
    //    only, 700k budget — rc2 v3 tuning, 25/25 `BIx` preserved).
    const CONFIGS: &[(bool, bool, usize, bool, usize, bool, usize)] = &[
        (false, true, 2, false, 36, false, 160_000),
        (true, true, 2, false, 36, false, 160_000),
        (false, true, 3, false, 36, false, 160_000),
        (false, true, 4, false, 36, false, 160_000),
        (false, true, 0, true, 36, true, 700_000),
    ];
    CONFIGS.iter().find_map(|&(az, a1, mk, ic, cq, cs, bud)| {
        if cs && lams > 0 {
            return None;
        }
        run_peel_gfp_256(w, lams, extra, az, a1, mk, ic, cq, cs, bud)
    })
}
