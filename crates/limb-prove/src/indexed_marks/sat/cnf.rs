//! 2-variable `(X, Y)` symbolic basis slot layout and sparse CNF encoder for `Tag I`.

use super::verify::{ir, Arena, Layout, Nk, MAX_G, MAX_SLOTS, TAG_NONE, V_DEPTH};
use crate::indexed_marks::{IExpr, IRule};
use std::collections::HashMap;
use IExpr::{C, V0, V1};

const SHIFT_PAIRS: [(u8, u8); 6] = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)];
const CROSS_Y_PAIRS: [(u8, u8); 3] = [(0, 0), (1, 0), (0, 1)];

pub(super) const F_WZ: u8 = 1;
pub(super) const F_OZ: u8 = 2;
pub(super) const F_CROSS: u8 = 4;
pub(super) const F_CROSS_LITE: u8 = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Style {
    Aux,
    Absorb,
    Free,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum PeelMode {
    K,
    I,
    ICross,
    Sat,
}

#[derive(Clone, Copy)]
enum CandRule {
    G(u8, u8, u8),
    Peel(u8, u8, u8, u8),
    Sh(u8, u8, u8, u8, u8),
    Cr(u8, u8, u8, u8, u8, u8),
    CrG(u8, u8, u8, u8),
}

/// `(q, k_cnt, peel, style, flags, budget, max_clauses)`
pub(super) type Spec = (usize, usize, PeelMode, Style, u8, usize, usize);
type ArgCache = HashMap<(u8, Vec<u8>), [i32; MAX_SLOTS]>;
type GroundArgRow = (u8, Vec<(u8, u8, i32)>);

pub(super) struct Cnf<'a> {
    arena: &'a Arena,
    lay: Layout,
    peel: PeelMode,
    q_peel: usize,
    style: Style,
    use_abs: bool,
    has_cross: bool,
    rules: Vec<CandRule>,
    g_by_arg: Vec<GroundArgRow>,
    pub(super) nvars: i32,
    pub(super) cnf: Vec<Vec<i32>>,
    max_clauses: usize,
    conj_c: HashMap<(i32, i32), i32>,
    apply_c: HashMap<([i32; MAX_SLOTS], [i32; MAX_SLOTS]), [i32; MAX_SLOTS]>,
    eval_c: HashMap<(u16, Vec<u8>), [i32; MAX_SLOTS]>,
    pub(super) overflow: bool,
}

impl<'a> Cnf<'a> {
    pub(super) fn new(arena: &'a Arena, spec: Spec) -> Self {
        let (q, k_cnt, peel, style, fl, _, max_clauses) = spec;
        let (wz, oz, cross, lite) = (
            fl & F_WZ != 0,
            fl & F_OZ != 0,
            fl & F_CROSS != 0,
            fl & F_CROSS_LITE != 0,
        );
        let (lay, q_peel) = (Layout::new(q, k_cnt), (2 + k_cnt).min(q - 1));
        let (f0, b0) = (if style == Style::Free { 1 } else { 2 }, usize::from(!oz));
        let (use_abs, is_ic) = (
            style == Style::Absorb && !oz,
            peel == PeelMode::ICross && k_cnt >= 2,
        );
        let mut arg_slots = Vec::new();
        if !lite {
            arg_slots.push(TAG_NONE);
        }
        if wz {
            arg_slots.push(0);
        }
        arg_slots.extend((1..q).map(|st| lay.g[st][0]));
        let (mut rules, mut g_by_arg) = (Vec::new(), Vec::with_capacity(arg_slots.len()));
        for &arg in &arg_slots {
            let mut entries = Vec::new();
            for qf in (f0..q).filter(|&f| !(is_ic && f == 3 && arg != TAG_NONE)) {
                for qb in
                    (b0..q).filter(|&b| !(is_ic && b == 3) && !(use_abs && arg == 1 && b != 1))
                {
                    let out = lay.gs(qb, 0);
                    if qf == 1 && arg == 0 && out == 1 {
                        continue;
                    }
                    let rv = 2 + rules.len() as i32;
                    rules.push(CandRule::G(qf as u8, arg, out as u8));
                    entries.push((qf as u8, out as u8, rv));
                }
            }
            g_by_arg.push((arg, entries));
        }
        for qf in 2..(2 + k_cnt) {
            for qb in 2..(2 + k_cnt) {
                if qf != qb && !is_ic {
                    rules.push(CandRule::Peel(qf as u8, 0, TAG_NONE, qb as u8));
                }
                if peel == PeelMode::Sat {
                    rules.push(CandRule::Peel(qf as u8, 1, TAG_NONE, qb as u8));
                    rules.push(CandRule::Peel(qf as u8, 1, qf as u8, qb as u8));
                    if q > 2 + k_cnt {
                        rules.push(CandRule::Peel(qf as u8, 1, q_peel as u8, qb as u8));
                    }
                }
            }
        }
        for qf in (f0..q).filter(|&f| !(is_ic && f == 3)) {
            for qa in 2..(2 + k_cnt) {
                let sh_pairs = if lite {
                    &SHIFT_PAIRS[..4]
                } else {
                    &SHIFT_PAIRS[..]
                };
                for qb in 2..(2 + k_cnt) {
                    for &(ao, bo) in sh_pairs {
                        if !(is_ic && qb == 3 && (qa != 3 || ao != 0 || bo != 0)) {
                            rules.push(CandRule::Sh(qf as u8, qa as u8, ao, qb as u8, bo));
                        }
                    }
                }
                for ao in [0u8, 1u8] {
                    if lite && ao == 0 && qf >= 2 && qf < 2 + k_cnt {
                        continue;
                    }
                    for qb in (b0..q).filter(|&b| !(is_ic && b == 3)) {
                        rules.push(CandRule::Sh(qf as u8, qa as u8, ao, qb as u8, TAG_NONE));
                    }
                }
            }
        }
        if cross || lite {
            for qf in (2..(2 + k_cnt)).filter(|&f| !(is_ic && f == 3)) {
                if lite {
                    rules.push(CandRule::CrG(qf as u8, 0, 1, 1));
                    for qa in 2..(2 + k_cnt) {
                        for qb in b0..q {
                            rules.push(CandRule::Cr(qf as u8, 0, qa as u8, 0, qb as u8, TAG_NONE));
                        }
                    }
                    continue;
                }
                for fo in [0u8, 1u8] {
                    for qa in 1..q {
                        for qb in (b0..q).filter(|&b| !(is_ic && b == 3)) {
                            if !(use_abs && qa == 1 && qb != 1) && !(fo == 0 && qa != 1 && qb != 1)
                            {
                                rules.push(CandRule::CrG(qf as u8, fo, qa as u8, qb as u8));
                            }
                        }
                    }
                    for qa in 2..(2 + k_cnt) {
                        for ao in [0u8, 1u8] {
                            for qb in (b0..q).filter(|&b| !(is_ic && b == 3)) {
                                rules.push(CandRule::Cr(
                                    qf as u8, fo, qa as u8, ao, qb as u8, TAG_NONE,
                                ));
                            }
                        }
                        for &(ao, bo) in &CROSS_Y_PAIRS {
                            for qb in (2..(2 + k_cnt)).filter(|&b| !(is_ic && b == 3)) {
                                rules.push(CandRule::Cr(qf as u8, fo, qa as u8, ao, qb as u8, bo));
                            }
                        }
                    }
                }
            }
        }
        let nvars = 2 + rules.len() as i32;
        let mut cnf = Vec::new();
        if peel == PeelMode::Sat {
            for qf in 2..(2 + k_cnt) {
                let cl: Vec<i32> = rules
                    .iter()
                    .enumerate()
                    .filter(|(_, r)| matches!(r, CandRule::Peel(f, ..) if *f as usize == qf))
                    .map(|(i, _)| 2 + i as i32)
                    .collect();
                if !cl.is_empty() {
                    cnf.push(cl);
                }
            }
        }
        if q == 6 && k_cnt == 1 && peel == PeelMode::I && use_abs {
            // States 4 and 5 are strictly isomorphic; break 4 <-> 5 symmetry WLOG.
            let r4 = rules.iter().position(
                |r| matches!(r, CandRule::G(2, a, o) if *a == lay.g[3][0] && *o == lay.g[4][0]),
            );
            let r5 = rules.iter().position(
                |r| matches!(r, CandRule::G(2, a, o) if *a == lay.g[3][0] && *o == lay.g[5][0]),
            );
            if let (Some(i4), Some(i5)) = (r4, r5) {
                cnf.push(vec![-(2 + i4 as i32), 2 + i5 as i32]);
            }
        }
        Self {
            arena,
            lay,
            peel,
            q_peel,
            style,
            use_abs,
            has_cross: cross || lite || k_cnt > 1 || peel == PeelMode::Sat,
            rules,
            g_by_arg,
            nvars,
            cnf,
            max_clauses,
            conj_c: HashMap::new(),
            apply_c: HashMap::new(),
            eval_c: HashMap::new(),
            overflow: false,
        }
    }

    pub(super) fn num_rules(&self) -> usize {
        self.rules.len()
    }
    fn fresh(&mut self) -> i32 {
        let v = self.nvars;
        self.nvars += 1;
        v
    }
    pub(super) fn push(&mut self, cl: Vec<i32>) {
        if self.cnf.len() >= self.max_clauses {
            self.overflow = true;
        } else {
            self.cnf.push(cl);
        }
    }
    fn push_imp(&mut self, zf: i32, rv: i32, y: i32) {
        if zf != 0 && y != 1 {
            self.push(if y == 0 {
                vec![-zf, -rv]
            } else {
                vec![-zf, -rv, y]
            });
        }
    }
    fn gate(&mut self, base: i32) -> i32 {
        if base == 0 || !self.has_cross {
            return base;
        }
        let z = self.fresh();
        if base != 1 {
            self.push(vec![-z, base]);
        }
        z
    }
    fn conj(&mut self, x: i32, y: i32) -> i32 {
        match (x, y) {
            (0, _) | (_, 0) => return 0,
            (1, v) | (v, 1) => return v,
            (a, b) if a == b => return a,
            _ => {}
        }
        let key = (x.min(y), x.max(y));
        if let Some(&z) = self.conj_c.get(&key) {
            return z;
        }
        let z = self.fresh();
        self.push(vec![-z, x]);
        self.push(vec![-z, y]);
        self.conj_c.insert(key, z);
        z
    }
    fn disj(&mut self, mut opts: Vec<i32>) -> i32 {
        opts.retain(|&x| x != 0);
        if opts.is_empty() {
            return 0;
        }
        if opts.contains(&1) {
            return 1;
        }
        opts.sort_unstable();
        opts.dedup();
        if opts.len() == 1 {
            return opts[0];
        }
        let z = self.fresh();
        let mut cl = Vec::with_capacity(opts.len() + 1);
        cl.push(-z);
        cl.extend(opts);
        self.push(cl);
        z
    }
    fn any_ge(&mut self, vec: &[i32; MAX_SLOTS], st: usize, mo: usize) -> i32 {
        let mut opts: Vec<i32> = (mo..=MAX_G).map(|d| vec[self.lay.gs(st, d)]).collect();
        for v in [1u8, 2u8] {
            opts.extend((mo..V_DEPTH).map(|o| vec[self.lay.vs(v, st, o)]));
        }
        self.disj(opts)
    }

    fn emit_peel(
        &mut self,
        l: &[i32; MAX_SLOTS],
        ch: &mut [Vec<i32>; MAX_SLOTS],
        qf: usize,
        qb: usize,
        dec: usize,
        g: i32,
    ) {
        if g == 0 {
            return;
        }
        for d in dec..=MAX_G {
            if l[self.lay.gs(qf, d)] != 0 {
                ch[self.lay.gs(qb, d - dec)].push(self.conj(l[self.lay.gs(qf, d)], g));
            }
        }
        for v in [1u8, 2u8] {
            for o in dec..V_DEPTH {
                if l[self.lay.vs(v, qf, o)] != 0 {
                    ch[self.lay.vs(v, qb, o - dec)].push(self.conj(l[self.lay.vs(v, qf, o)], g));
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_shift(
        &mut self,
        r: &[i32; MAX_SLOTS],
        ch: &mut [Vec<i32>; MAX_SLOTS],
        lr: i32,
        qa: usize,
        ao: usize,
        qb: usize,
        bo: usize,
    ) {
        for n in 0..(MAX_G + 1).saturating_sub(ao.max(bo)) {
            if r[self.lay.gs(qa, ao + n)] != 0 {
                ch[self.lay.gs(qb, bo + n)].push(self.conj(lr, r[self.lay.gs(qa, ao + n)]));
            }
        }
        for v in [1u8, 2u8] {
            for n in 0..V_DEPTH.saturating_sub(ao.max(bo)) {
                if r[self.lay.vs(v, qa, ao + n)] != 0 {
                    ch[self.lay.vs(v, qb, bo + n)]
                        .push(self.conj(lr, r[self.lay.vs(v, qa, ao + n)]));
                }
            }
        }
    }

    fn apply(&mut self, l: [i32; MAX_SLOTS], r: [i32; MAX_SLOTS]) -> [i32; MAX_SLOTS] {
        if self.overflow {
            return [0; MAX_SLOTS];
        }
        if let Some(&res) = self.apply_c.get(&(l, r)) {
            return res;
        }
        let mut ch: [Vec<i32>; MAX_SLOTS] = std::array::from_fn(|_| Vec::new());
        if l[0] != 0 {
            ch[0].push(l[0]);
            if r[1] != 0 {
                let t = self.conj(l[0], r[1]);
                ch[1..self.lay.num_slots].iter_mut().for_each(|c| c.push(t));
            }
        }
        if l[1] != 0 {
            match self.style {
                Style::Absorb => {
                    ch[1].push(l[1]);
                    if self.use_abs {
                        ch[2..self.lay.num_slots]
                            .iter_mut()
                            .for_each(|c| c.push(l[1]));
                    }
                }
                Style::Aux | Style::Free if r[0] != 0 => ch[1].push(self.conj(l[1], r[0])),
                Style::Aux | Style::Free => {}
            }
        }
        for q in 2..(2 + self.lay.k_cnt) {
            if self.peel == PeelMode::ICross && q == 3 {
                self.emit_peel(&l, &mut ch, 3, 2, 1, 1);
            } else {
                let g = match self.peel {
                    PeelMode::K => 1,
                    PeelMode::I | PeelMode::ICross => r[self.lay.gs(self.q_peel, 0)],
                    PeelMode::Sat => 0,
                };
                self.emit_peel(&l, &mut ch, q, q, 1, g);
            }
        }
        let (mut l_any, mut r_any) = ([[0i32; 2]; 8], [[0i32; 2]; 8]);
        for q in 2..(2 + self.lay.k_cnt) {
            for mo in 0..2 {
                l_any[q][mo] = self.any_ge(&l, q, mo);
                r_any[q][mo] = self.any_ge(&r, q, mo);
            }
        }
        for ri in 0..self.rules.len() {
            if self.overflow {
                break;
            }
            let rv = 2 + ri as i32;
            match self.rules[ri] {
                CandRule::G(qf, arg, out) => {
                    let lf = l[self.lay.gs(qf as usize, 0)];
                    let p = if lf == 0 || arg == TAG_NONE {
                        lf
                    } else {
                        self.conj(lf, r[arg as usize])
                    };
                    if p != 0 {
                        ch[out as usize].push(self.conj(p, rv));
                    }
                }
                CandRule::Peel(qf, dec, aq, qb) => {
                    let g = if aq == TAG_NONE {
                        rv
                    } else {
                        self.conj(r[self.lay.gs(aq as usize, 0)], rv)
                    };
                    self.emit_peel(&l, &mut ch, qf as usize, qb as usize, dec as usize, g);
                }
                CandRule::Sh(qf, qa, ao, qb, bo) => {
                    let lf = l[self.lay.gs(qf as usize, 0)];
                    if lf != 0 {
                        if bo == TAG_NONE {
                            let ra = r_any[qa as usize][ao as usize];
                            if ra != 0 {
                                let p = self.conj(lf, ra);
                                ch[self.lay.gs(qb as usize, 0)].push(self.conj(p, rv));
                            }
                        } else {
                            let lr = self.conj(lf, rv);
                            self.emit_shift(
                                &r,
                                &mut ch,
                                lr,
                                qa as usize,
                                ao as usize,
                                qb as usize,
                                bo as usize,
                            );
                        }
                    }
                }
                CandRule::Cr(qf, fo, qa, ao, qb, bo) => {
                    let lf = l_any[qf as usize][fo as usize];
                    if lf != 0 {
                        if bo == TAG_NONE {
                            let ra = r_any[qa as usize][ao as usize];
                            if ra != 0 {
                                let p = self.conj(lf, ra);
                                ch[self.lay.gs(qb as usize, 0)].push(self.conj(p, rv));
                            }
                        } else {
                            let lr = self.conj(lf, rv);
                            self.emit_shift(
                                &r,
                                &mut ch,
                                lr,
                                qa as usize,
                                ao as usize,
                                qb as usize,
                                bo as usize,
                            );
                        }
                    }
                }
                CandRule::CrG(qf, fo, qa, qb) => {
                    let (lf, ra) = (
                        l_any[qf as usize][fo as usize],
                        r[self.lay.gs(qa as usize, 0)],
                    );
                    if lf != 0 && ra != 0 {
                        let p = self.conj(lf, ra);
                        ch[self.lay.gs(qb as usize, 0)].push(self.conj(p, rv));
                    }
                }
            }
        }
        let mut out = [0i32; MAX_SLOTS];
        for (slot, opts) in out.iter_mut().zip(ch.iter_mut()).take(self.lay.num_slots) {
            *slot = self.disj(std::mem::take(opts));
        }
        self.apply_c.insert((l, r), out);
        out
    }

    pub(super) fn derive(&mut self, tid: u16, env: &[u8]) -> [i32; MAX_SLOTS] {
        if self.overflow {
            return [0; MAX_SLOTS];
        }
        if let Nk::Var(i) = self.arena.nodes[tid as usize] {
            let mut v = [0i32; MAX_SLOTS];
            let tag = env.get(i as usize).copied().unwrap_or(TAG_NONE);
            if (tag as usize) < self.lay.num_slots {
                v[tag as usize] = 1;
                if self.use_abs && tag == 1 {
                    v[1..self.lay.num_slots].fill(1);
                }
            }
            return v;
        }
        let mask = self.arena.free[tid as usize];
        let short: Vec<u8> = (0..(64 - mask.leading_zeros()) as usize)
            .map(|i| {
                if ((mask >> i) & 1) != 0 {
                    env.get(i).copied().unwrap_or(TAG_NONE)
                } else {
                    TAG_NONE
                }
            })
            .collect();
        if let Some(&res) = self.eval_c.get(&(tid, short.clone())) {
            return res;
        }
        let res = match self.arena.nodes[tid as usize] {
            Nk::Var(_) => unreachable!(),
            Nk::App(f, x) => {
                let (l, r) = (self.derive(f, &short), self.derive(x, &short));
                self.apply(l, r)
            }
            Nk::Lam(body) => self.derive_lam(body, &short),
        };
        self.eval_c.insert((tid, short), res);
        res
    }

    fn eval_arg(
        &mut self,
        body: u16,
        tail: &[u8],
        arg: u8,
        cache: &mut ArgCache,
    ) -> [i32; MAX_SLOTS] {
        let key = (arg, tail.to_vec());
        if let Some(&v) = cache.get(&key) {
            return v;
        }
        let mut ne = Vec::with_capacity(tail.len() + 1);
        ne.push(arg);
        ne.extend_from_slice(tail);
        let v = self.derive(body, &ne);
        cache.insert(key, v);
        v
    }

    #[allow(clippy::too_many_arguments)]
    fn sym_rhs(
        &mut self,
        body: u16,
        short: &[u8],
        protect: u8,
        qa: usize,
        ao: usize,
        qb: usize,
        bo: Option<usize>,
        cache: &mut ArgCache,
    ) -> i32 {
        let (var, base) = self.lay.fresh_var_env(short, protect);
        let tail = &base[1..];
        let vd = self.eval_arg(body, tail, self.lay.vs(var, qa, ao) as u8, cache);
        let vs = (ao + 1 < V_DEPTH)
            .then(|| self.eval_arg(body, tail, self.lay.vs(var, qa, ao + 1) as u8, cache));
        let vg0 = (ao <= MAX_G).then(|| self.eval_arg(body, tail, self.lay.g[qa][ao], cache));
        match bo {
            Some(bo) => {
                let ys = match (vg0, vs) {
                    (Some(g0), Some(s)) if bo <= MAX_G && bo + 1 < V_DEPTH => {
                        self.conj(g0[self.lay.gs(qb, bo)], s[self.lay.vs(var, qb, bo + 1)])
                    }
                    _ => 0,
                };
                self.disj(vec![vd[self.lay.vs(var, qb, bo)], ys])
            }
            None => {
                let dst = self.lay.gs(qb, 0);
                let ys = match (vg0, vs) {
                    (Some(g0), Some(s)) => self.conj(g0[dst], s[dst]),
                    _ => 0,
                };
                self.disj(vec![vd[dst], ys])
            }
        }
    }

    fn derive_lam(&mut self, body: u16, short: &[u8]) -> [i32; MAX_SLOTS] {
        let mut z = [0i32; MAX_SLOTS];
        let mut cache: ArgCache = HashMap::new();
        let val_none = self.eval_arg(body, short, TAG_NONE, &mut cache);
        let val_pi = matches!(self.peel, PeelMode::I | PeelMode::ICross | PeelMode::Sat)
            .then(|| self.eval_arg(body, short, self.lay.g[self.q_peel][0], &mut cache));
        match self.style {
            Style::Absorb => z[1] = val_none[1],
            Style::Aux => z[1] = self.eval_arg(body, short, 0, &mut cache)[1],
            Style::Free => {
                let m1 = self.eval_arg(body, short, 0, &mut cache)[1];
                if m1 != 0 {
                    z[1] = self.fresh();
                    if m1 != 1 {
                        self.push(vec![-z[1], m1]);
                    }
                }
            }
        }
        let has_x = short.iter().any(|&t| self.lay.var_of(t) == 1);
        let has_y = short.iter().any(|&t| self.lay.var_of(t) == 2);
        let sx0 = has_x.then(|| self.lay.subst_var(short, 1, true));
        let sx1 = has_x.then(|| self.lay.subst_var(short, 1, false));
        let sy0 = has_y.then(|| self.lay.subst_var(short, 2, true));
        let sy1 = has_y.then(|| self.lay.subst_var(short, 2, false));
        for qf in 2..self.lay.q {
            z[self.lay.gs(qf, 0)] = self.fresh();
        }
        for qf in 2..(2 + self.lay.k_cnt) {
            if self.peel == PeelMode::Sat {
                let (vp, kc) = (val_pi.unwrap(), self.lay.k_cnt);
                for d in 1..=MAX_G {
                    if (2..(2 + kc)).any(|qb| {
                        val_none[self.lay.gs(qb, d - 1)] != 0
                            || vp[self.lay.gs(qb, d - 1)] != 0
                            || val_none[self.lay.gs(qb, d)] != 0
                    }) {
                        z[self.lay.gs(qf, d)] = self.fresh();
                    }
                }
                for (var, has) in [(1u8, has_x), (2u8, has_y)] {
                    if has {
                        for o in 0..V_DEPTH {
                            if (2..(2 + kc)).any(|qb| {
                                val_none[self.lay.vs(var, qb, o)] != 0
                                    || (o > 0
                                        && (val_none[self.lay.vs(var, qb, o - 1)] != 0
                                            || vp[self.lay.vs(var, qb, o - 1)] != 0))
                            }) {
                                z[self.lay.vs(var, qf, o)] = self.fresh();
                            }
                        }
                    }
                }
                continue;
            }
            let (sq, arg, vsrc) = if self.peel == PeelMode::ICross && qf == 3 {
                (2, TAG_NONE, val_none)
            } else if self.peel == PeelMode::K {
                (qf, TAG_NONE, val_none)
            } else {
                (qf, self.lay.g[self.q_peel][0], val_pi.unwrap())
            };
            for d in 1..=MAX_G {
                z[self.lay.gs(qf, d)] = self.gate(vsrc[self.lay.gs(sq, d - 1)]);
            }
            for (v, sh1) in [(1u8, sx1.as_deref()), (2u8, sy1.as_deref())] {
                let Some(s1) = sh1 else { continue };
                let v1 = self.eval_arg(body, s1, arg, &mut cache);
                z[self.lay.vs(v, qf, 0)] = self.gate(v1[self.lay.vs(v, sq, 0)]);
                for o in 1..V_DEPTH {
                    z[self.lay.vs(v, qf, o)] = self.gate(vsrc[self.lay.vs(v, sq, o - 1)]);
                }
            }
        }
        let need_x0 = has_x && (2..(2 + self.lay.k_cnt)).any(|q| z[self.lay.vs(1, q, 0)] != 0);
        let need_y0 = has_y && (2..(2 + self.lay.k_cnt)).any(|q| z[self.lay.vs(2, q, 0)] != 0);
        for gi in 0..self.g_by_arg.len() {
            if self.overflow {
                break;
            }
            let arg = self.g_by_arg[gi].0;
            let val = self.eval_arg(body, short, arg, &mut cache);
            let vx0 =
                need_x0.then(|| self.eval_arg(body, sx0.as_deref().unwrap(), arg, &mut cache));
            let vy0 =
                need_y0.then(|| self.eval_arg(body, sy0.as_deref().unwrap(), arg, &mut cache));
            for ei in 0..self.g_by_arg[gi].1.len() {
                let (qf, out, rv) = self.g_by_arg[gi].1[ei];
                let (qf, out) = (qf as usize, out as usize);
                self.push_imp(z[self.lay.gs(qf, 0)], rv, val[out]);
                if qf >= 2 && qf < 2 + self.lay.k_cnt {
                    if let Some(v) = vx0 {
                        self.push_imp(z[self.lay.vs(1, qf, 0)], rv, v[out]);
                    }
                    if let Some(v) = vy0 {
                        self.push_imp(z[self.lay.vs(2, qf, 0)], rv, v[out]);
                    }
                }
            }
        }
        for ri in 0..self.rules.len() {
            if self.overflow {
                break;
            }
            let rv = 2 + ri as i32;
            match self.rules[ri] {
                CandRule::G(..) => {}
                CandRule::Peel(qf, dec, aq, qb) => {
                    let (qf, dec, qb) = (qf as usize, dec as usize, qb as usize);
                    let arg = if aq == TAG_NONE {
                        TAG_NONE
                    } else {
                        self.lay.g[aq as usize][0]
                    };
                    let va = self.eval_arg(body, short, arg, &mut cache);
                    for d in dec..=MAX_G {
                        self.push_imp(z[self.lay.gs(qf, d)], rv, va[self.lay.gs(qb, d - dec)]);
                    }
                    for (v, has, sh1) in
                        [(1u8, has_x, sx1.as_deref()), (2u8, has_y, sy1.as_deref())]
                    {
                        if !has {
                            continue;
                        }
                        if dec == 1 && z[self.lay.vs(v, qf, 0)] != 0 {
                            if let Some(s1) = sh1 {
                                let v1 = self.eval_arg(body, s1, arg, &mut cache);
                                self.push_imp(
                                    z[self.lay.vs(v, qf, 0)],
                                    rv,
                                    v1[self.lay.vs(v, qb, 0)],
                                );
                            }
                        }
                        for o in dec..V_DEPTH {
                            self.push_imp(
                                z[self.lay.vs(v, qf, o)],
                                rv,
                                va[self.lay.vs(v, qb, o - dec)],
                            );
                        }
                    }
                }
                CandRule::Sh(qf, qa, ao, qb, bo) => {
                    let (qf, qa, ao, qb, bo_o) = (
                        qf as usize,
                        qa as usize,
                        ao as usize,
                        qb as usize,
                        (bo != TAG_NONE).then_some(bo as usize),
                    );
                    if z[self.lay.gs(qf, 0)] != 0 {
                        let y = self.sym_rhs(body, short, 0, qa, ao, qb, bo_o, &mut cache);
                        self.push_imp(z[self.lay.gs(qf, 0)], rv, y);
                    }
                    if qf >= 2 && qf < 2 + self.lay.k_cnt {
                        for (pv, sh0) in [(1u8, sx0.as_deref()), (2u8, sy0.as_deref())] {
                            let (Some(s0), zv) = (sh0, z[self.lay.vs(pv, qf, 0)]) else {
                                continue;
                            };
                            if zv != 0 {
                                let y = self.sym_rhs(body, s0, 0, qa, ao, qb, bo_o, &mut cache);
                                self.push_imp(zv, rv, y);
                            }
                        }
                    }
                }
                CandRule::Cr(qf, fo, qa, ao, qb, bo) => {
                    let (qf, fo, qa, ao, qb, bo_o) = (
                        qf as usize,
                        fo as usize,
                        qa as usize,
                        ao as usize,
                        qb as usize,
                        (bo != TAG_NONE).then_some(bo as usize),
                    );
                    if (fo..=MAX_G).any(|d| z[self.lay.gs(qf, d)] != 0) {
                        let y = self.sym_rhs(body, short, 0, qa, ao, qb, bo_o, &mut cache);
                        for d in fo..=MAX_G {
                            self.push_imp(z[self.lay.gs(qf, d)], rv, y);
                        }
                    }
                    for (pv, has, sh1) in
                        [(1u8, has_x, sx1.as_deref()), (2u8, has_y, sy1.as_deref())]
                    {
                        if !has {
                            continue;
                        }
                        if (fo..V_DEPTH).any(|o| z[self.lay.vs(pv, qf, o)] != 0) {
                            let y = self.sym_rhs(body, short, pv, qa, ao, qb, bo_o, &mut cache);
                            for o in fo..V_DEPTH {
                                self.push_imp(z[self.lay.vs(pv, qf, o)], rv, y);
                            }
                        }
                        if fo == 1 && z[self.lay.vs(pv, qf, 0)] != 0 {
                            if let Some(s1) = sh1 {
                                let y1 = self.sym_rhs(body, s1, pv, qa, ao, qb, bo_o, &mut cache);
                                self.push_imp(z[self.lay.vs(pv, qf, 0)], rv, y1);
                            }
                        }
                    }
                }
                CandRule::CrG(qf, fo, qa, qb) => {
                    let (qf, fo, qa, qb) = (qf as usize, fo as usize, qa as usize, qb as usize);
                    let (arg, dst) = (self.lay.g[qa][0], self.lay.gs(qb, 0));
                    if (fo..=MAX_G).any(|d| z[self.lay.gs(qf, d)] != 0)
                        || (has_x && (fo..V_DEPTH).any(|o| z[self.lay.vs(1, qf, o)] != 0))
                        || (has_y && (fo..V_DEPTH).any(|o| z[self.lay.vs(2, qf, o)] != 0))
                    {
                        let va = self.eval_arg(body, short, arg, &mut cache);
                        for d in fo..=MAX_G {
                            self.push_imp(z[self.lay.gs(qf, d)], rv, va[dst]);
                        }
                        for (pv, has) in [(1u8, has_x), (2u8, has_y)] {
                            if has {
                                for o in fo..V_DEPTH {
                                    self.push_imp(z[self.lay.vs(pv, qf, o)], rv, va[dst]);
                                }
                            }
                        }
                    }
                    if fo == 1 {
                        for (pv, sh1) in [(1u8, sx1.as_deref()), (2u8, sy1.as_deref())] {
                            let (Some(s1), zv) = (sh1, z[self.lay.vs(pv, qf, 0)]) else {
                                continue;
                            };
                            if zv != 0 {
                                let v1 = self.eval_arg(body, s1, arg, &mut cache);
                                self.push_imp(zv, rv, v1[dst]);
                            }
                        }
                    }
                }
            }
        }
        if self.use_abs && z[1] != 0 {
            for s in 2..self.lay.num_slots {
                if z[s] != 0 {
                    z[s] = self.disj(vec![z[s], z[1]]);
                }
            }
        }
        z
    }

    pub(super) fn decode_rules(&self, model: &[bool], need_zero: bool) -> Vec<IRule> {
        let mut rs = vec![if self.style == Style::Absorb {
            ir(1, C(0), None, 1, C(0))
        } else {
            ir(1, C(0), Some((0, C(0))), 1, C(0))
        }];
        if need_zero {
            rs.extend([
                ir(1, C(0), Some((0, C(0))), 1, C(0)),
                ir(0, C(0), None, 0, C(0)),
            ]);
            for qb in 1..self.lay.q {
                let kb = if qb >= 2 && qb < 2 + self.lay.k_cnt {
                    V0(0)
                } else {
                    C(0)
                };
                rs.push(ir(0, C(0), Some((1, C(0))), qb, kb));
            }
        }
        for q in 2..(2 + self.lay.k_cnt) {
            if self.peel == PeelMode::ICross && q == 3 {
                rs.push(ir(3, V0(1), None, 2, V0(0)));
            } else if self.peel == PeelMode::K {
                rs.push(ir(q, V0(1), None, q, V0(0)));
            } else if matches!(self.peel, PeelMode::I | PeelMode::ICross) {
                rs.push(ir(q, V0(1), Some((self.q_peel, C(0))), q, V0(0)));
            }
        }
        for (ri, &rule) in self.rules.iter().enumerate() {
            if !model[ri] {
                continue;
            }
            let r = match rule {
                CandRule::G(qf, arg, out) => {
                    let a = (arg != TAG_NONE).then(|| {
                        let (qa, _, da) = self.lay.info[arg as usize];
                        (qa as usize, C(da as usize))
                    });
                    let (qb, _, db) = self.lay.info[out as usize];
                    ir(qf as usize, C(0), a, qb as usize, C(db as usize))
                }
                CandRule::Peel(qf, dec, aq, qb) => ir(
                    qf as usize,
                    V0(dec as usize),
                    (aq != TAG_NONE).then_some((aq as usize, C(0))),
                    qb as usize,
                    V0(0),
                ),
                CandRule::Sh(qf, qa, ao, qb, bo) => ir(
                    qf as usize,
                    C(0),
                    Some((qa as usize, V0(ao as usize))),
                    qb as usize,
                    if bo == TAG_NONE {
                        C(0)
                    } else {
                        V0(bo as usize)
                    },
                ),
                CandRule::Cr(qf, fo, qa, ao, qb, bo) => ir(
                    qf as usize,
                    V0(fo as usize),
                    Some((qa as usize, V1(ao as usize))),
                    qb as usize,
                    if bo == TAG_NONE {
                        C(0)
                    } else {
                        V1(bo as usize)
                    },
                ),
                CandRule::CrG(qf, fo, qa, qb) => ir(
                    qf as usize,
                    V0(fo as usize),
                    Some((qa as usize, C(0))),
                    qb as usize,
                    C(0),
                ),
            };
            if !rs.contains(&r) {
                rs.push(r);
            }
        }
        let mut extra = Vec::new();
        for &r in &rs {
            if let (V0(0), Some((qa, V1(0))), C(0)) = (r.kf, r.arg, r.kb) {
                extra.extend([
                    ir(r.qf, V0(0), Some((qa, V1(1))), r.qb, C(0)),
                    ir(r.qf, V0(1), Some((qa, V1(0))), r.qb, C(0)),
                    ir(r.qf, V0(1), Some((qa, V1(1))), r.qb, C(0)),
                ]);
            } else if let (C(0), Some((qa, V0(0))), C(0)) = (r.kf, r.arg, r.kb) {
                extra.push(ir(r.qf, C(0), Some((qa, V0(1))), r.qb, C(0)));
            }
        }
        for r in extra {
            if !rs.contains(&r) {
                rs.push(r);
            }
        }
        rs
    }
}
