//! CNF encoding and automaton slot layout for the `Tag P` CDCL SAT synthesizer.

use crate::counter_marks::{CExpr, CounterRule};
use crate::schemes::SchemeTerm;
use std::collections::HashMap;
use CExpr::{C, S};

pub(super) const MAX_SLOTS: usize = 24;
pub(super) const V_DEPTH: usize = 4;
pub(super) const MAX_TERM_NODES: usize = 140;
pub(super) const TAG_NONE: u8 = u8::MAX;
pub(super) const SHIFT_PAIRS: [(u8, u8); 6] = [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1)];
pub(super) const F_WZ: u8 = 1;
pub(super) const F_OZ: u8 = 2;
pub(super) const F_SH: u8 = 4;
pub(super) const F_SP: u8 = 8;
pub(super) const F_CU: u8 = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Style {
    Aux,
    Absorb,
    Free,
}

#[derive(Clone, Copy)]
pub(super) enum Nk {
    Var(u8),
    Lam(u16),
    App(u16, u16),
}

pub(super) struct Arena {
    pub(super) nodes: Vec<Nk>,
    pub(super) free: Vec<u64>,
}

impl Arena {
    pub(super) fn from_scheme(t: &SchemeTerm) -> Option<(Self, u16)> {
        let mut a = Self {
            nodes: Vec::new(),
            free: Vec::new(),
        };
        let r = a.build(t)?;
        Some((a, r))
    }

    fn build(&mut self, t: &SchemeTerm) -> Option<u16> {
        if self.nodes.len() >= MAX_TERM_NODES {
            return None;
        }
        let (kind, mask) = match t {
            SchemeTerm::Var(i) => {
                let v = u8::try_from(*i).ok().filter(|&x| x < 60)?;
                (Nk::Var(v), 1u64 << v)
            }
            SchemeTerm::Lam(b) => {
                let bi = self.build(b)?;
                (Nk::Lam(bi), self.free[bi as usize] >> 1)
            }
            SchemeTerm::App(f, x) => {
                let (fi, xi) = (self.build(f)?, self.build(x)?);
                (
                    Nk::App(fi, xi),
                    self.free[fi as usize] | self.free[xi as usize],
                )
            }
        };
        self.nodes.push(kind);
        self.free.push(mask);
        Some((self.nodes.len() - 1) as u16)
    }
}

#[inline]
pub(super) fn cr(
    qf: usize,
    kf: CExpr,
    arg: Option<(usize, CExpr)>,
    qb: usize,
    kb: CExpr,
) -> CounterRule {
    CounterRule {
        qf,
        kf,
        arg,
        qb,
        kb,
    }
}

#[derive(Clone, Copy)]
pub(super) enum CandRule {
    G(u8, u8, u8),
    S(u8, u8, u8, u8, u8),
}

pub(super) struct Layout {
    pub(super) q: usize,
    pub(super) k_cnt: usize,
    pub(super) max_g: usize,
    pub(super) shifts: bool,
    pub(super) num_ground: usize,
    pub(super) num_slots: usize,
    pub(super) g: [[u8; 4]; 10],
    pub(super) v: [[u8; V_DEPTH]; 10],
    pub(super) qd: [(u8, u8); MAX_SLOTS],
}

impl Layout {
    fn new(q: usize, k_cnt: usize, max_g: usize, shifts: bool) -> Self {
        let (mut g, mut v, mut qd) = (
            [[TAG_NONE; 4]; 10],
            [[TAG_NONE; V_DEPTH]; 10],
            [(0, 0); MAX_SLOTS],
        );
        let mut s = 0usize;
        for (st, row) in g.iter_mut().enumerate().take(q) {
            let lim = if st >= 2 && st < 2 + k_cnt { max_g } else { 0 };
            for (d, cell) in row.iter_mut().enumerate().take(lim + 1) {
                *cell = s as u8;
                qd[s] = (st as u8, d as u8);
                s += 1;
            }
        }
        let num_ground = s;
        if shifts {
            for (st, row) in v.iter_mut().enumerate().skip(2).take(k_cnt) {
                for (off, cell) in row.iter_mut().enumerate().take(V_DEPTH) {
                    *cell = s as u8;
                    qd[s] = (st as u8, off as u8);
                    s += 1;
                }
            }
        }
        Self {
            q,
            k_cnt,
            max_g,
            shifts,
            num_ground,
            num_slots: s,
            g,
            v,
            qd,
        }
    }

    #[inline]
    pub(super) fn gs(&self, st: usize, d: usize) -> usize {
        self.g[st][d] as usize
    }

    #[inline]
    pub(super) fn vs(&self, st: usize, off: usize) -> usize {
        self.v[st][off] as usize
    }
}

/// `(q, k_cnt, max_g, style, flags, budget, max_clauses)`
pub(super) type Spec = (usize, usize, usize, Style, u8, usize, usize);
type GroundGroup = (u8, Vec<(u8, u8, i32)>);
type ShiftGroup = (u8, u8, Vec<(u8, u8, u8, i32)>);

pub(super) struct Cnf<'a> {
    arena: &'a Arena,
    pub(super) lay: Layout,
    style: Style,
    pub(super) rules: Vec<CandRule>,
    ground_by_arg: Vec<GroundGroup>,
    shift_by_arg: Vec<ShiftGroup>,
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
        let (q, k_cnt, max_g, style, fl, _, max_clauses) = spec;
        let (wz, oz, sh, cu) = (
            fl & F_WZ != 0,
            fl & F_OZ != 0,
            fl & F_SH != 0,
            fl & F_CU != 0,
        );
        let lay = Layout::new(q, k_cnt, max_g, sh);
        let (f0, b0) = (if style == Style::Free { 1 } else { 2 }, usize::from(!oz));
        let mut arg_slots = vec![TAG_NONE];
        if wz {
            arg_slots.push(0);
        }
        arg_slots.extend(
            (1..lay.num_ground)
                .filter(|&s| !cu || lay.qd[s].1 <= 2)
                .map(|s| s as u8),
        );
        let (mut rules, mut ground_by_arg) = (Vec::new(), Vec::with_capacity(arg_slots.len()));
        for &arg in &arg_slots {
            let mut entries = Vec::new();
            for qf in f0..q {
                for (out, &(qb, db)) in lay.qd.iter().enumerate().take(lay.num_ground).skip(b0) {
                    if (qf == 1 && arg == 0 && out == 1)
                        || (cu && (db > 0 || (qf >= 2 + k_cnt && qb > 3)))
                    {
                        continue;
                    }
                    let rv = 2 + rules.len() as i32;
                    rules.push(CandRule::G(qf as u8, arg, out as u8));
                    entries.push((qf as u8, out as u8, rv));
                }
            }
            ground_by_arg.push((arg, entries));
        }
        let mut shift_by_arg = Vec::new();
        if sh && k_cnt > 0 {
            for qa in 2..(2 + k_cnt) {
                for a_off in [0u8, 1u8, 2u8] {
                    let mut entries = Vec::new();
                    for &(ao, bo) in SHIFT_PAIRS.iter().filter(|p| p.0 == a_off) {
                        for qf in f0..q {
                            for qb in 2..(2 + k_cnt) {
                                let rv = 2 + rules.len() as i32;
                                rules.push(CandRule::S(qf as u8, qa as u8, ao, qb as u8, bo));
                                entries.push((qf as u8, qb as u8, bo, rv));
                            }
                        }
                    }
                    shift_by_arg.push((qa as u8, a_off, entries));
                }
            }
        }
        let nvars = 2 + rules.len() as i32;
        Self {
            arena,
            lay,
            style,
            rules,
            ground_by_arg,
            shift_by_arg,
            nvars,
            cnf: Vec::new(),
            max_clauses,
            conj_c: HashMap::new(),
            apply_c: HashMap::new(),
            eval_c: HashMap::new(),
            overflow: false,
        }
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

    fn conj(&mut self, x: i32, y: i32) -> i32 {
        if x == 0 || y == 0 {
            return 0;
        }
        if x == 1 || x == y {
            return y;
        }
        if y == 1 {
            return x;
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
                Style::Absorb => ch[1].push(l[1]),
                Style::Aux | Style::Free if r[0] != 0 => ch[1].push(self.conj(l[1], r[0])),
                Style::Aux | Style::Free => {}
            }
        }
        for q in 2..(2 + self.lay.k_cnt) {
            for d in 1..=self.lay.max_g {
                let lf = l[self.lay.gs(q, d)];
                if lf != 0 {
                    ch[self.lay.gs(q, d - 1)].push(lf);
                }
            }
            if self.lay.shifts {
                for off in 1..V_DEPTH {
                    let lf = l[self.lay.vs(q, off)];
                    if lf != 0 {
                        ch[self.lay.vs(q, off - 1)].push(lf);
                    }
                }
            }
        }
        for ri in 0..self.rules.len() {
            let rv = 2 + ri as i32;
            match self.rules[ri] {
                CandRule::G(qf, arg, out) => {
                    let lf = l[self.lay.gs(qf as usize, 0)];
                    let pair = if lf == 0 || arg == TAG_NONE {
                        lf
                    } else {
                        self.conj(lf, r[arg as usize])
                    };
                    if pair != 0 {
                        let v = self.conj(pair, rv);
                        ch[out as usize].push(v);
                    }
                }
                CandRule::S(qf, qa, a_off, qb, b_off) => {
                    let lf = l[self.lay.gs(qf as usize, 0)];
                    if lf == 0 {
                        continue;
                    }
                    let (qa, qb, ao, bo) =
                        (qa as usize, qb as usize, a_off as usize, b_off as usize);
                    for (sym, lim) in [
                        (false, self.lay.max_g + 1),
                        (true, if self.lay.shifts { V_DEPTH } else { 0 }),
                    ] {
                        for n in 0..lim.saturating_sub(ao.max(bo)) {
                            let (src, dst) = if sym {
                                (self.lay.vs(qa, ao + n), self.lay.vs(qb, bo + n))
                            } else {
                                (self.lay.gs(qa, ao + n), self.lay.gs(qb, bo + n))
                            };
                            let ra = r[src];
                            if ra != 0 {
                                let p = self.conj(lf, ra);
                                let v = self.conj(p, rv);
                                ch[dst].push(v);
                            }
                        }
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

    fn derive_lam(&mut self, body: u16, short: &[u8]) -> [i32; MAX_SLOTS] {
        let mut z = [0i32; MAX_SLOTS];
        let mut ne = Vec::with_capacity(short.len() + 1);
        ne.push(TAG_NONE);
        ne.extend_from_slice(short);
        let val_none = self.derive(body, &ne);
        for q in 2..(2 + self.lay.k_cnt) {
            for d in 1..=self.lay.max_g {
                z[self.lay.gs(q, d)] = val_none[self.lay.gs(q, d - 1)];
            }
            if self.lay.shifts {
                for off in 1..V_DEPTH {
                    z[self.lay.vs(q, off)] = val_none[self.lay.vs(q, off - 1)];
                }
            }
        }
        match self.style {
            Style::Absorb => z[1] = val_none[1],
            Style::Aux => {
                ne[0] = 0;
                z[1] = self.derive(body, &ne)[1];
            }
            Style::Free => {
                ne[0] = 0;
                let m1 = self.derive(body, &ne)[1];
                if m1 != 0 {
                    z[1] = self.fresh();
                    if m1 != 1 {
                        self.push(vec![-z[1], m1]);
                    }
                }
            }
        }
        for qf in 2..self.lay.q {
            z[self.lay.gs(qf, 0)] = self.fresh();
        }
        let mut g_cache = HashMap::from([(TAG_NONE, val_none)]);
        for gi in 0..self.ground_by_arg.len() {
            let arg = self.ground_by_arg[gi].0;
            let val = if arg == TAG_NONE {
                val_none
            } else {
                ne[0] = arg;
                let v = self.derive(body, &ne);
                g_cache.insert(arg, v);
                v
            };
            for ei in 0..self.ground_by_arg[gi].1.len() {
                let (qf, out, rv) = self.ground_by_arg[gi].1[ei];
                self.push_imp(z[self.lay.gs(qf as usize, 0)], rv, val[out as usize]);
            }
        }
        if self.lay.shifts && self.lay.k_cnt > 0 {
            let mut base = Vec::with_capacity(short.len() + 1);
            base.push(TAG_NONE);
            base.extend(short.iter().map(|&t| {
                if (t as usize) < self.lay.num_ground {
                    t
                } else {
                    TAG_NONE
                }
            }));
            for si in 0..self.shift_by_arg.len() {
                let (qa, a_off) = (
                    self.shift_by_arg[si].0 as usize,
                    self.shift_by_arg[si].1 as usize,
                );
                base[0] = self.lay.v[qa][a_off];
                let val_dir = self.derive(body, &base);
                let val_succ = (a_off + 1 < V_DEPTH).then(|| {
                    base[0] = self.lay.v[qa][a_off + 1];
                    self.derive(body, &base)
                });
                let val_g0 = (a_off <= self.lay.max_g).then(|| {
                    let gs = self.lay.g[qa][a_off];
                    g_cache.get(&gs).copied().unwrap_or_else(|| {
                        ne[0] = gs;
                        self.derive(body, &ne)
                    })
                });
                for ei in 0..self.shift_by_arg[si].2.len() {
                    let (qf, qb, bo, rv) = self.shift_by_arg[si].2[ei];
                    let (qb, bo, zf) = (qb as usize, bo as usize, z[self.lay.gs(qf as usize, 0)]);
                    if zf == 0 {
                        continue;
                    }
                    let y_split = match (val_g0, val_succ) {
                        (Some(vg0), Some(vs)) if bo <= self.lay.max_g && bo + 1 < V_DEPTH => {
                            self.conj(vg0[self.lay.gs(qb, bo)], vs[self.lay.vs(qb, bo + 1)])
                        }
                        _ => 0,
                    };
                    let y = self.disj(vec![val_dir[self.lay.vs(qb, bo)], y_split]);
                    self.push_imp(zf, rv, y);
                }
            }
        }
        z
    }

    pub(super) fn decode_rules(&self, model: &[bool]) -> Vec<CounterRule> {
        let mut rs = vec![
            cr(1, C(0), Some((0, C(0))), 1, C(0)),
            cr(0, C(0), None, 0, C(0)),
        ];
        if self.style == Style::Absorb {
            rs.push(cr(1, C(0), None, 1, C(0)));
        }
        for qb in 1..self.lay.q {
            let kb = if qb >= 2 && qb < 2 + self.lay.k_cnt {
                S(0)
            } else {
                C(0)
            };
            rs.push(cr(0, C(0), Some((1, C(0))), qb, kb));
        }
        rs.extend((2..(2 + self.lay.k_cnt)).map(|q| cr(q, S(1), None, q, S(0))));
        for (ri, &rule) in self.rules.iter().enumerate() {
            if !model[ri] {
                continue;
            }
            let r = match rule {
                CandRule::G(qf, arg, out) => {
                    let a = (arg != TAG_NONE).then(|| {
                        let (qa, da) = self.lay.qd[arg as usize];
                        (qa as usize, C(da as usize))
                    });
                    let (qb, db) = self.lay.qd[out as usize];
                    cr(qf as usize, C(0), a, qb as usize, C(db as usize))
                }
                CandRule::S(qf, qa, ao, qb, bo) => cr(
                    qf as usize,
                    C(0),
                    Some((qa as usize, S(ao as usize))),
                    qb as usize,
                    S(bo as usize),
                ),
            };
            if !rs.contains(&r) {
                rs.push(r);
            }
        }
        rs
    }
}
