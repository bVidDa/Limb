//! General CDCL SAT synthesizer targeting `lean/Theory/CounterMarks.lean` (`Tag P`).
//!
//! Encodes `Fin Q × Nat` pushdown safe marking automata (`Q <= 10`) with pre-fixed `K`-unwrapper
//! counter states `(q, s1, -, q, s0)`, ground counter depths `0..=3`, symbolic shift rules
//! (`s1->s0`, `s2->s1`, `s2->s0`, `s1->s1`), curried 2-layer canonical dispatch (`Q <= 9` + spine),
//! and finite `Tag P` (`Q <= 10`, `with_zero`, `out_zero`, `Style::Absorb`/`Aux`/`Free`,
//! `lams ∈ 0..=2`). Every model is validated by `counter_marks::verify_p` and greedily minimized.
//! Pure Rust, `wasm32-unknown-unknown` compatible, zero floats, deterministic conflict/clause caps.

use crate::cdcl::Sat;
use crate::counter_marks::{verify_p, CExpr, CounterMarkCert, CounterMarkKind, CounterRule};
use crate::rates::nodes_to_term;
use crate::schemes::{contract, decode_term, SchemeTerm};
use limb_codec::Node;
use std::collections::{HashMap, HashSet, VecDeque};
use CExpr::{C, S};

const MAX_SLOTS: usize = 24;
const V_DEPTH: usize = 4;
const MAX_TERM_NODES: usize = 140;
const MAX_REDEXES: usize = 16;
const TAG_NONE: u8 = u8::MAX;
const SHIFT_PAIRS: [(u8, u8); 4] = [(1, 0), (2, 1), (2, 0), (1, 1)];
const F_WZ: u8 = 1;
const F_OZ: u8 = 2;
const F_SH: u8 = 4;
const F_SP: u8 = 8;
const F_CU: u8 = 16;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    Aux,
    Absorb,
    Free,
}
#[derive(Clone, Copy)]
enum Nk {
    Var(u8),
    Lam(u16),
    App(u16, u16),
}
struct Arena {
    nodes: Vec<Nk>,
    free: Vec<u64>,
}

impl Arena {
    fn from_scheme(t: &SchemeTerm) -> Option<(Self, u16)> {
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
fn cr(qf: usize, kf: CExpr, arg: Option<(usize, CExpr)>, qb: usize, kb: CExpr) -> CounterRule {
    CounterRule {
        qf,
        kf,
        arg,
        qb,
        kb,
    }
}

#[derive(Clone, Copy)]
enum CandRule {
    G(u8, u8, u8),
    S(u8, u8, u8, u8, u8),
}

struct Layout {
    q: usize,
    k_cnt: usize,
    max_g: usize,
    shifts: bool,
    num_ground: usize,
    num_slots: usize,
    g: [[u8; 4]; 10],
    v: [[u8; V_DEPTH]; 10],
    qd: [(u8, u8); MAX_SLOTS],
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
    fn gs(&self, st: usize, d: usize) -> usize {
        self.g[st][d] as usize
    }
    #[inline]
    fn vs(&self, st: usize, off: usize) -> usize {
        self.v[st][off] as usize
    }
}

/// `(q, k_cnt, max_g, style, flags, budget, max_clauses)`
type Spec = (usize, usize, usize, Style, u8, usize, usize);
type GroundGroup = (u8, Vec<(u8, u8, i32)>);
type ShiftGroup = (u8, u8, Vec<(u8, u8, u8, i32)>);

struct Cnf<'a> {
    arena: &'a Arena,
    lay: Layout,
    style: Style,
    rules: Vec<CandRule>,
    ground_by_arg: Vec<GroundGroup>,
    shift_by_arg: Vec<ShiftGroup>,
    nvars: i32,
    cnf: Vec<Vec<i32>>,
    max_clauses: usize,
    conj_c: HashMap<(i32, i32), i32>,
    apply_c: HashMap<([i32; MAX_SLOTS], [i32; MAX_SLOTS]), [i32; MAX_SLOTS]>,
    eval_c: HashMap<(u16, Vec<u8>), [i32; MAX_SLOTS]>,
    overflow: bool,
}

impl<'a> Cnf<'a> {
    fn new(arena: &'a Arena, spec: Spec) -> Self {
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
                for a_off in [1u8, 2u8] {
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

    fn push(&mut self, cl: Vec<i32>) {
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

    fn derive(&mut self, tid: u16, env: &[u8]) -> [i32; MAX_SLOTS] {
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

    fn decode_rules(&self, model: &[bool]) -> Vec<CounterRule> {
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

fn has_k_wrapper(t: &SchemeTerm) -> bool {
    fn uses(u: &SchemeTerm, d: usize) -> bool {
        match u {
            SchemeTerm::Var(i) => *i == d,
            SchemeTerm::Lam(b) => uses(b, d + 1),
            SchemeTerm::App(f, x) => uses(f, d) || uses(x, d),
        }
    }
    match t {
        SchemeTerm::Var(_) => false,
        SchemeTerm::Lam(b) => !uses(b, 0) || has_k_wrapper(b),
        SchemeTerm::App(f, x) => has_k_wrapper(f) || has_k_wrapper(x),
    }
}
struct CandState(SchemeTerm, Arena, u16, Vec<String>, usize, usize);
fn collect_redexes(t: &SchemeTerm, path: &mut String, out: &mut Vec<String>) {
    if out.len() >= MAX_REDEXES {
        return;
    }
    let kids: &[(char, &SchemeTerm)] = match t {
        SchemeTerm::Var(_) => &[],
        SchemeTerm::Lam(b) => &[('0', b)],
        SchemeTerm::App(f, a) => {
            if matches!(f.as_ref(), SchemeTerm::Lam(_)) {
                out.push(path.clone());
            }
            &[('0', f), ('1', a)]
        }
    };
    for &(ch, s) in kids {
        path.push(ch);
        collect_redexes(s, path, out);
        path.pop();
    }
}

fn collect_candidates(root: &SchemeTerm, max_pre: usize, max_cands: usize) -> Vec<CandState> {
    let (mut terms, mut vis) = (
        vec![(root.clone(), Vec::new())],
        HashSet::from([root.clone()]),
    );
    let mut q = VecDeque::from([(root.clone(), Vec::<String>::new())]);
    let (mut pbuf, mut rpaths) = (String::with_capacity(32), Vec::with_capacity(MAX_REDEXES));
    while let Some((cur, pre)) = q.pop_front() {
        if pre.len() >= max_pre || terms.len() >= max_cands {
            continue;
        }
        rpaths.clear();
        pbuf.replace_range(.., "r");
        collect_redexes(&cur, &mut pbuf, &mut rpaths);
        for p in &rpaths {
            if terms.len() >= max_cands {
                break;
            }
            let Some(next) = contract(&cur, p).filter(|n| n.fits_budget(MAX_TERM_NODES)) else {
                continue;
            };
            if vis.insert(next.clone()) {
                let npre = [pre.as_slice(), std::slice::from_ref(p)].concat();
                terms.push((next.clone(), npre.clone()));
                if npre.len() < max_pre && terms.len() < max_cands {
                    q.push_back((next, npre));
                }
            }
        }
    }
    let (mut out, mut seen) = (Vec::new(), HashSet::new());
    for (t, pre) in terms {
        let mut cur = &t;
        for lams in 0..=2 {
            let mut ce = cur;
            for extra in 0..=1 {
                if seen.insert((lams, extra, ce.clone())) {
                    if let Some((arena, rid)) = Arena::from_scheme(ce) {
                        out.push(CandState(ce.clone(), arena, rid, pre.clone(), lams, extra));
                    }
                }
                if lams > 0 {
                    break;
                }
                let SchemeTerm::App(f, _) = ce else { break };
                ce = f;
            }
            let SchemeTerm::Lam(b) = cur else { break };
            cur = b;
        }
    }
    out.sort_by_key(|c| (c.5, c.3.len(), c.1.nodes.len(), c.4));
    out.truncate(max_cands);
    out
}

fn minimize_rules(q: usize, mut rs: Vec<CounterRule>, st: &CandState) -> Vec<CounterRule> {
    let step = if rs.len() > 32 { 8 } else { 1 };
    let mut i = rs.len();
    while i > 0 {
        let lo = i.saturating_sub(step);
        let rm: Vec<_> = rs.drain(lo..i).collect();
        if !verify_p(q, &rs, st.4, st.5, &st.0) {
            rs.splice(lo..lo, rm);
        }
        i = lo;
    }
    rs
}

fn solve_cfg(
    st: &CandState,
    spec: Spec,
    bud: &mut (usize, usize),
) -> Option<(usize, Vec<CounterRule>)> {
    let (q, k_cnt, _, style, fl, local_bud, _) = spec;
    let (spine, curried) = (fl & F_SP != 0, fl & F_CU != 0);
    if bud.0 == 0 || bud.1 == 0 || (st.5 > 0 && style != Style::Absorb) {
        return None;
    }
    let mut b = Cnf::new(&st.1, spec);
    let init_env = vec![0u8; st.4];
    let goals = if spine {
        let Nk::App(f, arg) = st.1.nodes[st.2 as usize] else {
            return None;
        };
        let Nk::Lam(body) = st.1.nodes[f as usize] else {
            return None;
        };
        let g1 = b.derive(arg, &init_env)[b.lay.gs(2, 0)];
        let mut benv = vec![b.lay.g[2][0]];
        benv.extend_from_slice(&init_env);
        vec![g1, b.derive(body, &benv)[1]]
    } else {
        vec![b.derive(st.2, &init_env)[1]]
    };
    bud.1 = bud.1.saturating_sub(b.cnf.len());
    if b.overflow || goals.contains(&0) {
        return None;
    }
    for g in goals.into_iter().filter(|&g| g != 1) {
        b.push(vec![g]);
    }
    let n_rules = b.rules.len();
    let mut sat = Sat::new((b.nvars - 2) as usize, if curried { 0 } else { n_rules });
    let mut buf = Vec::new();
    for cl in std::mem::take(&mut b.cnf) {
        buf.clear();
        buf.extend(
            cl.into_iter()
                .map(|x| ((x.unsigned_abs() - 2) << 1) | u32::from(x < 0)),
        );
        sat.add_slice(&buf);
    }
    if curried && k_cnt == 1 && q >= 8 {
        let disp = [
            (b.lay.g[2][0], 3u8),
            (TAG_NONE, 4),
            (b.lay.g[2][1], 5),
            (b.lay.g[2][2], 6),
            (1, 7),
        ];
        for (ri, &rule) in b.rules.iter().enumerate() {
            if let CandRule::G(2, arg, out) = rule {
                let qb = b.lay.qd[out as usize].0;
                if let Some(&(_, tgt)) = disp.iter().find(|&&(a, _)| a == arg) {
                    if qb == tgt {
                        sat.add(vec![(ri as u32) << 1]);
                    } else if qb != 3 {
                        sat.add(vec![((ri as u32) << 1) | 1]);
                    }
                }
            }
        }
    }
    let (q_out, mut rem_local) = (if spine { q + 1 } else { q }, local_bud.min(bud.0));
    for _ in 0..2 {
        if rem_local == 0 || bud.0 == 0 {
            break;
        }
        let (model_opt, used) = sat.solve_counted(rem_local.min(bud.0));
        bud.0 = bud.0.saturating_sub(used);
        rem_local = rem_local.saturating_sub(used);
        let model = model_opt?;
        let mut rs = b.decode_rules(&model);
        if spine {
            rs.push(cr(q, C(0), Some((2, C(0))), 1, C(0)));
        }
        if verify_p(q_out, &rs, st.4, st.5, &st.0) {
            return Some((q_out, minimize_rules(q_out, rs, st)));
        }
        let block: Vec<u32> = (0..n_rules)
            .filter(|&i| model[i])
            .map(|i| ((i as u32) << 1) | 1)
            .collect();
        if block.is_empty() {
            break;
        }
        sat.add(block);
    }
    None
}

const K_FAST: &[Spec] = &[
    (4, 1, 2, Style::Absorb, F_SH, 600, 50_000),
    (5, 1, 2, Style::Absorb, F_WZ | F_SH, 800, 70_000),
    (6, 2, 2, Style::Absorb, F_SH, 1_000, 100_000),
    (9, 1, 3, Style::Absorb, F_SH | F_SP | F_CU, 2_500, 80_000),
    (6, 2, 2, Style::Aux, F_SH | F_SP, 1_200, 120_000),
];
const K_DEEP: &[Spec] = &[
    (5, 1, 3, Style::Absorb, F_SH | F_SP, 1_000, 80_000),
    (6, 1, 2, Style::Free, F_WZ | F_OZ | F_SH, 1_000, 90_000),
    (8, 1, 3, Style::Absorb, F_SH | F_SP | F_CU, 1_800, 80_000),
    (9, 1, 3, Style::Aux, F_SH | F_SP | F_CU, 2_000, 90_000),
    (6, 2, 2, Style::Absorb, F_WZ | F_SH, 1_200, 120_000),
];
const FINITE: &[Spec] = &[
    (6, 0, 0, Style::Free, F_WZ | F_OZ, 700, 160_000),
    (6, 0, 0, Style::Absorb, F_WZ | F_OZ, 600, 120_000),
    (7, 0, 0, Style::Free, F_WZ | F_OZ | F_SP, 800, 160_000),
    (8, 0, 0, Style::Free, F_WZ | F_OZ | F_SP, 900, 160_000),
    (8, 0, 0, Style::Absorb, F_WZ | F_OZ | F_SP, 700, 140_000),
];

fn run_specs(
    lid: u64,
    cands: &[CandState],
    specs: &[Spec],
    bud: &mut (usize, usize),
) -> Option<CounterMarkCert> {
    for &spec in specs {
        let lim = cands
            .len()
            .min(if spec.4 & (F_SP | F_CU) != 0 { 1 } else { 2 });
        for st in &cands[..lim] {
            if let Some((q_states, rules)) = solve_cfg(st, spec, bud) {
                return Some(CounterMarkCert {
                    lid,
                    pre: st.3.clone(),
                    lams: st.4,
                    extra: st.5,
                    kind: CounterMarkKind::Pushdown { q_states, rules },
                });
            }
            if bud.0 == 0 || bud.1 == 0 {
                return None;
            }
        }
    }
    None
}

fn synth_term(lid: u64, root: &SchemeTerm, fast: bool) -> Option<CounterMarkCert> {
    let cands = collect_candidates(root, if fast { 1 } else { 2 }, if fast { 2 } else { 4 });
    if cands.is_empty() {
        return None;
    }
    let has_k = has_k_wrapper(root);
    let mut bud = match (fast, has_k) {
        (true, _) => (3_500, 240_000),
        (false, true) => (7_500, 480_000),
        (false, false) => (3_500, 320_000),
    };
    if has_k {
        run_specs(lid, &cands, K_FAST, &mut bud).or_else(|| {
            (!fast)
                .then(|| {
                    run_specs(lid, &cands, K_DEEP, &mut bud)
                        .or_else(|| run_specs(lid, &cands, &FINITE[..2], &mut bud))
                })
                .flatten()
        })
    } else {
        let sp = if fast { &FINITE[..2] } else { FINITE };
        run_specs(lid, &cands, sp, &mut bud)
    }
}
/// General CDCL SAT `Tag P` counter-mark synthesizer for closed natural rank `lid`.
pub fn synth_counter_mark(lid: u64) -> Option<CounterMarkCert> {
    synth_term(lid, &decode_term(lid)?, false)
}
/// General CDCL SAT `Tag P` counter-mark synthesizer on a closed `Node` slice (`lid: 0`).
pub fn synth_counter_mark_nodes(tree: &[Node]) -> Option<CounterMarkCert> {
    synth_term(0, &nodes_to_term(tree)?, false)
}
/// Bounded fast (`< 300 ms`) CDCL SAT `Tag P` synthesizer on a closed `Node` slice (`lid: 0`).
pub fn synth_counter_mark_fast_nodes(tree: &[Node]) -> Option<CounterMarkCert> {
    synth_term(0, &nodes_to_term(tree)?, true)
}
