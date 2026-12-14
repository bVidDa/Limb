//! Pure-Rust, `wasm32`-compatible synthesizer for `Trap.Safe` marking tables (`Verify.lean`)
//! and 2-mark intersection tables (`lean/Theory/Intersections.lean`, `Marcas501`).
//!
//! Combines a compact CDCL SAT solver (`crate::cdcl::Sat`) over the marking-derivation CNF from
//! `tablas100` / `marcas501_sat` with bounded redex BFS, staged 3-tier search, bitmask forward
//! verification, and greedy rule minimization.

use crate::cdcl::Sat;
use crate::rates::nodes_to_term;
use crate::schemes::{contract, decode_term, SchemeTerm};
use crate::tables::{expand_table, format_lean_table, Table};
use limb_codec::Node;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

const MAX_MARKS: usize = 10;
const MAX_TERM_NODES: usize = 180;
const MAX_REDEXES: usize = 24;
const UNUSED_ARG: u8 = u8::MAX;
const SINGLE_ZERO: u8 = u8::MAX - 1;

/// Intersection-mark divergence certificate verified by `lean/Theory/Intersections.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InterCert {
    pub lid: u64,
    pub paths: Vec<String>,
    pub rows: Vec<(u32, Vec<u32>, u32)>,
}

impl InterCert {
    /// Format as `I <lid> <pre|-> <f:args:b> ...`.
    pub fn format_lean(&self) -> String {
        let pre = if self.paths.is_empty() {
            "-".to_owned()
        } else {
            self.paths.join(",")
        };
        let mut out = format!("I {} {pre}", self.lid);
        for (f, a, b) in &self.rows {
            let args = if a.is_empty() {
                "-".to_owned()
            } else {
                a.iter().map(u32::to_string).collect::<Vec<_>>().join(",")
            };
            out.push_str(&format!(" {f}:{args}:{b}"));
        }
        out
    }
}

/// Format a slice of [`InterCert`]s into a newline-terminated batch for `Intersections.lean`.
pub fn format_inter_batch(certs: &[InterCert]) -> String {
    certs
        .iter()
        .map(|c| format!("{}\n", c.format_lean()))
        .collect()
}

/// Synthesized non-termination certificate: ordinary `Trap.Safe` or 2-mark intersection.
#[derive(Clone, Debug)]
pub enum SynthCert {
    Safe {
        lid: u64,
        paths: Vec<String>,
        table: Table,
    },
    Inter(InterCert),
}

/// Format synthesized ordinary `Trap.Safe` certs as self-contained `T`/`C` lines for `Verify.lean`.
pub fn format_synth_safe_batch(certs: &[(u64, Vec<String>, Table)]) -> Option<String> {
    let mut ord: Vec<_> = certs.iter().collect();
    ord.sort_by_key(|c| c.0);
    if ord.windows(2).any(|w| w[0].0 == w[1].0) {
        return None;
    }
    let (mut tmap, mut tlines, mut clines) = (BTreeMap::new(), Vec::new(), Vec::new());
    for (lid, paths, table) in ord {
        let tl = format_lean_table(table);
        let idx = *tmap.entry(tl.clone()).or_insert_with(|| {
            tlines.push(tl);
            tlines.len() - 1
        });
        let tail = if paths.is_empty() {
            String::new()
        } else {
            format!(" {}", paths.join(" "))
        };
        clines.push(format!("C {lid} 0 {idx}{tail}"));
    }
    Some(
        tlines
            .into_iter()
            .chain(clines)
            .map(|l| format!("{l}\n"))
            .collect(),
    )
}

// ---------- Compact term arena & exact bitmask Marcas501 checker ----------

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

fn expand_rows(extra: &[(u32, Vec<u32>, u32)]) -> Vec<(u32, Vec<u32>, u32)> {
    let max_m = extra
        .iter()
        .flat_map(|(f, a, b)| [*f, *b].into_iter().chain(a.iter().copied()))
        .max()
        .unwrap_or(1)
        .max(1);
    let mut rows = Vec::with_capacity(2 + max_m as usize + extra.len());
    rows.push((1, vec![0], 1));
    rows.push((0, vec![], 0));
    rows.extend((1..=max_m).map(|b| (0, vec![1], b)));
    rows.extend_from_slice(extra);
    rows
}

fn check_inter(a: &Arena, root: u16, rows: &[(u32, Vec<u32>, u32)]) -> bool {
    let n = rows
        .iter()
        .flat_map(|(f, xs, b)| [*f, *b].into_iter().chain(xs.iter().copied()))
        .max()
        .unwrap_or(1) as usize
        + 1;
    let (mut bf, mut br) = (vec![Vec::new(); n], vec![Vec::new(); n]);
    for (f, xs, b) in rows {
        let am = xs.iter().fold(0u16, |acc, &m| acc | (1u16 << m));
        bf[*f as usize].push((am, *b as u8));
        br[*b as usize].push((*f as u8, am));
    }
    fn go(
        a: &Arena,
        tid: u16,
        env: &[u16],
        m: u8,
        bf: &[Vec<(u16, u8)>],
        br: &[Vec<(u8, u16)>],
        memo: &mut HashMap<(u16, Vec<u16>, u8), bool>,
    ) -> bool {
        if let Nk::Var(i) = a.nodes[tid as usize] {
            return (env.get(i as usize).copied().unwrap_or(0) & (1u16 << m)) != 0;
        }
        let mask = a.free[tid as usize];
        let ke: Vec<u16> = (0..(64 - mask.leading_zeros()) as usize)
            .map(|i| {
                if ((mask >> i) & 1) != 0 {
                    env.get(i).copied().unwrap_or(0)
                } else {
                    0
                }
            })
            .collect();
        if let Some(&v) = memo.get(&(tid, ke.clone(), m)) {
            return v;
        }
        let ok = match a.nodes[tid as usize] {
            Nk::Var(_) => unreachable!(),
            Nk::Lam(body) => {
                m != 0
                    && bf[m as usize].iter().all(|&(am, b)| {
                        let mut ne = Vec::with_capacity(ke.len() + 1);
                        ne.push(am);
                        ne.extend_from_slice(&ke);
                        go(a, body, &ne, b, bf, br, memo)
                    })
            }
            Nk::App(f, x) => br[m as usize].iter().any(|&(fm, mut am)| {
                if !go(a, f, &ke, fm, bf, br, memo) {
                    return false;
                }
                while am != 0 {
                    if !go(a, x, &ke, am.trailing_zeros() as u8, bf, br, memo) {
                        return false;
                    }
                    am &= am - 1;
                }
                true
            }),
        };
        memo.insert((tid, ke, m), ok);
        ok
    }
    go(a, root, &[], 1, &bf, &br, &mut HashMap::new())
}

// ---------- CNF encoder matching tablas100 / marcas501_sat ----------

#[derive(Clone, Copy, PartialEq, Eq)]
enum Style {
    Aux,
    Absorb,
    Free,
    Bottom,
}

struct Cnf<'a> {
    arena: &'a Arena,
    marks: usize,
    args: Vec<Vec<u32>>,
    f0: usize,
    b0: usize,
    style: Style,
    nvars: i32,
    cnf: Vec<Vec<i32>>,
    max_clauses: usize,
    conj_c: HashMap<(i32, i32), i32>,
    apply_c: HashMap<([i32; MAX_MARKS], [i32; MAX_MARKS]), [i32; MAX_MARKS]>,
    eval_c: HashMap<(u16, Vec<u8>), [i32; MAX_MARKS]>,
    overflow: bool,
}

impl<'a> Cnf<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        arena: &'a Arena,
        marks: usize,
        inputs: usize,
        pairs: &[(u32, u32)],
        style: Style,
        with_zero: bool,
        out_zero: bool,
        max_clauses: usize,
    ) -> Self {
        let mut args = vec![Vec::new()];
        if with_zero {
            args.push(vec![0]);
        }
        args.extend((1..=inputs).map(|a| vec![a as u32]));
        args.extend(pairs.iter().map(|&(a, b)| vec![a, b]));
        let f0 = if style == Style::Free { 1 } else { 2 };
        let b0 = usize::from(!out_zero);
        let shape_cnt = (marks - f0) * args.len() * (marks - b0);
        Self {
            arena,
            marks,
            args,
            f0,
            b0,
            style,
            nvars: 2 + shape_cnt as i32,
            cnf: Vec::new(),
            max_clauses,
            conj_c: HashMap::new(),
            apply_c: HashMap::new(),
            eval_c: HashMap::new(),
            overflow: false,
        }
    }

    #[inline]
    fn sh(&self, f: usize, ai: usize, b: usize) -> i32 {
        2 + (((f - self.f0) * self.args.len() + ai) * (self.marks - self.b0) + (b - self.b0)) as i32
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

    fn apply(&mut self, l: [i32; MAX_MARKS], r: [i32; MAX_MARKS]) -> [i32; MAX_MARKS] {
        if self.overflow {
            return [0; MAX_MARKS];
        }
        if let Some(&res) = self.apply_c.get(&(l, r)) {
            return res;
        }
        let mut ch: [Vec<i32>; MAX_MARKS] = std::array::from_fn(|_| Vec::new());
        if l[0] != 0 {
            ch[0].push(l[0]);
            if r[1] != 0 {
                let t = self.conj(l[0], r[1]);
                ch[1..self.marks].iter_mut().for_each(|c| c.push(t));
            }
        }
        if l[1] != 0 {
            match self.style {
                Style::Bottom => ch[1..self.marks].iter_mut().for_each(|c| c.push(l[1])),
                Style::Absorb => ch[1].push(l[1]),
                Style::Aux | Style::Free if r[0] != 0 => ch[1].push(self.conj(l[1], r[0])),
                _ => {}
            }
        }
        for (f, &lf) in l.iter().enumerate().take(self.marks).skip(self.f0) {
            if lf == 0 {
                continue;
            }
            for ai in 0..self.args.len() {
                let mut pair = lf;
                for k in 0..self.args[ai].len() {
                    pair = self.conj(pair, r[self.args[ai][k] as usize]);
                }
                if pair != 0 {
                    for (b, slot) in ch.iter_mut().enumerate().take(self.marks).skip(self.b0) {
                        let v = self.conj(pair, self.sh(f, ai, b));
                        slot.push(v);
                    }
                }
            }
        }
        let mut out = [0i32; MAX_MARKS];
        for b in 0..self.marks {
            out[b] = self.disj(std::mem::take(&mut ch[b]));
        }
        self.apply_c.insert((l, r), out);
        out
    }

    fn derive(&mut self, tid: u16, env: &[u8]) -> [i32; MAX_MARKS] {
        if self.overflow {
            return [0; MAX_MARKS];
        }
        if let Nk::Var(i) = self.arena.nodes[tid as usize] {
            let mut v = [0i32; MAX_MARKS];
            let tag = env[i as usize];
            if tag == SINGLE_ZERO {
                v[0] = 1;
            } else if (tag as usize) < self.args.len() {
                self.args[tag as usize]
                    .iter()
                    .for_each(|&m| v[m as usize] = 1);
            }
            return v;
        }
        let mask = self.arena.free[tid as usize];
        let short: Vec<u8> = (0..(64 - mask.leading_zeros()) as usize)
            .map(|i| {
                if ((mask >> i) & 1) != 0 {
                    env[i]
                } else {
                    UNUSED_ARG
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
            Nk::Lam(body) => {
                let mut z = [0i32; MAX_MARKS];
                let mut ne = Vec::with_capacity(short.len() + 1);
                ne.push(if self.style == Style::Absorb {
                    0
                } else {
                    SINGLE_ZERO
                });
                ne.extend_from_slice(&short);
                let m1 = if self.style == Style::Bottom {
                    0
                } else {
                    self.derive(body, &ne)[1]
                };
                if self.style == Style::Free && m1 != 0 {
                    z[1] = self.fresh();
                    if m1 != 1 {
                        self.push(vec![-z[1], m1]);
                    }
                } else {
                    z[1] = m1;
                }
                for zi in z.iter_mut().take(self.marks).skip(2) {
                    *zi = self.fresh();
                }
                for ai in 0..self.args.len() {
                    ne[0] = ai as u8;
                    let val = self.derive(body, &ne);
                    for (b, &y) in val.iter().enumerate().take(self.marks).skip(self.b0) {
                        if y == 1 {
                            continue;
                        }
                        for (f, &zf) in z.iter().enumerate().take(self.marks).skip(self.f0) {
                            if zf != 0 {
                                let k = self.sh(f, ai, b);
                                self.push(if y == 0 {
                                    vec![-zf, -k]
                                } else {
                                    vec![-zf, -k, y]
                                });
                            }
                        }
                    }
                }
                z
            }
        };
        self.eval_c.insert((tid, short), res);
        res
    }
}

#[derive(Clone, Copy)]
struct Cfg<'a> {
    marks: usize,
    inputs: usize,
    pairs: &'a [(u32, u32)],
    style: Style,
    with_zero: bool,
    out_zero: bool,
    spine: bool,
    budget: usize,
    max_clauses: usize,
}

#[allow(clippy::too_many_arguments)]
const fn cfg<'a>(
    marks: usize,
    inputs: usize,
    pairs: &'a [(u32, u32)],
    style: Style,
    with_zero: bool,
    out_zero: bool,
    spine: bool,
    budget: usize,
    max_clauses: usize,
) -> Cfg<'a> {
    Cfg {
        marks,
        inputs,
        pairs,
        style,
        with_zero,
        out_zero,
        spine,
        budget,
        max_clauses,
    }
}

fn solve_cfg(arena: &Arena, root: u16, cfg: Cfg<'_>) -> Option<Vec<(u32, Vec<u32>, u32)>> {
    let Cfg {
        marks,
        inputs,
        pairs,
        style,
        with_zero,
        out_zero,
        spine,
        budget,
        max_clauses,
    } = cfg;
    let mut b = Cnf::new(
        arena,
        marks,
        inputs,
        pairs,
        style,
        with_zero,
        out_zero,
        max_clauses,
    );
    let scnt = (b.nvars - 2) as usize;
    let mut spine_sel = [0i32; MAX_MARKS];
    let mut spine_has_tail = false;
    let goals: Vec<i32> = if spine {
        // Decompose outer λ^k. ((λx. body) arg) tail... reserving mark 2 for `arg` (tablas100 espina).
        let (mut cur, mut env) = (root, Vec::new());
        while let Nk::Lam(body) = arena.nodes[cur as usize] {
            env.push(SINGLE_ZERO);
            cur = body;
        }
        let mut tail = Vec::new();
        while let Nk::App(f, a) = arena.nodes[cur as usize] {
            tail.push(a);
            cur = f;
        }
        let Nk::Lam(body) = arena.nodes[cur as usize] else {
            return None;
        };
        let arg = tail.pop()?;
        let g1 = b.derive(arg, &env)[2];
        let mut benv = Vec::with_capacity(env.len() + 1);
        let m2_tag = b.args.iter().position(|xs| xs.as_slice() == [2])? as u8;
        benv.push(m2_tag);
        benv.extend_from_slice(&env);
        if tail.is_empty() {
            let g2 = b.derive(body, &benv)[1];
            vec![g1, g2]
        } else {
            spine_has_tail = true;
            let bvec = b.derive(body, &benv);
            for (r, &br) in bvec.iter().enumerate().take(marks) {
                if br != 0 {
                    let s = b.fresh();
                    spine_sel[r] = s;
                    if br != 1 {
                        b.push(vec![-s, br]);
                    }
                }
            }
            let mut acc = spine_sel;
            for &t_arg in tail.iter().rev() {
                let tv = b.derive(t_arg, &env);
                acc = b.apply(acc, tv);
            }
            vec![g1, acc[1]]
        }
    } else {
        vec![b.derive(root, &[])[1]]
    };
    if b.overflow || goals.contains(&0) {
        return None;
    }
    for g in goals {
        if g != 1 {
            b.push(vec![g]);
        }
    }
    let mut sat = Sat::new((b.nvars - 2) as usize, scnt);
    for cl in std::mem::take(&mut b.cnf) {
        sat.add(
            cl.into_iter()
                .map(|x| ((x.unsigned_abs() - 2) << 1) | u32::from(x < 0))
                .collect(),
        );
    }
    let model = sat.solve(budget)?;
    let mut extra = Vec::new();
    for f in b.f0..marks {
        for ai in 0..b.args.len() {
            for ob in b.b0..marks {
                if model[(b.sh(f, ai, ob) - 2) as usize] {
                    extra.push((f as u32, b.args[ai].clone(), ob as u32));
                }
            }
        }
    }
    if style == Style::Absorb {
        extra.push((1, vec![], 1));
    } else if style == Style::Bottom {
        extra.extend((1..marks).map(|ob| (1, vec![], ob as u32)));
    }
    if spine {
        if spine_has_tail {
            for (r, &s) in spine_sel.iter().enumerate().take(marks) {
                if s >= 2 && model[(s - 2) as usize] {
                    extra.push((marks as u32, vec![2], r as u32));
                }
            }
        } else {
            extra.push((marks as u32, vec![2], 1));
        }
    }
    extra.sort();
    extra.dedup();
    if !check_inter(arena, root, &expand_rows(&extra)) {
        return None;
    }
    for i in (0..extra.len()).rev() {
        let rem = extra.remove(i);
        if !check_inter(arena, root, &expand_rows(&extra)) {
            extra.insert(i, rem);
        }
    }
    Some(extra)
}

// ---------- Bounded redex BFS pre-reduction with pre-built Arenas ----------

struct PreState {
    arena: Arena,
    root: u16,
    paths: Vec<String>,
}

fn collect_redexes(t: &SchemeTerm, path: &mut String, out: &mut Vec<String>, limit: usize) {
    if out.len() >= limit {
        return;
    }
    match t {
        SchemeTerm::Var(_) => {}
        SchemeTerm::Lam(b) => {
            path.push('0');
            collect_redexes(b, path, out, limit);
            path.pop();
        }
        SchemeTerm::App(f, a) => {
            if matches!(f.as_ref(), SchemeTerm::Lam(_)) {
                out.push(path.clone());
            }
            path.push('0');
            collect_redexes(f, path, out, limit);
            path.pop();
            path.push('1');
            collect_redexes(a, path, out, limit);
            path.pop();
        }
    }
}

fn collect_pre(root: &SchemeTerm, max_pre: usize, max_states: usize) -> Vec<PreState> {
    let Some((arena, tid)) = Arena::from_scheme(root) else {
        return Vec::new();
    };
    let mut out = vec![PreState {
        arena,
        root: tid,
        paths: Vec::new(),
    }];
    let max_depth = max_pre.min(3);
    if max_depth == 0 || max_states <= 1 {
        return out;
    }
    let mut visited = HashSet::with_capacity(max_states);
    visited.insert(root.clone());
    let mut queue = VecDeque::from([(root.clone(), Vec::<String>::new())]);
    let (mut pbuf, mut rpaths) = (String::with_capacity(32), Vec::with_capacity(MAX_REDEXES));
    while let Some((cur, pre)) = queue.pop_front() {
        if pre.len() >= max_depth || out.len() >= max_states {
            continue;
        }
        rpaths.clear();
        pbuf.clear();
        pbuf.push('r');
        collect_redexes(&cur, &mut pbuf, &mut rpaths, MAX_REDEXES);
        for p in &rpaths {
            if out.len() >= max_states {
                break;
            }
            let Some(next) = contract(&cur, p).filter(|n| n.fits_budget(MAX_TERM_NODES)) else {
                continue;
            };
            if !visited.insert(next.clone()) {
                continue;
            }
            let Some((a, rid)) = Arena::from_scheme(&next) else {
                continue;
            };
            let mut npre = pre.clone();
            npre.push(p.clone());
            out.push(PreState {
                arena: a,
                root: rid,
                paths: npre.clone(),
            });
            if npre.len() < max_depth && out.len() < max_states {
                queue.push_back((next, npre));
            }
        }
    }
    out
}

// ---------- Unified 3-tier SAFE + INTER configuration schedule ----------

type TierSpec = (usize, usize, &'static [(u32, u32)], Style, bool, bool, bool);

const P0: &[(u32, u32)] = &[];
const P02: &[(u32, u32)] = &[(0, 2)];
const P23: &[(u32, u32)] = &[(2, 3)];
const P12_23: &[(u32, u32)] = &[(1, 2), (2, 3)];
const P23_24: &[(u32, u32)] = &[(2, 3), (2, 4)];
const P23_24_34: &[(u32, u32)] = &[(2, 3), (2, 4), (3, 4)];
const P12_23_24: &[(u32, u32)] = &[(1, 2), (2, 3), (2, 4)];
const P23_24_25_34: &[(u32, u32)] = &[(2, 3), (2, 4), (2, 5), (3, 4)];

const TIER1: &[TierSpec] = &[
    // Ordinary Trap.Safe (marks 4..8, budget = 1_000, max_clauses = 90_000)
    (4, 3, P0, Style::Aux, true, false, false),
    (5, 4, P0, Style::Aux, true, true, true),
    (5, 4, P0, Style::Aux, true, false, false),
    (5, 4, P0, Style::Absorb, false, false, false),
    (6, 5, P0, Style::Aux, true, true, true),
    (6, 5, P0, Style::Aux, true, true, false),
    (6, 4, P0, Style::Free, false, false, false),
    (7, 6, P0, Style::Aux, false, false, true),
    (7, 6, P0, Style::Aux, false, true, true),
    (7, 5, P0, Style::Aux, false, false, false),
    (7, 4, P0, Style::Absorb, false, false, false),
    (7, 3, P0, Style::Bottom, false, false, false),
    (8, 7, P0, Style::Aux, false, false, true),
    (8, 4, P0, Style::Aux, false, false, false),
    // Intersection marks 5..7 with with_zero/out_zero and all 7 pair shapes
    (5, 3, P02, Style::Aux, true, true, false),
    (5, 3, P23, Style::Aux, false, false, false),
    (5, 3, P23, Style::Aux, true, true, true),
    (5, 3, P12_23, Style::Free, false, false, false),
    (6, 4, P23_24, Style::Aux, false, false, false),
    (6, 4, P23_24, Style::Aux, true, true, true),
    (6, 4, P23_24_34, Style::Aux, true, false, false),
    (6, 4, P12_23_24, Style::Free, false, true, false),
    (6, 5, P23_24_25_34, Style::Aux, false, false, true),
    (7, 4, P23_24, Style::Aux, false, false, false),
    (7, 4, P23_24_34, Style::Aux, true, true, true),
    (7, 5, P23_24_25_34, Style::Aux, true, true, false),
    (7, 3, P23, Style::Bottom, false, false, false),
];

const TIER2: &[TierSpec] = &[
    // Deep Tier 2: budget = 8_000, max_clauses = 150_000, marks = 7..9
    (7, 6, P0, Style::Aux, true, true, true),
    (7, 5, P0, Style::Free, true, true, false),
    (7, 4, P23_24_34, Style::Aux, true, true, false),
    (7, 4, P12_23_24, Style::Free, true, true, true),
    (8, 7, P0, Style::Aux, true, true, true),
    (8, 6, P0, Style::Aux, true, false, false),
    (8, 5, P0, Style::Absorb, false, true, false),
    (8, 5, P23_24, Style::Aux, true, true, true),
    (8, 5, P23_24_25_34, Style::Aux, false, true, false),
    (9, 8, P0, Style::Aux, false, false, true),
    (9, 6, P0, Style::Aux, false, true, false),
    (9, 5, P23_24, Style::Aux, false, false, true),
];

const TIER3: &[TierSpec] = &[
    // Deep Tier 3: budget = 20_000, max_clauses = 150_000, marks = 9..10
    (9, 8, P0, Style::Aux, true, true, true),
    (9, 6, P0, Style::Free, false, true, false),
    (9, 5, P23_24_34, Style::Aux, true, true, false),
    (9, 5, P23_24_25_34, Style::Aux, false, true, true),
    (10, 9, P0, Style::Aux, false, false, true),
    (10, 7, P0, Style::Aux, false, true, false),
    (10, 5, P23_24, Style::Aux, false, false, true),
];

fn finish_cert(lid: u64, paths: &[String], extra: Vec<(u32, Vec<u32>, u32)>) -> Option<SynthCert> {
    if extra.iter().all(|(_, a, _)| a.len() <= 1) {
        let flat: Vec<_> = extra
            .into_iter()
            .map(|(f, a, b)| (f, a.first().map_or(-1, |&x| x as i32), b))
            .collect();
        Some(SynthCert::Safe {
            lid,
            paths: paths.to_vec(),
            table: expand_table(&flat)?,
        })
    } else {
        Some(SynthCert::Inter(InterCert {
            lid,
            paths: paths.to_vec(),
            rows: expand_rows(&extra),
        }))
    }
}

fn run_tier(
    lid: u64,
    states: &[PreState],
    order: &[usize],
    specs: &[TierSpec],
    budget: usize,
    max_clauses: usize,
) -> Option<SynthCert> {
    for &(marks, inputs, pairs, style, with_zero, out_zero, spine) in specs {
        let c = cfg(
            marks,
            inputs,
            pairs,
            style,
            with_zero,
            out_zero,
            spine,
            budget,
            max_clauses,
        );
        for &idx in order {
            let st = &states[idx];
            if let Some(ex) = solve_cfg(&st.arena, st.root, c) {
                return finish_cert(lid, &st.paths, ex);
            }
        }
    }
    None
}

fn synth_term(lid: u64, root: &SchemeTerm, max_pre: usize, deep: bool) -> Option<SynthCert> {
    let max_states = if deep { 12 } else { 6 };
    let states = collect_pre(root, max_pre, max_states);
    if states.is_empty() {
        return None;
    }
    let bfs_order: Vec<usize> = (0..states.len()).collect();
    let t1_budget = if deep { 600 } else { 500 };
    if let Some(cert) = run_tier(lid, &states, &bfs_order, TIER1, t1_budget, 90_000) {
        return Some(cert);
    }
    if !deep {
        return None;
    }
    let mut by_size = bfs_order;
    by_size.sort_by_key(|&i| (states[i].arena.nodes.len(), states[i].paths.len(), i));
    let t2_len = by_size.len().min(4);
    if let Some(cert) = run_tier(lid, &states, &by_size[..t2_len], TIER2, 3_000, 120_000) {
        return Some(cert);
    }
    let t3_len = by_size.len().min(2);
    run_tier(lid, &states, &by_size[..t3_len], TIER3, 8_000, 120_000)
}

/// Fast Tier-1 synthesis (`<= 12` BFS states) on `&[Node]` (`lid: 0`).
pub fn synth_safe_nodes(tree: &[Node], max_pre: usize) -> Option<SynthCert> {
    synth_term(0, &nodes_to_term(tree)?, max_pre, false)
}

/// Fast Tier-1 synthesis (`<= 12` BFS states) for closed natural rank `lid`.
pub fn synth_safe(lid_rank: u64, max_pre: usize) -> Option<SynthCert> {
    synth_term(lid_rank, &decode_term(lid_rank)?, max_pre, false)
}

/// Deep 3-tier synthesis (`<= 24` BFS states, marks up to 10) on `&[Node]` (`lid: 0`).
pub fn synth_safe_nodes_deep(tree: &[Node], max_pre: usize) -> Option<SynthCert> {
    synth_term(0, &nodes_to_term(tree)?, max_pre, true)
}

/// Deep 3-tier synthesis (`<= 24` BFS states, marks up to 10) for closed natural rank `lid`.
pub fn synth_safe_deep(lid_rank: u64, max_pre: usize) -> Option<SynthCert> {
    synth_term(lid_rank, &decode_term(lid_rank)?, max_pre, true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn synthesizes_safe_tables_and_rejects_normals() {
        assert!(matches!(synth_safe(441, 0), Some(SynthCert::Safe { .. })));
        assert!(matches!(
            synth_safe(19_071_981, 1),
            Some(SynthCert::Inter(_))
        ));
        for n in [0u64, 1, 2, 13, 17, 21_185, 951_705] {
            assert!(
                synth_safe(n, 2).is_none(),
                "fast must not prove normal LID {n}"
            );
            assert!(
                synth_safe_deep(n, 2).is_none(),
                "deep must not prove normal LID {n}"
            );
        }
    }

    #[test]
    fn spine_handles_non_empty_tail_soundly() {
        // Ω I = ((λx. x x) (λx. x x)) (λy. y) has tail.len() == 1.
        let omega_i = decode_term(883).expect("decode 883");
        let (arena, root) = Arena::from_scheme(&omega_i).expect("arena");
        let c = cfg(5, 4, P0, Style::Aux, true, true, true, 600, 90_000);
        let extra = solve_cfg(&arena, root, c).expect("spine with tail must solve Ω I");
        assert!(check_inter(&arena, root, &expand_rows(&extra)));
    }
}
