//! Hash-consed DAG pattern recurrence prover matching `lean/Theory/Patterns.lean`.
//!
//! Ports `Patrones501` (outer-neutral `•` and arbitrary `?` wildcards, WHNF memoization,
//! size-bounded internal simplification, depth capping) and `generalizar502` (bounded
//! anti-unification over active states). Every emitted [`PatternCert`] is independently
//! verifiable by `Limb.Theory.Patterns.checkLine`.

use crate::rates::nodes_to_term;
use crate::schemes::SchemeTerm;
use limb_codec::{lid, Node};
use std::collections::{HashMap, HashSet};

pub(crate) const HOLE: i32 = -10_000;
pub(crate) const NO_CHILD: i32 = i32::MIN;
const MAX_SIZE: u64 = 1_000_000_000_000;
const LEAN_SIZE_LIMIT: u64 = 200_000;
pub(crate) const MAX_NODES: usize = 30_000;
pub(crate) const MAX_RULES: usize = 200_000;
pub(crate) const MAX_GEN_CACHE: usize = 110_000;
const MAX_DEPTH: u16 = 400;

/// Pattern recurrence kind verified by `Limb.Theory.Patterns`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PatternKind {
    Head,
    Recurrence,
}

/// Anti-unification generalization mode (`generalizar502`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Generalize {
    Off,
    Standard,
    Wide,
}

/// Pattern recurrence divergence certificate verifiable by `lean/Theory/Patterns.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PatternCert {
    pub lid: u64,
    pub kind: PatternKind,
    pub before: Vec<usize>,
    pub stem: Vec<usize>,
    pub cycle: Vec<usize>,
    pub rules: Vec<(u8, usize, usize)>,
}

fn fmt_codes(xs: &[usize]) -> String {
    if xs.is_empty() {
        return "-".to_owned();
    }
    xs.iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

impl PatternCert {
    /// Format as `<lid> <H|R> <before> <stem> <cycle> <op,i,j> ...`.
    pub fn format_lean(&self) -> String {
        let tag = match self.kind {
            PatternKind::Head => "H",
            PatternKind::Recurrence => "R",
        };
        let mut out = format!(
            "{} {tag} {} {} {}",
            self.lid,
            fmt_codes(&self.before),
            fmt_codes(&self.stem),
            fmt_codes(&self.cycle),
        );
        for &(op, i, j) in &self.rules {
            out.push_str(&format!(" {op},{i},{j}"));
        }
        out
    }
}

/// Format a slice of [`PatternCert`]s into a newline-terminated batch for `lean/Theory/Patterns.lean`.
pub fn format_pattern_batch(certs: &[PatternCert]) -> String {
    certs
        .iter()
        .map(|c| format!("{}\n", c.format_lean()))
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum Rw {
    Lift,
    Sub(i32),
    Expose,
}

#[derive(Default)]
pub(crate) struct Arena {
    pub(crate) nodes: Vec<(i32, i32)>,
    node_map: HashMap<(i32, i32), i32>,
    meta: Vec<(usize, bool, u64, u16)>, // (free, neu, size, height)
    pub(crate) aborted: bool,
    pub(crate) rules: Vec<(u8, usize, usize)>,
    pub(crate) rule_io: Vec<(i32, i32)>,
    rule_map: HashMap<(u8, usize, usize), usize>,
    rw_c: HashMap<(i32, usize, Rw), i32>,
    occ_c: HashMap<(i32, usize), u8>,
    ident_c: HashMap<i32, usize>,
    cap_c: HashMap<(i32, usize), (i32, usize)>,
    trim_c: HashMap<(i32, u8), (i32, usize)>,
    simp_c: HashMap<i32, (i32, usize)>,
    pub(crate) wh: HashMap<i32, (i32, usize)>,
    pub(crate) proj_c: HashMap<(i32, usize), Option<(i32, usize)>>,
    pub(crate) meet_c: HashMap<(i32, i32), i32>,
    pub(crate) forget_c: HashMap<(i32, i32), Option<usize>>,
    pub(crate) sig_c: HashMap<(i32, u8), u64>,
    pub(crate) prior: HashMap<(bool, u64), Vec<(usize, i32)>>,
    simple: Option<i32>,
    mode: u32,
    depth: usize,
    strategy: u32,
    pub(crate) size_limit: u64,
    max_nodes: usize,
    max_rules: usize,
}

impl Arena {
    fn with_limits(raw_mode: i32, size_limit: u64, max_nodes: usize, max_rules: usize) -> Self {
        let (simple, mode) = if raw_mode < 0 {
            (Some(-1 - raw_mode), 0)
        } else {
            (None, raw_mode as u32)
        };
        Self {
            nodes: vec![(0, 0)],
            meta: vec![(0, true, 1, 0)],
            simple,
            mode,
            depth: ((mode >> 16) & 255) as usize,
            strategy: mode >> 24,
            size_limit,
            max_nodes,
            max_rules,
            ..Self::default()
        }
    }

    fn free(&self, t: i32) -> usize {
        match t {
            HOLE => 0,
            ..=0 => (-t) as usize,
            _ => self.meta[t as usize].0,
        }
    }
    pub(crate) fn neu(&self, t: i32) -> bool {
        t == 0 || (t > 0 && self.meta[t as usize].1)
    }
    pub(crate) fn size(&self, t: i32) -> u64 {
        if t > 0 {
            self.meta[t as usize].2
        } else {
            1
        }
    }
    fn height(&self, t: i32) -> u16 {
        if t > 0 {
            self.meta[t as usize].3
        } else {
            0
        }
    }

    pub(crate) fn mk(&mut self, a: i32, b: i32) -> i32 {
        if let Some(&id) = self.node_map.get(&(a, b)) {
            return id;
        }
        let id = self.nodes.len() as i32;
        let m = if b == NO_CHILD {
            (
                self.free(a).saturating_sub(1),
                false,
                (1 + self.size(a)).min(MAX_SIZE),
                self.height(a).saturating_add(1),
            )
        } else {
            (
                self.free(a).max(self.free(b)),
                self.neu(a),
                (1 + self.size(a) + self.size(b)).min(MAX_SIZE),
                self.height(a).max(self.height(b)).saturating_add(1),
            )
        };
        self.aborted |= m.3 > MAX_DEPTH || self.nodes.len() >= self.max_nodes;
        self.nodes.push((a, b));
        self.meta.push(m);
        self.node_map.insert((a, b), id);
        id
    }

    fn encode(&mut self, t: &SchemeTerm) -> Option<i32> {
        match t {
            SchemeTerm::Var(i) => (-1 - i32::try_from(*i).ok()?)
                .checked_sub(0)
                .filter(|&v| v > HOLE),
            SchemeTerm::Lam(b) => {
                let eb = self.encode(b)?;
                Some(self.mk(eb, NO_CHILD))
            }
            SchemeTerm::App(f, a) => {
                let (ef, ea) = (self.encode(f)?, self.encode(a)?);
                Some(self.mk(ef, ea))
            }
        }
    }

    pub(crate) fn rw(&mut self, t: i32, d: usize, k: Rw) -> i32 {
        if self.aborted || self.free(t) <= d {
            return t;
        }
        if self.height(t) > MAX_DEPTH {
            self.aborted = true;
            return t;
        }
        if t < 0 {
            let hit = t == -(d as i32) - 1;
            return match k {
                Rw::Lift => t - 1,
                Rw::Sub(y) if hit => y,
                Rw::Sub(_) => t + 1,
                Rw::Expose if hit => 0,
                Rw::Expose => t,
            };
        }
        if let Some(&v) = self.rw_c.get(&(t, d, k)) {
            return v;
        }
        let (a, b) = self.nodes[t as usize];
        let v = if b == NO_CHILD {
            let k2 = match k {
                Rw::Sub(y) => Rw::Sub(self.rw(y, 0, Rw::Lift)),
                other => other,
            };
            let ra = self.rw(a, d + 1, k2);
            self.mk(ra, NO_CHILD)
        } else {
            let (ra, rb) = (self.rw(a, d, k), self.rw(b, d, k));
            self.mk(ra, rb)
        };
        self.rw_c.insert((t, d, k), v);
        v
    }

    fn occ(&mut self, t: i32, d: usize) -> u8 {
        if self.free(t) <= d {
            return 0;
        }
        if t < 0 {
            return u8::from(t == -(d as i32) - 1);
        }
        if let Some(&v) = self.occ_c.get(&(t, d)) {
            return v;
        }
        let (a, b) = self.nodes[t as usize];
        let v = if b == NO_CHILD {
            self.occ(a, d + 1)
        } else {
            (self.occ(a, d) + self.occ(b, d)).min(3)
        };
        self.occ_c.insert((t, d), v);
        v
    }

    pub(crate) fn add(&mut self, op: u8, i: usize, j: usize) -> usize {
        if let Some(&id) = self.rule_map.get(&(op, i, j)) {
            return id;
        }
        let io = match op {
            0 => (0, 0),
            1 => (-1 - i as i32, -1 - i as i32),
            2 => {
                let (si, di) = self.rule_io[i];
                (self.mk(si, NO_CHILD), self.mk(di, NO_CHILD))
            }
            3 => {
                let ((si, di), (sj, dj)) = (self.rule_io[i], self.rule_io[j]);
                (self.mk(si, sj), self.mk(di, dj))
            }
            4 => (self.rule_io[i].0, self.rule_io[j].1),
            5 => {
                let (si, di) = self.rule_io[i];
                (si, self.contract(di).unwrap_or(di))
            }
            6 => (self.rule_io[i].0, 0),
            7 => (HOLE, HOLE),
            8 => (self.rule_io[i].0, HOLE),
            _ => (0, 0),
        };
        let id = self.rules.len();
        self.rules.push((op, i, j));
        self.rule_io.push(io);
        self.rule_map.insert((op, i, j), id);
        id
    }
    fn seq(&mut self, i: usize, j: usize) -> usize {
        self.add(4, i, j)
    }
    pub(crate) fn add_id(&mut self, op: u8, x: i32) -> usize {
        let id = self.ident(x);
        self.add(op, id, 0)
    }

    pub(crate) fn ident(&mut self, x: i32) -> usize {
        if self.aborted || self.height(x) > MAX_DEPTH {
            self.aborted = true;
            return 0;
        }
        if let Some(&r) = self.ident_c.get(&x) {
            return r;
        }
        let r = match x {
            HOLE => self.add(7, 0, 0),
            0 => self.add(0, 0, 0),
            ..0 => self.add(1, (-1 - x) as usize, 0),
            _ => {
                let (a, b) = self.nodes[x as usize];
                let ia = self.ident(a);
                if b == NO_CHILD {
                    self.add(2, ia, 0)
                } else {
                    let ib = self.ident(b);
                    self.add(3, ia, ib)
                }
            }
        };
        self.ident_c.insert(x, r);
        r
    }

    fn rep(&mut self, t: i32) -> (i32, usize) {
        self.wh
            .get(&t)
            .copied()
            .unwrap_or_else(|| (t, self.ident(t)))
    }

    fn reduce_arg(&mut self, x: i32) -> (i32, usize) {
        let (b, r) = self.rep(x);
        let collapse = matches!(self.simple, Some(3..=6)) || (self.mode & 8192) != 0;
        if collapse && b != 0 && self.neu(b) {
            (0, self.add(6, r, 0))
        } else {
            (b, r)
        }
    }

    fn capterm(&mut self, u: i32, left: usize) -> (i32, usize) {
        if u <= 0 {
            return (u, self.ident(u));
        }
        if let Some(&res) = self.cap_c.get(&(u, left)) {
            return res;
        }
        let res = if left == 0
            || ((self.mode & 16384) != 0 && self.size(u) > (self.depth * 10) as u64)
        {
            (HOLE, self.add_id(8, u))
        } else {
            let (f, a) = self.nodes[u as usize];
            let (x, i) = self.capterm(f, left - usize::from(self.strategy != 3 || a == NO_CHILD));
            if a == NO_CHILD {
                (self.mk(x, NO_CHILD), self.add(2, i, 0))
            } else {
                let (y, j) = self.capterm(a, left - 1);
                (self.mk(x, y), self.add(3, i, j))
            }
        };
        self.cap_c.insert((u, left), res);
        res
    }

    fn trim(&mut self, u: i32, budget: u8, rec: u16) -> (i32, usize) {
        if self.aborted || rec > 160 || self.height(u) > MAX_DEPTH {
            self.aborted = true;
            return (u, 0);
        }
        if u <= 0 {
            return (u, self.ident(u));
        }
        if let Some(&res) = self.trim_c.get(&(u, budget)) {
            return res;
        }
        let (i, j) = self.nodes[u as usize];
        let (left, alpha) = self.trim(i, budget, rec + 1);
        let res = if j == NO_CHILD {
            (self.mk(left, NO_CHILD), self.add(2, alpha, 0))
        } else {
            let (r, beta) = self.trim(j, budget, rec + 1);
            let (z, p) = (self.mk(left, r), self.add(3, alpha, beta));
            let mut out = (z, p);
            if !self.aborted && left > 0 && self.nodes[left as usize].1 == NO_CHILD {
                let b = self.nodes[left as usize].0;
                let (m, sr) = (self.occ(b, 0) as u64, self.size(r));
                let ok = m <= 1
                    || sr <= 1
                    || budget > 0
                    || ((self.mode & 1) != 0 && sr.saturating_mul(m - 1) <= m + 2)
                    || ((self.mode & 2) != 0 && sr <= 12 && self.size(b) <= 120);
                if ok {
                    let t = self.rw(b, 0, Rw::Sub(r));
                    let (st, sz) = (self.size(t), self.size(z));
                    if budget > 0 && z != t && st <= 4000u64.min(sz.saturating_mul(4)) && st >= sz {
                        let (y, a) = self.trim(t, budget - 1, rec + 1);
                        if (self.mode & 64) != 0 || self.size(y) < sz {
                            let step = self.add(5, p, 0);
                            out = (y, self.seq(step, a));
                        }
                    } else if z != t && (st < sz || ((self.mode & 2) != 0 && st <= 120)) {
                        let step = self.add(5, p, 0);
                        out = if st < sz {
                            let (y, a) = self.trim(t, budget, rec + 1);
                            (y, self.seq(step, a))
                        } else {
                            (t, step)
                        };
                    }
                }
            }
            out
        };
        if !self.aborted {
            self.trim_c.insert((u, budget), res);
        }
        res
    }

    fn simp(&mut self, u: i32) -> (i32, usize) {
        if self.aborted || self.height(u) > MAX_DEPTH {
            self.aborted = true;
            return (u, 0);
        }
        if u <= 0 {
            return self.rep(u);
        }
        if let Some(&res) = self.simp_c.get(&u) {
            return res;
        }
        let rn = matches!(self.simple, Some(4 | 6)) || (self.mode & 8192) != 0;
        let nh = (self.simple == Some(4) || (self.mode & 8192) != 0) && self.neu(u);
        let res = if self.wh.contains_key(&u) || nh {
            if rn {
                self.reduce_arg(u)
            } else {
                self.rep(u)
            }
        } else {
            let (i, j) = self.nodes[u as usize];
            let (left, alpha) = self.simp(i);
            let (z, p) = if j == NO_CHILD {
                (self.mk(left, NO_CHILD), self.add(2, alpha, 0))
            } else {
                let (r, beta) = self.simp(j);
                (self.mk(left, r), self.add(3, alpha, beta))
            };
            if self.wh.contains_key(&z) {
                let (w, h) = if rn { self.reduce_arg(z) } else { self.wh[&z] };
                (w, self.seq(p, h))
            } else {
                (z, p)
            }
        };
        self.simp_c.insert(u, res);
        res
    }

    pub(crate) fn contract(&mut self, x: i32) -> Option<i32> {
        let &(f, a) = (x > 0).then(|| &self.nodes[x as usize])?;
        let &(body, NO_CHILD) = (f > 0 && a != NO_CHILD).then(|| &self.nodes[f as usize])? else {
            return None;
        };
        Some(self.rw(body, 0, Rw::Sub(a)))
    }

    pub(crate) fn project(&mut self, x: i32, r: usize, rec: u16) -> Option<(i32, usize)> {
        if self.aborted || rec > 256 || self.height(x) > MAX_DEPTH {
            return None;
        }
        if let Some(&c) = self.proj_c.get(&(x, r)) {
            return c;
        }
        let (op, i, j) = self.rules[r];
        let res = match op {
            _ if x == HOLE => Some((x, self.ident(x))),
            8 => Some((HOLE, self.add_id(8, x))),
            0 | 1 | 7 => Some((x, self.ident(x))),
            _ if x == 0 => Some((x, self.ident(x))),
            4 => {
                let (y, p) = self.project(x, i, rec + 1)?;
                let (z, q) = self.project(y, j, rec + 1)?;
                Some((z, self.seq(p, q)))
            }
            5 => {
                let (y, p) = self.project(x, i, rec + 1)?;
                Some((self.contract(y)?, self.add(5, p, 0)))
            }
            6 => {
                let (y, p) = self.project(x, i, rec + 1)?;
                Some(if self.neu(y) {
                    (0, self.add(6, p, 0))
                } else {
                    (HOLE, self.add_id(8, x))
                })
            }
            2 | 3 if x > 0 => {
                let (left, a) = self.nodes[x as usize];
                let (u, p) = self.project(left, i, rec + 1)?;
                match (op, a) {
                    (2, NO_CHILD) => Some((self.mk(u, NO_CHILD), self.add(2, p, 0))),
                    (3, a) if a != NO_CHILD => {
                        let (v, q) = self.project(a, j, rec + 1)?;
                        Some((self.mk(u, v), self.add(3, p, q)))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        self.proj_c.insert((x, r), res);
        res
    }

    fn apply_rewrite(
        &mut self,
        v: &mut i32,
        pr: &mut usize,
        pp: &mut Vec<usize>,
        (y, r): (i32, usize),
    ) {
        if y != *v {
            pp.push(r + 5);
            *pr = self.seq(*pr, r);
            *v = y;
        }
    }

    fn step_beta(&mut self, x: i32, mut pp: Vec<usize>, todo: &mut Vec<Task>) -> bool {
        if x <= 0 {
            return true;
        }
        let (f, arg) = self.nodes[x as usize];
        let (g, rf) = self.rep(f);
        if self.neu(g) {
            self.simp_c.clear();
            let ra = self.ident(arg);
            let (n, r) = (self.mk(g, arg), self.add(3, rf, ra));
            self.wh.insert(x, (n, r));
            return true;
        }
        if g <= 0 || self.nodes[g as usize].1 != NO_CHILD {
            return false;
        }
        let (mut b, mut ra) = if self.simple != Some(0) && (self.mode & 4) == 0 {
            self.reduce_arg(arg)
        } else {
            (arg, self.ident(arg))
        };
        if self.depth > 0 && self.strategy == 1 {
            let (nb, z) = self.capterm(b, self.depth);
            (b, ra) = (nb, self.seq(ra, z));
        }
        let budget = (((self.mode >> 4) & 3) + if (self.mode & 128) != 0 { 4 } else { 0 }) as u8;
        let before = self.add(3, rf, ra);
        let (mut v, mut pr) = (
            self.rw(self.nodes[g as usize].0, 0, Rw::Sub(b)),
            self.add(5, before, 0),
        );
        pp.extend([before + 5, 0]);
        let trimmed = if self.simple.is_some() || (self.mode & 32768) != 0 {
            (v, self.ident(v))
        } else if (self.mode & 512) != 0 && v > 0 && self.nodes[v as usize].1 != NO_CHILD {
            let (vl, vr) = self.nodes[v as usize];
            let ((ll, p1), (rr, p2)) = (self.trim(vl, budget, 0), self.trim(vr, budget, 0));
            (self.mk(ll, rr), self.add(3, p1, p2))
        } else {
            self.trim(v, budget, 0)
        };
        self.apply_rewrite(&mut v, &mut pr, &mut pp, trimmed);
        if (self.mode & 8) != 0 || matches!(self.simple, Some(2 | 3 | 4 | 6)) {
            let simped = self.simp(v);
            self.apply_rewrite(&mut v, &mut pr, &mut pp, simped);
        }
        if self.depth > 0
            && self.strategy != 1
            && (self.strategy != 2 || pp.len() >= 32)
            && (self.strategy != 4 || pp.len().is_multiple_of(5))
        {
            let capped = self.capterm(v, self.depth);
            self.apply_rewrite(&mut v, &mut pr, &mut pp, capped);
        }
        todo.extend([Task::Copy(x, v, pr), Task::Wh(v, pp)]);
        true
    }
}

enum Task {
    Wh(i32, Vec<usize>),
    Beta(i32, Vec<usize>),
    Nf(i32, Vec<usize>),
    Enter(i32, Vec<usize>),
    Done(i32),
    Copy(i32, i32, usize),
}

fn solve_pattern_term(
    lid_rank: u64,
    term: &SchemeTerm,
    cap: usize,
    mode: i32,
    size_limit: u64,
    gen: Generalize,
) -> Option<PatternCert> {
    solve_pattern_term_with_limits(
        lid_rank, term, cap, mode, size_limit, MAX_NODES, MAX_RULES, gen,
    )
}

#[allow(clippy::too_many_arguments)]
fn solve_pattern_term_with_limits(
    lid_rank: u64,
    term: &SchemeTerm,
    cap: usize,
    mode: i32,
    size_limit: u64,
    max_nodes: usize,
    max_rules: usize,
    gen: Generalize,
) -> Option<PatternCert> {
    let mut a = Arena::with_limits(mode, size_limit, max_nodes, max_rules);
    let root = a.encode(term)?;
    let (mut todo, mut done, mut active, mut steps) = (
        vec![Task::Nf(root, Vec::new())],
        HashSet::new(),
        HashMap::new(),
        0,
    );
    while let Some(task) = todo.pop() {
        if a.aborted || steps >= cap || a.nodes.len() >= a.max_nodes || a.rules.len() >= a.max_rules
        {
            break;
        }
        steps += 1;
        match task {
            Task::Wh(HOLE, _) | Task::Nf(HOLE, _) => return None,
            Task::Wh(x, path)
                if x > 0 && !a.wh.contains_key(&x) && a.nodes[x as usize].1 != NO_CHILD =>
            {
                if let Some(c) = active
                    .get(&(true, x))
                    .and_then(|&s| a.serialize(lid_rank, root, PatternKind::Head, s, &path))
                    .or_else(|| a.explore_gen(lid_rank, root, true, x, &path, gen, &active, &done))
                {
                    return Some(c);
                }
                active.insert((true, x), path.len());
                let (f, mut fp) = (a.nodes[x as usize].0, path.clone());
                fp.push(4);
                todo.extend([Task::Beta(x, path), Task::Wh(f, fp)]);
            }
            Task::Beta(x, pp) => {
                if !a.step_beta(x, pp, &mut todo) {
                    return None;
                }
            }
            Task::Nf(x, path) if x > 0 && !done.contains(&x) => {
                if let Some(c) = active
                    .get(&(false, x))
                    .and_then(|&s| a.serialize(lid_rank, root, PatternKind::Recurrence, s, &path))
                    .or_else(|| a.explore_gen(lid_rank, root, false, x, &path, gen, &active, &done))
                {
                    return Some(c);
                }
                active.insert((false, x), path.len());
                todo.extend([
                    Task::Done(x),
                    Task::Enter(x, path.clone()),
                    Task::Wh(x, path),
                ]);
            }
            Task::Enter(x, mut path) if x > 0 => {
                let (y, r) = a.rep(x);
                if x != y {
                    path.push(r + 5);
                    todo.push(Task::Nf(y, path));
                } else if a.nodes[x as usize].1 == NO_CHILD {
                    let nf = a.rw(a.nodes[x as usize].0, 0, Rw::Expose);
                    path.push(1);
                    todo.push(Task::Nf(nf, path));
                } else {
                    let (f, arg) = a.nodes[x as usize];
                    let flip =
                        ((a.mode & 2048) != 0) ^ ((a.mode & 4096) != 0 && a.size(arg) > a.size(f));
                    let mut pf = path.clone();
                    pf.push(2);
                    path.push(3);
                    todo.extend(if flip {
                        [Task::Nf(f, pf), Task::Nf(arg, path)]
                    } else {
                        [Task::Nf(arg, path), Task::Nf(f, pf)]
                    });
                }
            }
            Task::Done(x) => {
                done.insert(x);
            }
            Task::Copy(x, v, pr) => {
                let (y, r) = a.rep(v);
                a.simp_c.clear();
                let sr = a.seq(pr, r);
                a.wh.insert(x, (y, sr));
            }
            _ => {}
        }
    }
    None
}

/// Run the DAG pattern recurrence solver on closed rank `lid` with explicit search mode and budget.
pub fn solve_pattern(
    lid_rank: u64,
    cap: usize,
    mode: i32,
    size_limit: u64,
    gen: Generalize,
) -> Option<PatternCert> {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree)?;
    solve_pattern_term(lid_rank, &nodes_to_term(&tree)?, cap, mode, size_limit, gen)
}

fn find_pattern_term(lid_rank: u64, term: &SchemeTerm, deep: bool) -> Option<PatternCert> {
    use Generalize::{Off, Standard, Wide};
    const MODES: &[(i32, usize, Generalize)] = &[
        (-3, 600, Off),
        (-1, 600, Off),
        (-2, 600, Off),
        (16, 800, Off),
        (-4, 600, Off),
        (-3, 800, Standard),
        (32, 1200, Off),
        (4, 1200, Off),
        (112, 1200, Off),
        (1_048_584, 1200, Off),
        (1_050_640, 1200, Off),
        (1_581_080, 1200, Off),
        (1_605_632, 1200, Off),
        (1_081_344, 1200, Off),
        (8192, 1200, Wide),
        (0, 1000, Standard),
        (96, 1000, Standard),
        (-3, 6000, Off),
        (-2, 6000, Off),
        (-1, 6000, Off),
        (112, 3500, Off),
        (2080, 3500, Off),
        (6176, 3500, Off),
        (-3, 3500, Standard),
        (-2, 3500, Standard),
        (-1, 3500, Standard),
        (112, 3500, Standard),
        (8192, 3500, Wide),
        (-3, 6000, Standard),
        (-2, 6000, Wide),
        (112, 6000, Wide),
    ];
    let slice = if deep { MODES } else { &MODES[..6] };
    slice
        .iter()
        .find_map(|&(m, c, g)| solve_pattern_term(lid_rank, term, c, m, LEAN_SIZE_LIMIT, g))
}

/// Curated multi-mode pattern recurrence search on a closed preorder `Node` slice (`lid: 0`).
pub fn find_pattern_nodes(tree: &[Node], deep: bool) -> Option<PatternCert> {
    find_pattern_term(0, &nodes_to_term(tree)?, deep)
}

/// Curated multi-mode pattern recurrence search combining `Patrones501` and `generalizar502`.
pub fn find_pattern(lid_rank: u64, deep: bool) -> Option<PatternCert> {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree)?;
    find_pattern_term(lid_rank, &nodes_to_term(&tree)?, deep)
}

const DEMAND_LEAN_SIZE_LIMIT: u64 = 200_000_000;

fn find_pattern_demand_guided_term(
    lid_rank: u64,
    term: &SchemeTerm,
    loop_work: usize,
) -> Option<PatternCert> {
    let cap = loop_work.saturating_mul(3).clamp(25_000, 120_000);
    [-4, -5, -3, -2, -1].into_iter().find_map(|mode| {
        solve_pattern_term_with_limits(
            lid_rank,
            term,
            cap,
            mode,
            DEMAND_LEAN_SIZE_LIMIT,
            120_000,
            600_000,
            Generalize::Off,
        )
    })
}

/// Demand-guided exact pattern search on a closed preorder `Node` slice (`lid: 0`), mirroring
/// [`find_pattern_demand_guided`].
pub fn find_pattern_demand_guided_nodes(tree: &[Node], loop_work: usize) -> Option<PatternCert> {
    find_pattern_demand_guided_term(0, &nodes_to_term(tree)?, loop_work)
}

/// Demand-guided exact pattern search for terms already diagnosed as `HeadLoop`/`NfLoop` by
/// `demand_pos`. Uses `cap = (loop_work * 3).max(25_000)` and `max_nodes = 120_000` across
/// exact simplification modes `[-4, -5, -3, -2, -1]` with a Lean-fast unfolded `size_limit`.
pub fn find_pattern_demand_guided(lid_rank: u64, loop_work: usize) -> Option<PatternCert> {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree)?;
    find_pattern_demand_guided_term(lid_rank, &nodes_to_term(&tree)?, loop_work)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn proves_golden_patterns_and_rejects_normals() {
        for (l, c, m, g) in [
            (441, 64, -1, Generalize::Off),
            (100_809_177, 200, -1, Generalize::Off),
            (102_812_409, 400, -2, Generalize::Off),
            (134_304_273, 800, -3, Generalize::Standard),
        ] {
            assert!(solve_pattern(l, c, m, MAX_SIZE, g).is_some());
        }
        for n in [0u64, 1, 2, 13, 17, 21_185, 951_705] {
            assert!(find_pattern(n, true).is_none(), "must not prove LID {n}");
        }
    }
    #[test]
    fn dead_branch_oversized_node_does_not_reject_small_cycle() {
        let (mut a, mut tree) = (Arena::with_limits(-1, 12, MAX_NODES, MAX_RULES), Vec::new());
        lid::decode(441, 0, &mut tree).unwrap();
        let root = a.encode(&nodes_to_term(&tree).unwrap()).unwrap();
        let mut big = root;
        for _ in 0..4 {
            big = a.mk(big, big);
        }
        assert!(
            a.size(big) > a.size_limit
                && a.serialize(441, root, PatternKind::Head, 0, &[0]).is_some()
        );
    }
}
