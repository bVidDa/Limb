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

const HOLE: i32 = -10_000;
const NO_CHILD: i32 = i32::MIN;
const MAX_SIZE: u64 = 1_000_000_000_000;
const LEAN_SIZE_LIMIT: u64 = 200_000;
const MAX_NODES: usize = 30_000;
const MAX_RULES: usize = 200_000;
const MAX_GEN_CACHE: usize = 110_000;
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
enum Rw {
    Lift,
    Sub(i32),
    Expose,
}

#[derive(Default)]
struct Arena {
    nodes: Vec<(i32, i32)>,
    node_map: HashMap<(i32, i32), i32>,
    meta: Vec<(usize, bool, u64, u16)>, // (free, neu, size, height)
    aborted: bool,
    rules: Vec<(u8, usize, usize)>,
    rule_map: HashMap<(u8, usize, usize), usize>,
    rw_c: HashMap<(i32, usize, Rw), i32>,
    occ_c: HashMap<(i32, usize), u8>,
    ident_c: HashMap<i32, usize>,
    cap_c: HashMap<(i32, usize), (i32, usize)>,
    trim_c: HashMap<(i32, u8), (i32, usize)>,
    simp_c: HashMap<i32, (i32, usize)>,
    wh: HashMap<i32, (i32, usize)>,
    proj_c: HashMap<(i32, usize), Option<(i32, usize)>>,
    meet_c: HashMap<(i32, i32), i32>,
    forget_c: HashMap<(i32, i32), Option<usize>>,
    sig_c: HashMap<(i32, u8), u64>,
    prior: HashMap<(bool, u64), Vec<(usize, i32)>>,
    simple: Option<i32>,
    mode: u32,
    depth: usize,
    strategy: u32,
    size_limit: u64,
}

impl Arena {
    fn new(raw_mode: i32, size_limit: u64) -> Self {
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
    fn neu(&self, t: i32) -> bool {
        t == 0 || (t > 0 && self.meta[t as usize].1)
    }
    fn size(&self, t: i32) -> u64 {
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

    fn mk(&mut self, a: i32, b: i32) -> i32 {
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
        self.aborted |= m.3 > MAX_DEPTH || self.nodes.len() >= MAX_NODES;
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

    fn rw(&mut self, t: i32, d: usize, k: Rw) -> i32 {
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

    fn add(&mut self, op: u8, i: usize, j: usize) -> usize {
        if let Some(&id) = self.rule_map.get(&(op, i, j)) {
            return id;
        }
        let id = self.rules.len();
        self.rules.push((op, i, j));
        self.rule_map.insert((op, i, j), id);
        id
    }
    fn seq(&mut self, i: usize, j: usize) -> usize {
        self.add(4, i, j)
    }
    fn add_id(&mut self, op: u8, x: i32) -> usize {
        let id = self.ident(x);
        self.add(op, id, 0)
    }

    fn ident(&mut self, x: i32) -> usize {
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

    fn contract(&mut self, x: i32) -> Option<i32> {
        let &(f, a) = (x > 0).then(|| &self.nodes[x as usize])?;
        let &(body, NO_CHILD) = (f > 0 && a != NO_CHILD).then(|| &self.nodes[f as usize])? else {
            return None;
        };
        Some(self.rw(body, 0, Rw::Sub(a)))
    }

    fn project(&mut self, x: i32, r: usize, rec: u16) -> Option<(i32, usize)> {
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

    fn meet(&mut self, x: i32, y: i32) -> i32 {
        if x == y {
            return x;
        }
        if self.neu(x) && self.neu(y) && (x == 0 || y == 0) {
            return 0;
        }
        if x <= 0 || y <= 0 {
            return HOLE;
        }
        if let Some(&v) = self.meet_c.get(&(x, y)) {
            return v;
        }
        let ((a, b), (c, d)) = (self.nodes[x as usize], self.nodes[y as usize]);
        let v = match (b == NO_CHILD, d == NO_CHILD) {
            (true, true) => {
                let m = self.meet(a, c);
                self.mk(m, NO_CHILD)
            }
            (false, false) => {
                let (m1, m2) = (self.meet(a, c), self.meet(b, d));
                self.mk(m1, m2)
            }
            _ => HOLE,
        };
        self.meet_c.insert((x, y), v);
        v
    }

    fn forget(&mut self, x: i32, y: i32) -> Option<usize> {
        if let Some(&v) = self.forget_c.get(&(x, y)) {
            return v;
        }
        let res = match (x, y) {
            (x, y) if x == y => Some(self.ident(x)),
            (_, HOLE) => Some(self.add_id(8, x)),
            (_, 0) if self.neu(x) => Some(self.add_id(6, x)),
            (x, y) if x > 0 && y > 0 => {
                let ((a, b), (c, d)) = (self.nodes[x as usize], self.nodes[y as usize]);
                let u = self.forget(a, c)?;
                match (b == NO_CHILD, d == NO_CHILD) {
                    (true, true) => Some(self.add(2, u, 0)),
                    (false, false) => {
                        let v = self.forget(b, d)?;
                        Some(self.add(3, u, v))
                    }
                    _ => None,
                }
            }
            _ => None,
        };
        self.forget_c.insert((x, y), res);
        res
    }

    fn sig(&mut self, x: i32, d: u8) -> u64 {
        if x <= 0 || d == 0 {
            return u64::from(x > 0);
        }
        if let Some(&h) = self.sig_c.get(&(x, d)) {
            return h;
        }
        let (a, b) = self.nodes[x as usize];
        let (ha, hb) = (
            self.sig(a, d - 1),
            if b == NO_CHILD {
                u64::MAX
            } else {
                self.sig(b, d - 1)
            },
        );
        let h = ha.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(17)
            ^ hb.wrapping_mul(0xBF58_476D_1CE4_E5B9);
        self.sig_c.insert((x, d), h);
        h
    }

    fn tryloop(
        &mut self,
        lid: u64,
        wh: bool,
        x: i32,
        y: i32,
        path: &[usize],
        h: usize,
    ) -> Option<PatternCert> {
        let ops = &path[h..];
        let prog = if wh {
            ops.contains(&0)
        } else {
            ops.iter().any(|&i| matches!(i, 1..=3))
        };
        let mut t = prog.then(|| self.meet(x, y))?;
        for _ in 0..6 {
            let (mut z, mut instr) = ((t > 0).then_some(t)?, Vec::with_capacity(ops.len()));
            for &j in ops {
                if j >= 5 {
                    let (nz, ri) = self.project(z, j - 5, 0)?;
                    z = nz;
                    instr.push(5 + ri);
                    continue;
                }
                let &(a, b) = (z > 0).then(|| &self.nodes[z as usize])?;
                z = match j {
                    0 => self.contract(z)?,
                    1 if b == NO_CHILD => self.rw(a, 0, Rw::Expose),
                    4 if b != NO_CHILD => a,
                    2 if b != NO_CHILD && self.neu(a) => a,
                    3 if b != NO_CHILD && self.neu(a) => b,
                    _ => return None,
                };
                instr.push(j);
            }
            let s = self.meet(t, z);
            if s == t {
                let (fx, fz) = (self.forget(x, t)?, self.forget(z, t)?);
                let mut full = path[..h].to_vec();
                full.push(fx + 5);
                let start = full.len();
                full.extend(instr);
                full.push(fz + 5);
                let kind = if wh {
                    PatternKind::Head
                } else {
                    PatternKind::Recurrence
                };
                return self.serialize(lid, kind, start, &full);
            }
            t = s;
        }
        None
    }

    #[allow(clippy::too_many_arguments)]
    fn explore_gen(
        &mut self,
        lid: u64,
        wh: bool,
        x: i32,
        path: &[usize],
        gen: Generalize,
        active: &HashMap<(bool, i32), usize>,
        done: &HashSet<i32>,
    ) -> Option<PatternCert> {
        let (depth, win, dist) = match gen {
            Generalize::Standard => (3, 4, 100),
            Generalize::Wide => (1, 12, 256),
            Generalize::Off => return None,
        };
        if x <= 0 || self.proj_c.len() + self.meet_c.len() > MAX_GEN_CACHE {
            return None;
        }
        let key = (wh, self.sig(x, depth));
        let cands: Vec<_> = self
            .prior
            .get(&key)
            .map(|v| v[v.len().saturating_sub(win)..].to_vec())
            .unwrap_or_default();
        for &(h, y) in cands.iter().rev() {
            let live = active.contains_key(&(wh, y))
                && !if wh {
                    self.wh.contains_key(&y)
                } else {
                    done.contains(&y)
                };
            if h < path.len() && path.len() - h <= dist && live {
                if let Some(c) = self.tryloop(lid, wh, y, x, path, h) {
                    return Some(c);
                }
            }
        }
        self.prior.entry(key).or_default().push((path.len(), x));
        None
    }

    fn emit_rule(
        &self,
        root: usize,
        ids: &mut HashMap<usize, usize>,
        out: &mut Vec<(u8, usize, usize)>,
    ) -> usize {
        let mut stack = vec![(root, false)];
        while let Some((i, exp)) = stack.pop() {
            if ids.contains_key(&i) {
                continue;
            }
            let (op, a, b) = self.rules[i];
            if exp {
                let na = if matches!(op, 2..=6 | 8) { ids[&a] } else { a };
                let nb = if matches!(op, 3 | 4) { ids[&b] } else { b };
                ids.insert(i, out.len());
                out.push((op, na, nb));
            } else {
                stack.push((i, true));
                if matches!(op, 3 | 4) && !ids.contains_key(&b) {
                    stack.push((b, false));
                }
                if matches!(op, 2..=6 | 8) && !ids.contains_key(&a) {
                    stack.push((a, false));
                }
            }
        }
        ids[&root]
    }

    fn serialize(
        &self,
        lid: u64,
        kind: PatternKind,
        start: usize,
        path: &[usize],
    ) -> Option<PatternCert> {
        if self.aborted || self.meta.iter().map(|m| m.2).max().unwrap_or(1) > self.size_limit {
            return None;
        }
        let cyc = &path[start..];
        let prog = if kind == PatternKind::Head {
            cyc.contains(&0)
        } else {
            cyc.iter().any(|&k| matches!(k, 1..=3))
        };
        if !prog {
            return None;
        }
        let cut = path[..start].iter().position(|&k| k == 4).unwrap_or(start);
        let (mut ids, mut rules) = (HashMap::new(), Vec::new());
        let mut enc = |xs: &[usize]| -> Vec<usize> {
            xs.iter()
                .map(|&k| {
                    if k < 5 {
                        k
                    } else {
                        self.emit_rule(k - 5, &mut ids, &mut rules) + 5
                    }
                })
                .collect()
        };
        Some(PatternCert {
            lid,
            kind,
            before: enc(&path[..cut]),
            stem: enc(&path[cut..start]),
            cycle: enc(cyc),
            rules,
        })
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
    let mut a = Arena::new(mode, size_limit);
    let root = a.encode(term)?;
    let (mut todo, mut done, mut active, mut steps) = (
        vec![Task::Nf(root, Vec::new())],
        HashSet::new(),
        HashMap::new(),
        0,
    );
    while let Some(task) = todo.pop() {
        if a.aborted || steps >= cap || a.nodes.len() >= MAX_NODES || a.rules.len() >= MAX_RULES {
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
                    .and_then(|&s| a.serialize(lid_rank, PatternKind::Head, s, &path))
                    .or_else(|| a.explore_gen(lid_rank, true, x, &path, gen, &active, &done))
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
                    .and_then(|&s| a.serialize(lid_rank, PatternKind::Recurrence, s, &path))
                    .or_else(|| a.explore_gen(lid_rank, false, x, &path, gen, &active, &done))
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_golden_patterns_and_rejects_normals() {
        assert!(solve_pattern(441, 64, -1, MAX_SIZE, Generalize::Off).is_some());
        assert!(solve_pattern(100_809_177, 200, -1, MAX_SIZE, Generalize::Off).is_some());
        assert!(solve_pattern(102_812_409, 400, -2, MAX_SIZE, Generalize::Off).is_some());
        assert!(solve_pattern(134_304_273, 800, -3, MAX_SIZE, Generalize::Standard).is_some());
        for n in [0u64, 1, 2, 13, 17, 21_185, 951_705] {
            assert!(find_pattern(n, true).is_none(), "must not prove LID {n}");
        }
    }
}
