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
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
pub(crate) struct FxHash(u64);
impl Hasher for FxHash {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517cc1b727220a95);
        }
    }
}
pub(crate) type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHash>>;

#[inline]
fn enc_lit(x: i32) -> u32 {
    ((x.unsigned_abs() - 2) << 1) | u32::from(x < 0)
}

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

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Nk {
    Var(u8),
    Lam(u16),
    App(u16, u16),
}

struct Arena {
    nodes: Vec<Nk>,
    free: Vec<u64>,
    intern: FxMap<Nk, u16>,
}

impl Arena {
    fn from_scheme(t: &SchemeTerm) -> Option<(Self, u16)> {
        let mut a = Self {
            nodes: Vec::new(),
            free: Vec::new(),
            intern: FxMap::default(),
        };
        let r = a.build(t)?;
        Some((a, r))
    }

    fn build(&mut self, t: &SchemeTerm) -> Option<u16> {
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
        if let Some(&id) = self.intern.get(&kind) {
            return Some(id);
        }
        (self.nodes.len() < MAX_TERM_NODES).then(|| {
            let id = self.nodes.len() as u16;
            self.nodes.push(kind);
            self.free.push(mask);
            self.intern.insert(kind, id);
            id
        })
    }
}

fn expand_rows(extra: &[(u32, Vec<u32>, u32)]) -> Vec<(u32, Vec<u32>, u32)> {
    let max_m = extra
        .iter()
        .flat_map(|(f, a, b)| [*f, *b].into_iter().chain(a.iter().copied()))
        .max()
        .unwrap_or(1)
        .max(1);
    let mut rows = vec![(1, vec![0], 1), (0, vec![], 0)];
    rows.extend((1..=max_m).map(|b| (0, vec![1], b)));
    rows.extend_from_slice(extra);
    rows
}

type InterTabs<'a> = (&'a [Vec<(u16, u8)>], &'a [Vec<(u8, u16)>]);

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
        tabs: InterTabs<'_>,
        memo: &mut HashMap<(u16, Vec<u16>, u8), bool>,
    ) -> bool {
        if let Nk::Var(i) = a.nodes[tid as usize] {
            return (env.get(i as usize).copied().unwrap_or(0) & (1u16 << m)) != 0;
        }
        let mask = a.free[tid as usize];
        let ke: Vec<u16> = (0..(64 - mask.leading_zeros()) as usize)
            .map(|i| env.get(i).copied().unwrap_or(0) * u16::from(((mask >> i) & 1) != 0))
            .collect();
        if let Some(&v) = memo.get(&(tid, ke.clone(), m)) {
            return v;
        }
        let ok = match a.nodes[tid as usize] {
            Nk::Var(_) => unreachable!(),
            Nk::Lam(body) => {
                m != 0
                    && tabs.0[m as usize].iter().all(|&(am, b)| {
                        let mut ne = Vec::with_capacity(ke.len() + 1);
                        ne.push(am);
                        ne.extend_from_slice(&ke);
                        go(a, body, &ne, b, tabs, memo)
                    })
            }
            Nk::App(f, x) => tabs.1[m as usize].iter().any(|&(fm, mut am)| {
                if !go(a, f, &ke, fm, tabs, memo) {
                    return false;
                }
                while am != 0 {
                    if !go(a, x, &ke, am.trailing_zeros() as u8, tabs, memo) {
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
    go(a, root, &[], 1, (&bf, &br), &mut HashMap::new())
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
    cnf_lits: Vec<u32>,
    cnf_off: Vec<u32>,
    max_clauses: usize,
    conj_c: FxMap<(i32, i32), i32>,
    apply_c: FxMap<([i32; MAX_MARKS], [i32; MAX_MARKS]), [i32; MAX_MARKS]>,
    eval_c: FxMap<(u16, [u8; 16]), [i32; MAX_MARKS]>,
    eval_big: FxMap<(u16, Vec<u8>), [i32; MAX_MARKS]>,
    ch_buf: [Vec<i32>; MAX_MARKS],
    overflow: bool,
}

impl<'a> Cnf<'a> {
    fn new(arena: &'a Arena, spec: TierSpec, max_clauses: usize) -> Self {
        let (marks, inputs, pairs, style, with_zero, out_zero, _) = spec;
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
            cnf_lits: Vec::with_capacity(4096),
            cnf_off: vec![0],
            max_clauses,
            conj_c: FxMap::default(),
            apply_c: FxMap::default(),
            eval_c: FxMap::default(),
            eval_big: FxMap::default(),
            ch_buf: Default::default(),
            overflow: false,
        }
    }

    #[inline]
    fn sh(&self, f: usize, ai: usize, b: usize) -> i32 {
        2 + (((f - self.f0) * self.args.len() + ai) * (self.marks - self.b0) + (b - self.b0)) as i32
    }

    #[inline]
    fn fresh(&mut self) -> i32 {
        self.nvars += 1;
        self.nvars - 1
    }

    #[inline]
    fn push(&mut self, cl: &[i32]) {
        if self.cnf_off.len() > self.max_clauses {
            self.overflow = true;
        } else {
            self.cnf_lits.extend(cl.iter().map(|&x| enc_lit(x)));
            self.cnf_off.push(self.cnf_lits.len() as u32);
        }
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
        self.push(&[-z, x]);
        self.push(&[-z, y]);
        self.conj_c.insert(key, z);
        z
    }

    fn disj(&mut self, opts: &mut Vec<i32>) -> i32 {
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
        if self.cnf_off.len() > self.max_clauses {
            self.overflow = true;
        } else {
            self.cnf_lits.push(enc_lit(-z));
            self.cnf_lits.extend(opts.iter().map(|&x| enc_lit(x)));
            self.cnf_off.push(self.cnf_lits.len() as u32);
        }
        z
    }

    fn apply(&mut self, l: [i32; MAX_MARKS], r: [i32; MAX_MARKS]) -> [i32; MAX_MARKS] {
        if self.overflow {
            return [0; MAX_MARKS];
        }
        if let Some(&res) = self.apply_c.get(&(l, r)) {
            return res;
        }
        let mut ch = std::mem::take(&mut self.ch_buf);
        for c in ch.iter_mut().take(self.marks) {
            c.clear();
        }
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
            if lf == 0 || self.overflow {
                continue;
            }
            for ai in 0..self.args.len() {
                if self.overflow {
                    break;
                }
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
        if !self.overflow {
            for (b, slot) in ch.iter_mut().enumerate().take(self.marks) {
                out[b] = self.disj(slot);
            }
        }
        self.ch_buf = ch;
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
        let len = (64 - mask.leading_zeros()) as usize;
        let (mut small, mut big) = ([UNUSED_ARG; 16], Vec::new());
        let short: &[u8] = if len <= 16 {
            for (i, s) in small.iter_mut().enumerate().take(len) {
                if ((mask >> i) & 1) != 0 {
                    *s = env[i];
                }
            }
            if let Some(&res) = self.eval_c.get(&(tid, small)) {
                return res;
            }
            &small[..len]
        } else {
            big.extend((0..len).map(|i| {
                if ((mask >> i) & 1) != 0 {
                    env[i]
                } else {
                    UNUSED_ARG
                }
            }));
            if let Some(&res) = self.eval_big.get(&(tid, big.clone())) {
                return res;
            }
            &big
        };
        let first = if self.style == Style::Absorb {
            0
        } else {
            SINGLE_ZERO
        };
        let res = match self.arena.nodes[tid as usize] {
            Nk::Var(_) => unreachable!(),
            Nk::App(f, x) => {
                let (l, r) = (self.derive(f, short), self.derive(x, short));
                self.apply(l, r)
            }
            Nk::Lam(body) => {
                let (mut z, mut ne_arr, mut ne_vec) = ([0i32; MAX_MARKS], [0u8; 17], Vec::new());
                let ne: &mut [u8] = if len < 16 {
                    ne_arr[0] = first;
                    ne_arr[1..=len].copy_from_slice(short);
                    &mut ne_arr[..=len]
                } else {
                    ne_vec.reserve(len + 1);
                    ne_vec.push(first);
                    ne_vec.extend_from_slice(short);
                    &mut ne_vec
                };
                let m1 = if self.style == Style::Bottom {
                    0
                } else {
                    self.derive(body, ne)[1]
                };
                z[1] = if self.style == Style::Free && m1 != 0 {
                    let v = self.fresh();
                    if m1 != 1 {
                        self.push(&[-v, m1]);
                    }
                    v
                } else {
                    m1
                };
                z.iter_mut()
                    .take(self.marks)
                    .skip(2)
                    .for_each(|zi| *zi = self.fresh());
                for ai in 0..self.args.len() {
                    if self.overflow {
                        break;
                    }
                    ne[0] = ai as u8;
                    let val = self.derive(body, ne);
                    for (b, &y) in val.iter().enumerate().take(self.marks).skip(self.b0) {
                        if y == 1 || self.overflow {
                            continue;
                        }
                        for (f, &zf) in z.iter().enumerate().take(self.marks).skip(self.f0) {
                            if zf != 0 {
                                let c = [-zf, -self.sh(f, ai, b), y];
                                self.push(&c[..if y == 0 { 2 } else { 3 }]);
                            }
                        }
                    }
                }
                z
            }
        };
        if len <= 16 {
            self.eval_c.insert((tid, small), res);
        } else {
            self.eval_big.insert((tid, big), res);
        }
        res
    }
}

fn solve_cfg(
    arena: &Arena,
    root: u16,
    spec: TierSpec,
    budget: usize,
    max_clauses: usize,
    rem_confls: &mut usize,
) -> Option<Vec<(u32, Vec<u32>, u32)>> {
    let cap = budget.min(*rem_confls);
    if cap == 0 {
        return None;
    }
    let (marks, _, _, style, _, _, spine) = spec;
    let mut b = Cnf::new(arena, spec, max_clauses);
    let scnt = (b.nvars - 2) as usize;
    let (mut cur, mut env) = (root, Vec::new());
    let (mut spine_sel, mut spine_has_tail) = ([0i32; MAX_MARKS], false);
    let goals: Vec<i32> = if spine {
        // Decompose outer λ^k. ((λx. body) arg) tail... reserving mark 2 for `arg` (tablas100 espina).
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
        benv.push(b.args.iter().position(|xs| xs.as_slice() == [2])? as u8);
        benv.extend_from_slice(&env);
        if tail.is_empty() {
            vec![g1, b.derive(body, &benv)[1]]
        } else {
            spine_has_tail = true;
            for (r, &br) in b.derive(body, &benv).iter().enumerate().take(marks) {
                if br != 0 {
                    let s = b.fresh();
                    spine_sel[r] = s;
                    if br != 1 {
                        b.push(&[-s, br]);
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
        *rem_confls = rem_confls.saturating_sub((b.cnf_off.len() / 2_000).max(1));
        return None;
    }
    for g in goals.into_iter().filter(|&g| g != 1) {
        b.push(&[g]);
    }
    let (mut sat, mut extra) = (Sat::new((b.nvars - 2) as usize, scnt), Vec::new());
    b.cnf_off
        .windows(2)
        .for_each(|w| sat.add_slice(&b.cnf_lits[w[0] as usize..w[1] as usize]));
    let model = if *rem_confls == usize::MAX {
        sat.solve(cap)?
    } else {
        let (m, used) = sat.solve_counted(cap);
        *rem_confls = rem_confls.saturating_sub(used + (b.cnf_off.len() / 2_000).max(1));
        m?
    };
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
    if spine && spine_has_tail {
        for (r, &s) in spine_sel.iter().enumerate().take(marks) {
            if s >= 2 && model[(s - 2) as usize] {
                extra.push((marks as u32, vec![2], r as u32));
            }
        }
    } else if spine {
        extra.push((marks as u32, vec![2], 1));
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

struct PreState(Arena, u16, Vec<String>);

fn collect_redexes(t: &SchemeTerm, path: &mut String, out: &mut Vec<String>, limit: usize) {
    if out.len() >= limit {
        return;
    }
    let go = |c: char, sub: &SchemeTerm, p: &mut String, o: &mut Vec<String>| {
        p.push(c);
        collect_redexes(sub, p, o, limit);
        p.pop();
    };
    match t {
        SchemeTerm::Var(_) => {}
        SchemeTerm::Lam(b) => go('0', b, path, out),
        SchemeTerm::App(f, a) => {
            if matches!(f.as_ref(), SchemeTerm::Lam(_)) {
                out.push(path.clone());
            }
            go('0', f, path, out);
            go('1', a, path, out);
        }
    }
}

fn collect_pre(root: &SchemeTerm, max_pre: usize, max_states: usize) -> Vec<PreState> {
    let Some((arena, root_id)) = Arena::from_scheme(root) else {
        return Vec::new();
    };
    let (mut out, max_depth) = (vec![PreState(arena, root_id, Vec::new())], max_pre.min(3));
    if max_depth == 0 || max_states <= 1 {
        return out;
    }
    let mut visited = HashSet::from([root.clone()]);
    let mut queue = VecDeque::from([(root.clone(), Vec::<String>::new())]);
    let (mut pbuf, mut rpaths) = (String::with_capacity(32), Vec::with_capacity(MAX_REDEXES));
    while let Some((cur, pre)) = queue.pop_front() {
        if pre.len() >= max_depth || out.len() >= max_states {
            continue;
        }
        rpaths.clear();
        pbuf.replace_range(.., "r");
        collect_redexes(&cur, &mut pbuf, &mut rpaths, MAX_REDEXES);
        for p in &rpaths {
            if out.len() >= max_states {
                break;
            }
            let Some(next) = contract(&cur, p).filter(|n| n.fits_budget(MAX_TERM_NODES)) else {
                continue;
            };
            let Some((a, rid)) = visited
                .insert(next.clone())
                .then(|| Arena::from_scheme(&next))
                .flatten()
            else {
                continue;
            };
            let mut npre = pre.clone();
            npre.push(p.clone());
            out.push(PreState(a, rid, npre.clone()));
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
    // Ordinary Trap.Safe (marks 4..8, budget = 600, max_clauses = 90_000)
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
    (6, 4, P23_24, Style::Absorb, false, false, false),
    (6, 4, P23_24, Style::Aux, true, true, true),
    (6, 4, P23_24_34, Style::Aux, true, false, false),
    (6, 4, P12_23_24, Style::Free, false, true, false),
    (6, 5, P23_24_25_34, Style::Aux, false, false, true),
    (7, 4, P23_24, Style::Aux, false, false, false),
    (7, 5, P23_24, Style::Absorb, true, true, true),
    (7, 4, P23_24_34, Style::Aux, true, true, true),
    (7, 5, P23_24_25_34, Style::Aux, true, true, false),
    (7, 5, P23_24_25_34, Style::Absorb, false, false, false),
    (7, 3, P23, Style::Bottom, false, false, false),
];

const TIER2: &[TierSpec] = &[
    // Deep Tier 2: 4 states × 2_000 conflicts, max_clauses = 250_000, marks = 7..9
    (7, 6, P0, Style::Free, true, true, false),
    (7, 6, P0, Style::Aux, true, true, true),
    (7, 4, P23_24_34, Style::Aux, true, true, false),
    (7, 4, P12_23_24, Style::Free, true, true, true),
    (8, 7, P0, Style::Aux, true, true, true),
    (8, 6, P0, Style::Aux, true, false, false),
    (8, 7, P0, Style::Free, true, true, false),
    (8, 5, P0, Style::Absorb, false, true, false),
    (8, 5, P23_24, Style::Absorb, true, true, true),
    (8, 5, P23_24, Style::Aux, true, true, true),
    (8, 5, P23_24, Style::Absorb, false, false, false),
    (8, 5, P23_24_25_34, Style::Aux, false, true, false),
    (9, 8, P0, Style::Aux, false, false, true),
    (9, 6, P0, Style::Aux, false, true, false),
    (9, 5, P23_24, Style::Aux, false, false, true),
];

const TIER3: &[TierSpec] = &[
    // Deep Tier 3: 2 states × 6_000 conflicts, max_clauses = 120_000, marks = 9..10
    (9, 8, P0, Style::Aux, true, true, true),
    (9, 6, P0, Style::Free, false, true, false),
    (9, 5, P23_24_34, Style::Aux, true, true, false),
    (9, 5, P23_24_25_34, Style::Aux, false, true, true),
    (10, 9, P0, Style::Aux, false, false, true),
    (10, 7, P0, Style::Aux, false, true, false),
    (10, 5, P23_24, Style::Aux, false, false, true),
];

fn finish_cert(lid: u64, paths: &[String], extra: Vec<(u32, Vec<u32>, u32)>) -> Option<SynthCert> {
    let paths = paths.to_vec();
    if extra.iter().all(|(_, a, _)| a.len() <= 1) {
        let flat: Vec<_> = extra
            .into_iter()
            .map(|(f, a, b)| (f, a.first().map_or(-1, |&x| x as i32), b))
            .collect();
        Some(SynthCert::Safe {
            lid,
            paths,
            table: expand_table(&flat)?,
        })
    } else {
        Some(SynthCert::Inter(InterCert {
            lid,
            paths,
            rows: expand_rows(&extra),
        }))
    }
}

fn run_tier(
    lid: u64,
    states: &[PreState],
    order: &[usize],
    specs: &[TierSpec],
    (budget, max_clauses, cap_large, mut rem): (usize, usize, Option<usize>, usize),
) -> Option<SynthCert> {
    for &spec in specs {
        let lim = match cap_large {
            Some(cap) if spec.0 > 6 || !spec.2.is_empty() => order.len().min(cap),
            _ => order.len(),
        };
        let mc = if spec.2.is_empty() {
            max_clauses
        } else {
            max_clauses.min(240_000)
        };
        for &idx in &order[..lim] {
            if rem == 0 {
                return None;
            }
            let st = &states[idx];
            if let Some(ex) = solve_cfg(&st.0, st.1, spec, budget, mc, &mut rem) {
                return finish_cert(lid, &st.2, ex);
            }
        }
    }
    None
}

fn synth_term(lid: u64, root: &SchemeTerm, max_pre: usize, deep: bool) -> Option<SynthCert> {
    let states = collect_pre(root, max_pre, if deep { 12 } else { 6 });
    if states.is_empty() {
        return None;
    }
    let bfs: Vec<usize> = (0..states.len()).collect();
    let t1 = (600, 90_000, Some(8), if deep { 8_000 } else { 4_000 });
    for half in [&TIER1[..14], &TIER1[14..]] {
        if let Some(c) = run_tier(lid, &states, &bfs, half, t1) {
            return Some(c);
        }
    }
    if !deep {
        return None;
    }
    let mut by_size = bfs;
    by_size.sort_by_key(|&i| (states[i].0.nodes.len(), states[i].2.len(), i));
    let (t2, t3) = (
        &by_size[..by_size.len().min(4)],
        &by_size[..by_size.len().min(2)],
    );
    for half in [&TIER2[..8], &TIER2[8..]] {
        if let Some(c) = run_tier(lid, &states, t2, half, (2_000, 1_000_000, None, 20_000)) {
            return Some(c);
        }
    }
    run_tier(lid, &states, t3, TIER3, (6_000, 120_000, None, 5_000))
}

/// Fast Tier-1 synthesis (`<= 6` BFS states) on `&[Node]` (`lid: 0`).
pub fn synth_safe_nodes(tree: &[Node], max_pre: usize) -> Option<SynthCert> {
    synth_term(0, &nodes_to_term(tree)?, max_pre, false)
}
/// Fast Tier-1 synthesis (`<= 6` BFS states) for closed natural rank `lid`.
pub fn synth_safe(lid_rank: u64, max_pre: usize) -> Option<SynthCert> {
    synth_term(lid_rank, &decode_term(lid_rank)?, max_pre, false)
}
/// Deep 3-tier synthesis (`<= 12` BFS states, marks up to 10) on `&[Node]` (`lid: 0`).
pub fn synth_safe_nodes_deep(tree: &[Node], max_pre: usize) -> Option<SynthCert> {
    synth_term(0, &nodes_to_term(tree)?, max_pre, true)
}
/// Deep 3-tier synthesis (`<= 12` BFS states, marks up to 10) for closed natural rank `lid`.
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
                synth_safe(n, 2).is_none() && synth_safe_deep(n, 2).is_none(),
                "proved {n}"
            );
        }
    }

    #[test]
    fn spine_handles_non_empty_tail_soundly() {
        let (arena, root) = Arena::from_scheme(&decode_term(883).unwrap()).unwrap();
        let (spec, mut rem) = ((5, 4, P0, Style::Aux, true, true, true), usize::MAX);
        let extra = solve_cfg(&arena, root, spec, 600, 90_000, &mut rem).expect("Ω I");
        assert!(check_inter(&arena, root, &expand_rows(&extra)));
    }
}
