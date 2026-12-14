//! Head-descent (`H`) and structural-recurrence (`R`) divergence route searcher.
//!
//! Ports the best-first (`BestFirst`), pure head-linear (`HeadLinear`), light-minor-step
//! (`LightLinear`), and full multi-strategy (`FullStrategies`) provers over hash-consed
//! De Bruijn terms loaded directly from `limb_codec::lid::decode`.
//!
//! Every [`RouteCert`] emits canonical unitary-lambda lines directly verifiable by `lean/Routes.lean`:
//! `<H|R> <lid> <k> <r_0 ... r_{k-1}> [p<bits> q<zeros>] <r_k ... r_{m-1}>`.

use crate::cert::DivergenceCert;
use crate::tables::{Table, DEFAULT_TABLE_ORDER};
use crate::trap::ProofKind;
use limb_codec::{lid, Node as CodecNode, APP};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap, HashSet};

type Id = usize;
const MAX_BINDER_RUN: u64 = 4096;
const BEST_FIRST_TABLE_FUEL: u32 = 2000;
const BEST_FIRST_TABLE_MAX_SIZE: usize = 256;
const BEST_FIRST_TABLE_MAX_LAM_DEPTH: usize = 24;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Term {
    Var(usize),
    Lam(Id),
    App(Id, Id),
}

use Term::*;

/// Kind of route divergence witness verified by `lean/Routes.lean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RouteKind {
    /// Head-step descent (`H`): `T ->_head u ->* T A_1 ... A_m`.
    Head,
    /// Structural recurrence (`R`): `T ->+ C[T]` with `T` in a strictly deeper required position.
    Recurrence,
}

/// Search strategy for [`RouteArena::find`] and [`search_route`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RouteMode {
    /// Best-first search prioritizing small reducts; also checks `tables` for `C` certificates.
    BestFirst,
    /// Pure head-step descent across all 4 neutral-branch selection choices.
    HeadLinear,
    /// Light minor contractions interleaved with head steps (6 curated `(freq, mode)` pairs).
    LightLinear,
    /// Exhaustive sweep across 17 frequencies, 12 minor-step modes, and branch choices.
    FullStrategies,
}

/// Lean-verifiable `H` or `R` route divergence certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RouteCert {
    pub lid: u64,
    pub kind: RouteKind,
    pub prefix_paths: Vec<String>,
    pub select_path: String,
    pub left_depth: usize,
    pub cycle_paths: Vec<String>,
}

impl RouteCert {
    /// Number of prefix beta-contractions (`k`) before subterm selection.
    pub fn prefix_len(&self) -> usize {
        self.prefix_paths.len()
    }

    /// Format into the canonical `lean/Routes.lean` wire line:
    /// `<H|R> <lid> <k> <r_0 ... r_{k-1}> [p<bits> q<zeros>] <r_k ... r_{m-1}>`.
    pub fn format_lean(&self) -> String {
        let tag = match self.kind {
            RouteKind::Head => "H",
            RouteKind::Recurrence => "R",
        };
        let mut out = format!("{tag} {} {}", self.lid, self.prefix_paths.len());
        for p in &self.prefix_paths {
            out.push(' ');
            out.push_str(p);
        }
        if self.left_depth > 0 || !self.select_path.is_empty() {
            out.push_str(" p");
            out.push_str(&self.select_path);
            out.push_str(" q");
            for _ in 0..self.left_depth {
                out.push('0');
            }
        }
        for p in &self.cycle_paths {
            out.push(' ');
            out.push_str(p);
        }
        out
    }
}

/// Result produced by route search: either an `H`/`R` route or a `Verify.lean` table certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RouteOutcome {
    Route(RouteCert),
    Table(DivergenceCert),
}

/// Hash-consed De Bruijn term arena supporting route search and dynamic-mark table checks.
#[derive(Default)]
pub struct RouteArena {
    terms: Vec<Term>,
    ids: HashMap<Term, Id>,
    size: Vec<usize>,
    width: Vec<usize>,
    lam_depth: Vec<usize>,
    beta: Vec<bool>,
    memo: Vec<Vec<u32>>,
    big_memo: HashMap<(Id, usize, u32), bool>,
}

impl RouteArena {
    /// Reset all hash-consed terms and mark caches while preserving backing capacity for reuse.
    pub fn clear(&mut self) {
        self.terms.clear();
        self.ids.clear();
        self.size.clear();
        self.width.clear();
        self.lam_depth.clear();
        self.beta.clear();
        self.memo.clear();
        self.big_memo.clear();
    }

    fn make(&mut self, t: Term) -> Id {
        if let Some(&v) = self.ids.get(&t) {
            return v;
        }
        let (size, width, lam_depth, beta) = match t {
            Var(v) => (1, v + 1, 0, false),
            Lam(x) => (
                self.size[x].saturating_add(1),
                self.width[x].saturating_sub(1),
                self.lam_depth[x].saturating_add(1),
                self.beta[x],
            ),
            App(x, y) => (
                self.size[x].saturating_add(self.size[y]).saturating_add(1),
                self.width[x].max(self.width[y]),
                self.lam_depth[x].max(self.lam_depth[y]),
                self.beta[x] || self.beta[y] || matches!(self.terms[x], Lam(_)),
            ),
        };
        let v = self.terms.len();
        self.terms.push(t);
        self.ids.insert(t, v);
        self.size.push(size);
        self.width.push(width);
        self.lam_depth.push(lam_depth);
        self.beta.push(beta);
        self.memo.push(Vec::new());
        v
    }

    /// Load a decoded `limb_codec` preorder `Node` slice into the arena.
    pub fn load_nodes(&mut self, tree: &[CodecNode]) -> Option<Id> {
        let mut frames: Vec<(u64, u64, Option<Id>)> = Vec::new();
        let mut depth = 0u64;
        for (i, node) in tree.iter().enumerate() {
            if node.k > MAX_BINDER_RUN {
                return None;
            }
            depth = depth.checked_add(node.k)?;
            if node.v == APP {
                frames.push((depth, node.k, None));
                continue;
            }
            let idx = usize::try_from(depth.checked_sub(node.v)?.checked_sub(1)?).ok()?;
            let mut cur = self.make(Var(idx));
            let mut binders = node.k;
            loop {
                for _ in 0..binders {
                    cur = self.make(Lam(cur));
                }
                match frames.last_mut() {
                    None => return (i + 1 == tree.len()).then_some(cur),
                    Some((d, k, slot)) => match *slot {
                        None => {
                            *slot = Some(cur);
                            depth = *d;
                            break;
                        }
                        Some(f) => {
                            binders = *k;
                            frames.pop();
                            cur = self.make(App(f, cur));
                        }
                    },
                }
            }
        }
        None
    }

    /// Decode closed rank `lid` directly into the arena.
    pub fn load_lid(&mut self, lid: u64) -> Option<Id> {
        let mut tree = Vec::new();
        lid::decode(lid, 0, &mut tree)?;
        self.load_nodes(&tree)
    }

    fn rewrite(&mut self, t: Id, arg: usize, cut: usize, sub: bool) -> Id {
        if self.width[t] <= cut || (!sub && arg == 0) {
            return t;
        }
        let term = match self.terms[t] {
            Var(i) if sub && i == cut => return self.rewrite(arg, cut, 0, false),
            Var(i) => Var(if sub { i - 1 } else { i + arg }),
            Lam(x) => Lam(self.rewrite(x, arg, cut + 1, sub)),
            App(x, y) => App(
                self.rewrite(x, arg, cut, sub),
                self.rewrite(y, arg, cut, sub),
            ),
        };
        self.make(term)
    }

    fn successors(&mut self, t: Id, p: &mut String, out: &mut Vec<(Id, String)>) {
        if !self.beta[t] {
            return;
        }
        match self.terms[t] {
            Var(_) => unreachable!(),
            Lam(b) => {
                p.push('0');
                let n = out.len();
                self.successors(b, p, out);
                for (u, _) in &mut out[n..] {
                    *u = self.make(Lam(*u));
                }
                p.pop();
            }
            App(x, y) => {
                if let Lam(b) = self.terms[x] {
                    let z = self.rewrite(b, y, 0, true);
                    out.push((z, p.clone()));
                }
                for (bit, sub) in [('0', x), ('1', y)] {
                    p.push(bit);
                    let n = out.len();
                    self.successors(sub, p, out);
                    for (u, _) in &mut out[n..] {
                        *u = self.make(if bit == '0' { App(*u, y) } else { App(x, *u) });
                    }
                    p.pop();
                }
            }
        }
    }

    fn neutral(&self, mut t: Id) -> bool {
        while let App(x, _) = self.terms[t] {
            t = x;
        }
        matches!(self.terms[t], Var(_))
    }

    fn needed(&self, t: Id, u: Id) -> bool {
        if t == u {
            return true;
        }
        if self.size[t] >= self.size[u] {
            return false;
        }
        match self.terms[u] {
            Lam(b) => self.needed(t, b),
            App(x, y) => self.neutral(x) && (self.needed(t, x) || self.needed(t, y)),
            Var(_) => false,
        }
    }

    fn marked(
        &mut self,
        t: Id,
        env: &mut Vec<Option<u32>>,
        m: u32,
        table_idx: usize,
        tab: &Table,
        fuel: &mut u32,
    ) -> bool {
        if *fuel == 0 || m > tab.max_mark {
            return false;
        }
        *fuel -= 1;
        if let Var(i) = self.terms[t] {
            let val = if i < env.len() {
                env[env.len() - 1 - i]
            } else {
                Some(0)
            };
            return val == Some(m);
        }
        let cacheable = self.width[t] == 0 && self.size[t] >= 5;
        if cacheable {
            if m < 16 {
                let hit = 1u32 << m;
                if let Some(&v) = self.memo[t].get(table_idx) {
                    if v & (hit << 16) != 0 {
                        return v & hit != 0;
                    }
                }
            } else if let Some(&ans) = self.big_memo.get(&(t, table_idx, m)) {
                return ans;
            }
        }
        let ok = match self.terms[t] {
            Var(_) => unreachable!(),
            Lam(b) => {
                m != 0
                    && tab.by_fun[m as usize].iter().all(|&(a, r)| {
                        env.push(a);
                        let ans = self.marked(b, env, r, table_idx, tab, fuel);
                        env.pop();
                        ans
                    })
            }
            App(x, y) => {
                let y_term = self.terms[y];
                let y_var = match y_term {
                    Var(v) => Some(if v < env.len() {
                        env[env.len() - 1 - v]
                    } else {
                        Some(0)
                    }),
                    _ => None,
                };
                let (mut failed_f, mut passed_f) = (0u64, 0u64);
                let mut found = false;
                for &(f, a) in &tab.by_res[m as usize] {
                    if *fuel == 0 {
                        break;
                    }
                    if let Some(am) = a {
                        if (matches!(y_term, Lam(_)) && am == 0)
                            || y_var.is_some_and(|val| val != Some(am))
                        {
                            continue;
                        }
                    }
                    let bit = if f < 64 { 1u64 << f } else { 0 };
                    if failed_f & bit != 0 {
                        continue;
                    }
                    let left = if passed_f & bit != 0 {
                        true
                    } else if self.marked(x, env, f, table_idx, tab, fuel) {
                        passed_f |= bit;
                        true
                    } else {
                        if *fuel != 0 {
                            failed_f |= bit;
                        }
                        false
                    };
                    if left {
                        let right = match a {
                            None => true,
                            Some(_) if y_var.is_some() => true,
                            Some(am) => self.marked(y, env, am, table_idx, tab, fuel),
                        };
                        if right {
                            found = true;
                            break;
                        }
                    }
                }
                found
            }
        };
        if cacheable && *fuel != 0 {
            if m < 16 {
                let hit = 1u32 << m;
                let memo = &mut self.memo[t];
                if table_idx >= memo.len() {
                    memo.resize(table_idx + 1, 0);
                }
                memo[table_idx] |= (hit << 16) | if ok { hit } else { 0 };
            } else {
                self.big_memo.insert((t, table_idx, m), ok);
            }
        }
        ok
    }

    fn is_head(&self, mut t: Id, p: &str) -> bool {
        for b in p.bytes().skip(1) {
            let App(f, _) = self.terms[t] else {
                return false;
            };
            if b != b'0' {
                return false;
            }
            t = f;
        }
        matches!(self.terms[t], App(f, _) if matches!(self.terms[f], Lam(_)))
    }

    fn projects(&self, t: Id, mut u: Id) -> bool {
        while t != u {
            let App(f, _) = self.terms[u] else {
                return false;
            };
            u = f;
        }
        true
    }

    fn occurs(&self, t: Id, d: usize) -> usize {
        if self.width[t] <= d {
            return 0;
        }
        match self.terms[t] {
            Var(i) => usize::from(i == d),
            Lam(b) => self.occurs(b, d + 1),
            App(a, b) => self.occurs(a, d) + self.occurs(b, d),
        }
    }

    fn minor(&self, t: Id, p: &mut String, mode: usize, seen: &mut usize, max: usize) -> bool {
        if !self.beta[t] || *seen >= max {
            return false;
        }
        *seen += 1;
        match self.terms[t] {
            Var(_) => false,
            Lam(b) => {
                p.push('0');
                if self.minor(b, p, mode, seen, max) {
                    return true;
                }
                p.pop();
                false
            }
            App(a, b) => {
                for i in [mode % 2, 1 - mode % 2] {
                    p.push(if i == 0 { '0' } else { '1' });
                    if self.minor(if i == 0 { a } else { b }, p, mode, seen, max) {
                        return true;
                    }
                    p.pop();
                }
                if let Lam(x) = self.terms[a] {
                    self.size[x] < max
                        && match mode / 2 {
                            0 => self.occurs(x, 0) <= 1,
                            1 => {
                                self.occurs(x, 0)
                                    .saturating_sub(1)
                                    .saturating_mul(self.size[b])
                                    <= 3
                            }
                            2 => self.size[t] <= 50,
                            3 => self.size[t] <= 100,
                            4 => self.size[t] <= 200,
                            _ => self.size[t] <= 500,
                        }
                } else {
                    false
                }
            }
        }
    }

    fn apply(&mut self, t: Id, p: &[u8]) -> Id {
        match self.terms[t] {
            Var(_) => unreachable!(),
            Lam(b) => {
                let z = self.apply(b, &p[1..]);
                self.make(Lam(z))
            }
            App(a, b) if p.is_empty() => {
                let Lam(w) = self.terms[a] else {
                    unreachable!()
                };
                self.rewrite(w, b, 0, true)
            }
            App(a, b) if p[0] == b'0' => {
                let z = self.apply(a, &p[1..]);
                self.make(App(z, b))
            }
            App(a, b) => {
                let z = self.apply(b, &p[1..]);
                self.make(App(a, z))
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn linear(
        &mut self,
        lid: u64,
        t: Id,
        limit: usize,
        cap: usize,
        choice: usize,
        mode: usize,
        frequency: usize,
    ) -> Option<RouteCert> {
        let mut u = t;
        let mut pre = String::new();
        let mut path: Vec<String> = Vec::new();
        let mut strong: HashMap<Id, (usize, usize)> = HashMap::new();
        let mut weak: Vec<HashMap<Id, usize>> = Vec::new();
        let finish = |kind: RouteKind, paths: &[String], k: usize, depth: usize, sel: &str| {
            let prefix_paths = paths[..k].to_vec();
            let cycle_paths = paths[k..]
                .iter()
                .map(|p| format!("r{}", &p[1 + sel.len() + depth..]))
                .collect();
            Some(RouteCert {
                lid,
                kind,
                prefix_paths,
                select_path: sel.to_owned(),
                left_depth: depth,
                cycle_paths,
            })
        };
        while path.len() < limit && self.size[u] <= cap && self.beta[u] {
            if let Some(&(k, len)) = strong.get(&u) {
                if pre.len() > len {
                    return finish(RouteKind::Recurrence, &path, k, 0, &pre[..len]);
                }
            }
            strong.entry(u).or_insert((path.len(), pre.len()));
            if let Lam(b) = self.terms[u] {
                u = b;
                pre.push('0');
                weak.clear();
                continue;
            }
            if self.neutral(u) {
                let App(a, b) = self.terms[u] else {
                    return None;
                };
                if self.beta[a]
                    && (!self.beta[b]
                        || match choice {
                            0 => true,
                            1 => false,
                            2 => self.size[a] < self.size[b],
                            _ => self.size[a] >= self.size[b],
                        })
                {
                    u = a;
                    pre.push('0');
                } else {
                    u = b;
                    pre.push('1');
                }
                weak.clear();
                continue;
            }
            if !path.len().is_multiple_of(frequency) {
                let mut p = String::new();
                if self.minor(u, &mut p, mode, &mut 0, 500) && !self.is_head(u, &format!("r{p}")) {
                    let dep = p.bytes().take_while(|&b| b == b'0').count();
                    weak.truncate(dep + 1);
                    path.push(format!("r{pre}{p}"));
                    u = self.apply(u, p.as_bytes());
                    continue;
                }
            }
            let mut f = u;
            let mut args = Vec::new();
            while let App(x, y) = self.terms[f] {
                let d = args.len();
                for j in 0..=d.min(weak.len().saturating_sub(1)) {
                    if let Some(&k) = weak.get(j).and_then(|m| m.get(&f)) {
                        return finish(RouteKind::Head, &path, k, j, &pre);
                    }
                }
                if d >= weak.len() {
                    weak.push(HashMap::new());
                }
                weak[d].insert(f, path.len());
                if let Lam(b) = self.terms[x] {
                    weak.truncate(d + 1);
                    path.push(format!("r{}{}", pre, "0".repeat(d)));
                    u = self.rewrite(b, y, 0, true);
                    while let Some(a) = args.pop() {
                        u = self.make(App(u, a));
                    }
                    break;
                }
                args.push(y);
                f = x;
            }
        }
        None
    }

    fn strategies(&mut self, lid: u64, t: Id, limit: usize, cap: usize) -> Option<RouteCert> {
        for freq in [1, 3, 5, 11, 101, 2, 4, 6, 7, 8, 9, 13, 16, 24, 32, 55, 1000] {
            for mode in 0..if freq == 1 { 1 } else { 12 } {
                for choice in 0..if freq == 1 { 4 } else { 2 } {
                    if let Some(cert) = self.linear(lid, t, limit, cap, choice, mode, freq) {
                        return Some(cert);
                    }
                }
            }
        }
        None
    }

    fn search(
        &mut self,
        lid: u64,
        t: Id,
        tables: &[Table],
        limit: usize,
        cap: usize,
    ) -> Option<RouteOutcome> {
        let mut seen = HashSet::from([t]);
        let mut queue = BinaryHeap::from([Reverse((self.size[t], 0usize, 0usize, t))]);
        let mut routes = vec![(0usize, String::new(), t)];
        let mut env = Vec::new();
        for _ in 0..limit {
            let Reverse((_, d, i, u)) = queue.pop()?;
            if !self.beta[u] {
                return None;
            }
            let mut k = i;
            let mut paths = Vec::new();
            while k > 0 {
                paths.push(routes[k].1.clone());
                k = routes[k].0;
                let prev = routes[k].2;
                let kind = if self.needed(prev, u) && prev != u {
                    RouteKind::Recurrence
                } else if self.projects(prev, u) && self.is_head(prev, paths.last().unwrap()) {
                    RouteKind::Head
                } else {
                    continue;
                };
                let cycle_len = paths.len();
                while k > 0 {
                    paths.push(routes[k].1.clone());
                    k = routes[k].0;
                }
                paths.reverse();
                let split = paths.len() - cycle_len;
                let cycle_paths = paths.split_off(split);
                return Some(RouteOutcome::Route(RouteCert {
                    lid,
                    kind,
                    prefix_paths: paths,
                    select_path: String::new(),
                    left_depth: 0,
                    cycle_paths,
                }));
            }
            if i > 0
                && !tables.is_empty()
                && self.size[u] <= BEST_FIRST_TABLE_MAX_SIZE
                && self.lam_depth[u] <= BEST_FIRST_TABLE_MAX_LAM_DEPTH
            {
                if tables.len() == DEFAULT_TABLE_ORDER.len() {
                    for &j in DEFAULT_TABLE_ORDER {
                        env.clear();
                        let mut fuel = BEST_FIRST_TABLE_FUEL;
                        if self.marked(u, &mut env, 1, j, &tables[j], &mut fuel) {
                            paths.reverse();
                            return Some(RouteOutcome::Table(DivergenceCert {
                                lid,
                                rounds: 0,
                                kind: ProofKind::Table(j),
                                paths,
                            }));
                        }
                    }
                } else {
                    for (j, tab) in tables.iter().enumerate() {
                        env.clear();
                        let mut fuel = BEST_FIRST_TABLE_FUEL;
                        if self.marked(u, &mut env, 1, j, tab, &mut fuel) {
                            paths.reverse();
                            return Some(RouteOutcome::Table(DivergenceCert {
                                lid,
                                rounds: 0,
                                kind: ProofKind::Table(j),
                                paths,
                            }));
                        }
                    }
                }
            }
            let mut out = Vec::new();
            self.successors(u, &mut "r".to_owned(), &mut out);
            for (v, p) in out {
                if self.size[v] > cap {
                    continue;
                }
                let pos = routes.len();
                if !seen.insert(v) {
                    let mut cycle_back = vec![p];
                    let mut k = i;
                    loop {
                        if routes[k].2 == v && self.is_head(v, cycle_back.last().unwrap()) {
                            let cycle_len = cycle_back.len();
                            while k > 0 {
                                cycle_back.push(routes[k].1.clone());
                                k = routes[k].0;
                            }
                            cycle_back.reverse();
                            let split = cycle_back.len() - cycle_len;
                            let cycle_paths = cycle_back.split_off(split);
                            return Some(RouteOutcome::Route(RouteCert {
                                lid,
                                kind: RouteKind::Head,
                                prefix_paths: cycle_back,
                                select_path: String::new(),
                                left_depth: 0,
                                cycle_paths,
                            }));
                        }
                        if k == 0 {
                            break;
                        }
                        cycle_back.push(routes[k].1.clone());
                        k = routes[k].0;
                    }
                    continue;
                }
                routes.push((i, p, v));
                queue.push(Reverse((self.size[v], d + 1, pos, v)));
            }
        }
        None
    }

    /// Run `mode` on a previously loaded term `root` belonging to `lid`.
    pub fn find(
        &mut self,
        lid: u64,
        root: Id,
        mode: RouteMode,
        limit: usize,
        cap: usize,
        tables: &[Table],
    ) -> Option<RouteOutcome> {
        match mode {
            RouteMode::BestFirst => self.search(lid, root, tables, limit, cap),
            RouteMode::HeadLinear => {
                for choice in 0..4 {
                    if let Some(cert) = self.linear(lid, root, limit, cap, choice, 0, 1) {
                        return Some(RouteOutcome::Route(cert));
                    }
                }
                None
            }
            RouteMode::LightLinear => {
                for (freq, m) in [(3, 0), (3, 1), (5, 2), (11, 4), (5, 5), (101, 6)] {
                    for choice in 0..2 {
                        if let Some(cert) = self.linear(lid, root, limit, cap, choice, m, freq) {
                            return Some(RouteOutcome::Route(cert));
                        }
                    }
                }
                None
            }
            RouteMode::FullStrategies => self
                .strategies(lid, root, limit, cap)
                .map(RouteOutcome::Route),
        }
    }
    /// Run a sequence of `(RouteMode, limit, cap)` strategies on a previously loaded term `root`
    /// reusing this single [`RouteArena`] (sharing hash-consed terms and closed-subterm mark caches).
    pub fn find_chain(
        &mut self,
        lid: u64,
        root: Id,
        steps: &[(RouteMode, usize, usize)],
        tables: &[Table],
    ) -> Option<RouteOutcome> {
        for &(mode, limit, cap) in steps {
            if let Some(out) = self.find(lid, root, mode, limit, cap, tables) {
                return Some(out);
            }
        }
        None
    }
}

/// Search for a Lean-verifiable `H`/`R` route (or `C` table witness in [`RouteMode::BestFirst`])
/// for closed rank `lid`.
pub fn search_route(
    lid: u64,
    mode: RouteMode,
    limit: usize,
    cap: usize,
    tables: &[Table],
) -> Option<RouteOutcome> {
    let mut arena = RouteArena::default();
    let root = arena.load_lid(lid)?;
    arena.find(lid, root, mode, limit, cap, tables)
}

/// Run a chain of `(RouteMode, limit, cap)` strategies for closed rank `lid` using a single
/// shared [`RouteArena`], avoiding repeated LID decoding and arena allocations.
pub fn find_fast_chain(
    lid: u64,
    steps: &[(RouteMode, usize, usize)],
    tables: &[Table],
) -> Option<RouteOutcome> {
    let mut arena = RouteArena::default();
    let root = arena.load_lid(lid)?;
    arena.find_chain(lid, root, steps, tables)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_head_and_recurrence_routes_and_rejects_normals() {
        // 441 = Omega -> H 441 0 r
        let omega = search_route(441, RouteMode::BestFirst, 32, 64, &[]).unwrap();
        let RouteOutcome::Route(cert) = omega else {
            panic!("expected RouteCert for 441");
        };
        assert_eq!(cert.kind, RouteKind::Head);
        assert_eq!(cert.format_lean(), "H 441 0 r");

        // 7349841 is the canonical recurrence witness from Recurrencia.lean
        let rec = search_route(7_349_841, RouteMode::BestFirst, 128, 128, &[]).unwrap();
        let RouteOutcome::Route(cert) = rec else {
            panic!("expected RouteCert for 7349841");
        };
        assert_eq!(cert.kind, RouteKind::Recurrence);
        assert!(cert.format_lean().starts_with("R 7349841 "));

        // Linear modes also prove 441, 7349841, and the 135-binder run LIDs 397160083 & 400134825
        assert!(search_route(441, RouteMode::HeadLinear, 64, 128, &[]).is_some());
        assert!(search_route(7_349_841, RouteMode::HeadLinear, 64, 128, &[]).is_some());
        for lid in [397_160_083, 400_134_825] {
            let outcome = search_route(lid, RouteMode::HeadLinear, 64, 1024, &[]).unwrap();
            assert!(matches!(outcome, RouteOutcome::Route(c) if c.kind == RouteKind::Head));
        }

        // Normalizing terms must NEVER produce a route certificate
        for n in [0, 1, 2, 13, 17, 21185, 951_705] {
            for mode in [
                RouteMode::BestFirst,
                RouteMode::HeadLinear,
                RouteMode::LightLinear,
            ] {
                assert!(
                    search_route(n, mode, 64, 128, &[]).is_none(),
                    "soundness violation on normalizing LID {n} under {mode:?}"
                );
            }
        }
    }
}
