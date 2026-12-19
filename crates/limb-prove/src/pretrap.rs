//! Pure-Rust finite semantic preorder trap (`PreTrap`, wire tag `BPT`) synthesizer and verifier.
//!
//! Zero-intermediate-variable `(Lam-Beta)` CNF encoding directly on `crate::cdcl::Sat`
//! (zero floats, zero external deps, `wasm32-unknown-unknown` clean, deterministic), gated by an
//! independent `u8`-bitmask `eval_set_u8` verifier mirroring `lean/Theory/PreTrap.lean` bit-for-bit.

use crate::cdcl::Sat;
use crate::synth_safe::FxMap;
use limb_codec::{blc, lid, Node, APP};

const MAX_ARENA_NODES: usize = 512;
const MAX_FREE_VARS: u32 = 40;
const MAX_M: usize = 6;

/// Verified `PreTrap` non-termination certificate checkable by `Limb.Theory.PreTrap`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreTrapCert {
    pub k: usize,
    pub paths: Vec<String>,
    pub m: u8,
    pub edges: Vec<(u8, u8)>,
    pub table: Vec<u8>,
}

impl PreTrapCert {
    /// Format into `BPT <bits> <k> <paths|-> <m> <edges|-> <flat_table_digits>`.
    pub fn format_blc(&self, bits: &str) -> String {
        let paths = if self.paths.is_empty() {
            "-".to_owned()
        } else {
            self.paths.join(",")
        };
        let edges = if self.edges.is_empty() {
            "-".to_owned()
        } else {
            self.edges
                .iter()
                .map(|&(a, b)| format!("{a}:{b}"))
                .collect::<Vec<_>>()
                .join(",")
        };
        let digits: String = self.table.iter().map(|&d| (b'0' + d) as char).collect();
        format!("BPT {bits} {} {paths} {} {edges} {digits}", self.k, self.m)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Nk {
    Var(u8),
    Lam(u16),
    App(u16, u16),
}

struct Arena {
    nodes: Vec<Nk>,
    free: Vec<u64>,
    lam_i: Vec<bool>,
    intern: FxMap<Nk, u16>,
}

impl Arena {
    fn from_nodes(tree: &[Node]) -> Option<(Self, u16)> {
        if tree.is_empty() {
            return None;
        }
        let mut a = Self {
            nodes: Vec::new(),
            free: Vec::new(),
            lam_i: Vec::new(),
            intern: FxMap::default(),
        };
        let root = a.build(tree, 0, 0)?;
        Some((a, root))
    }

    fn intern_node(&mut self, kind: Nk, mask: u64, li: bool) -> Option<u16> {
        if let Some(&id) = self.intern.get(&kind) {
            return Some(id);
        }
        if self.nodes.len() >= MAX_ARENA_NODES {
            return None;
        }
        let id = self.nodes.len() as u16;
        self.nodes.push(kind);
        self.free.push(mask);
        self.lam_i.push(li);
        self.intern.insert(kind, id);
        Some(id)
    }

    fn build(&mut self, tree: &[Node], idx: usize, depth: u64) -> Option<u16> {
        let n = *tree.get(idx)?;
        let d_in = depth.checked_add(n.k)?;
        let mut cur = if n.v == APP {
            let (f, a) = (
                self.build(tree, idx + 1, d_in)?,
                self.build(tree, n.right, d_in)?,
            );
            self.intern_node(
                Nk::App(f, a),
                self.free[f as usize] | self.free[a as usize],
                self.lam_i[f as usize] && self.lam_i[a as usize],
            )?
        } else {
            let v = u8::try_from(d_in.checked_sub(n.v)?.checked_sub(1)?)
                .ok()
                .filter(|&x| x < 64)?;
            self.intern_node(Nk::Var(v), 1u64 << v, true)?
        };
        for _ in 0..n.k {
            let (bm, bli) = (self.free[cur as usize], self.lam_i[cur as usize]);
            cur = self.intern_node(Nk::Lam(cur), bm >> 1, ((bm & 1) != 0) && bli)?;
        }
        Some(cur)
    }
}

/// Read De Bruijn index `i` from a reverse-ordered binder stack (`env.last()` is index 0).
#[inline]
fn env_get(env: &[u8], i: usize) -> u8 {
    env.len().checked_sub(1 + i).map_or(0, |idx| env[idx])
}

#[inline]
fn pack_env(mask: u64, env: &[u8]) -> Option<u128> {
    if mask.count_ones() > MAX_FREE_VARS {
        return None;
    }
    let (mut key, mut rem, mut shift) = (0u128, mask, 0u32);
    while rem != 0 {
        let i = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        key |= u128::from(env_get(env, i)) << shift;
        shift += 3;
    }
    Some(key)
}

// ============================================================================
// Independent u8-Bitmask Verifier (mirrors `PreTrap.lean` bit-for-bit)
// ============================================================================

struct EvalCtx<'a> {
    arena: &'a Arena,
    m: usize,
    erasing: bool,
    t: [[usize; MAX_M + 1]; MAX_M + 1],
    down: [u8; MAX_M + 1],
    app_mask: [[u8; MAX_M + 1]; MAX_M + 1],
    memo: FxMap<(u16, u128), u8>,
}

impl EvalCtx<'_> {
    fn eval(&mut self, tid: u16, env: &mut Vec<u8>) -> Option<u8> {
        let key = (tid, pack_env(self.arena.free[tid as usize], env)?);
        if let Some(&v) = self.memo.get(&key) {
            return Some(v);
        }
        let out = match self.arena.nodes[tid as usize] {
            Nk::Var(i) => self.down[env_get(env, i as usize) as usize],
            Nk::App(f, u) => {
                let (mut fm, su, mut acc) = (self.eval(f, env)?, self.eval(u, env)?, 0u8);
                while fm != 0 {
                    let a = fm.trailing_zeros() as usize;
                    fm &= fm - 1;
                    let mut um = su;
                    while um != 0 {
                        let b = um.trailing_zeros() as usize;
                        um &= um - 1;
                        acc |= self.app_mask[a][b];
                    }
                }
                acc
            }
            Nk::Lam(body) => {
                let d_lim = if self.erasing { self.m + 1 } else { self.m };
                let mut bmasks = [0u8; MAX_M + 1];
                for (d, slot) in bmasks.iter_mut().enumerate().take(d_lim) {
                    env.push(d as u8);
                    let res = self.eval(body, env);
                    env.pop();
                    *slot = res?;
                }
                let mut acc = 0u8;
                for f in 0..=self.m {
                    let ok = if !self.erasing && f == self.m {
                        (bmasks[0] & (1u8 << self.m)) != 0
                    } else {
                        (0..d_lim).all(|d| (bmasks[d] & (1u8 << self.t[f][d])) != 0)
                    };
                    if ok {
                        acc |= self.down[f];
                    }
                }
                acc
            }
        };
        self.memo.insert(key, out);
        Some(out)
    }
}

fn verify_model_u8(
    arena: &Arena,
    root: u16,
    m: usize,
    edges: &[(u8, u8)],
    table: &[u8],
    erasing: bool,
) -> bool {
    let n = m + 1;
    if m == 0 || m > MAX_M || table.len() != n * n || (!erasing && !arena.lam_i[root as usize]) {
        return false;
    }
    let mut leq = [[false; MAX_M + 1]; MAX_M + 1];
    for (a, row) in leq.iter_mut().enumerate().take(n) {
        for (b, cell) in row.iter_mut().enumerate().take(n) {
            *cell = a == 0 || b == m || a == b;
        }
    }
    for &(a, b) in edges {
        if (a as usize) <= m && (b as usize) <= m {
            leq[a as usize][b as usize] = true;
        }
    }
    let valid_leq = (0..n).all(|a| {
        leq[a][a]
            && leq[0][a]
            && leq[a][m]
            && (a == m || !leq[m][a])
            && (0..n).all(|b| !leq[a][b] || (0..n).all(|c| !leq[b][c] || leq[a][c]))
    });
    if !valid_leq {
        return false;
    }

    let mut t = [[0usize; MAX_M + 1]; MAX_M + 1];
    for (a, row) in t.iter_mut().enumerate().take(n) {
        for (b, cell) in row.iter_mut().enumerate().take(n) {
            let v = table[a * n + b] as usize;
            if v > m {
                return false;
            }
            *cell = v;
        }
    }
    if (0..n).any(|b| t[m][b] != m || (b < m && t[0][b] != 0) || (!erasing && t[b][m] != m)) {
        return false;
    }
    let mono = (0..n).all(|a1| {
        (0..n).all(|a2| {
            !leq[a1][a2]
                || (0..n).all(|b1| (0..n).all(|b2| !leq[b1][b2] || leq[t[a1][b1]][t[a2][b2]]))
        })
    });
    if !mono {
        return false;
    }

    let mut down = [0u8; MAX_M + 1];
    for (v, slot) in down.iter_mut().enumerate().take(n) {
        for (u, row) in leq.iter().enumerate().take(n) {
            if row[v] {
                *slot |= 1u8 << u;
            }
        }
    }
    let mut app_mask = [[0u8; MAX_M + 1]; MAX_M + 1];
    for a in 0..n {
        for b in 0..n {
            app_mask[a][b] = down[t[a][b]];
        }
    }
    let mut ctx = EvalCtx {
        arena,
        m,
        erasing,
        t,
        down,
        app_mask,
        memo: FxMap::default(),
    };
    ctx.eval(root, &mut Vec::new())
        .is_some_and(|mk| (mk & (1u8 << m)) != 0)
}

/// Independently verify a [`PreTrapCert`] (`k == 0`, empty `paths`) on a `Node` tape.
pub fn verify_pretrap_nodes(tree: &[Node], cert: &PreTrapCert) -> bool {
    if cert.k != 0 || !cert.paths.is_empty() {
        return false;
    }
    let Some((arena, root)) = Arena::from_nodes(tree) else {
        return false;
    };
    let m = cert.m as usize;
    verify_model_u8(&arena, root, m, &cert.edges, &cert.table, false)
        || verify_model_u8(&arena, root, m, &cert.edges, &cert.table, true)
}

// ============================================================================
// Constant-Folding CNF Builder & Zero-Intermediate `(Lam-Beta)` Encoder
// ============================================================================

#[derive(Clone, Copy, PartialEq, Eq)]
enum Lit {
    False,
    True,
    Var(u32),
}

impl Lit {
    #[inline]
    fn not(self) -> Self {
        match self {
            Self::False => Self::True,
            Self::True => Self::False,
            Self::Var(l) => Self::Var(l ^ 1),
        }
    }
    #[inline]
    fn eval(self, model: &[bool]) -> bool {
        match self {
            Self::False => false,
            Self::True => true,
            Self::Var(l) => model[(l >> 1) as usize] ^ ((l & 1) != 0),
        }
    }
}

type Oh = [Lit; MAX_M + 1];

fn const_oh(c: usize) -> Oh {
    let mut v = [Lit::False; MAX_M + 1];
    v[c] = Lit::True;
    v
}

#[inline]
fn const_idx(oh: &Oh, n: usize) -> Option<usize> {
    (0..n).find(|&i| oh[i] == Lit::True)
}

struct Encoder {
    m: usize,
    general: bool,
    n_vars: usize,
    cl_lits: Vec<u32>,
    cl_off: Vec<usize>,
    unsat: bool,
    leq: [[Lit; MAX_M + 1]; MAX_M + 1],
    tab: [[Oh; MAX_M + 1]; MAX_M + 1],
}

impl Encoder {
    fn new(m: usize, general: bool) -> Self {
        let mut e = Self {
            m,
            general,
            n_vars: 0,
            cl_lits: Vec::with_capacity(8192),
            cl_off: vec![0],
            unsat: false,
            leq: [[Lit::False; MAX_M + 1]; MAX_M + 1],
            tab: [[const_oh(0); MAX_M + 1]; MAX_M + 1],
        };
        let n = m + 1;
        for a in 0..n {
            for b in 0..n {
                e.leq[a][b] = if a == 0 || b == m || a == b {
                    Lit::True
                } else if !general || a == m || b == 0 {
                    Lit::False
                } else {
                    e.fresh_lit()
                };
            }
        }
        if general {
            for a in 1..m {
                for b in 1..m {
                    for c in 1..m {
                        if a != b && b != c && a != c {
                            let (ab, bc, ac) = (e.leq[a][b], e.leq[b][c], e.leq[a][c]);
                            e.add_clause(&[ab.not(), bc.not(), ac]);
                        }
                    }
                }
            }
        }
        for a in 0..n {
            for b in 0..n {
                e.tab[a][b] = if a == m || b == m {
                    const_oh(m)
                } else if a == 0 {
                    const_oh(0)
                } else {
                    e.fresh_oh()
                };
            }
        }
        if !general {
            for a in 1..m {
                for b in 1..m {
                    let (t0, tb) = (e.tab[a][0], e.tab[a][b]);
                    for c in 1..m {
                        e.add_clause(&[t0[c].not(), tb[c], tb[m]]);
                    }
                    e.add_clause(&[t0[m].not(), tb[m]]);
                }
            }
        } else {
            for a1 in 1..m {
                for a2 in (1..m).filter(|&x| x != a1) {
                    let cond = e.leq[a1][a2];
                    for b in 0..m {
                        let (x, y) = (e.tab[a1][b], e.tab[a2][b]);
                        e.add_imp_leq(cond, &x, &y);
                    }
                }
            }
            for a in 1..m {
                for b1 in 0..m {
                    for b2 in (1..m).filter(|&x| x != b1) {
                        let (cond, x, y) = (e.leq[b1][b2], e.tab[a][b1], e.tab[a][b2]);
                        e.add_imp_leq(cond, &x, &y);
                    }
                }
            }
        }
        e
    }

    #[inline]
    fn fresh_lit(&mut self) -> Lit {
        let v = self.n_vars as u32;
        self.n_vars += 1;
        Lit::Var(v << 1)
    }

    fn add_clause(&mut self, lits: &[Lit]) {
        if self.unsat {
            return;
        }
        let start = self.cl_lits.len();
        for &l in lits {
            match l {
                Lit::True => {
                    self.cl_lits.truncate(start);
                    return;
                }
                Lit::False => {}
                Lit::Var(raw) => self.cl_lits.push(raw),
            }
        }
        if self.cl_lits.len() == start {
            self.unsat = true;
            return;
        }
        self.cl_off.push(self.cl_lits.len());
    }

    fn enforce_oh(&mut self, oh: &Oh) {
        let n = self.m + 1;
        self.add_clause(&oh[..n]);
        for i in 0..n {
            for j in (i + 1)..n {
                self.add_clause(&[oh[i].not(), oh[j].not()]);
            }
        }
    }

    fn fresh_oh(&mut self) -> Oh {
        let mut oh = [Lit::False; MAX_M + 1];
        for slot in oh.iter_mut().take(self.m + 1) {
            *slot = self.fresh_lit();
        }
        self.enforce_oh(&oh);
        oh
    }

    fn add_imp_leq(&mut self, cond: Lit, x: &Oh, y: &Oh) {
        if cond == Lit::False {
            return;
        }
        for a in 1..=self.m {
            if x[a] == Lit::False {
                continue;
            }
            for b in 0..self.m {
                let le = self.leq[a][b];
                if y[b] != Lit::False && le != Lit::True {
                    self.add_clause(&[cond.not(), x[a].not(), y[b].not(), le]);
                }
            }
        }
    }

    fn enc_app(&mut self, x: &Oh, y: &Oh) -> Oh {
        let (m, n) = (self.m, self.m + 1);
        let (xc, yc) = (const_idx(x, n), const_idx(y, n));
        if let (Some(a), Some(b)) = (xc, yc) {
            return self.tab[a][b];
        }
        if xc == Some(m) || yc == Some(m) {
            return const_oh(m);
        }
        if xc == Some(0) {
            if y[m] == Lit::False {
                return const_oh(0);
            }
            let mut out = [Lit::False; MAX_M + 1];
            (out[0], out[m]) = (y[m].not(), y[m]);
            return out;
        }
        let z = self.fresh_oh();
        if let Some(k) = xc.or(yc) {
            let (var, left) = if xc.is_some() { (y, true) } else { (x, false) };
            for i in 0..n {
                if var[i] != Lit::False {
                    let row = if left { self.tab[k][i] } else { self.tab[i][k] };
                    for c in 0..n {
                        if row[c] != Lit::False {
                            self.add_clause(&[var[i].not(), row[c].not(), z[c]]);
                        }
                    }
                }
            }
            return z;
        }
        self.add_clause(&[x[m].not(), z[m]]);
        self.add_clause(&[y[m].not(), z[m]]);
        self.add_clause(&[x[0].not(), y[m], z[0]]);
        for a in 1..m {
            if x[a] == Lit::False {
                continue;
            }
            for b in 0..m {
                if y[b] == Lit::False {
                    continue;
                }
                let tab = self.tab[a][b];
                for c in 0..n {
                    if tab[c] != Lit::False {
                        self.add_clause(&[x[a].not(), y[b].not(), tab[c].not(), z[c]]);
                    }
                }
            }
        }
        z
    }

    /// Zero-intermediate-var `(Lam-Beta)` + `(Lam-Exact-Top)` encoding.
    fn enc_lam(&mut self, bvals: &[Oh]) -> Oh {
        let m = self.m;
        if bvals[0][m] == Lit::True {
            return const_oh(m);
        }
        let mut lv = [Lit::False; MAX_M + 1];
        for slot in lv.iter_mut().take(m) {
            *slot = self.fresh_lit();
        }
        lv[m] = bvals[0][m];
        self.enforce_oh(&lv);
        for f in 1..m {
            for (d, bv) in bvals.iter().enumerate().take(m) {
                let tfd = self.tab[f][d];
                self.add_clause(&[lv[f].not(), tfd[m].not(), bv[m]]);
                for c in 1..m {
                    if !self.general {
                        self.add_clause(&[lv[f].not(), tfd[c].not(), bv[c], bv[m]]);
                    } else if tfd[c] != Lit::False {
                        for b in 0..m {
                            let le = self.leq[c][b];
                            if bv[b] != Lit::False && le != Lit::True {
                                self.add_clause(&[lv[f].not(), tfd[c].not(), bv[b].not(), le]);
                            }
                        }
                    }
                }
            }
        }
        lv
    }

    fn ev(
        &mut self,
        arena: &Arena,
        tid: u16,
        env: &mut Vec<u8>,
        memo: &mut FxMap<(u16, u128), Oh>,
        cap: usize,
    ) -> Option<Oh> {
        let key = (tid, pack_env(arena.free[tid as usize], env)?);
        if let Some(&v) = memo.get(&key) {
            return Some(v);
        }
        if memo.len() >= cap {
            return None;
        }
        let val = match arena.nodes[tid as usize] {
            Nk::Var(i) => const_oh(env_get(env, i as usize) as usize),
            Nk::App(f, a) => {
                let (vf, va) = (
                    self.ev(arena, f, env, memo, cap)?,
                    self.ev(arena, a, env, memo, cap)?,
                );
                self.enc_app(&vf, &va)
            }
            Nk::Lam(body) => {
                let mut bvals = [const_oh(0); MAX_M + 1];
                for (d, slot) in bvals.iter_mut().enumerate().take(self.m) {
                    env.push(d as u8);
                    let res = self.ev(arena, body, env, memo, cap);
                    env.pop();
                    *slot = res?;
                }
                self.enc_lam(&bvals[..self.m])
            }
        };
        memo.insert(key, val);
        Some(val)
    }

    fn solve(&self, budget: usize) -> Option<PreTrapCert> {
        if self.unsat {
            return None;
        }
        let mut sat = Sat::new(self.n_vars, self.n_vars);
        for w in self.cl_off.windows(2) {
            sat.add_slice(&self.cl_lits[w[0]..w[1]]);
        }
        let model = sat.solve(budget)?;
        let n = self.m + 1;
        let mut edges = Vec::new();
        if self.general {
            for (a, row) in self.leq.iter().enumerate().take(self.m).skip(1) {
                for (b, lit) in row.iter().enumerate().take(self.m).skip(1) {
                    if a != b && lit.eval(&model) {
                        edges.push((a as u8, b as u8));
                    }
                }
            }
        }
        let mut table = Vec::with_capacity(n * n);
        for a in 0..n {
            for b in 0..n {
                let v = (0..n)
                    .find(|&c| self.tab[a][b][c].eval(&model))
                    .unwrap_or(self.m);
                table.push(v as u8);
            }
        }
        Some(PreTrapCert {
            k: 0,
            paths: Vec::new(),
            m: self.m as u8,
            edges,
            table,
        })
    }
}

fn try_stage(
    arena: &Arena,
    root: u16,
    m: usize,
    general: bool,
    budget: usize,
    cap: usize,
) -> Option<PreTrapCert> {
    let mut enc = Encoder::new(m, general);
    let root_oh = enc.ev(arena, root, &mut Vec::new(), &mut FxMap::default(), cap)?;
    enc.add_clause(&[root_oh[m]]);
    let cert = enc.solve(budget)?;
    verify_model_u8(arena, root, m, &cert.edges, &cert.table, false).then_some(cert)
}

/// Search for a verified `PreTrap` (`BPT`) divergence certificate on a `Node` tape.
///
/// - Fast/default (`deep == false`): `flat m=3` (2,000 confls) -> `flat m=4` (15,000 confls), `max_states = 1_000`.
/// - Deep (`deep == true`): adds `flat m=5` (30,000 confls, `max_states = 1_500`) -> `general m=5` (30,000 confls, `max_states = 800`).
pub fn find_pretrap_nodes(tree: &[Node], deep: bool) -> Option<PreTrapCert> {
    let (arena, root) = Arena::from_nodes(tree)?;
    if !arena.lam_i[root as usize] {
        return None;
    }
    let fast: &[(usize, bool, usize, usize)] =
        &[(3, false, 2_000, 1_000), (4, false, 15_000, 1_000)];
    let deep_st: &[(usize, bool, usize, usize)] =
        &[(5, false, 30_000, 1_500), (5, true, 30_000, 800)];
    fast.iter()
        .chain(if deep { deep_st } else { &[] })
        .find_map(|&(m, gen, budget, cap)| try_stage(&arena, root, m, gen, budget, cap))
}

/// Search for a verified `PreTrap` (`BPT`) certificate directly from a BLC bitstring.
pub fn find_pretrap_blc(bits: &str, deep: bool) -> Option<PreTrapCert> {
    find_pretrap_nodes(&blc::parse_blc(bits)?, deep)
}

/// Search for a verified `PreTrap` (`BPT`) certificate directly from a `nuevo-lambda` LID.
pub fn find_pretrap_lid(id: u64, deep: bool) -> Option<PreTrapCert> {
    let mut nodes = Vec::new();
    lid::decode(id, 0, &mut nodes)?;
    find_pretrap_nodes(&nodes, deep)
}
