//! Pure-Rust finite semantic preorder trap (`PreTrap`, wire tag `BPT`) synthesizer and verifier.
//!
//! Zero-intermediate-variable `(Lam-Beta)` CNF encoding directly on `crate::cdcl::Sat`
//! (zero floats, zero external deps, `wasm32-unknown-unknown` clean, deterministic), supporting
//! `m <= 9`, `erasing` (`λK`) models, topological partial-order restriction, lossless `S_{m-1}`
//! value-precedence symmetry breaking, and independent-occurrence evaluation with `!has_lam`
//! memoization — gated by an independent `u16`-bitmask verifier mirroring `lean/Theory/PreTrap.lean`.

mod enc;

use crate::synth_safe::FxMap;
use enc::{encode_and_solve, encode_and_solve_status, EncConfig};
use limb_codec::{blc, lid, Node, APP};

const MAX_ARENA_NODES: usize = 2048;
const MAX_FREE_VARS: u32 = 32;
pub(super) const MAX_M: usize = 9;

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
pub(super) enum Nk {
    Var(u8),
    Lam(u16),
    App(u16, u16),
}

pub(super) struct Arena {
    pub(super) nodes: Vec<Nk>,
    pub(super) free: Vec<u64>,
    pub(super) lam_i: Vec<bool>,
    pub(super) has_lam: Vec<bool>,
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
            has_lam: Vec::new(),
            intern: FxMap::default(),
        };
        let root = a.build(tree, 0, 0)?;
        Some((a, root))
    }

    fn intern_node(&mut self, kind: Nk, mask: u64, li: bool, hl: bool) -> Option<u16> {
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
        self.has_lam.push(hl);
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
                self.has_lam[f as usize] || self.has_lam[a as usize],
            )?
        } else {
            let v = u8::try_from(d_in.checked_sub(n.v)?.checked_sub(1)?)
                .ok()
                .filter(|&x| x < 64)?;
            self.intern_node(Nk::Var(v), 1u64 << v, true, false)?
        };
        for _ in 0..n.k {
            let (bm, bli) = (self.free[cur as usize], self.lam_i[cur as usize]);
            cur = self.intern_node(Nk::Lam(cur), bm >> 1, ((bm & 1) != 0) && bli, true)?;
        }
        Some(cur)
    }
}

/// Read De Bruijn index `i` from a reverse-ordered binder stack (`env.last()` is index 0).
#[inline]
pub(super) fn env_get(env: &[u8], i: usize) -> u8 {
    env.len().checked_sub(1 + i).map_or(0, |idx| env[idx])
}

#[inline]
pub(super) fn pack_env(mask: u64, env: &[u8]) -> Option<u128> {
    if mask.count_ones() > MAX_FREE_VARS {
        return None;
    }
    let (mut key, mut rem, mut shift) = (0u128, mask, 0u32);
    while rem != 0 {
        let i = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        key |= u128::from(env_get(env, i)) << shift;
        shift += 4;
    }
    Some(key)
}

// ============================================================================
// Independent u16-Bitmask Verifier (mirrors `PreTrap.lean` bit-for-bit)
// ============================================================================

struct EvalCtx<'a> {
    arena: &'a Arena,
    m: usize,
    erasing: bool,
    t: [[usize; MAX_M + 1]; MAX_M + 1],
    down: [u16; MAX_M + 1],
    app_mask: [[u16; MAX_M + 1]; MAX_M + 1],
    memo: FxMap<(u16, u128), u16>,
}

impl EvalCtx<'_> {
    fn eval(&mut self, tid: u16, env: &mut Vec<u8>) -> Option<u16> {
        let key = (tid, pack_env(self.arena.free[tid as usize], env)?);
        if let Some(&v) = self.memo.get(&key) {
            return Some(v);
        }
        let out = match self.arena.nodes[tid as usize] {
            Nk::Var(i) => self.down[env_get(env, i as usize) as usize],
            Nk::App(f, u) => {
                let (mut fm, su, mut acc) = (self.eval(f, env)?, self.eval(u, env)?, 0u16);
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
                let mut bmasks = [0u16; MAX_M + 1];
                for (d, slot) in bmasks.iter_mut().enumerate().take(d_lim) {
                    env.push(d as u8);
                    let res = self.eval(body, env);
                    env.pop();
                    *slot = res?;
                }
                let mut acc = 0u16;
                for f in 0..=self.m {
                    let ok = if !self.erasing && f == self.m {
                        (bmasks[0] & (1u16 << self.m)) != 0
                    } else {
                        (0..d_lim).all(|d| (bmasks[d] & (1u16 << self.t[f][d])) != 0)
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

fn verify_model_u16(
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

    let mut down = [0u16; MAX_M + 1];
    for (v, slot) in down.iter_mut().enumerate().take(n) {
        for (u, row) in leq.iter().enumerate().take(n) {
            if row[v] {
                *slot |= 1u16 << u;
            }
        }
    }
    let mut app_mask = [[0u16; MAX_M + 1]; MAX_M + 1];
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
        .is_some_and(|mk| (mk & (1u16 << m)) != 0)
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
    verify_model_u16(&arena, root, m, &cert.edges, &cert.table, false)
        || verify_model_u16(&arena, root, m, &cert.edges, &cert.table, true)
}

fn try_cfg(arena: &Arena, root: u16, cfg: EncConfig) -> Option<PreTrapCert> {
    let cert = encode_and_solve(arena, root, cfg)?;
    verify_model_u16(arena, root, cfg.m, &cert.edges, &cert.table, cfg.erasing).then_some(cert)
}

const FAST_LI: &[EncConfig] = &[
    EncConfig::flat(2, false, true, 1_000, 20_000),
    EncConfig::flat(3, false, true, 2_000, 20_000),
    EncConfig::flat(4, false, true, 15_000, 20_000),
    EncConfig::flat(5, false, true, 15_000, 20_000),
];

const FAST_LK: &[EncConfig] = &[
    EncConfig::flat(2, true, true, 1_000, 20_000),
    EncConfig::flat(3, true, true, 2_000, 20_000),
    EncConfig::flat(4, true, true, 8_000, 20_000),
];

const DEEP_LI: &[EncConfig] = &[
    EncConfig::flat(5, false, false, 3_000, 8_000),
    EncConfig::po(5, false, true, 8_000, 25_000),
    EncConfig::flat(6, false, true, 15_000, 25_000),
    EncConfig::flat(7, false, true, 65_000, 28_000),
    EncConfig::po(7, false, true, 45_000, 20_000),
    EncConfig::flat(8, false, true, 25_000, 22_000),
];

const DEEP_LK: &[EncConfig] = &[
    EncConfig::flat(5, true, false, 15_000, 20_000),
    EncConfig::flat(6, true, false, 20_000, 20_000),
    EncConfig::flat(7, true, false, 50_000, 22_000),
    EncConfig::flat(8, true, false, 20_000, 22_000),
    EncConfig::flat(9, true, false, 200_000, 19_500),
];

fn try_deep_slice(arena: &Arena, root: u16, deep_st: &[EncConfig]) -> Option<PreTrapCert> {
    let mut lk_m5_timeout = false;
    let mut lk_m6_timeout = false;
    for &cfg in deep_st {
        if cfg.erasing && cfg.m >= 7 && lk_m5_timeout {
            continue;
        }
        if cfg.erasing && cfg.m >= 8 && lk_m6_timeout {
            continue;
        }
        let (cert_opt, timed_out) = encode_and_solve_status(arena, root, cfg);
        if let Some(cert) = cert_opt {
            if verify_model_u16(arena, root, cfg.m, &cert.edges, &cert.table, cfg.erasing) {
                return Some(cert);
            }
        }
        if cfg.erasing && timed_out {
            if cfg.m == 5 {
                lk_m5_timeout = true;
            } else if cfg.m == 6 {
                lk_m6_timeout = true;
            }
        }
    }
    None
}

/// Deep-only `PreTrap` search (skips `FAST_LI`/`FAST_LK` when fast tier already ran).
pub fn find_pretrap_deep_only_nodes(tree: &[Node]) -> Option<PreTrapCert> {
    let (arena, root) = Arena::from_nodes(tree)?;
    let deep_st = if arena.lam_i[root as usize] {
        DEEP_LI
    } else {
        DEEP_LK
    };
    try_deep_slice(&arena, root, deep_st)
}

/// Search for a verified `PreTrap` (`BPT`) divergence certificate on a `Node` tape.
///
/// - Fast (`deep == false`): `λI` `m=2..=5` flat (`1k/2k/15k/15k`); `λK` `m=2..=4` flat
///   `erasing=true` (`1k/2k/8k`, `var_cap = 20_000`).
/// - Deep (`deep == true`): adds `λI` `m=5..=8` flat + `m=5`/`m=7` topological partial order
///   (`161k` total conflicts) and `λK` `m=5..=9` flat `erasing=true` (`305k` total, `m≥7`
///   skipped after an `m=5` timeout, `m≥8` after an `m=6` timeout).
pub fn find_pretrap_nodes(tree: &[Node], deep: bool) -> Option<PreTrapCert> {
    let (arena, root) = Arena::from_nodes(tree)?;
    let (fast, deep_st) = if arena.lam_i[root as usize] {
        (FAST_LI, DEEP_LI)
    } else {
        (FAST_LK, DEEP_LK)
    };
    if let Some(cert) = fast.iter().find_map(|&cfg| try_cfg(&arena, root, cfg)) {
        return Some(cert);
    }
    if deep {
        try_deep_slice(&arena, root, deep_st)
    } else {
        None
    }
}

/// Deep-tier `PreTrap` (`BPT`) search on a `Node` tape (equivalent to `find_pretrap_nodes(tree, true)`).
pub fn find_pretrap_deep_nodes(tree: &[Node]) -> Option<PreTrapCert> {
    find_pretrap_nodes(tree, true)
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
