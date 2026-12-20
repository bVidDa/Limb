//! Constant-folding CNF builder & zero-intermediate `(Lam-Beta)` encoder for `PreTrap` (`BPT`).
//!
//! Supports `m <= 9`, `erasing` (`λK`) tables, topological partial-order restriction (`general`),
//! lossless `S_{m-1}` value-precedence symmetry breaking (flat), and `independent`-occurrence
//! evaluation with lossless `!has_lam` memoization.

use super::{env_get, pack_env, Arena, Nk, PreTrapCert, MAX_M};
use crate::cdcl::Sat;
use crate::synth_safe::FxMap;

const MAX_CL_LITS: usize = 3_350_000;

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

#[derive(Clone, Copy, Debug)]
pub(super) struct EncConfig {
    pub(super) m: usize,
    pub(super) general: bool,
    pub(super) erasing: bool,
    pub(super) independent: bool,
    pub(super) partial_order: bool,
    pub(super) sym_break: bool,
    pub(super) require_edge: bool,
    pub(super) budget: usize,
    pub(super) var_cap: usize,
}

impl EncConfig {
    pub(super) const fn flat(
        m: usize,
        erasing: bool,
        independent: bool,
        budget: usize,
        var_cap: usize,
    ) -> Self {
        Self {
            m,
            general: false,
            erasing,
            independent,
            partial_order: true,
            sym_break: true,
            require_edge: false,
            budget,
            var_cap,
        }
    }

    pub(super) const fn po(
        m: usize,
        erasing: bool,
        independent: bool,
        budget: usize,
        var_cap: usize,
    ) -> Self {
        Self {
            m,
            general: true,
            erasing,
            independent,
            partial_order: true,
            sym_break: false,
            require_edge: true,
            budget,
            var_cap,
        }
    }
}

pub(super) struct Encoder {
    cfg: EncConfig,
    n_vars: usize,
    cl_lits: Vec<u32>,
    cl_off: Vec<usize>,
    unsat: bool,
    leq: [[Lit; MAX_M + 1]; MAX_M + 1],
    tab: [[Oh; MAX_M + 1]; MAX_M + 1],
    sym_candidates: Vec<Oh>,
}

impl Encoder {
    fn new(cfg: EncConfig) -> Self {
        let m = cfg.m;
        let n = m + 1;
        let mut e = Self {
            cfg,
            n_vars: 0,
            cl_lits: Vec::with_capacity(8192),
            cl_off: vec![0],
            unsat: false,
            leq: [[Lit::False; MAX_M + 1]; MAX_M + 1],
            tab: [[const_oh(0); MAX_M + 1]; MAX_M + 1],
            sym_candidates: Vec::new(),
        };
        for a in 0..n {
            for b in 0..n {
                e.leq[a][b] = if a == 0 || b == m || a == b {
                    Lit::True
                } else if !cfg.general || a == m || b == 0 || (cfg.partial_order && a > b) {
                    Lit::False
                } else {
                    e.fresh_lit()
                };
            }
        }
        if cfg.general {
            if cfg.partial_order {
                for a in 1..m {
                    for b in (a + 1)..m {
                        for c in (b + 1)..m {
                            let (ab, bc, ac) = (e.leq[a][b], e.leq[b][c], e.leq[a][c]);
                            e.add_clause(&[ab.not(), bc.not(), ac]);
                        }
                    }
                }
            } else {
                for a in 1..m {
                    for b in (1..m).filter(|&x| x != a) {
                        for c in (1..m).filter(|&x| x != a && x != b) {
                            let (ab, bc, ac) = (e.leq[a][b], e.leq[b][c], e.leq[a][c]);
                            e.add_clause(&[ab.not(), bc.not(), ac]);
                        }
                    }
                }
            }
            if cfg.require_edge {
                let mut edges = Vec::new();
                for (a, row) in e.leq.iter().enumerate().take(m).skip(1) {
                    for (b, &lit) in row.iter().enumerate().take(m).skip(1) {
                        if b != a && lit != Lit::False {
                            edges.push(lit);
                        }
                    }
                }
                e.add_clause(&edges);
            }
        }
        for a in 0..n {
            for b in 0..n {
                e.tab[a][b] = if a == m || (!cfg.erasing && b == m) {
                    const_oh(m)
                } else if a == 0 && b < m {
                    const_oh(0)
                } else {
                    e.fresh_oh()
                };
            }
        }
        e.encode_monotonicity();
        e
    }

    fn encode_monotonicity(&mut self) {
        let m = self.cfg.m;
        let n = m + 1;
        let b_lim = if self.cfg.erasing { n } else { m };
        if !self.cfg.general {
            for a in 1..m {
                for b in 1..m {
                    let (t0, tb) = (self.tab[a][0], self.tab[a][b]);
                    self.add_imp_leq(Lit::True, &t0, &tb);
                }
            }
            if self.cfg.erasing {
                let t0m = self.tab[0][m];
                for a in 1..m {
                    let tam = self.tab[a][m];
                    self.add_imp_leq(Lit::True, &t0m, &tam);
                    for b in 0..m {
                        let tab_ab = self.tab[a][b];
                        self.add_imp_leq(Lit::True, &tab_ab, &tam);
                    }
                }
            }
            return;
        }
        let a_start = usize::from(!self.cfg.erasing);
        for a1 in a_start..m {
            for a2 in (1..m).filter(|&x| x != a1) {
                let cond = self.leq[a1][a2];
                if cond == Lit::False {
                    continue;
                }
                for b in 0..b_lim {
                    if a1 == 0 && b < m {
                        continue;
                    }
                    let (x, y) = (self.tab[a1][b], self.tab[a2][b]);
                    self.add_imp_leq(cond, &x, &y);
                }
            }
        }
        for a in 1..m {
            for b1 in 0..m {
                for b2 in (1..b_lim).filter(|&x| x != b1) {
                    let cond = self.leq[b1][b2];
                    if cond == Lit::False {
                        continue;
                    }
                    let (x, y) = (self.tab[a][b1], self.tab[a][b2]);
                    self.add_imp_leq(cond, &x, &y);
                }
            }
        }
    }

    #[inline]
    fn fresh_lit(&mut self) -> Lit {
        let v = self.n_vars as u32;
        self.n_vars += 1;
        Lit::Var(v << 1)
    }

    fn add_clause(&mut self, lits: &[Lit]) {
        if self.unsat || self.cl_lits.len() > MAX_CL_LITS {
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
        let n = self.cfg.m + 1;
        self.add_clause(&oh[..n]);
        for i in 0..n {
            for j in (i + 1)..n {
                self.add_clause(&[oh[i].not(), oh[j].not()]);
            }
        }
    }

    fn fresh_oh(&mut self) -> Oh {
        let mut oh = [Lit::False; MAX_M + 1];
        for slot in oh.iter_mut().take(self.cfg.m + 1) {
            *slot = self.fresh_lit();
        }
        self.enforce_oh(&oh);
        oh
    }

    fn add_imp_leq(&mut self, cond: Lit, x: &Oh, y: &Oh) {
        if cond == Lit::False {
            return;
        }
        let m = self.cfg.m;
        for a in 1..=m {
            if x[a] == Lit::False {
                continue;
            }
            for b in 0..m {
                let le = self.leq[a][b];
                if y[b] != Lit::False && le != Lit::True {
                    self.add_clause(&[cond.not(), x[a].not(), y[b].not(), le]);
                }
            }
        }
    }

    fn enc_app(&mut self, x: &Oh, y: &Oh) -> Oh {
        let (m, n, erasing) = (self.cfg.m, self.cfg.m + 1, self.cfg.erasing);
        let (xc, yc) = (const_idx(x, n), const_idx(y, n));
        if let (Some(a), Some(b)) = (xc, yc) {
            return self.tab[a][b];
        }
        if xc == Some(m) || (!erasing && yc == Some(m)) {
            return const_oh(m);
        }
        if xc == Some(0) {
            if y[m] == Lit::False {
                return const_oh(0);
            }
            if !erasing {
                let mut out = [Lit::False; MAX_M + 1];
                (out[0], out[m]) = (y[m].not(), y[m]);
                return out;
            }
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
        if !erasing {
            self.add_clause(&[y[m].not(), z[m]]);
        }
        self.add_clause(&[x[0].not(), y[m], z[0]]);
        let a_start = usize::from(!erasing);
        let b_lim = if erasing { n } else { m };
        for a in a_start..m {
            if x[a] == Lit::False {
                continue;
            }
            for b in 0..b_lim {
                if (a == 0 && b < m) || y[b] == Lit::False {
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

    /// Zero-intermediate-var `(Lam-Beta)` + `(Lam-Exact-Top)` encoding (supports `erasing`).
    fn enc_lam(&mut self, bvals: &[Oh]) -> Oh {
        let (m, erasing) = (self.cfg.m, self.cfg.erasing);
        let d_lim = if erasing { m + 1 } else { m };
        if bvals[0][m] == Lit::True {
            return const_oh(m);
        }
        let mut lv = [Lit::False; MAX_M + 1];
        for slot in lv.iter_mut().take(m) {
            *slot = self.fresh_lit();
        }
        lv[m] = bvals[0][m];
        self.enforce_oh(&lv);
        let f_start = usize::from(!erasing);
        for f in f_start..m {
            for (d, bv) in bvals.iter().enumerate().take(d_lim) {
                if f == 0 && d < m {
                    continue;
                }
                let tfd = self.tab[f][d];
                self.add_clause(&[lv[f].not(), tfd[m].not(), bv[m]]);
                for c in 1..m {
                    if !self.cfg.general {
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
    ) -> Option<Oh> {
        if self.n_vars > self.cfg.var_cap || self.cl_lits.len() > MAX_CL_LITS {
            return None;
        }
        let key = (tid, pack_env(arena.free[tid as usize], env)?);
        let use_memo = !self.cfg.independent || !arena.has_lam[tid as usize];
        if use_memo {
            if let Some(&v) = memo.get(&key) {
                return Some(v);
            }
        }
        let val = match arena.nodes[tid as usize] {
            Nk::Var(i) => const_oh(env_get(env, i as usize) as usize),
            Nk::App(f, a) => {
                let vf = self.ev(arena, f, env, memo)?;
                let va = self.ev(arena, a, env, memo)?;
                self.enc_app(&vf, &va)
            }
            Nk::Lam(body) => {
                let d_lim = if self.cfg.erasing {
                    self.cfg.m + 1
                } else {
                    self.cfg.m
                };
                let mut bvals = [const_oh(0); MAX_M + 1];
                for (d, slot) in bvals.iter_mut().enumerate().take(d_lim) {
                    env.push(d as u8);
                    let res = self.ev(arena, body, env, memo);
                    env.pop();
                    *slot = res?;
                }
                self.enc_lam(&bvals[..d_lim])
            }
        };
        if use_memo {
            memo.insert(key, val);
        }
        if self.cfg.sym_break
            && !self.cfg.general
            && const_idx(&val, self.cfg.m + 1).is_none()
            && env.iter().all(|&d| d == 0 || d == self.cfg.m as u8)
        {
            self.sym_candidates.push(val);
        }
        Some(val)
    }

    /// Lossless full `S_{m-1}` first-appearance value-precedence symmetry breaking for flat order.
    fn apply_flat_sym_break(&mut self) {
        if !self.cfg.sym_break || self.cfg.general || self.cfg.m <= 2 {
            return;
        }
        let m = self.cfg.m;
        let mut seen = [Lit::False; MAX_M + 1];
        seen[0] = Lit::True;
        seen[m] = Lit::True;

        let mut cands = self.sym_candidates.clone();
        cands.reverse();
        if !cands.is_empty() {
            cands.remove(0);
        }
        cands.truncate(12);
        for oh in &cands {
            for k in 2..m {
                if oh[k] != Lit::False {
                    self.add_clause(&[oh[k].not(), seen[k - 1]]);
                }
            }
            for k in 1..m {
                if seen[k] == Lit::True || oh[k] == Lit::False {
                    continue;
                }
                if seen[k] == Lit::False {
                    seen[k] = oh[k];
                } else {
                    let nv = self.fresh_lit();
                    self.add_clause(&[seen[k].not(), nv]);
                    self.add_clause(&[oh[k].not(), nv]);
                    self.add_clause(&[nv.not(), seen[k], oh[k]]);
                    seen[k] = nv;
                }
            }
        }

        let mut pairs = Vec::new();
        for s in 1..m {
            pairs.push((s, 0));
            if self.cfg.erasing {
                pairs.push((s, m));
            }
            for j in 1..s {
                pairs.push((s, j));
                pairs.push((j, s));
            }
            pairs.push((s, s));
        }
        for (i, j) in pairs {
            let tab_ij = self.tab[i][j];
            for k in 2..m {
                if tab_ij[k] != Lit::False {
                    self.add_clause(&[seen[i].not(), seen[j].not(), tab_ij[k].not(), seen[k - 1]]);
                }
            }
            for k in 1..m {
                if seen[k] == Lit::True || tab_ij[k] == Lit::False {
                    continue;
                }
                let nv = self.fresh_lit();
                self.add_clause(&[nv.not(), seen[k], seen[i]]);
                self.add_clause(&[nv.not(), seen[k], seen[j]]);
                self.add_clause(&[nv.not(), seen[k], tab_ij[k]]);
                self.add_clause(&[seen[k].not(), nv]);
                self.add_clause(&[seen[i].not(), seen[j].not(), tab_ij[k].not(), nv]);
                seen[k] = nv;
            }
        }
    }

    fn solve_status(&self) -> (Option<PreTrapCert>, bool) {
        if self.unsat {
            return (None, false);
        }
        let mut sat = Sat::new(self.n_vars, self.n_vars);
        for w in self.cl_off.windows(2) {
            sat.add_slice(&self.cl_lits[w[0]..w[1]]);
        }
        let (model_opt, confls) = sat.solve_counted(self.cfg.budget);
        let timed_out = model_opt.is_none() && confls > self.cfg.budget;
        let Some(model) = model_opt else {
            return (None, timed_out);
        };
        let m = self.cfg.m;
        let n = m + 1;
        let mut edges = Vec::new();
        if self.cfg.general {
            for (a, row) in self.leq.iter().enumerate().take(m).skip(1) {
                for (b, lit) in row.iter().enumerate().take(m).skip(1) {
                    if a != b && lit.eval(&model) {
                        edges.push((a as u8, b as u8));
                    }
                }
            }
        }
        let mut table = Vec::with_capacity(n * n);
        for row in self.tab.iter().take(n) {
            for cell in row.iter().take(n) {
                let v = (0..n).find(|&c| cell[c].eval(&model)).unwrap_or(m);
                table.push(v as u8);
            }
        }
        (
            Some(PreTrapCert {
                k: 0,
                paths: Vec::new(),
                m: m as u8,
                edges,
                table,
            }),
            false,
        )
    }
}

pub(super) fn encode_and_solve_status(
    arena: &Arena,
    root: u16,
    cfg: EncConfig,
) -> (Option<PreTrapCert>, bool) {
    if !cfg.erasing && !arena.lam_i[root as usize] {
        return (None, false);
    }
    let mut enc = Encoder::new(cfg);
    let Some(root_oh) = enc.ev(arena, root, &mut Vec::new(), &mut FxMap::default()) else {
        return (None, false);
    };
    enc.add_clause(&[root_oh[cfg.m]]);
    enc.apply_flat_sym_break();
    if enc.n_vars > cfg.var_cap || enc.cl_lits.len() > MAX_CL_LITS {
        return (None, false);
    }
    enc.solve_status()
}

pub(super) fn encode_and_solve(arena: &Arena, root: u16, cfg: EncConfig) -> Option<PreTrapCert> {
    encode_and_solve_status(arena, root, cfg).0
}
