//! Universal Strong-CBV CEK `HoleReturn` Divergence Prover (`BHR`).
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, deterministic.
//! Flat closure bytecode (`CloNode` with 3 inline slots + overflow spill, `eval_imm`
//! Var/Lam inlining, tail-recursive Strong-CBV CEK) gated by `is_lambda_i_nodes`.
//! Emits compact `BHR <bits> <pre> <period> <pat>` certificates verified 1:1 by `HoleReturn.lean`.

use crate::lambda_i::is_lambda_i_nodes;
use crate::schemes::{nodes_to_scheme_term, SchemeTerm};
use limb_codec::blc::parse_blc;
use limb_codec::Node;
use std::collections::{HashMap, HashSet, VecDeque};

/// Fast-tier CBV trace fuel (`< 2 ms`, solves all 5 BLC 45 + 8/9 1B cases).
pub const FAST_FUEL: usize = 50_000;
/// Deep-tier maximum CBV trace fuel (solves BLC 44 Rows 9 & 13 / `213555321`).
pub const DEEP_FUEL: usize = 200_000_000;

const HOLE: u32 = 0;
const HOLE_EXPR: u16 = u16::MAX;
const RIGID_EXPR: u16 = u16::MAX - 1;
const ARG_SLOT: u16 = u16::MAX;
const MAX_BFS_ENTRIES: usize = 48;
const MAX_QUEUE_LEN: usize = 200;
const PROBE_TOTAL_STEPS: usize = 15_000;
const PROBE_PURE_TRIGGER: usize = 2_000;

/// Single linear Strong-CBV prefix step matching `Limb.Theory.HoleReturn.PreStep`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreStep {
    Beta(usize),
    WrapRigid,
    PickArg,
    EnterLam,
}
/// Verified universal Strong-CBV `HoleReturn` divergence certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HoleReturnCert {
    pub pre: Vec<PreStep>,
    pub period: usize,
    pub pat: String,
    pub pat_nodes: usize,
    pub growth: usize,
}

impl HoleReturnCert {
    /// Format the linear prefix (`-` when empty, comma-separated otherwise).
    pub fn format_pre(&self) -> String {
        if self.pre.is_empty() {
            return "-".to_string();
        }
        self.pre
            .iter()
            .map(|&s| match s {
                PreStep::Beta(n) => n.to_string(),
                PreStep::WrapRigid => "w".to_string(),
                PreStep::PickArg => "a".to_string(),
                PreStep::EnterLam => "l".to_string(),
            })
            .collect::<Vec<_>>()
            .join(",")
    }
    /// Format a full `BHR` wire certificate line accepted by `HoleReturn.lean`.
    pub fn format_blc(&self, bits: &str) -> String {
        format!(
            "BHR {bits} {} {} {}",
            self.format_pre(),
            self.period,
            self.pat
        )
    }
}

#[derive(Clone, Copy)]
enum Expr {
    Var(u16),
    Lam(usize),
    App(usize, usize),
}
struct Prog {
    exprs: Vec<Expr>,
    var_slot: Vec<u16>,
    app_f_map: Vec<Vec<u16>>,
    app_a_map: Vec<Vec<u16>>,
    lam_apply_map: Vec<Vec<u16>>,
    root: usize,
}

fn compile_term(root_term: &SchemeTerm) -> Option<Prog> {
    fn rec(t: &SchemeTerm, exprs: &mut Vec<Expr>) -> Option<usize> {
        let e = match t {
            SchemeTerm::Var(v) => Expr::Var(u16::try_from(*v).ok()?),
            SchemeTerm::Lam(b) => Expr::Lam(rec(b, exprs)?),
            SchemeTerm::App(f, a) => Expr::App(rec(f, exprs)?, rec(a, exprs)?),
        };
        let id = exprs.len();
        exprs.push(e);
        (exprs.len() < RIGID_EXPR as usize).then_some(id)
    }
    let mut exprs = Vec::new();
    let root = rec(root_term, &mut exprs)?;
    let n = exprs.len();
    let mut fvs: Vec<Vec<u16>> = vec![Vec::new(); n];
    for i in 0..n {
        let mut set = HashSet::new();
        match exprs[i] {
            Expr::Var(v) => {
                set.insert(v);
            }
            Expr::Lam(b) => {
                for &v in &fvs[b] {
                    if v > 0 {
                        set.insert(v - 1);
                    }
                }
            }
            Expr::App(f, a) => {
                set.extend(&fvs[f]);
                set.extend(&fvs[a]);
            }
        }
        let mut vec: Vec<u16> = set.into_iter().collect();
        vec.sort_unstable();
        fvs[i] = vec;
    }
    if !fvs[root].is_empty() {
        return None;
    }
    let (mut var_slot, mut app_f_map, mut app_a_map, mut lam_apply_map) = (
        vec![0u16; n],
        vec![Vec::new(); n],
        vec![Vec::new(); n],
        vec![Vec::new(); n],
    );
    for i in 0..n {
        let pos = |v: u16| fvs[i].binary_search(&v).ok().map(|p| p as u16);
        match exprs[i] {
            Expr::Var(v) => var_slot[i] = pos(v)?,
            Expr::App(f, a) => {
                for &v in &fvs[f] {
                    app_f_map[i].push(pos(v)?);
                }
                for &v in &fvs[a] {
                    app_a_map[i].push(pos(v)?);
                }
            }
            Expr::Lam(b) => {
                for &v in &fvs[b] {
                    lam_apply_map[i].push(if v == 0 { ARG_SLOT } else { pos(v - 1)? });
                }
            }
        }
    }
    Some(Prog {
        exprs,
        var_slot,
        app_f_map,
        app_a_map,
        lam_apply_map,
        root,
    })
}

#[derive(Clone, Copy)]
struct CloNode {
    expr: u16,
    len: u16,
    c: [u32; 3],
}

struct Arena {
    nodes: Vec<CloNode>,
    extra: Vec<u32>,
}

impl Arena {
    fn with_cap(cap: usize) -> Self {
        let mut nodes = Vec::with_capacity(cap.max(64));
        nodes.push(CloNode {
            expr: HOLE_EXPR,
            len: 0,
            c: [0; 3],
        });
        Self {
            nodes,
            extra: Vec::new(),
        }
    }
    #[inline(always)]
    fn push_node(&mut self, node: CloNode) -> u32 {
        let id = self.nodes.len() as u32;
        self.nodes.push(node);
        id
    }
    #[inline(always)]
    fn mk0(&mut self, expr: u16) -> u32 {
        self.push_node(CloNode {
            expr,
            len: 0,
            c: [0; 3],
        })
    }
    #[inline(always)]
    fn mk_rigid(&mut self, rid: u32) -> u32 {
        self.push_node(CloNode {
            expr: RIGID_EXPR,
            len: 0,
            c: [rid, 0, 0],
        })
    }
    #[inline(always)]
    fn mk_slice(&mut self, expr: u16, sl: &[u32]) -> u32 {
        let len = sl.len();
        if len <= 3 {
            let mut c = [0u32; 3];
            c[..len].copy_from_slice(sl);
            self.push_node(CloNode {
                expr,
                len: len as u16,
                c,
            })
        } else {
            let start = self.extra.len() as u32;
            self.extra.extend_from_slice(sl);
            self.push_node(CloNode {
                expr,
                len: len as u16,
                c: [start, 0, 0],
            })
        }
    }
    #[inline(always)]
    fn get_env(&self, id: u32, slot: usize) -> u32 {
        let n = self.nodes[id as usize];
        if n.len <= 3 {
            n.c[slot]
        } else {
            self.extra[n.c[0] as usize + slot]
        }
    }
    #[inline(always)]
    fn mk_mapped(
        &mut self,
        e: usize,
        parent: u32,
        arg: u32,
        map: &[u16],
        buf: &mut Vec<u32>,
    ) -> u32 {
        if map.len() <= 3 {
            let mut c = [0u32; 3];
            for (i, &m) in map.iter().enumerate() {
                c[i] = if m == ARG_SLOT {
                    arg
                } else {
                    self.get_env(parent, m as usize)
                };
            }
            self.push_node(CloNode {
                expr: e as u16,
                len: map.len() as u16,
                c,
            })
        } else {
            buf.clear();
            for &m in map {
                buf.push(if m == ARG_SLOT {
                    arg
                } else {
                    self.get_env(parent, m as usize)
                });
            }
            self.mk_slice(e as u16, buf)
        }
    }
    fn meet(&mut self, a: u32, b: u32, mm: &mut HashMap<(u32, u32), u32>, depth: u32) -> u32 {
        if a == b {
            return a;
        }
        if a == HOLE || b == HOLE || depth > 4096 {
            return HOLE;
        }
        if let Some(&r) = mm.get(&(a, b)) {
            return r;
        }
        let (na, nb) = (self.nodes[a as usize], self.nodes[b as usize]);
        let r = if na.expr != nb.expr || na.len != nb.len {
            HOLE
        } else if na.expr == RIGID_EXPR {
            if na.c[0] == nb.c[0] {
                a
            } else {
                HOLE
            }
        } else {
            let (mut kids, mut same_a) = (Vec::with_capacity(na.len as usize), true);
            for i in 0..na.len as usize {
                let ka = self.get_env(a, i);
                let km = self.meet(ka, self.get_env(b, i), mm, depth + 1);
                if km != ka {
                    same_a = false;
                }
                kids.push(km);
            }
            if same_a {
                a
            } else {
                self.mk_slice(na.expr, &kids)
            }
        };
        mm.insert((a, b), r);
        r
    }
    fn covers(&self, p: u32, t: u32, seen: &mut HashMap<(u32, u32), bool>) -> bool {
        if p == HOLE || p == t {
            return true;
        }
        if t == HOLE {
            return false;
        }
        if let Some(&r) = seen.get(&(p, t)) {
            return r;
        }
        let (np, nt) = (self.nodes[p as usize], self.nodes[t as usize]);
        let ok = if np.expr != nt.expr || np.len != nt.len {
            false
        } else if np.expr == RIGID_EXPR {
            np.c[0] == nt.c[0]
        } else {
            (0..np.len as usize).all(|i| self.covers(self.get_env(p, i), self.get_env(t, i), seen))
        };
        seen.insert((p, t), ok);
        ok
    }
}

#[derive(Clone, Copy)]
enum Frame {
    Arg(u32),
    AppL(u32),
}
enum State {
    Apply(u32, u32),
    Val(u32),
}

#[inline(always)]
fn eval_imm(
    prog: &Prog,
    arena: &mut Arena,
    e: usize,
    parent: u32,
    map: &[u16],
    buf: &mut Vec<u32>,
) -> Option<u32> {
    match prog.exprs[e] {
        Expr::Var(_) => Some(arena.get_env(parent, map[prog.var_slot[e] as usize] as usize)),
        Expr::Lam(_) => Some(arena.mk_mapped(e, parent, 0, map, buf)),
        Expr::App(_, _) => None,
    }
}

#[inline(always)]
fn return_val(
    prog: &Prog,
    arena: &mut Arena,
    val: u32,
    stk: &mut Vec<Frame>,
    buf: &mut Vec<u32>,
) -> Option<State> {
    match stk.pop() {
        None => Some(State::Val(val)),
        Some(Frame::AppL(fn_val)) => Some(State::Apply(fn_val, val)),
        Some(Frame::Arg(ac)) => {
            stk.push(Frame::AppL(val));
            unwind(prog, arena, ac, stk, buf)
        }
    }
}

fn unwind(
    prog: &Prog,
    arena: &mut Arena,
    mut cur: u32,
    stk: &mut Vec<Frame>,
    buf: &mut Vec<u32>,
) -> Option<State> {
    loop {
        if cur == HOLE {
            return None;
        }
        let node = arena.nodes[cur as usize];
        let val = if node.expr == RIGID_EXPR {
            cur
        } else {
            let e = node.expr as usize;
            match prog.exprs[e] {
                Expr::Var(_) => arena.get_env(cur, prog.var_slot[e] as usize),
                Expr::Lam(_) => cur,
                Expr::App(f, a) => {
                    if let Some(vf) = eval_imm(prog, arena, f, cur, &prog.app_f_map[e], buf) {
                        if let Some(va) = eval_imm(prog, arena, a, cur, &prog.app_a_map[e], buf) {
                            return Some(State::Apply(vf, va));
                        }
                        stk.push(Frame::AppL(vf));
                        cur = arena.mk_mapped(a, cur, 0, &prog.app_a_map[e], buf);
                    } else {
                        let ac = arena.mk_mapped(a, cur, 0, &prog.app_a_map[e], buf);
                        stk.push(Frame::Arg(ac));
                        cur = arena.mk_mapped(f, cur, 0, &prog.app_f_map[e], buf);
                    }
                    continue;
                }
            }
        };
        match stk.pop() {
            None => return Some(State::Val(val)),
            Some(Frame::AppL(fn_val)) => return Some(State::Apply(fn_val, val)),
            Some(Frame::Arg(ac)) => {
                stk.push(Frame::AppL(val));
                cur = ac;
            }
        }
    }
}

#[inline(always)]
fn step_beta1(
    prog: &Prog,
    arena: &mut Arena,
    x: u32,
    y: u32,
    stk: &mut Vec<Frame>,
    buf: &mut Vec<u32>,
) -> Option<State> {
    if x == HOLE {
        return None;
    }
    let fnode = arena.nodes[x as usize];
    if fnode.expr == RIGID_EXPR {
        return None;
    }
    let fe = fnode.expr as usize;
    let Expr::Lam(b) = prog.exprs[fe] else {
        return None;
    };
    let map = &prog.lam_apply_map[fe];
    match prog.exprs[b] {
        Expr::Var(_) => {
            let m = map[prog.var_slot[b] as usize];
            return_val(
                prog,
                arena,
                if m == ARG_SLOT {
                    y
                } else {
                    arena.get_env(x, m as usize)
                },
                stk,
                buf,
            )
        }
        Expr::Lam(_) => {
            let val = arena.mk_mapped(b, x, y, map, buf);
            return_val(prog, arena, val, stk, buf)
        }
        Expr::App(_, _) => {
            let bclo = arena.mk_mapped(b, x, y, map, buf);
            unwind(prog, arena, bclo, stk, buf)
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_betas(
    prog: &Prog,
    arena: &mut Arena,
    mut x: u32,
    mut y: u32,
    stk: &mut Vec<Frame>,
    steps: usize,
    max_nodes: usize,
    mut trace: Option<(&mut Vec<u8>, &mut Vec<u32>)>,
) -> Option<(u32, u32)> {
    let mut buf = Vec::with_capacity(8);
    for _ in 0..steps {
        if let Some((ref mut tr, ref mut dp)) = trace {
            tr.push((arena.nodes[x as usize].expr & 0xFF) as u8);
            dp.push(stk.len() as u32);
        }
        let State::Apply(nx, ny) = step_beta1(prog, arena, x, y, stk, &mut buf)? else {
            return None;
        };
        x = nx;
        y = ny;
        if arena.nodes.len() > max_nodes {
            return None;
        }
    }
    Some((x, y))
}

fn run_pre(
    prog: &Prog,
    arena: &mut Arena,
    pre: &[PreStep],
    max_nodes: usize,
) -> Option<(u32, State, Vec<Frame>)> {
    let (mut buf, mut stk, mut rc) = (Vec::with_capacity(8), Vec::new(), 0u32);
    let root_clo = arena.mk0(prog.root as u16);
    let mut st = unwind(prog, arena, root_clo, &mut stk, &mut buf)?;
    for &step in pre {
        match step {
            PreStep::Beta(0) => {}
            PreStep::Beta(n) => {
                let State::Apply(x, y) = st else {
                    return None;
                };
                let (x1, y1) = run_betas(prog, arena, x, y, &mut stk, n - 1, max_nodes, None)?;
                st = step_beta1(prog, arena, x1, y1, &mut stk, &mut buf)?;
            }
            PreStep::WrapRigid => {
                let State::Apply(x, _) = st else {
                    return None;
                };
                if arena.nodes[x as usize].expr != RIGID_EXPR {
                    return None;
                }
                let r = arena.mk_rigid(rc);
                rc += 1;
                st = unwind(prog, arena, r, &mut stk, &mut buf)?;
            }
            PreStep::PickArg => {
                let State::Apply(_, y) = st else {
                    return None;
                };
                stk.clear();
                st = unwind(prog, arena, y, &mut stk, &mut buf)?;
            }
            PreStep::EnterLam => {
                let State::Val(v) = st else {
                    return None;
                };
                let fnode = arena.nodes[v as usize];
                if fnode.expr == RIGID_EXPR {
                    return None;
                }
                let fe = fnode.expr as usize;
                let Expr::Lam(b) = prog.exprs[fe] else {
                    return None;
                };
                let r = arena.mk_rigid(rc);
                rc += 1;
                let bclo = arena.mk_mapped(b, v, r, &prog.lam_apply_map[fe], &mut buf);
                stk.clear();
                st = unwind(prog, arena, bclo, &mut stk, &mut buf)?;
            }
        }
    }
    Some((rc, st, stk))
}

fn push_betas(path: &mut Vec<PreStep>, n: usize) {
    if n == 0 {
        return;
    }
    if let Some(PreStep::Beta(prev)) = path.last_mut() {
        *prev += n;
    } else {
        path.push(PreStep::Beta(n));
    }
}

fn find_candidates(trace: &[u8], depths: &[u32]) -> Vec<(usize, usize)> {
    let (mut out, mut seen_p, n) = (Vec::new(), HashSet::new(), trace.len());
    for &k in &[1024usize, 256, 64, 16, 6] {
        if n <= 2 * k + 4 {
            continue;
        }
        let (tail, mut i, mut tries) = (&trace[n - k..n], n - k, 0);
        while i > 0 && tries < 64 && out.len() < 10 {
            i -= 1;
            if trace[i] != tail[0] || &trace[i..i + k] != tail {
                continue;
            }
            tries += 1;
            let p = n - k - i;
            if p == 0 || 2 * p > n {
                break;
            }
            if !seen_p.insert(p) || trace[n - p..n] != trace[n - 2 * p..n - p] {
                continue;
            }
            let mut start = n - 2 * p;
            while start > 0 && trace[start - 1] == trace[start - 1 + p] {
                start -= 1;
            }
            if depths[start + p] < depths[start] {
                continue;
            }
            let (mut low, mut shift) = (depths[start], 0);
            for j in 1..p {
                if depths[start + j] < low {
                    low = depths[start + j];
                    shift = j;
                }
            }
            let c = start + shift;
            if c + p < depths.len() && depths[c + p] >= depths[c] {
                out.push((c, p));
            }
        }
    }
    out
}

fn serialize_pat(arena: &Arena, px: u32, py: u32) -> (String, usize) {
    fn emit(
        arena: &Arena,
        id: u32,
        id_map: &mut HashMap<u32, usize>,
        toks: &mut Vec<String>,
    ) -> usize {
        if let Some(&idx) = id_map.get(&id) {
            return idx;
        }
        let tok = if id == HOLE {
            "h".to_string()
        } else {
            let n = arena.nodes[id as usize];
            if n.expr == RIGID_EXPR {
                format!("r{}", n.c[0])
            } else {
                let kids: Vec<usize> = (0..n.len as usize)
                    .map(|i| emit(arena, arena.get_env(id, i), id_map, toks))
                    .collect();
                let mut s = n.expr.to_string();
                for k in kids {
                    s.push('.');
                    s.push_str(&k.to_string());
                }
                s
            }
        };
        let idx = toks.len();
        toks.push(tok);
        id_map.insert(id, idx);
        idx
    }
    let (mut id_map, mut toks) = (HashMap::new(), Vec::new());
    let (ix, iy) = (
        emit(arena, px, &mut id_map, &mut toks),
        emit(arena, py, &mut id_map, &mut toks),
    );
    (format!("{ix}:{iy}:{}", toks.join(",")), toks.len())
}

fn collect_candidates(prog: &Prog, anchor_path: &[PreStep], budget: usize) -> Vec<(usize, usize)> {
    let max_nodes = budget.saturating_mul(2).clamp(2_000_000, 450_000_000);
    let mut arena = Arena::with_cap(budget.min(262_144));
    let Some((_, State::Apply(x0, y0), mut stk)) =
        run_pre(prog, &mut arena, anchor_path, max_nodes)
    else {
        return Vec::new();
    };
    let (mut tr, mut dp) = (
        Vec::with_capacity(budget.min(5_000_000)),
        Vec::with_capacity(budget.min(5_000_000)),
    );
    if run_betas(
        prog,
        &mut arena,
        x0,
        y0,
        &mut stk,
        budget,
        max_nodes,
        Some((&mut tr, &mut dp)),
    )
    .is_none()
    {
        return Vec::new();
    }
    find_candidates(&tr, &dp)
}

/// Lossless batched candidate verification: groups candidates by `start` so `run_pre(start)`
/// is executed ONCE per distinct `start` instead of up to 10× for harmonic period multiples.
fn verify_candidates_batched(
    prog: &Prog,
    anchor_path: &[PreStep],
    cands: &[(usize, usize)],
) -> Option<HoleReturnCert> {
    if cands.is_empty() {
        return None;
    }
    let mut by_start: Vec<(usize, Vec<usize>)> = Vec::new();
    for &(start, period) in cands {
        if let Some(entry) = by_start.iter_mut().find(|(s, _)| *s == start) {
            entry.1.push(period);
        } else {
            by_start.push((start, vec![period]));
        }
    }
    for (start, periods) in by_start {
        let max_p = periods.iter().copied().max().unwrap_or(0);
        let mut pre = anchor_path.to_vec();
        push_betas(&mut pre, start);
        let total_steps = start.saturating_add(max_p.saturating_mul(2));
        let max_nodes = total_steps.saturating_mul(2).clamp(2_000_000, 450_000_000);
        let mut arena = Arena::with_cap(total_steps.min(262_144));
        let Some((_, State::Apply(cx, cy), _)) = run_pre(prog, &mut arena, &pre, max_nodes) else {
            continue;
        };
        let base_nodes = arena.nodes.len();
        let base_extra = arena.extra.len();
        for period in periods {
            arena.nodes.truncate(base_nodes);
            arena.extra.truncate(base_extra);
            let p_max_nodes = arena
                .nodes
                .len()
                .saturating_add(period.saturating_mul(4))
                .clamp(2_000_000, 450_000_000);
            let Some((rx, ry)) = run_betas(
                prog,
                &mut arena,
                cx,
                cy,
                &mut Vec::new(),
                period,
                p_max_nodes,
                None,
            ) else {
                continue;
            };
            let mut mm = HashMap::new();
            let (px, py) = (
                arena.meet(cx, rx, &mut mm, 0),
                arena.meet(cy, ry, &mut mm, 0),
            );
            let mut sym_stk = Vec::new();
            let Some((ax, ay)) = run_betas(
                prog,
                &mut arena,
                px,
                py,
                &mut sym_stk,
                period,
                p_max_nodes,
                None,
            ) else {
                continue;
            };
            let mut seen = HashMap::new();
            if !arena.covers(px, ax, &mut seen) || !arena.covers(py, ay, &mut seen) {
                continue;
            }
            let (pat, pat_nodes) = serialize_pat(&arena, px, py);
            return Some(HoleReturnCert {
                pre,
                period,
                pat,
                pat_nodes,
                growth: sym_stk.len(),
            });
        }
    }
    None
}

fn solve_strong_cbv(
    prog: &Prog,
    budgets: &[usize],
    deep_budgets: &[usize],
) -> Option<HoleReturnCert> {
    let (mut arena, mut buf) = (Arena::with_cap(4096), Vec::with_capacity(8));
    let (root_clo, mut rigid_cnt, mut deep_tries) = (arena.mk0(prog.root as u16), 0u32, 0usize);
    let mut queue: VecDeque<(u32, Vec<PreStep>)> = VecDeque::new();
    for entry_idx in 0..MAX_BFS_ENTRIES {
        let (start_clo, entry_path) = if entry_idx == 0 {
            (root_clo, Vec::new())
        } else {
            let Some((clo, path)) = queue.pop_front() else {
                break;
            };
            let r = arena.mk_rigid(rigid_cnt);
            rigid_cnt += 1;
            let fe = arena.nodes[clo as usize].expr as usize;
            let Expr::Lam(b) = prog.exprs[fe] else {
                continue;
            };
            (
                arena.mk_mapped(b, clo, r, &prog.lam_apply_map[fe], &mut buf),
                path,
            )
        };
        let (mut stk, mut expr_clo, mut cur_path) = (Vec::new(), start_clo, entry_path);
        let (mut betas_since_last, mut pure_steps, mut total_steps) = (0usize, 0usize, 0usize);
        let (mut anchor_path, mut diverged_pure) = (None, false);
        while total_steps < PROBE_TOTAL_STEPS {
            match unwind(prog, &mut arena, expr_clo, &mut stk, &mut buf) {
                None => break,
                Some(State::Val(val)) => {
                    if arena.nodes[val as usize].expr != RIGID_EXPR && queue.len() < MAX_QUEUE_LEN {
                        let mut cp = cur_path.clone();
                        push_betas(&mut cp, betas_since_last);
                        cp.push(PreStep::EnterLam);
                        queue.push_back((val, cp));
                    }
                    break;
                }
                Some(State::Apply(x, y)) => {
                    if arena.nodes[x as usize].expr == RIGID_EXPR {
                        if arena.nodes[y as usize].expr != RIGID_EXPR && queue.len() < MAX_QUEUE_LEN
                        {
                            let mut cp = cur_path.clone();
                            push_betas(&mut cp, betas_since_last);
                            cp.push(PreStep::PickArg);
                            cp.push(PreStep::EnterLam);
                            queue.push_back((y, cp));
                        }
                        push_betas(&mut cur_path, betas_since_last);
                        cur_path.push(PreStep::WrapRigid);
                        (betas_since_last, anchor_path, pure_steps) = (0, None, 0);
                        expr_clo = arena.mk_rigid(rigid_cnt);
                        rigid_cnt += 1;
                        continue;
                    }
                    if anchor_path.is_none() {
                        anchor_path = Some(cur_path.clone());
                    }
                    let fe = arena.nodes[x as usize].expr as usize;
                    let Expr::Lam(b) = prog.exprs[fe] else {
                        break;
                    };
                    expr_clo = arena.mk_mapped(b, x, y, &prog.lam_apply_map[fe], &mut buf);
                    betas_since_last += 1;
                    pure_steps += 1;
                    total_steps += 1;
                    if pure_steps >= PROBE_PURE_TRIGGER {
                        diverged_pure = true;
                        break;
                    }
                }
            }
        }
        if diverged_pure {
            let ap = anchor_path.unwrap();
            let tier = if !deep_budgets.is_empty() && ap.is_empty() && deep_tries < 1 {
                deep_tries += 1;
                deep_budgets
            } else {
                budgets
            };
            for &b in tier {
                let cands = collect_candidates(prog, &ap, b);
                if let Some(cert) = verify_candidates_batched(prog, &ap, &cands) {
                    return Some(cert);
                }
            }
        }
    }
    None
}

/// Fast-tier Strong-CBV `HoleReturn` search (`fuel = 50_000`, `< 2 ms`).
pub fn find_hole_return_nodes(tree: &[Node]) -> Option<HoleReturnCert> {
    if !is_lambda_i_nodes(tree) {
        return None;
    }
    solve_strong_cbv(
        &compile_term(&nodes_to_scheme_term(tree)?)?,
        &[FAST_FUEL],
        &[],
    )
}

/// Deep-tier Strong-CBV `HoleReturn` search (escalates up to `DEEP_FUEL = 200_000_000`).
pub fn find_hole_return_nodes_deep(tree: &[Node]) -> Option<HoleReturnCert> {
    if !is_lambda_i_nodes(tree) {
        return None;
    }
    let prog = compile_term(&nodes_to_scheme_term(tree)?)?;
    solve_strong_cbv(
        &prog,
        &[FAST_FUEL, 500_000],
        &[FAST_FUEL, 500_000, 5_000_000, 50_000_000, DEEP_FUEL],
    )
}

/// Deep-only Strong-CBV `HoleReturn` search: identical to [`find_hole_return_nodes_deep`] minus
/// the `FAST_FUEL` tier (lossless when [`find_hole_return_nodes`] already ran and failed, since
/// the BFS entry schedule is budget-independent).
pub fn find_hole_return_nodes_deep_only(tree: &[Node]) -> Option<HoleReturnCert> {
    if !is_lambda_i_nodes(tree) {
        return None;
    }
    let prog = compile_term(&nodes_to_scheme_term(tree)?)?;
    solve_strong_cbv(
        &prog,
        &[500_000],
        &[500_000, 5_000_000, 50_000_000, DEEP_FUEL],
    )
}

/// Convenience fast-tier wrapper over a closed BLC bitstring.
pub fn find_hole_return_blc(bits: &str) -> Option<HoleReturnCert> {
    find_hole_return_nodes(&parse_blc(bits)?)
}

/// Convenience deep-tier wrapper over a closed BLC bitstring.
pub fn find_hole_return_blc_deep(bits: &str) -> Option<HoleReturnCert> {
    find_hole_return_nodes_deep(&parse_blc(bits)?)
}
