//! Zero-allocation flat-preorder safe marking table and periodic complete-development prover.
//!
//! Uses a two-tier search plan:
//! - Tier 1 (`short = true`): frequency-ranked prefix (`width = 32`, fuel `cap = 256`) + cheap
//!   development periods.
//! - Tier 2 (`short = false`): suffix tables (`cap = 128`), full-budget retry (`10_000`) for
//!   fuel-exhausted candidates, and periodic complete development cycles up to 64 rounds.

use crate::cert::DivergenceCert;
use crate::tables::{self, Table, DEFAULT_TABLE_ORDER};
use crate::trap::ProofKind;
use limb_codec::{lid, Node, APP};
use smallvec::SmallVec;
use std::cmp::Reverse;
use std::sync::OnceLock;

const FUEL: u32 = 10_000;
const PREFIX_CAP: u32 = 256;
const SUFFIX_CAP: u32 = 128;
const MAX_BINDER_RUN: u64 = 256;
pub(crate) const MAX_DEV_OPS: usize = 4096;
pub(crate) const MAX_CHECK_OPS: usize = 96;
const MAX_CYCLE_OPS: usize = 512;
const MAX_DEV_ROUNDS: usize = 64;

/// Flat preorder De Bruijn term opcode.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum TermOp {
    Var(usize),
    Lam,
    /// Application node storing the offset to the argument subtree in preorder.
    App(usize),
}

use TermOp::*;

/// Compact 4-byte preorder De Bruijn opcode used internally inside [`Scratch`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
struct Op(u32);

const OP_TAG_SHIFT: u32 = 30;
const OP_PAYLOAD_MASK: u32 = (1 << 30) - 1;

trait Token: Copy + Eq {
    fn mk_lam() -> Self;
    fn mk_var(v: usize) -> Option<Self>;
    fn mk_app(jump: usize) -> Self;
    fn decode(self) -> TermOp;
}

impl Token for TermOp {
    #[inline(always)]
    fn mk_lam() -> Self {
        Lam
    }
    #[inline(always)]
    fn mk_var(v: usize) -> Option<Self> {
        Some(Var(v))
    }
    #[inline(always)]
    fn mk_app(jump: usize) -> Self {
        App(jump)
    }
    #[inline(always)]
    fn decode(self) -> TermOp {
        self
    }
}

impl Token for Op {
    #[inline(always)]
    fn mk_lam() -> Self {
        Self(0)
    }
    #[inline(always)]
    fn mk_var(v: usize) -> Option<Self> {
        u32::try_from(v)
            .ok()
            .filter(|&x| x <= OP_PAYLOAD_MASK)
            .map(|x| Self((1 << OP_TAG_SHIFT) | x))
    }
    #[inline(always)]
    fn mk_app(jump: usize) -> Self {
        debug_assert!(jump <= OP_PAYLOAD_MASK as usize);
        Self((2 << OP_TAG_SHIFT) | (jump as u32))
    }
    #[inline(always)]
    fn decode(self) -> TermOp {
        match self.0 >> OP_TAG_SHIFT {
            0 => Lam,
            1 => Var((self.0 & OP_PAYLOAD_MASK) as usize),
            _ => App((self.0 & OP_PAYLOAD_MASK) as usize),
        }
    }
}

#[inline(always)]
fn env_lookup(env: &[i16], v: usize) -> i16 {
    if v < env.len() {
        env[env.len() - 1 - v]
    } else {
        0
    }
}

/// Verified candidate witness returned by [`Scratch::find`].
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct TableProof {
    pub rounds: usize,
    pub kind: ProofKind,
}

impl TableProof {
    /// Convert into a Lean-serializable [`DivergenceCert`] with empty beta paths.
    pub fn into_cert(self, lid: u64) -> DivergenceCert {
        DivergenceCert {
            lid,
            rounds: self.rounds,
            kind: self.kind,
            paths: Vec::new(),
        }
    }

    /// Format as a Lean `Verify.lean` certificate line `C <lid> <rounds> <idx|-period>`.
    pub fn format_lean_line(&self, lid: u64) -> String {
        match self.kind {
            ProofKind::Table(idx) => format!("C {lid} {} {idx}", self.rounds),
            ProofKind::Periodic(period) => format!("C {lid} {} -{period}", self.rounds),
        }
    }
}

/// Flat contiguous CSR adjacency table for fast backtracking mark checking.
#[derive(Clone, Debug)]
pub struct FastTable {
    num_marks: usize,
    from_off: Box<[u16]>,
    from_edges: Box<[(i16, i16)]>,
    to_off: Box<[u16]>,
    to_edges: Box<[(i16, i16)]>,
    unit_from1: bool,
    to0_only_base: bool,
}

#[inline]
fn has_mark0<T: Token>(t: &[T], env: &[i16], fuel: &mut u32) -> bool {
    let mut pos = 0usize;
    loop {
        if *fuel == 0 {
            return false;
        }
        *fuel -= 1;
        match t[pos].decode() {
            App(_) => pos += 1,
            Var(v) => return env_lookup(env, v) == 0,
            Lam => return false,
        }
    }
}

impl FastTable {
    fn from_rows(max_mark: u32, rows: &[(u32, Option<u32>, u32)]) -> Option<Self> {
        if max_mark > i16::MAX as u32 || rows.len() > u16::MAX as usize {
            return None;
        }
        let num_marks = max_mark as usize + 1;
        let mut from_deg = vec![0u16; num_marks];
        let mut to_deg = vec![0u16; num_marks];
        for &(f, _, b) in rows {
            from_deg[f as usize] += 1;
            to_deg[b as usize] += 1;
        }
        let mut from_off = vec![0u16; num_marks + 1];
        let mut to_off = vec![0u16; num_marks + 1];
        for i in 0..num_marks {
            from_off[i + 1] = from_off[i] + from_deg[i];
            to_off[i + 1] = to_off[i] + to_deg[i];
        }
        let mut from_cur = from_off[..num_marks].to_vec();
        let mut to_cur = to_off[..num_marks].to_vec();
        let mut from_edges = vec![(0i16, 0i16); rows.len()];
        let mut to_edges = vec![(0i16, 0i16); rows.len()];
        for &(f, a, b) in rows {
            let arg = a.map_or(-1i16, |v| v as i16);
            let fi = from_cur[f as usize] as usize;
            from_edges[fi] = (arg, b as i16);
            from_cur[f as usize] += 1;
            let ti = to_cur[b as usize] as usize;
            to_edges[ti] = (f as i16, arg);
            to_cur[b as usize] += 1;
        }
        let unit_from1 = num_marks > 1
            && from_edges[from_off[1] as usize..from_off[2] as usize] == [(0i16, 1i16)];
        let to0_only_base =
            num_marks > 0 && to_edges[to_off[0] as usize..to_off[1] as usize] == [(0i16, -1i16)];
        Some(Self {
            num_marks,
            from_off: from_off.into_boxed_slice(),
            from_edges: from_edges.into_boxed_slice(),
            to_off: to_off.into_boxed_slice(),
            to_edges: to_edges.into_boxed_slice(),
            unit_from1,
            to0_only_base,
        })
    }

    #[inline(always)]
    fn out_edges(&self, m: usize) -> &[(i16, i16)] {
        &self.from_edges[self.from_off[m] as usize..self.from_off[m + 1] as usize]
    }

    #[inline(always)]
    fn in_edges(&self, m: usize) -> &[(i16, i16)] {
        &self.to_edges[self.to_off[m] as usize..self.to_off[m + 1] as usize]
    }

    /// Build a [`FastTable`] from a verified [`Table`].
    pub fn from_table(table: &Table) -> Self {
        Self::from_rows(table.max_mark, &table.rows)
            .expect("table dimensions fit within CSR i16/u16 bounds")
    }

    /// Parse a Lean `T f a b ...` line into a [`FastTable`], verifying `Trap.Safe`.
    pub fn from_lean_line(line: &str) -> Option<Self> {
        let mut iter = line.split_whitespace();
        if iter.next()? != "T" {
            return None;
        }
        let nums: Option<Vec<i32>> = iter.map(|s| s.parse().ok()).collect();
        let nums = nums?;
        if !nums.len().is_multiple_of(3) || nums.is_empty() {
            return None;
        }
        let mut rows = Vec::with_capacity(nums.len() / 3);
        let mut max_mark = 0u32;
        for chunk in nums.as_chunks::<3>().0 {
            let f = u32::try_from(chunk[0]).ok()?;
            let a = if chunk[1] < 0 {
                if chunk[1] != -1 {
                    return None;
                }
                None
            } else {
                let v = chunk[1] as u32;
                max_mark = max_mark.max(v);
                Some(v)
            };
            let b = u32::try_from(chunk[2]).ok()?;
            max_mark = max_mark.max(f).max(b);
            rows.push((f, a, b));
        }
        if !tables::is_safe(&rows) {
            return None;
        }
        Self::from_rows(max_mark, &rows)
    }

    fn has_token<T: Token>(
        &self,
        mut t: &[T],
        env: &mut SmallVec<[i16; 32]>,
        m: i16,
        fuel: &mut u32,
    ) -> bool {
        if *fuel == 0 || m < 0 || (m as usize) >= self.num_marks {
            return false;
        }
        if m == 0 && self.to0_only_base {
            return has_mark0(t, env, fuel);
        }
        if m == 1 && self.unit_from1 && env.is_empty() && matches!(t[0].decode(), Lam) {
            let mut skip = 1usize;
            while skip < t.len() && matches!(t[skip].decode(), Lam) {
                skip += 1;
            }
            if skip == t.len() || *fuel <= skip as u32 {
                *fuel = 0;
                return false;
            }
            *fuel -= skip as u32;
            t = &t[skip..];
        }
        *fuel -= 1;
        match t[0].decode() {
            Var(v) => env_lookup(env, v) == m,
            Lam => {
                m != 0
                    && self.out_edges(m as usize).iter().all(|&(a, b)| {
                        env.push(a);
                        let ok = self.has_token(&t[1..], env, b, fuel);
                        env.pop();
                        ok
                    })
            }
            App(i) => {
                let (lh, rh) = (t[1].decode(), t[i].decode());
                let lvm = match lh {
                    Var(v) => Some(env_lookup(env, v)),
                    _ => None,
                };
                let rvm = match rh {
                    Var(v) => Some(env_lookup(env, v)),
                    _ => None,
                };
                let (mut failed_f, mut passed_f) = (0u64, 0u64);
                for &(f, a) in self.in_edges(m as usize) {
                    if *fuel == 0 {
                        break;
                    }
                    if a >= 0 && ((matches!(rh, Lam) && a == 0) || rvm.is_some_and(|rm| rm != a)) {
                        continue;
                    }
                    let bit = if (f as u16) < 64 { 1u64 << f } else { 0 };
                    if failed_f & bit != 0 {
                        continue;
                    }
                    let left = if passed_f & bit != 0 {
                        true
                    } else {
                        let ok = if let Some(lm) = lvm {
                            *fuel -= 1;
                            lm == f
                        } else if matches!(lh, Lam) && f == 0 {
                            *fuel -= 1;
                            false
                        } else {
                            self.has_token(&t[1..i], env, f, fuel)
                        };
                        if ok {
                            passed_f |= bit;
                        } else if *fuel != 0 {
                            failed_f |= bit;
                        }
                        ok
                    };
                    if left {
                        if a < 0 || rvm.is_some() {
                            return true;
                        }
                        if *fuel == 0 {
                            break;
                        }
                        if self.has_token(&t[i..], env, a, fuel) {
                            return true;
                        }
                    }
                }
                false
            }
        }
    }

    /// Backtracking check for `Marked R env t m` with a bounded step `fuel`.
    #[allow(clippy::ptr_arg)]
    pub fn has(&self, t: &[TermOp], env: &mut Vec<i32>, m: i32, fuel: &mut u32) -> bool {
        if m < 0 || (m as usize) >= self.num_marks {
            return false;
        }
        let mut env16: SmallVec<[i16; 32]> = env.iter().map(|&x| x as i16).collect();
        self.has_token(t, &mut env16, m as i16, fuel)
    }
}

/// Cached [`FastTable`] array mirroring all 461 tables in [`tables::catalog`].
pub fn fast_catalog() -> &'static [FastTable] {
    static CATALOG: OnceLock<Vec<FastTable>> = OnceLock::new();
    CATALOG.get_or_init(|| {
        tables::catalog()
            .iter()
            .map(FastTable::from_table)
            .collect()
    })
}

fn read_term_generic<T: Token>(
    tree: &[Node],
    pos: usize,
    mut depth: u64,
    out: &mut Vec<T>,
) -> Option<()> {
    let n = tree.get(pos)?;
    if n.k > MAX_BINDER_RUN {
        return None;
    }
    depth = depth.checked_add(n.k)?;
    out.extend(std::iter::repeat_n(T::mk_lam(), n.k as usize));
    if n.v == APP {
        let i = out.len();
        out.push(T::mk_app(0));
        read_term_generic(tree, pos + 1, depth, out)?;
        out[i] = T::mk_app(out.len() - i);
        read_term_generic(tree, n.right, depth, out)?;
    } else {
        let idx = usize::try_from(depth.checked_sub(1)?.checked_sub(n.v)?).ok()?;
        out.push(T::mk_var(idx)?);
    }
    Some(())
}

/// Decode a compressed preorder `Node` slice into flat [`TermOp`] tokens.
/// Allows binder runs up to `n.k <= 256`.
pub fn read_term(tree: &[Node], pos: usize, depth: u64, out: &mut Vec<TermOp>) -> Option<()> {
    read_term_generic(tree, pos, depth, out)
}

fn sub_pool<T: Token>(
    pool: &mut Vec<T>,
    pos: usize,
    i: usize,
    arg: Option<usize>,
    lift: usize,
    base: usize,
    max_dev_ops: usize,
) -> Option<()> {
    if pool.len() - base >= max_dev_ops || i > 256 {
        return None;
    }
    match pool[pos].decode() {
        Var(v) => {
            if let Some(a) = arg {
                if v == i {
                    return sub_pool(pool, a, 0, None, i, base, max_dev_ops);
                }
                pool.push(T::mk_var(v - usize::from(v > i))?);
            } else {
                pool.push(T::mk_var(if v >= i { v + lift } else { v })?);
            }
        }
        Lam => {
            pool.push(T::mk_lam());
            sub_pool(pool, pos + 1, i + 1, arg, lift, base, max_dev_ops)?;
        }
        App(j) => {
            let p = pool.len();
            pool.push(T::mk_app(0));
            sub_pool(pool, pos + 1, i, arg, lift, base, max_dev_ops)?;
            pool[p] = T::mk_app(pool.len() - p);
            sub_pool(pool, pos + j, i, arg, lift, base, max_dev_ops)?;
        }
    }
    Some(())
}

fn dev_pool<T: Token>(t: &[T], out: &mut Vec<T>, base: usize, max_dev_ops: usize) -> Option<()> {
    if out.len() - base >= max_dev_ops {
        return None;
    }
    match t[0].decode() {
        Var(_) => out.push(t[0]),
        Lam => {
            out.push(T::mk_lam());
            dev_pool(&t[1..], out, base, max_dev_ops)?;
        }
        App(i) if matches!(t[1].decode(), Lam) => {
            let l_start = out.len();
            dev_pool(&t[2..i], out, l_start, max_dev_ops)?;
            let r_start = out.len();
            dev_pool(&t[i..], out, r_start, max_dev_ops)?;
            let res_start = out.len();
            sub_pool(out, l_start, 0, Some(r_start), 0, res_start, max_dev_ops)?;
            let res_len = out.len() - res_start;
            out.copy_within(res_start.., l_start);
            out.truncate(l_start + res_len);
        }
        App(i) => {
            let p = out.len();
            out.push(T::mk_app(0));
            dev_pool(&t[1..i], out, base, max_dev_ops)?;
            out[p] = T::mk_app(out.len() - p);
            dev_pool(&t[i..], out, base, max_dev_ops)?;
        }
    }
    Some(())
}

/// Compute one complete development (`dev`) over flat preorder [`TermOp`] tokens
/// without per-redex heap allocations.
pub fn dev(t: &[TermOp], out: &mut Vec<TermOp>) -> Option<()> {
    let base = out.len();
    dev_pool(t, out, base, MAX_DEV_OPS)
}

#[inline]
fn has_redex<T: Token>(t: &[T]) -> bool {
    t.windows(2)
        .any(|p| matches!((p[0].decode(), p[1].decode()), (App(_), Lam)))
}

/// Per-round table search schedule; table indices remain immutable.
pub struct Plan<'a> {
    tables: &'a [FastTable],
    order: Vec<Vec<usize>>,
    widths: Vec<usize>,
    pub width: usize,
    pub priority: bool,
}

impl<'a> Plan<'a> {
    /// Build a search plan using the built-in 1B-census frequency-ranked [`DEFAULT_TABLE_ORDER`].
    ///
    /// For 4-round (`rounds == 3`) default plans with `width == 32`, uses adaptive per-round
    /// Tier-1 widths `[32, 32, 16, 16]` (clamped to `tables.len()`).
    pub fn with_default_order(tables: &'a [FastTable], rounds: usize, width: usize) -> Self {
        let len = tables.len();
        let mut base = Vec::with_capacity(len);
        let mut seen = vec![false; len];
        for &id in DEFAULT_TABLE_ORDER {
            if id < len && !seen[id] {
                seen[id] = true;
                base.push(id);
            }
        }
        for (id, &present) in seen.iter().enumerate() {
            if !present {
                base.push(id);
            }
        }
        let levels = rounds.min(MAX_DEV_ROUNDS) + 1;
        let w0 = width.min(len);
        let widths = if levels == 4 && width == 32 {
            vec![32.min(len), 32.min(len), 16.min(len), 16.min(len)]
        } else {
            vec![w0; levels]
        };
        Self {
            tables,
            order: vec![base; levels],
            widths,
            width: w0,
            priority: true,
        }
    }

    /// Build a search plan over the embedded 461-table catalog using [`DEFAULT_TABLE_ORDER`].
    pub fn catalog_default(rounds: usize, width: usize) -> Plan<'static> {
        Plan::with_default_order(fast_catalog(), rounds, width)
    }

    /// Override per-round Tier-1 prefix widths (clamped to `tables.len()`).
    pub fn with_widths(mut self, widths: &[usize]) -> Self {
        let len = self.tables.len();
        for (slot, &w) in self.widths.iter_mut().zip(widths.iter()) {
            *slot = w.min(len);
        }
        if let Some(&first) = self.widths.first() {
            self.width = first;
        }
        self
    }

    /// Tier-1 prefix width for complete-development round `k`.
    #[inline]
    pub fn width_for(&self, round: usize) -> usize {
        self.widths
            .get(round)
            .copied()
            .unwrap_or(self.width)
            .min(self.tables.len())
    }

    /// Build a per-round frequency-ranked search plan from historical `C <lid> <k> <idx>` lines.
    pub fn from_history(
        tables: &'a [FastTable],
        history: &str,
        rounds: usize,
        width: usize,
    ) -> Self {
        let mut freq = vec![vec![0usize; tables.len()]; rounds.min(MAX_DEV_ROUNDS) + 1];
        for line in history.lines().filter(|l| l.starts_with("C ")) {
            let mut fields = line.split_whitespace().skip(2);
            let k = fields.next().and_then(|s| s.parse::<usize>().ok());
            let i = fields.next().and_then(|s| s.parse::<usize>().ok());
            if let (Some(k), Some(i), None) = (k, i, fields.next()) {
                if let Some(f) = freq.get_mut(k).and_then(|row| row.get_mut(i)) {
                    *f += 1;
                }
            }
        }
        let order: Vec<Vec<usize>> = freq
            .into_iter()
            .map(|counts| {
                let mut ids: Vec<_> = (0..tables.len()).collect();
                ids.sort_by_key(|&j| Reverse(counts[j]));
                ids
            })
            .collect();
        let w = width.min(tables.len());
        let widths = vec![w; order.len()];
        Self {
            tables,
            order,
            widths,
            width: w,
            priority: true,
        }
    }

    /// Number of complete-development rounds covered by table checks (inclusive `0..=rounds`).
    pub fn rounds(&self) -> usize {
        self.order.len().saturating_sub(1)
    }
}

/// Reusable per-worker scratch buffers for zero-allocation steady-state proving.
#[derive(Default)]
pub struct Scratch {
    raw: Vec<Node>,
    levels: Vec<Vec<Op>>,
    env: SmallVec<[i16; 32]>,
    retry: Vec<(usize, usize)>,
}

impl Scratch {
    fn slot(&mut self, k: usize) {
        if self.levels.len() <= k {
            self.levels.push(Vec::with_capacity(64));
        }
        self.levels[k].clear();
    }

    fn test(&mut self, plan: &Plan<'_>, k: usize, id: usize, cap: u32) -> bool {
        self.env.clear();
        let mut fuel = cap;
        let ok = plan.tables[id].has_token(&self.levels[k], &mut self.env, 1, &mut fuel);
        if !ok && fuel == 0 && cap < FUEL {
            self.retry.push((k, id));
        }
        ok
    }

    fn retry_exhausted(&mut self, plan: &Plan<'_>) -> Option<TableProof> {
        for i in 0..self.retry.len() {
            let (k, id) = self.retry[i];
            if self.test(plan, k, id, FUEL) {
                return Some(TableProof {
                    rounds: k,
                    kind: ProofKind::Table(id),
                });
            }
        }
        self.retry.clear();
        None
    }

    fn test_slice(
        &mut self,
        plan: &Plan<'_>,
        depth: usize,
        max_check_ops: usize,
        suffix: bool,
        cap: u32,
    ) -> Option<TableProof> {
        for k in 0..depth.min(plan.order.len()) {
            if self.levels[k].len() > max_check_ops {
                continue;
            }
            let w = plan.width_for(k);
            let slice = if suffix {
                &plan.order[k][w..]
            } else {
                &plan.order[k][..w]
            };
            for &id in slice {
                if self.test(plan, k, id, cap) {
                    return Some(TableProof {
                        rounds: k,
                        kind: ProofKind::Table(id),
                    });
                }
            }
        }
        None
    }

    pub(crate) fn load_nodes(&mut self, tree: &[Node]) -> Option<()> {
        self.slot(0);
        read_term_generic(tree, 0, 0, &mut self.levels[0])
    }

    fn build_levels<const TEST_PREFIX: bool>(
        &mut self,
        plan: &Plan<'_>,
        max_check_ops: usize,
        max_dev_ops: usize,
    ) -> Result<TableProof, usize> {
        self.retry.clear();
        let max_cycle_ops = MAX_CYCLE_OPS.max(max_check_ops);
        let mut depth = 0;
        for k in 0..plan.order.len() {
            let t = &self.levels[k];
            if t.len() > max_cycle_ops || !has_redex(t) {
                break;
            }
            if let Some(i) = self.levels[..k].iter().position(|v| v == t) {
                return Ok(TableProof {
                    rounds: i,
                    kind: ProofKind::Periodic(k - i),
                });
            }
            depth = k + 1;
            if TEST_PREFIX && t.len() <= max_check_ops {
                let w = plan.width_for(k);
                for &id in &plan.order[k][..w] {
                    if self.test(plan, k, id, PREFIX_CAP) {
                        return Ok(TableProof {
                            rounds: k,
                            kind: ProofKind::Table(id),
                        });
                    }
                }
            }
            if k + 1 >= plan.order.len() {
                break;
            }
            self.slot(k + 1);
            let (prev, next) = self.levels.split_at_mut(k + 1);
            if dev_pool(&prev[k], &mut next[0], 0, max_dev_ops).is_none() {
                break;
            }
        }
        Err(depth)
    }

    /// Run Tier-1 search over the term already loaded in `levels[0]`.
    /// On `Err(depth)`, `levels[0..depth]` and `retry` stay intact for [`Self::continue_tier2`].
    pub(crate) fn find_tier1_loaded(
        &mut self,
        plan: &Plan<'_>,
        max_check_ops: usize,
        max_dev_ops: usize,
    ) -> Result<TableProof, usize> {
        self.build_levels::<true>(plan, max_check_ops, max_dev_ops)
    }

    /// Finish Tier-2 search directly from the `levels` and `retry` state left by
    /// [`Self::find_tier1_loaded`] without re-decoding or recomputing developments.
    pub(crate) fn continue_tier2(
        &mut self,
        plan: &Plan<'_>,
        depth: usize,
        max_check_ops: usize,
        max_dev_ops: usize,
    ) -> Option<TableProof> {
        let max_cycle_ops = MAX_CYCLE_OPS.max(max_check_ops);
        if plan.priority {
            if let Some(proof) = self.retry_exhausted(plan) {
                return Some(proof);
            }
        }
        if let Some(proof) = self.test_slice(plan, depth, max_check_ops, true, SUFFIX_CAP) {
            return Some(proof);
        }
        if let Some(proof) = self.retry_exhausted(plan) {
            return Some(proof);
        }
        if depth != plan.order.len() {
            return None;
        }
        self.find_cycles(depth, max_cycle_ops, max_dev_ops)
    }

    pub(crate) fn find_loaded(
        &mut self,
        plan: &Plan<'_>,
        short: bool,
        max_check_ops: usize,
        max_dev_ops: usize,
    ) -> Option<TableProof> {
        match self.find_tier1_loaded(plan, max_check_ops, max_dev_ops) {
            Ok(proof) => Some(proof),
            Err(_) if short => None,
            Err(depth) => self.continue_tier2(plan, depth, max_check_ops, max_dev_ops),
        }
    }

    fn find_cycles(
        &mut self,
        depth: usize,
        max_cycle_ops: usize,
        max_dev_ops: usize,
    ) -> Option<TableProof> {
        for k in depth..=MAX_DEV_ROUNDS {
            self.slot(k);
            let (prev, next) = self.levels.split_at_mut(k);
            dev_pool(&prev[k - 1], &mut next[0], 0, max_dev_ops)?;
            let t = &next[0];
            if t.len() > max_cycle_ops || !has_redex(t) {
                return None;
            }
            if let Some(i) = prev.iter().position(|v| v == t) {
                return Some(TableProof {
                    rounds: i,
                    kind: ProofKind::Periodic(k - i),
                });
            }
        }
        None
    }

    /// Search for a safe-table or periodic-development divergence proof directly from a
    /// pre-decoded preorder `tree` slice without decoding a LID.
    ///
    /// When `short` is `true`, only Tier 1 (the per-round prefix tables with `cap = 256`
    /// and early development cycles) is attempted.
    pub fn find_nodes(
        &mut self,
        tree: &[Node],
        plan: &Plan<'_>,
        short: bool,
    ) -> Option<TableProof> {
        self.load_nodes(tree)?;
        self.find_loaded(plan, short, MAX_CHECK_OPS, MAX_DEV_OPS)
    }

    /// Pass-2 search from a pre-decoded preorder `tree` slice when Tier-1 (`short = true`)
    /// already ran and returned `None`: skips redoing the Pass-1 prefix at `PREFIX_CAP`,
    /// checks suffix tables first, retries fuel-exhausted tables (including prefix at full
    /// `FUEL`), and finishes periodic development cycle detection.
    pub fn find_tier2_nodes(&mut self, tree: &[Node], plan: &Plan<'_>) -> Option<TableProof> {
        self.load_nodes(tree)?;
        let depth = match self.build_levels::<false>(plan, MAX_CHECK_OPS, MAX_DEV_OPS) {
            Ok(proof) => return Some(proof),
            Err(d) => d,
        };
        if let Some(proof) = self.test_slice(plan, depth, MAX_CHECK_OPS, true, SUFFIX_CAP) {
            return Some(proof);
        }
        if let Some(proof) = self.retry_exhausted(plan) {
            return Some(proof);
        }
        if let Some(proof) = self.test_slice(plan, depth, MAX_CHECK_OPS, false, PREFIX_CAP) {
            return Some(proof);
        }
        if let Some(proof) = self.retry_exhausted(plan) {
            return Some(proof);
        }
        if depth != plan.order.len() {
            return None;
        }
        self.find_cycles(depth, MAX_CYCLE_OPS, MAX_DEV_OPS)
    }

    /// Search for a safe-table or periodic-development divergence proof for closed `lid`
    /// with custom deep `max_check_ops` and `max_dev_ops` budgets.
    pub fn find_deep(
        &mut self,
        lid: u64,
        plan: &Plan<'_>,
        max_check_ops: usize,
        max_dev_ops: usize,
    ) -> Option<TableProof> {
        lid::decode(lid, 0, &mut self.raw)?;
        self.slot(0);
        read_term_generic(&self.raw, 0, 0, &mut self.levels[0])?;
        self.find_loaded(plan, false, max_check_ops, max_dev_ops)
    }

    /// Search for a safe-table or periodic-development divergence proof for closed `lid`.
    ///
    /// When `short` is `true`, only Tier 1 (the per-round prefix tables with `cap = 256`
    /// and early development cycles) is attempted. Returning `None` never implies normalization.
    pub fn find(&mut self, lid: u64, plan: &Plan<'_>, short: bool) -> Option<TableProof> {
        lid::decode(lid, 0, &mut self.raw)?;
        self.slot(0);
        read_term_generic(&self.raw, 0, 0, &mut self.levels[0])?;
        self.find_loaded(plan, short, MAX_CHECK_OPS, MAX_DEV_OPS)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ordered_search_preserves_coverage() {
        let history =
            "T 1 0 1 0 -1 0 0 1 1 0 1 2 2 2 1\nT 1 0 1 0 -1 0 0 1 1 0 1 2 2 2 1 2 2 2\nC 441 0 1";
        let tables: Vec<_> = history
            .lines()
            .take(2)
            .map(|l| FastTable::from_lean_line(l).unwrap())
            .collect();
        let mut work = Scratch::default();
        for width in [0, 1, 2] {
            let mut plan = Plan::from_history(&tables, history, 3, width);
            for n in (0..4096).chain([21185, 735_273, 16_778_498]) {
                let short = work.find(n, &plan, true);
                let result = work.find(n, &plan, false);
                plan.priority = false;
                let historical = work.find(n, &plan, false);
                plan.priority = true;
                assert_eq!(historical.is_some(), result.is_some(), "LID {n}");
                if short.is_some() {
                    assert_eq!(short, result);
                }
                if n == 441 && width > 0 {
                    assert_eq!(
                        result,
                        Some(TableProof {
                            rounds: 0,
                            kind: ProofKind::Table(1),
                        })
                    );
                }
            }
        }
    }

    #[test]
    fn exhausted_prefix_can_change_witness() {
        let tables = [
            FastTable::from_lean_line(
                "T 1 0 1 0 -1 0 0 1 1 0 1 2 3 -1 3 4 -1 3 5 -1 3 3 -1 4 4 -1 4 5 -1 4 3 -1 5 4 -1 5 5 -1 5 3 -1 1 4 -1 1 5 -1 1 2 2 1 2 2 2",
            )
            .unwrap(),
            FastTable::from_lean_line(
                "T 1 0 1 0 -1 0 0 1 1 0 1 2 0 1 3 0 1 4 2 4 1 2 4 2 3 2 1 4 4 2",
            )
            .unwrap(),
        ];
        let mut plan = Plan::from_history(&tables, "", 3, 1);
        let mut work = Scratch::default();
        let n = 974_332_833;
        assert_eq!(work.find(n, &plan, true), None);
        assert_eq!(
            work.find(n, &plan, false),
            Some(TableProof {
                rounds: 0,
                kind: ProofKind::Table(0),
            })
        );
        plan.priority = false;
        assert_eq!(
            work.find(n, &plan, false),
            Some(TableProof {
                rounds: 0,
                kind: ProofKind::Table(1),
            })
        );
        plan.priority = true;
        assert_eq!(work.find(0, &plan, false), None);
        assert_eq!(
            work.find(n, &plan, false),
            Some(TableProof {
                rounds: 0,
                kind: ProofKind::Table(0),
            })
        );
    }

    #[test]
    fn default_plan_proves_known_divergences_and_rejects_normals() {
        let plan = Plan::catalog_default(3, 32);
        let mut work = Scratch::default();
        for n in [441, 1521, 3033, 735_273, 397_160_083] {
            assert!(
                work.find(n, &plan, false).is_some(),
                "expected fast proof for LID {n}"
            );
        }
        for n in [0, 1, 2, 13, 17, 21185, 951_705] {
            assert!(
                work.find(n, &plan, false).is_none(),
                "soundness violation: proved normalizing LID {n}"
            );
        }
    }
}
