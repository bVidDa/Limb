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
use std::cmp::Reverse;
use std::sync::OnceLock;

const FUEL: u32 = 10_000;
const PREFIX_CAP: u32 = 256;
const SUFFIX_CAP: u32 = 128;
const MAX_BINDER_RUN: u64 = 256;
const MAX_DEV_OPS: usize = 4096;
const MAX_CHECK_OPS: usize = 96;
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

/// Compact adjacency table for fast backtracking mark checking.
#[derive(Clone, Debug)]
pub struct FastTable {
    pub from: Vec<Vec<(i32, i32)>>,
    pub to: Vec<Vec<(i32, i32)>>,
}

impl FastTable {
    /// Build a [`FastTable`] from a verified [`Table`].
    pub fn from_table(table: &Table) -> Self {
        let size = table.max_mark as usize + 1;
        let mut from = vec![Vec::new(); size];
        let mut to = vec![Vec::new(); size];
        for &(f, a, b) in &table.rows {
            let arg = a.map_or(-1, |v| v as i32);
            from[f as usize].push((arg, b as i32));
            to[b as usize].push((f as i32, arg));
        }
        Self { from, to }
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
        let size = max_mark as usize + 1;
        let mut from = vec![Vec::new(); size];
        let mut to = vec![Vec::new(); size];
        for (f, a, b) in rows {
            let arg = a.map_or(-1, |v| v as i32);
            from[f as usize].push((arg, b as i32));
            to[b as usize].push((f as i32, arg));
        }
        Some(Self { from, to })
    }

    /// Backtracking check for `Marked R env t m` with a bounded step `fuel`.
    pub fn has(&self, t: &[TermOp], env: &mut Vec<i32>, m: i32, fuel: &mut u32) -> bool {
        if *fuel == 0 || m < 0 || (m as usize) >= self.from.len() {
            return false;
        }
        *fuel -= 1;
        match t[0] {
            Var(v) => {
                let mark = if v < env.len() {
                    env[env.len() - 1 - v]
                } else {
                    0
                };
                mark == m
            }
            Lam => {
                m != 0
                    && self.from[m as usize].iter().all(|&(a, b)| {
                        env.push(a);
                        let ok = self.has(&t[1..], env, b, fuel);
                        env.pop();
                        ok
                    })
            }
            App(i) => {
                for &(f, a) in &self.to[m as usize] {
                    if *fuel == 0 {
                        break;
                    }
                    let left = match t[1] {
                        Var(v) => {
                            *fuel -= 1;
                            let mark = if v < env.len() {
                                env[env.len() - 1 - v]
                            } else {
                                0
                            };
                            mark == f
                        }
                        Lam if f == 0 => {
                            *fuel -= 1;
                            false
                        }
                        _ => self.has(&t[1..i], env, f, fuel),
                    };
                    if left {
                        if a < 0 {
                            return true;
                        }
                        if *fuel == 0 {
                            break;
                        }
                        let right = match t[i] {
                            Var(v) => {
                                *fuel -= 1;
                                let mark = if v < env.len() {
                                    env[env.len() - 1 - v]
                                } else {
                                    0
                                };
                                mark == a
                            }
                            Lam if a == 0 => {
                                *fuel -= 1;
                                false
                            }
                            _ => self.has(&t[i..], env, a, fuel),
                        };
                        if right {
                            return true;
                        }
                    }
                }
                false
            }
        }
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

/// Decode a compressed preorder `Node` slice into flat [`TermOp`] tokens.
/// Allows binder runs up to `n.k <= 256`.
pub fn read_term(tree: &[Node], pos: usize, mut depth: u64, out: &mut Vec<TermOp>) -> Option<()> {
    let n = tree.get(pos)?;
    if n.k > MAX_BINDER_RUN {
        return None;
    }
    depth = depth.checked_add(n.k)?;
    out.extend(std::iter::repeat_n(Lam, n.k as usize));
    if n.v == APP {
        let i = out.len();
        out.push(App(0));
        read_term(tree, pos + 1, depth, out)?;
        out[i] = App(out.len() - i);
        read_term(tree, n.right, depth, out)?;
    } else {
        let idx = usize::try_from(depth.checked_sub(1)?.checked_sub(n.v)?).ok()?;
        out.push(Var(idx));
    }
    Some(())
}

fn sub_pool(
    pool: &mut Vec<TermOp>,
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
    match pool[pos] {
        Var(v) => {
            if let Some(a) = arg {
                if v == i {
                    return sub_pool(pool, a, 0, None, i, base, max_dev_ops);
                }
                pool.push(Var(v - usize::from(v > i)));
            } else {
                pool.push(Var(if v >= i { v + lift } else { v }));
            }
        }
        Lam => {
            pool.push(Lam);
            sub_pool(pool, pos + 1, i + 1, arg, lift, base, max_dev_ops)?;
        }
        App(j) => {
            let p = pool.len();
            pool.push(App(0));
            sub_pool(pool, pos + 1, i, arg, lift, base, max_dev_ops)?;
            pool[p] = App(pool.len() - p);
            sub_pool(pool, pos + j, i, arg, lift, base, max_dev_ops)?;
        }
    }
    Some(())
}

fn dev_pool(t: &[TermOp], out: &mut Vec<TermOp>, base: usize, max_dev_ops: usize) -> Option<()> {
    if out.len() - base >= max_dev_ops {
        return None;
    }
    match t[0] {
        Var(v) => out.push(Var(v)),
        Lam => {
            out.push(Lam);
            dev_pool(&t[1..], out, base, max_dev_ops)?;
        }
        App(i) if t[1] == Lam => {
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
            out.push(App(0));
            dev_pool(&t[1..i], out, base, max_dev_ops)?;
            out[p] = App(out.len() - p);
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
fn has_redex(t: &[TermOp]) -> bool {
    t.windows(2).any(|p| matches!(p, [App(_), Lam]))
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
    levels: Vec<Vec<TermOp>>,
    env: Vec<i32>,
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
        let ok = plan.tables[id].has(&self.levels[k], &mut self.env, 1, &mut fuel);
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

    fn find_loaded(
        &mut self,
        plan: &Plan<'_>,
        short: bool,
        max_check_ops: usize,
        max_dev_ops: usize,
    ) -> Option<TableProof> {
        self.retry.clear();
        let max_cycle_ops = MAX_CYCLE_OPS.max(max_check_ops);
        let mut depth = 0;
        for k in 0..plan.order.len() {
            let t = &self.levels[k];
            if t.len() > max_cycle_ops || !has_redex(t) {
                break;
            }
            if let Some(i) = self.levels[..k].iter().position(|v| v == t) {
                return Some(TableProof {
                    rounds: i,
                    kind: ProofKind::Periodic(k - i),
                });
            }
            depth = k + 1;
            let w = plan.width_for(k);
            if t.len() <= max_check_ops {
                for &id in &plan.order[k][..w] {
                    if self.test(plan, k, id, PREFIX_CAP) {
                        return Some(TableProof {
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
        if short {
            return None;
        }
        if plan.priority {
            if let Some(proof) = self.retry_exhausted(plan) {
                return Some(proof);
            }
        }
        for k in 0..depth.min(plan.order.len()) {
            if self.levels[k].len() > max_check_ops {
                continue;
            }
            let w = plan.width_for(k);
            for &id in &plan.order[k][w..] {
                if self.test(plan, k, id, SUFFIX_CAP) {
                    return Some(TableProof {
                        rounds: k,
                        kind: ProofKind::Table(id),
                    });
                }
            }
        }
        if let Some(proof) = self.retry_exhausted(plan) {
            return Some(proof);
        }
        if depth != plan.order.len() {
            return None;
        }
        self.find_cycles(depth, max_cycle_ops, max_dev_ops)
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
        self.slot(0);
        read_term(tree, 0, 0, &mut self.levels[0])?;
        self.find_loaded(plan, short, MAX_CHECK_OPS, MAX_DEV_OPS)
    }

    /// Pass-2 search from a pre-decoded preorder `tree` slice when Tier-1 (`short = true`)
    /// already ran and returned `None`: skips redoing the Pass-1 prefix at `PREFIX_CAP`,
    /// checks suffix tables first, retries fuel-exhausted tables (including prefix at full
    /// `FUEL`), and finishes periodic development cycle detection.
    pub fn find_tier2_nodes(&mut self, tree: &[Node], plan: &Plan<'_>) -> Option<TableProof> {
        self.retry.clear();
        self.slot(0);
        read_term(tree, 0, 0, &mut self.levels[0])?;
        let mut depth = 0;
        for k in 0..plan.order.len() {
            let t = &self.levels[k];
            if t.len() > MAX_CYCLE_OPS || !has_redex(t) {
                break;
            }
            if let Some(i) = self.levels[..k].iter().position(|v| v == t) {
                return Some(TableProof {
                    rounds: i,
                    kind: ProofKind::Periodic(k - i),
                });
            }
            depth = k + 1;
            if k + 1 >= plan.order.len() {
                break;
            }
            self.slot(k + 1);
            let (prev, next) = self.levels.split_at_mut(k + 1);
            if dev_pool(&prev[k], &mut next[0], 0, MAX_DEV_OPS).is_none() {
                break;
            }
        }
        for k in 0..depth.min(plan.order.len()) {
            if self.levels[k].len() > MAX_CHECK_OPS {
                continue;
            }
            let w = plan.width_for(k);
            for &id in &plan.order[k][w..] {
                if self.test(plan, k, id, SUFFIX_CAP) {
                    return Some(TableProof {
                        rounds: k,
                        kind: ProofKind::Table(id),
                    });
                }
            }
        }
        if let Some(proof) = self.retry_exhausted(plan) {
            return Some(proof);
        }
        // Catch any prefix table that exhausted PREFIX_CAP during Pass 1 without burning
        // full FUEL on prefix tables that fail fast.
        for k in 0..depth.min(plan.order.len()) {
            if self.levels[k].len() > MAX_CHECK_OPS {
                continue;
            }
            let w = plan.width_for(k);
            for &id in &plan.order[k][..w] {
                if self.test(plan, k, id, PREFIX_CAP) {
                    return Some(TableProof {
                        rounds: k,
                        kind: ProofKind::Table(id),
                    });
                }
            }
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
        read_term(&self.raw, 0, 0, &mut self.levels[0])?;
        self.find_loaded(plan, false, max_check_ops, max_dev_ops)
    }

    /// Search for a safe-table or periodic-development divergence proof for closed `lid`.
    ///
    /// When `short` is `true`, only Tier 1 (the per-round prefix tables with `cap = 256`
    /// and early development cycles) is attempted. Returning `None` never implies normalization.
    pub fn find(&mut self, lid: u64, plan: &Plan<'_>, short: bool) -> Option<TableProof> {
        lid::decode(lid, 0, &mut self.raw)?;
        self.slot(0);
        read_term(&self.raw, 0, 0, &mut self.levels[0])?;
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
            FastTable::from_lean_line("T 1 0 1 0 -1 0 0 1 1 0 1 2 2 2 1 2 2 2").unwrap(),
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
