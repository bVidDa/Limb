//! High-throughput bounded-memory interval processing and range census.
//!
//! Uses `limb-arith` 1-step affine projections, a 512-slot per-block destination cache,
//! and a read-only 2-byte `Cost` seed prefix shared across workers.
//! Parallelizes via Rayon on native targets and falls back seamlessly to sequential on `wasm32`.

use crate::{Engine, Limits, Rank, ResultRow, Status};
use limb_codec::{edges, lid, Node, APP};
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Plain,
    Lid,
    Batch,
    Parallel,
}

const BLOCK: usize = 65_536;
const SLOTS: usize = 512;

#[derive(Clone, Copy)]
struct Cost(u16);

impl Cost {
    const SAT: u16 = u16::MAX >> 2;
    fn new(status: Status, steps: u64) -> Self {
        Self(((steps.min(u64::from(Self::SAT)) as u16) << 2) | status as u16)
    }
}

trait Row: Send + Sync + Clone {
    type Target: Copy + TryFrom<u64> + Eq + Into<u64>;
    const NONE: Self::Target;
    fn status(&self) -> Status;
    fn resolve(engine: &mut Engine, n: u64, limits: Limits, mode: Mode) -> Option<Self>;
    fn reuse(self, budget: u64) -> Option<Self>;
}

impl Row for ResultRow {
    type Target = u64;
    const NONE: u64 = u64::MAX;

    #[inline]
    fn status(&self) -> Status {
        self.status
    }

    #[inline]
    fn resolve(engine: &mut Engine, n: u64, limits: Limits, mode: Mode) -> Option<Self> {
        if mode == Mode::Plain {
            engine.plain(&Rank::Small(n), limits)
        } else {
            engine.normalize(&Rank::Small(n), limits)
        }
    }

    #[inline]
    fn reuse(self, budget: u64) -> Option<Self> {
        (self.status == Status::Normal && self.steps < budget).then(|| Self {
            steps: self.steps + 1,
            ..self
        })
    }
}

impl Row for Cost {
    type Target = u32;
    const NONE: u32 = u32::MAX;

    #[inline]
    fn status(&self) -> Status {
        [Status::Normal, Status::Steps, Status::Nodes, Status::Cycle][(self.0 & 3) as usize]
    }

    #[inline]
    fn resolve(engine: &mut Engine, n: u64, limits: Limits, _: Mode) -> Option<Self> {
        let (status, steps) = engine.classify(n, limits)?;
        Some(Self::new(status, steps))
    }

    #[inline]
    fn reuse(self, budget: u64) -> Option<Self> {
        (self.status() == Status::Normal
            && self.0 >> 2 < Self::SAT
            && u64::from(self.0 >> 2) < budget)
            .then(|| Self(self.0 + 4))
    }
}

#[allow(clippy::too_many_arguments)]
fn block_into<R: Row>(
    start: u64,
    len: usize,
    limits: Limits,
    mode: Mode,
    seed: &[R],
    engine: &mut Engine,
    targets: &mut Vec<R::Target>,
    rows: &mut Vec<R>,
) -> Option<()> {
    let use_proj = matches!(mode, Mode::Batch | Mode::Parallel)
        && limits.context == 0
        && limits.steps > 0
        && len >= 1024;
    rows.clear();
    rows.reserve(len);
    if !use_proj {
        for i in 0..len {
            rows.push(R::resolve(engine, start + i as u64, limits, mode)?);
        }
        return Some(());
    }
    limb_arith::project_into_buf(start, len, R::NONE, targets);
    let proj = &targets[..len];
    let mut normal = [0usize; SLOTS];
    for (i, &raw_y) in proj.iter().enumerate() {
        let n = start + i as u64;
        if raw_y != R::NONE {
            let y: u64 = raw_y.into();
            if y != n {
                let prev = if y >= start && y < n {
                    rows.get((y - start) as usize)
                } else {
                    seed.get(usize::try_from(y).ok()?)
                };
                let prior = match prev {
                    Some(r) => r.clone().reuse(limits.steps),
                    None => {
                        let slot = &mut normal[y as usize & (SLOTS - 1)];
                        if *slot != 0 && proj[*slot - 1] == raw_y {
                            rows.push(rows[*slot - 1].clone());
                            continue;
                        }
                        let row = R::resolve(
                            engine,
                            y,
                            Limits {
                                steps: limits.steps - 1,
                                ..limits
                            },
                            mode,
                        )
                        .and_then(|r| r.reuse(limits.steps));
                        if row.is_some() {
                            *slot = i + 1;
                        }
                        row
                    }
                };
                if let Some(r) = prior {
                    rows.push(r);
                    continue;
                }
            }
        }
        rows.push(R::resolve(engine, n, limits, mode)?);
    }
    Some(())
}

fn block<R: Row>(start: u64, len: usize, limits: Limits, mode: Mode, seed: &[R]) -> Option<Vec<R>> {
    let mut engine = Engine::default();
    let mut targets = Vec::new();
    let mut rows = Vec::with_capacity(len);
    block_into(
        start,
        len,
        limits,
        mode,
        seed,
        &mut engine,
        &mut targets,
        &mut rows,
    )?;
    Some(rows)
}

/// Direct 1-step negative link `(lid, target, compressed_path)` short-circuited during scan.
pub type DirectLink = (u64, u64, &'static str);

fn catalog_path_pool() -> &'static [&'static str] {
    static PATHS: OnceLock<Vec<&'static str>> = OnceLock::new();
    PATHS.get_or_init(|| {
        let mut paths: Vec<&'static str> = limb_arith::catalog_with_paths()
            .iter()
            .map(|&(_, p)| p)
            .collect();
        paths.sort_unstable();
        paths.dedup();
        paths
    })
}

fn lazy_redex_path(n: u64, y: u64, tree: &mut Vec<Node>) -> Option<&'static str> {
    if let Some((sy, path)) = limb_arith::shortcut_with_path(n) {
        if sy == y {
            return Some(path);
        }
    }
    lid::decode(n, 0, tree)?;
    let pos = edges::first_redex(tree)?;
    if pos == 0 {
        return Some("r");
    }
    let mut buf = [0u8; 64];
    let mut len = 0usize;
    let mut i = 0usize;
    while i < pos {
        let node = *tree.get(i)?;
        if node.v != APP || node.right <= i || len >= buf.len() {
            return None;
        }
        if pos < node.right {
            buf[len] = b'0';
            i += 1;
        } else {
            buf[len] = b'1';
            i = node.right;
        }
        len += 1;
    }
    let path = std::str::from_utf8(&buf[..len]).ok()?;
    let pool = catalog_path_pool();
    pool.binary_search(&path).ok().map(|idx| pool[idx])
}

#[allow(clippy::too_many_arguments)]
fn block_scan_cost<const FILTER: bool>(
    start: u64,
    len: usize,
    limits: Limits,
    mode: Mode,
    seed: &[Cost],
    engine: &mut Engine,
    targets: &mut Vec<u32>,
    tree_buf: &mut Vec<Node>,
    rows: &mut Vec<Cost>,
    is_known_neg: &(impl Fn(u64) -> bool + Sync),
) -> Option<(Scan, Vec<DirectLink>)> {
    let use_proj = matches!(mode, Mode::Batch | Mode::Parallel)
        && limits.context == 0
        && limits.steps > 0
        && len >= 1024;
    rows.clear();
    rows.reserve(len);
    let mut scan = Scan::default();
    let mut direct_links = Vec::new();
    if !use_proj {
        for i in 0..len {
            let n = start + i as u64;
            let cost = Cost::resolve(engine, n, limits, mode)?;
            let status = cost.status();
            rows.push(cost);
            scan.counts[status as usize] += 1;
            if status != Status::Normal {
                scan.exceptions.push((n, status));
            }
        }
        return Some((scan, direct_links));
    }
    limb_arith::project_into_buf(start, len, u32::MAX, targets);
    let proj = &targets[..len];
    let mut normal = [0usize; SLOTS];
    for (i, &y32) in proj.iter().enumerate() {
        let n = start + i as u64;
        if y32 != u32::MAX {
            let y = u64::from(y32);
            if y != n {
                let prev = if y >= start && y < n {
                    rows.get((y - start) as usize).copied()
                } else {
                    usize::try_from(y)
                        .ok()
                        .and_then(|idx| seed.get(idx).copied())
                };
                if let Some(r) = prev {
                    if let Some(reused) = r.reuse(limits.steps) {
                        rows.push(reused);
                        scan.counts[Status::Normal as usize] += 1;
                        continue;
                    }
                    if FILTER && y < n && is_known_neg(y) {
                        if let Some(path) = lazy_redex_path(n, y, tree_buf) {
                            rows.push(Cost::new(Status::Cycle, 0));
                            scan.counts[Status::Cycle as usize] += 1;
                            direct_links.push((n, y, path));
                            continue;
                        }
                    }
                } else {
                    let slot = &mut normal[y as usize & (SLOTS - 1)];
                    if *slot != 0 && proj[*slot - 1] == y32 {
                        let reused = rows[*slot - 1];
                        rows.push(reused);
                        scan.counts[Status::Normal as usize] += 1;
                        continue;
                    }
                    if FILTER && y < n && is_known_neg(y) {
                        if let Some(path) = lazy_redex_path(n, y, tree_buf) {
                            rows.push(Cost::new(Status::Cycle, 0));
                            scan.counts[Status::Cycle as usize] += 1;
                            direct_links.push((n, y, path));
                            continue;
                        }
                    }
                    if let Some(reused) = Cost::resolve(
                        engine,
                        y,
                        Limits {
                            steps: limits.steps - 1,
                            ..limits
                        },
                        mode,
                    )
                    .and_then(|r| r.reuse(limits.steps))
                    {
                        *slot = i + 1;
                        rows.push(reused);
                        scan.counts[Status::Normal as usize] += 1;
                        continue;
                    }
                }
            }
        }
        let cost = Cost::resolve(engine, n, limits, mode)?;
        let status = cost.status();
        rows.push(cost);
        scan.counts[status as usize] += 1;
        if status != Status::Normal {
            scan.exceptions.push((n, status));
        }
    }
    Some((scan, direct_links))
}

fn valid(start: u64, len: usize) -> Option<()> {
    start.checked_add(len.saturating_sub(1) as u64)?;
    Some(())
}

pub fn interval(start: u64, len: usize, limits: Limits) -> Option<Vec<ResultRow>> {
    parallel(start, len, limits)
}

fn parallel<R: Row>(start: u64, len: usize, limits: Limits) -> Option<Vec<R>> {
    valid(start, len)?;
    if len <= BLOCK {
        return block(start, len, limits, Mode::Batch, &[]);
    }
    let parts = ordered_parts(start, len, limits)?;
    let mut output = Vec::with_capacity(len);
    for part in parts {
        output.extend(part);
    }
    Some(output)
}

/// Return interval results as ordered contiguous blocks without flattening.
pub fn interval_parts(start: u64, len: usize, limits: Limits) -> Option<Vec<Vec<ResultRow>>> {
    valid(start, len)?;
    ordered_parts(start, len, limits)
}

fn ordered_parts<R: Row>(start: u64, len: usize, limits: Limits) -> Option<Vec<Vec<R>>> {
    let run_chunk = |j: usize| {
        let i = j * BLOCK;
        block(
            start + i as u64,
            BLOCK.min(len - i),
            limits,
            Mode::Parallel,
            &[],
        )
    };
    #[cfg(not(target_arch = "wasm32"))]
    let parts: Vec<Option<Vec<R>>> = (0..len.div_ceil(BLOCK))
        .into_par_iter()
        .map(run_chunk)
        .collect();
    #[cfg(target_arch = "wasm32")]
    let parts: Vec<Option<Vec<R>>> = (0..len.div_ceil(BLOCK)).map(run_chunk).collect();
    parts.into_iter().collect()
}

pub fn first_steps(start: u64, len: usize, ctx: u64) -> Option<Vec<Option<Rank>>> {
    valid(start, len)?;
    let targets = if ctx == 0 && len >= 1024 {
        limb_arith::project(start, len)
    } else {
        Vec::new()
    };
    let mut engine = Engine::default();
    (0..len)
        .map(|i| {
            if let Some(&y) = targets.get(i).filter(|&&y| y != u64::MAX) {
                Some(Some(Rank::Small(y)))
            } else {
                engine.step(&Rank::Small(start + i as u64), ctx)
            }
        })
        .collect()
}

pub fn counts(start: u64, len: usize, limits: Limits, mode: Mode) -> Option<[u64; 4]> {
    if matches!(mode, Mode::Plain | Mode::Lid) {
        return totals::<ResultRow>(start, len, limits, mode);
    }
    totals::<Cost>(start, len, limits, mode)
}

fn seed<R: Row>(start: u64, len: usize, limits: Limits, mode: Mode) -> Option<Vec<R>> {
    valid(start, len)?;
    let prefix = if start == 0
        && limits.context == 0
        && limits.steps != 0
        && (len >= 4 * BLOCK || (mode == Mode::Batch && len >= 2 * BLOCK))
        && matches!(mode, Mode::Batch | Mode::Parallel)
    {
        (len / 12).min(1 << 20)
    } else {
        0
    };
    if prefix > 0 {
        if mode == Mode::Parallel {
            parallel::<R>(0, prefix, limits)
        } else {
            block(0, prefix, limits, mode, &[])
        }
    } else {
        Some(vec![])
    }
}

// Block and seed lengths fit in u32. Independent reductions avoid a serial
// read/modify/write chain on the overwhelmingly common Normal bucket.
#[inline]
fn histogram<R: Row>(rows: &[R]) -> [u64; 4] {
    debug_assert!(rows.len() <= u32::MAX as usize);
    let (mut steps, mut nodes, mut cycles) = (0u32, 0u32, 0u32);
    for row in rows {
        let s = row.status();
        steps += u32::from(s == Status::Steps);
        nodes += u32::from(s == Status::Nodes);
        cycles += u32::from(s == Status::Cycle);
    }
    let normal = rows.len() as u32 - steps - nodes - cycles;
    [normal, steps, nodes, cycles].map(u64::from)
}

fn totals<R: Row>(start: u64, len: usize, limits: Limits, mode: Mode) -> Option<[u64; 4]> {
    let seed = seed::<R>(start, len, limits, mode)?;
    let prefix = seed.len();
    let initial = histogram(&seed);
    let add = |mut a: [u64; 4], b: [u64; 4]| {
        for k in 0..4 {
            a[k] += b[k];
        }
        Some(a)
    };
    // For short sequential scans the shared prefix comes out of the
    // existing block budget. It replaces rows and reduces target storage.
    let chunk_len = if len < 4 * BLOCK {
        BLOCK - prefix
    } else {
        BLOCK
    };
    let mut chunks = 0..(len - prefix).div_ceil(chunk_len);
    #[cfg(not(target_arch = "wasm32"))]
    if mode == Mode::Parallel {
        return add(
            initial,
            chunks
                .into_par_iter()
                .map_init(
                    || (Engine::default(), Vec::<R::Target>::new(), Vec::<R>::new()),
                    |(engine, targets, rows), j| {
                        let i = prefix + j * BLOCK;
                        let begin = start + i as u64;
                        let size = BLOCK.min(len - i);
                        block_into(begin, size, limits, mode, &seed, engine, targets, rows)?;
                        Some(histogram(rows))
                    },
                )
                .try_reduce(|| [0; 4], add)?,
        );
    }
    let (mut engine, mut targets, mut rows) = (Engine::default(), Vec::new(), Vec::new());
    chunks.try_fold(initial, |acc, j| {
        let i = prefix + j * chunk_len;
        let begin = start + i as u64;
        let size = chunk_len.min(len - i);
        block_into(
            begin,
            size,
            limits,
            mode,
            &seed,
            &mut engine,
            &mut targets,
            &mut rows,
        )?;
        add(acc, histogram(&rows))
    })
}

/// Precomputed read-only `Cost` seed prefix (`[0, len)`) reusable across `scan_with_seed` calls.
pub struct ScanSeed {
    rows: Vec<Cost>,
    limits: Limits,
}

fn build_seed_rows(len: usize, limits: Limits, mode: Mode) -> Option<Vec<Cost>> {
    if len == 0 {
        return Some(Vec::new());
    }
    if len <= BLOCK {
        return block::<Cost>(0, len, limits, mode, &[]);
    }
    #[cfg(not(target_arch = "wasm32"))]
    const SEED_PREFIX_CAP: usize = 1 << 21;
    #[cfg(target_arch = "wasm32")]
    const SEED_PREFIX_CAP: usize = 1 << 18;
    let prefix_len = if limits.context == 0 && limits.steps > 0 {
        (len / 12).min(SEED_PREFIX_CAP)
    } else {
        0
    };
    let mut out = if prefix_len > 0 {
        build_seed_rows(prefix_len, limits, mode)?
    } else {
        Vec::new()
    };
    let chunks = 0..(len - prefix_len).div_ceil(BLOCK);
    #[cfg(not(target_arch = "wasm32"))]
    let parts: Vec<Option<Vec<Cost>>> = if mode == Mode::Parallel {
        chunks
            .into_par_iter()
            .map_init(
                || (Engine::default(), Vec::<u32>::new()),
                |(engine, targets), j| {
                    let offset = prefix_len + j * BLOCK;
                    let size = BLOCK.min(len - offset);
                    let mut rows = Vec::with_capacity(size);
                    block_into(
                        offset as u64,
                        size,
                        limits,
                        mode,
                        &out,
                        engine,
                        targets,
                        &mut rows,
                    )?;
                    Some(rows)
                },
            )
            .collect()
    } else {
        let (mut engine, mut targets) = (Engine::default(), Vec::new());
        chunks
            .map(|j| {
                let offset = prefix_len + j * BLOCK;
                let size = BLOCK.min(len - offset);
                let mut rows = Vec::with_capacity(size);
                block_into(
                    offset as u64,
                    size,
                    limits,
                    mode,
                    &out,
                    &mut engine,
                    &mut targets,
                    &mut rows,
                )?;
                Some(rows)
            })
            .collect()
    };
    #[cfg(target_arch = "wasm32")]
    let parts: Vec<Option<Vec<Cost>>> = {
        let (mut engine, mut targets) = (Engine::default(), Vec::new());
        chunks
            .map(|j| {
                let offset = prefix_len + j * BLOCK;
                let size = BLOCK.min(len - offset);
                let mut rows = Vec::with_capacity(size);
                block_into(
                    offset as u64,
                    size,
                    limits,
                    mode,
                    &out,
                    &mut engine,
                    &mut targets,
                    &mut rows,
                )?;
                Some(rows)
            })
            .collect()
    };
    out.reserve(len - out.len());
    for part in parts {
        out.extend(part?);
    }
    Some(out)
}

impl ScanSeed {
    /// Build a reusable 2-byte-per-LID `Cost` seed covering `[0, len)` under `limits`.
    pub fn new(len: usize, limits: Limits, parallel: bool) -> Option<Self> {
        valid(0, len)?;
        let mode = if parallel {
            Mode::Parallel
        } else {
            Mode::Batch
        };
        let rows = build_seed_rows(len, limits, mode)?;
        Some(Self { rows, limits })
    }

    /// Number of LIDs covered by this seed (`[0, len)`).
    #[inline]
    pub fn len(&self) -> usize {
        self.rows.len()
    }

    /// Returns `true` when the seed covers zero LIDs.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    /// Evaluation [`Limits`] under which this seed was computed.
    #[inline]
    pub fn limits(&self) -> Limits {
        self.limits
    }
}

/// Range scan output preserving exact status counts and strictly ascending exceptions.
#[derive(Debug, Default, PartialEq, Eq)]
pub struct Scan {
    pub counts: [u64; 4],
    pub exceptions: Vec<(u64, Status)>,
}

impl Scan {
    fn from_rows(start: u64, rows: &[Cost]) -> Self {
        let mut result = Self::default();
        for (i, row) in rows.iter().enumerate() {
            let status = row.status();
            result.counts[status as usize] += 1;
            if status != Status::Normal {
                result.exceptions.push((start + i as u64, status));
            }
        }
        result
    }

    fn append(&mut self, next: Self) {
        for (count, value) in self.counts.iter_mut().zip(next.counts) {
            *count += value;
        }
        self.exceptions.extend(next.exceptions);
    }
}

fn scan_impl<const FILTER: bool>(
    start: u64,
    len: usize,
    limits: Limits,
    parallel: bool,
    seed_rows: &[Cost],
    is_known_neg: impl Fn(u64) -> bool + Sync,
) -> Option<(Scan, Vec<DirectLink>)> {
    valid(start, len)?;
    let mode = if parallel {
        Mode::Parallel
    } else {
        Mode::Batch
    };
    let overlap_len = if start < seed_rows.len() as u64 {
        len.min(seed_rows.len() - start as usize)
    } else {
        0
    };
    let mut result = if overlap_len > 0 {
        Scan::from_rows(
            start,
            &seed_rows[start as usize..start as usize + overlap_len],
        )
    } else {
        Scan::default()
    };
    let mut direct_links = Vec::new();
    let rem_len = len - overlap_len;
    if rem_len == 0 {
        return Some((result, direct_links));
    }
    let rem_start = start + overlap_len as u64;
    let chunks = 0..rem_len.div_ceil(BLOCK);
    #[cfg(not(target_arch = "wasm32"))]
    if parallel {
        let parts: Vec<_> = chunks
            .into_par_iter()
            .map_init(
                || {
                    (
                        Engine::default(),
                        Vec::<u32>::new(),
                        Vec::<Node>::new(),
                        Vec::<Cost>::new(),
                    )
                },
                |(engine, targets, tree_buf, rows), j| {
                    let offset = j * BLOCK;
                    let begin = rem_start + offset as u64;
                    block_scan_cost::<FILTER>(
                        begin,
                        BLOCK.min(rem_len - offset),
                        limits,
                        mode,
                        seed_rows,
                        engine,
                        targets,
                        tree_buf,
                        rows,
                        &is_known_neg,
                    )
                },
            )
            .collect();
        for part in parts {
            let (s, dl) = part?;
            result.append(s);
            direct_links.extend(dl);
        }
        return Some((result, direct_links));
    }
    let (mut engine, mut targets, mut tree_buf, mut rows) =
        (Engine::default(), Vec::new(), Vec::new(), Vec::new());
    for j in chunks {
        let offset = j * BLOCK;
        let begin = rem_start + offset as u64;
        let (s, dl) = block_scan_cost::<FILTER>(
            begin,
            BLOCK.min(rem_len - offset),
            limits,
            mode,
            seed_rows,
            &mut engine,
            &mut targets,
            &mut tree_buf,
            &mut rows,
            &is_known_neg,
        )?;
        result.append(s);
        direct_links.extend(dl);
    }
    Some((result, direct_links))
}

/// Single-pass census + exception extraction without encoding normal forms.
pub fn scan(start: u64, len: usize, limits: Limits, parallel: bool) -> Option<Scan> {
    let mode = if parallel {
        Mode::Parallel
    } else {
        Mode::Batch
    };
    let seed_rows = seed::<Cost>(start, len, limits, mode)?;
    let (res, _) = scan_impl::<false>(start, len, limits, parallel, &seed_rows, |_| false)?;
    Some(res)
}

/// Single-pass census + exception extraction reusing a precomputed [`ScanSeed`].
pub fn scan_with_seed(
    start: u64,
    len: usize,
    limits: Limits,
    parallel: bool,
    seed: &ScanSeed,
) -> Option<Scan> {
    let seed_rows = if seed.limits == limits {
        seed.rows.as_slice()
    } else {
        &[]
    };
    let (res, _) = scan_impl::<false>(start, len, limits, parallel, seed_rows, |_| false)?;
    Some(res)
}

/// Single-pass census + exception extraction reusing a precomputed [`ScanSeed`] and
/// short-circuiting any projected 1-step target `y < n` for which `is_known_neg(y)` is `true`.
///
/// Sound by Church-Rosser confluence: if `n ->_β y` and `y` is known divergent, `n` cannot
/// normalize and is returned directly in the second tuple element `(lid, target, path)`
/// without running `Machine::evaluate`.
pub fn scan_with_seed_and_filter(
    start: u64,
    len: usize,
    limits: Limits,
    parallel: bool,
    seed: &ScanSeed,
    is_known_neg: impl Fn(u64) -> bool + Sync,
) -> Option<(Scan, Vec<DirectLink>)> {
    let seed_rows = if seed.limits == limits {
        seed.rows.as_slice()
    } else {
        &[]
    };
    scan_impl::<true>(start, len, limits, parallel, seed_rows, is_known_neg)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_seed_matches_independent_rows_at_block_boundaries() {
        for (steps, nodes) in [(0, 3), (4, 3), (256, 4096)] {
            let limits = Limits {
                context: 0,
                steps,
                nodes,
            };
            let mut reference = Engine::default();
            let mut expected = [0; 4];
            let mut prev = 0;
            for len in [100_000, 2 * BLOCK - 1, 2 * BLOCK, 4 * BLOCK - 1, 4 * BLOCK] {
                for n in prev..len {
                    let r = reference.normalize(&Rank::Small(n as u64), limits).unwrap();
                    expected[r.status as usize] += 1;
                }
                prev = len;
                assert_eq!(counts(0, len, limits, Mode::Batch), Some(expected));
            }
        }
    }

    #[test]
    fn golden_census_100k() {
        let limits = Limits {
            context: 0,
            steps: 256,
            nodes: 4096,
        };
        assert_eq!(
            counts(0, 100_000, limits, Mode::Parallel),
            Some([99_332, 515, 0, 153])
        );
    }

    #[test]
    fn bounds_and_ordered_parts() {
        let limits = Limits {
            context: 0,
            steps: 32,
            nodes: 100,
        };
        assert!(interval(u64::MAX, 2, limits).is_none());
        assert!(scan(u64::MAX, 2, limits, true).is_none());
        assert_eq!(scan(0, 0, limits, false), Some(Scan::default()));
        assert_eq!(interval(0, 0, limits), Some(vec![]));
        assert_eq!(counts(0, 1000, limits, Mode::Batch), Some([998, 0, 0, 2]));

        for start in [0, 12 * u64::from(u32::MAX) + 1, u64::MAX - 2 * BLOCK as u64] {
            let parts = interval_parts(start, BLOCK + 1, limits).unwrap();
            let rows = interval(start, BLOCK + 1, limits).unwrap();
            assert_eq!(parts.into_iter().flatten().collect::<Vec<_>>(), rows);
            let mut expected = [0; 4];
            for row in rows {
                expected[row.status as usize] += 1;
            }
            assert_eq!(
                counts(start, BLOCK + 1, limits, Mode::Parallel),
                Some(expected)
            );
        }
    }

    #[test]
    fn short_scan_and_compact_cost() {
        assert_eq!(std::mem::size_of::<Cost>(), 2);
        let last = Cost::new(Status::Normal, u64::from(Cost::SAT - 1));
        assert!(last.reuse(u64::from(Cost::SAT - 1)).is_none());
        let saturated = last.reuse(u64::MAX).unwrap();
        assert!(saturated.reuse(u64::MAX).is_none());
        for status in [Status::Nodes, Status::Steps, Status::Cycle] {
            assert!(Cost::new(status, 0).reuse(1).is_none());
            assert_eq!(Cost::new(status, u64::MAX).status(), status);
        }
        let mut engine = Engine::default();
        for n in (0..2048u64).chain([u64::MAX, u64::MAX - 1, 21_185, 95_000_001]) {
            for (steps, nodes) in [(0, 0), (0, 1), (1, 0), (2, 1), (64, 3), (256, 4096)] {
                let limits = Limits {
                    context: 0,
                    steps,
                    nodes,
                };
                let row = engine.normalize(&Rank::Small(n), limits).unwrap();
                assert_eq!(
                    engine.classify(n, limits),
                    Some((row.status, row.steps)),
                    "n={n} {steps}/{nodes}"
                );
            }
        }
    }

    #[test]
    fn projected_costs_match_scalar() {
        for (context, steps, nodes) in [(0, 0, 3), (0, 1, 0), (0, 4, 3), (0, 64, 4096), (2, 8, 24)]
        {
            let limits = Limits {
                context,
                steps,
                nodes,
            };
            let len = 4 * BLOCK + 37;
            let actual = interval(0, len, limits).unwrap();
            let mut reference = Engine::default();
            let mut expected = [0; 4];
            let mut exceptions = vec![];
            for (id, row) in actual.into_iter().enumerate() {
                let r = reference
                    .normalize(&Rank::Small(id as u64), limits)
                    .unwrap();
                assert_eq!(row, r, "LID {id}, {context}, {steps}, {nodes}");
                expected[row.status as usize] += 1;
                if row.status != Status::Normal {
                    exceptions.push((id as u64, row.status));
                }
            }
            for mode in [Mode::Batch, Mode::Parallel] {
                assert_eq!(counts(0, len, limits, mode), Some(expected));
                let result = scan(0, len, limits, mode == Mode::Parallel).unwrap();
                assert_eq!(result.counts, expected);
                assert_eq!(result.exceptions, exceptions);
            }
        }
    }
}
