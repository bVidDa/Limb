//! High-throughput bounded-memory interval processing and range census.
//!
//! Uses `limb-arith` 1-step affine projections, a 128-slot per-block destination cache,
//! and a read-only 2-byte `Cost` seed prefix (up to 2^20 entries) shared across workers.
//! Parallelizes via Rayon on native targets and falls back seamlessly to sequential on `wasm32`.

use crate::{Engine, Limits, Rank, ResultRow, Status};
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Plain,
    Lid,
    Batch,
    Parallel,
}

const BLOCK: usize = 8192;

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

fn block<R: Row>(start: u64, len: usize, limits: Limits, mode: Mode, seed: &[R]) -> Option<Vec<R>> {
    let mut engine = Engine::default();
    let targets = if matches!(mode, Mode::Batch | Mode::Parallel)
        && limits.context == 0
        && limits.steps > 0
        && len >= 1024
    {
        limb_arith::project_into(start, len, R::NONE)
    } else {
        Vec::new()
    };
    const SLOTS: usize = 128;
    let mut normal = [0usize; SLOTS];
    let mut rows: Vec<R> = Vec::with_capacity(len);
    for i in 0..len {
        let n = start + i as u64;
        if let Some(y) = targets
            .get(i)
            .copied()
            .filter(|&y| y != R::NONE)
            .map(Into::<u64>::into)
            .filter(|&y| y != n)
        {
            let prev = if y >= start && y < n {
                rows.get((y - start) as usize)
            } else {
                seed.get(usize::try_from(y).ok()?)
            };
            let prior = match prev {
                Some(r) => r.clone().reuse(limits.steps),
                None => {
                    let slot = &mut normal[y as usize % SLOTS];
                    if *slot != 0 && targets[*slot - 1] == targets[i] {
                        rows.push(rows[*slot - 1].clone());
                        continue;
                    }
                    let row = R::resolve(
                        &mut engine,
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
        rows.push(R::resolve(&mut engine, n, limits, mode)?);
    }
    Some(rows)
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
        && len >= 4 * BLOCK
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

fn totals<R: Row>(start: u64, len: usize, limits: Limits, mode: Mode) -> Option<[u64; 4]> {
    let seed = seed::<R>(start, len, limits, mode)?;
    let prefix = seed.len();
    let mut initial = [0; 4];
    for r in &seed {
        initial[r.status() as usize] += 1;
    }
    let work = |j: usize| {
        let i = prefix + j * BLOCK;
        let mut totals = [0; 4];
        let begin = start + i as u64;
        let size = BLOCK.min(len - i);
        for r in block(begin, size, limits, mode, &seed)? {
            totals[r.status() as usize] += 1;
        }
        Some(totals)
    };
    let add = |mut a: [u64; 4], b: [u64; 4]| {
        for k in 0..4 {
            a[k] += b[k];
        }
        Some(a)
    };
    let chunks = 0..(len - prefix).div_ceil(BLOCK);
    #[cfg(not(target_arch = "wasm32"))]
    if mode == Mode::Parallel {
        return add(
            initial,
            chunks
                .into_par_iter()
                .map(work)
                .try_reduce(|| [0; 4], add)?,
        );
    }
    chunks.map(work).try_fold(initial, |a, b| add(a, b?))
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

/// Single-pass census + exception extraction without encoding normal forms.
pub fn scan(start: u64, len: usize, limits: Limits, parallel: bool) -> Option<Scan> {
    let mode = if parallel {
        Mode::Parallel
    } else {
        Mode::Batch
    };
    let seed = seed::<Cost>(start, len, limits, mode)?;
    let mut result = Scan::from_rows(start, &seed);
    let work = |j: usize| {
        let offset = seed.len() + j * BLOCK;
        let begin = start + offset as u64;
        let rows = block(begin, BLOCK.min(len - offset), limits, mode, &seed)?;
        Some(Scan::from_rows(begin, &rows))
    };
    let chunks = 0..(len - seed.len()).div_ceil(BLOCK);
    #[cfg(not(target_arch = "wasm32"))]
    if parallel {
        let parts: Vec<_> = chunks.into_par_iter().map(work).collect();
        for part in parts {
            result.append(part?);
        }
        return Some(result);
    }
    for part in chunks.map(work) {
        result.append(part?);
    }
    Some(result)
}

#[cfg(test)]
mod tests {
    use super::*;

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
