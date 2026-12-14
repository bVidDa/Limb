//! Bounded evaluation accelerated by compiled multi-step affine families (`limb_arith::Compiler`).

use crate::{batch, Engine, Limits, Rank, ResultRow, Status};
use limb_arith::Compiler;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;

fn resume(
    engine: &mut Engine,
    n: u64,
    jump: Option<(u64, usize, usize)>,
    limits: Limits,
) -> Option<ResultRow> {
    if let Some((y, k, _)) = jump {
        let steps = k as u64;
        if let Some(mut result) = engine.normalize(
            &Rank::Small(y),
            Limits {
                steps: limits.steps - steps,
                ..limits
            },
        ) {
            // Only complete normal forms may add the compiled prefix step count.
            if result.status == Status::Normal {
                result.steps += steps;
                return Some(result);
            }
        }
    }
    engine.normalize(&Rank::Small(n), limits)
}

/// Normalize a single `u64` rank using compiled affine jumps when `limits.context == 0`.
pub fn normalize(
    compiler: &Compiler,
    engine: &mut Engine,
    n: u64,
    limits: Limits,
) -> Option<ResultRow> {
    let jump = if limits.context == 0 {
        compiler.jump(n, usize::try_from(limits.steps).unwrap_or(usize::MAX))
    } else {
        None
    };
    resume(engine, n, jump, limits)
}

/// Normalize an interval `[start, start + len)` using batch-projected compiled affine jumps.
pub fn interval(
    compiler: &Compiler,
    start: u64,
    len: usize,
    limits: Limits,
) -> Option<Vec<ResultRow>> {
    if limits.context != 0 {
        return batch::interval(start, len, limits);
    }
    let jumps = compiler.project(
        start,
        len,
        usize::try_from(limits.steps).unwrap_or(usize::MAX),
    )?;
    #[cfg(not(target_arch = "wasm32"))]
    {
        jumps
            .into_par_iter()
            .enumerate()
            .map_init(Engine::default, |engine, (i, j)| {
                resume(engine, start + i as u64, j, limits)
            })
            .collect()
    }
    #[cfg(target_arch = "wasm32")]
    {
        let mut engine = Engine::default();
        jumps
            .into_iter()
            .enumerate()
            .map(|(i, j)| resume(&mut engine, start + i as u64, j, limits))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compiled_matches_ordinary_including_inconclusive() {
        let c = Compiler::new(1_000, 4, 10_000).unwrap();
        let mut engine = Engine::default();
        for (context, steps, nodes) in [
            (0, 0, 0),
            (0, 1, 1),
            (0, 2, 2),
            (0, 3, 7),
            (0, 17, 200),
            (2, 8, 4),
        ] {
            let limits = Limits {
                context,
                steps,
                nodes,
            };
            let rows = interval(&c, 0, 10_000, limits).unwrap();
            for (i, r) in rows.iter().enumerate() {
                let n = i as u64;
                assert_eq!(
                    &engine.normalize(&Rank::Small(n), limits).unwrap(),
                    r,
                    "{i}"
                );
                assert_eq!(&normalize(&c, &mut engine, n, limits).unwrap(), r);
            }
        }
    }
}
