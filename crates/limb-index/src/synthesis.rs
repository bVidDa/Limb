//! Independent minimum-witness synthesis by range sweep, plus route reconstruction.
//!
//! Witnesses are exact within `(max_steps, max_nodes)` and globally minimal whenever
//! no earlier unresolved origin precedes them (`first_unknown`).

use limb_codec::{edges, lid, Limits, Rank, ResultRow, Status, APP};
use limb_eval::{batch, Engine};
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// `(witnesses_in_target_order, first_unresolved_origin_in_range)`.
pub type Search = (Vec<Option<u64>>, Option<u64>);

const BLOCK: u64 = 8192;

fn record(slot: &AtomicU64, origin: u64) {
    if origin < slot.load(Relaxed) {
        slot.fetch_min(origin, Relaxed);
    }
}

fn read(slot: &AtomicU64) -> Option<u64> {
    let n = slot.load(Relaxed);
    (n != u64::MAX).then_some(n)
}

/// Sweep `[0, stop)` for the smallest closed origin normalizing to each target in `targets`.
pub fn search(targets: &[Rank], stop: u64, max_steps: usize, max_nodes: usize) -> Option<Search> {
    let limits = Limits {
        context: 0,
        steps: max_steps.try_into().ok()?,
        nodes: max_nodes.try_into().ok()?,
    };
    let blocks = usize::try_from(stop.div_ceil(BLOCK)).ok()?;
    let mut minima = HashMap::with_capacity(targets.len());
    // 8 KiB bitset prefilter avoids HashMap lookups for non-target small normal forms.
    let mut present = [0u64; 1024];
    for target in targets {
        if let Rank::Small(n) = target {
            present[(n >> 6) as usize & 1023] |= 1 << (n & 63);
        }
        minima.insert(target, AtomicU64::new(u64::MAX));
    }
    let unknown = AtomicU64::new(u64::MAX);
    let inspect = |origin: u64, row: Option<ResultRow>| match row {
        Some(ResultRow {
            status: Status::Normal,
            rank: Some(target),
            ..
        }) => {
            if let Rank::Small(n) = target {
                if present[(n >> 6) as usize & 1023] & (1 << (n & 63)) == 0 {
                    return;
                }
            }
            if let Some(slot) = minima.get(&target) {
                record(slot, origin);
            }
        }
        Some(ResultRow {
            status: Status::Cycle,
            ..
        }) => {}
        _ => record(&unknown, origin),
    };
    let run_block = |i: usize| {
        let start = i as u64 * BLOCK;
        let len = (stop - start).min(BLOCK) as usize;
        if let Some(rows) = batch::interval(start, len, limits) {
            for (j, row) in rows.into_iter().enumerate() {
                inspect(start + j as u64, Some(row));
            }
        } else {
            let mut engine = Engine::default();
            for j in 0..len {
                let origin = start + j as u64;
                inspect(origin, engine.normalize(&Rank::Small(origin), limits));
            }
        }
    };
    #[cfg(not(target_arch = "wasm32"))]
    (0..blocks).into_par_iter().for_each(run_block);
    #[cfg(target_arch = "wasm32")]
    (0..blocks).for_each(run_block);

    let results = targets.iter().map(|t| read(&minima[t])).collect();
    Some((results, read(&unknown)))
}

fn route_one(
    x: u64,
    y: &Rank,
    max_steps: usize,
    max_nodes: usize,
    tree: &mut Vec<limb_codec::Node>,
    output: &mut Vec<limb_codec::Node>,
) -> Option<String> {
    lid::decode(x, 0, tree)?;
    let mut path = String::new();
    let mut steps = 0;
    while let Some(i) = edges::first_redex(tree) {
        if steps == max_steps || tree.len() > max_nodes {
            return None;
        }
        let mut level = tree[i].k;
        if steps != 0 {
            path.push(',');
        }
        if i == 0 {
            path.push('r');
        }
        let mut j = 0;
        while j < i {
            level = level.checked_add(tree[j].k)?;
            if i < tree[j].right {
                path.push('0');
                j += 1;
            } else {
                path.push('1');
                j = tree[j].right;
            }
        }
        let arg = tree[i].right;
        let body = &tree[i + 1..arg];
        if body.len().saturating_mul(tree.len() - arg) > max_nodes - tree.len() {
            let uses = body.iter().filter(|n| n.v == level).count();
            let mut end = arg;
            while tree[end].v == APP {
                end = tree[end].right;
            }
            let size = end + 1 - arg;
            let base = tree.len() - size - 1 - uses;
            if uses.checked_mul(size)? > max_nodes - base {
                return None;
            }
        }
        edges::contract(tree, 0, i, output)?;
        std::mem::swap(tree, output);
        steps += 1;
    }
    if tree.len() > max_nodes || lid::encode(tree, 0)? != *y {
        return None;
    }
    if steps == 0 {
        path.push('-');
    }
    Some(path)
}

/// Independently reconstruct compressed normal-order beta routes for `(origin, target)` pairs.
pub fn routes(pairs: &[(u64, Rank)], max_steps: usize, max_nodes: usize) -> Option<Vec<String>> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        pairs
            .par_iter()
            .map_init(
                || (Vec::new(), Vec::new()),
                |(tree, output), (x, y)| route_one(*x, y, max_steps, max_nodes, tree, output),
            )
            .collect()
    }
    #[cfg(target_arch = "wasm32")]
    {
        let (mut tree, mut output) = (Vec::new(), Vec::new());
        pairs
            .iter()
            .map(|(x, y)| route_one(*x, y, max_steps, max_nodes, &mut tree, &mut output))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigUint;

    #[test]
    fn replay_routes_and_exact_bounds() {
        let pairs = [
            (6273, Rank::Small(11022)),
            (0, Rank::Small(0)),
            (19284, Rank::Small(23436)),
        ];
        assert_eq!(routes(&pairs, 2, 256).unwrap(), ["r,r", "-", "0"]);
        assert_eq!(routes(&pairs, 1, 256), None);
        assert_eq!(routes(&pairs, 2, 1), None);
        assert_eq!(routes(&[(5, Rank::Small(7))], 2, 256), None);

        let targets = [
            Rank::Small(0),
            Rank::Small(1),
            Rank::Small(0),
            Rank::Small(65536),
            Rank::Big(BigUint::from(1u8) << 128usize),
        ];
        assert_eq!(search(&targets, 0, 64, 256), Some((vec![None; 5], None)));
        assert_eq!(
            search(&targets, 1, 64, 256),
            Some((vec![Some(0), None, Some(0), None, None], None))
        );
        assert_eq!(search(&targets, 2, 0, 256).unwrap().1, Some(1));
        assert_eq!(search(&targets, 1000, 32, 100).unwrap().1, None);
        assert_eq!(search(&[], 3, 10, 0), Some((vec![], Some(0))));
    }

    #[test]
    fn matches_scalar_across_blocks() {
        let stop = 2 * BLOCK + 37;
        for (steps, nodes) in [(0, 2), (3, 10), (64, 256)] {
            let limits = Limits {
                context: 0,
                steps,
                nodes,
            };
            let mut engine = Engine::default();
            let mut normals = HashMap::new();
            let mut unknown = None;
            for lid in 0..stop {
                let row = engine.normalize(&Rank::Small(lid), limits).unwrap();
                match row.status {
                    Status::Normal => {
                        normals.entry(row.rank.unwrap()).or_insert(lid);
                    }
                    Status::Cycle => {}
                    _ => {
                        unknown.get_or_insert(lid);
                    }
                }
            }
            let targets: Vec<_> = normals.keys().cloned().collect();
            let expected = targets.iter().map(|t| Some(normals[t])).collect();
            assert_eq!(
                search(&targets, stop, steps as usize, nodes as usize),
                Some((expected, unknown))
            );
        }
    }
}
