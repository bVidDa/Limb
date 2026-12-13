//! Bounded multi-step beta-meet search (`walk_bfs`, `walk_smallest`) and bridge finder.
//!
//! Pure Rust and `wasm32-unknown-unknown` compatible (Rayon parallelism on native targets,
//! deterministic sequential fallback on `wasm32`). Every emitted [`Bridge`] is a standard
//! 4-field compressed-binder route verifiable by `limb_prove::meet::follow` and `Links.lean`.

use super::forest::{pack_path, route, unpack_path};
use super::format::{validate_route, ClassesError, NEG};
use limb_codec::Rank;
use limb_eval::Engine;
use limb_prove::meet::follow;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use std::cmp::Reverse;
use std::collections::hash_map::Entry;
use std::collections::{BinaryHeap, HashMap, HashSet, VecDeque};

/// Search bounds and execution mode for [`find_bridges`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BridgeConfig {
    /// Maximum distinct reducts visited per pending LID (including the start term).
    pub cap: usize,
    /// Maximum bit-length of intermediate reducts accepted into the frontier.
    pub max_bits: u64,
    /// Maximum route string length expanded in `walk_smallest`.
    pub max_route_len: usize,
    /// When `true`, explore smallest bit-length reducts first (`walk_smallest`); otherwise BFS.
    pub shortest_first: bool,
    /// Optional bounded BFS cap per resolved anchor to enrich `extra` multi-step anchors (`0` disables).
    pub extra_anchor_cap: usize,
    /// Enable Rayon parallelism across pending LIDs on non-`wasm32` targets.
    pub parallel: bool,
}

impl Default for BridgeConfig {
    fn default() -> Self {
        Self {
            cap: 64,
            max_bits: 512,
            max_route_len: 1024,
            shortest_first: false,
            extra_anchor_cap: 16,
            parallel: true,
        }
    }
}

impl BridgeConfig {
    /// Default configuration tuned for min-bit-length (`walk_smallest`) search.
    pub fn smallest_default() -> Self {
        Self {
            max_bits: 768,
            shortest_first: true,
            ..Self::default()
        }
    }
}

/// Verified beta-equivalence bridge between two closed LIDs via a common reduct.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Bridge {
    pub left: u32,
    pub right: u32,
    pub path_left: String,
    pub path_right: String,
}

impl Bridge {
    /// Format as a 4-field compressed-binder line `<left> <right> <path_left> <path_right>`
    /// directly accepted by `limb_prove::meet::follow` and `Links.lean`.
    pub fn format_line(&self) -> String {
        format!(
            "{} {} {} {}",
            self.left, self.right, self.path_left, self.path_right
        )
    }
}

#[inline]
fn rank_bits(r: &Rank) -> u64 {
    match r {
        Rank::Small(v) => u64::from(64 - v.leading_zeros()),
        Rank::Big(z) => z.bits(),
    }
}

#[inline]
fn append_step(path: &str, step: &str) -> String {
    let s = route(step);
    if path.is_empty() {
        s.to_owned()
    } else {
        format!("{path},{s}")
    }
}

/// Bounded breadth-first exploration of multi-step beta reducts from `lid`.
///
/// Visits each newly discovered reduct `(rank, route)` up to `cap` total distinct states
/// (including `lid`) whose bit-length does not exceed `max_bits`. Stops early when `visit`
/// returns `true`.
pub fn walk_bfs(
    engine: &mut Engine,
    lid: u32,
    cap: usize,
    max_bits: u64,
    mut visit: impl FnMut(&Rank, &str) -> bool,
) {
    if cap <= 1 {
        return;
    }
    let initial = Rank::Small(u64::from(lid));
    let mut queue = VecDeque::from([(initial.clone(), String::new())]);
    let mut seen = HashSet::from([initial]);
    while let Some((x, path)) = queue.pop_front() {
        let Some(succ) = engine.successors(&x, 0) else {
            continue;
        };
        for (p, y) in succ {
            if seen.len() >= cap {
                return;
            }
            if rank_bits(&y) > max_bits || !seen.insert(y.clone()) {
                continue;
            }
            let r = append_step(&path, &p);
            if visit(&y, &r) {
                return;
            }
            queue.push_back((y, r));
        }
    }
}

/// Bounded min-bit-length best-first exploration of multi-step beta reducts from `lid`.
///
/// Expands the smallest bit-length reduct first (breaking ties by insertion order), up to `cap`
/// distinct states with bit-length `<= max_bits` and expanded route length `<= max_route_len`.
/// Stops early when `visit` returns `true`.
pub fn walk_smallest(
    engine: &mut Engine,
    lid: u32,
    cap: usize,
    max_bits: u64,
    max_route_len: usize,
    mut visit: impl FnMut(&Rank, &str) -> bool,
) {
    if cap <= 1 {
        return;
    }
    let initial = Rank::Small(u64::from(lid));
    let mut tasks = vec![(initial.clone(), String::new())];
    let mut queue = BinaryHeap::from([Reverse((0u64, 0usize))]);
    let mut seen = HashSet::from([initial]);
    while let Some(Reverse((_, i))) = queue.pop() {
        let (x, path) = std::mem::replace(&mut tasks[i], (Rank::Small(0), String::new()));
        let Some(succ) = engine.successors(&x, 0) else {
            continue;
        };
        for (p, y) in succ {
            if seen.len() >= cap {
                return;
            }
            let bits = rank_bits(&y);
            if bits > max_bits || !seen.insert(y.clone()) {
                continue;
            }
            let r = append_step(&path, &p);
            if visit(&y, &r) {
                return;
            }
            if r.len() <= max_route_len {
                queue.push(Reverse((bits, tasks.len())));
                tasks.push((y, r));
            }
        }
    }
}

/// Discover multi-step beta bridges from `pending` LIDs to resolved targets in `[0, limit)`.
///
/// 1. Builds a 1-step anchor map from `resolved_lids` using 63-bit packed paths (+ side-table
///    fallback), skipping targets already in `[0, limit) \ pending`.
/// 2. When `cfg.extra_anchor_cap > 0`, enriches a multi-step `extra` anchor map via bounded BFS.
/// 3. Searches from every LID in `pending` (in parallel via Rayon on native targets when
///    `cfg.parallel` is true), emitting deduplicated [`Bridge`] witnesses whenever a reduct hits
///    a `< limit` resolved LID, a 1-step anchor, or an `extra` anchor.
pub fn find_bridges(
    limit: u32,
    pending: &[u32],
    resolved_lids: &[u32],
    cfg: &BridgeConfig,
) -> Result<Vec<Bridge>, ClassesError> {
    if limit == 0 || limit >= NEG {
        return Err(ClassesError::InvalidFormat(format!(
            "invalid limit {limit}"
        )));
    }
    let mut active = HashSet::with_capacity(pending.len());
    let mut unique_pending = Vec::with_capacity(pending.len());
    for &n in pending {
        if n >= limit {
            return Err(ClassesError::OutOfBounds { lid: n, limit });
        }
        if active.insert(n) {
            unique_pending.push(n);
        }
    }
    let mut unique_resolved = Vec::with_capacity(resolved_lids.len());
    let mut seen_resolved = HashSet::with_capacity(resolved_lids.len());
    for &m in resolved_lids {
        if m >= limit {
            return Err(ClassesError::OutOfBounds { lid: m, limit });
        }
        if !active.contains(&m) && seen_resolved.insert(m) {
            unique_resolved.push(m);
        }
    }
    if unique_pending.is_empty() {
        return Ok(Vec::new());
    }

    // 1. Build 1-step anchor map from resolved_lids.
    let mut anchors: HashMap<Rank, (u32, u64)> = HashMap::new();
    let mut long_paths: Vec<String> = Vec::new();
    let mut engine = Engine::default();
    for &m in &unique_resolved {
        let Some(succ) = engine.successors(&Rank::Small(u64::from(m)), 0) else {
            continue;
        };
        for (p, y) in succ {
            if matches!(&y, Rank::Small(q) if *q < u64::from(limit) && !active.contains(&(*q as u32)))
            {
                continue;
            }
            if let Entry::Vacant(entry) = anchors.entry(y) {
                let packed = pack_path(&p, &mut long_paths)?;
                entry.insert((m, packed));
            }
        }
    }

    // 2. Optionally enrich multi-step anchors via bounded BFS from resolved_lids.
    let mut extra: HashMap<Rank, (u32, String)> = HashMap::new();
    if cfg.extra_anchor_cap > 1 {
        for &m in &unique_resolved {
            walk_bfs(
                &mut engine,
                m,
                cfg.extra_anchor_cap,
                cfg.max_bits,
                |x, p| {
                    if !anchors.contains_key(x)
                        && !matches!(x, Rank::Small(q) if *q < u64::from(limit) && !active.contains(&(*q as u32)))
                    {
                        extra.entry(x.clone()).or_insert_with(|| (m, p.to_owned()));
                    }
                    false
                },
            );
        }
    }

    // 3. Search from each pending LID (parallel via Rayon on native targets).
    let search_one = |e: &mut Engine, n: u32| -> Result<Vec<Bridge>, ClassesError> {
        let mut found = Vec::new();
        let mut touched = HashSet::from([n]);
        let mut err: Option<ClassesError> = None;

        let mut check = |x: &Rank, p: &str| -> bool {
            if err.is_some() {
                return true;
            }
            let mut add = |m: u32, q: &str| -> bool {
                if !touched.insert(m) {
                    return false;
                }
                found.push(Bridge {
                    left: n,
                    right: m,
                    path_left: p.to_owned(),
                    path_right: q.to_owned(),
                });
                !active.contains(&m)
            };
            if let Rank::Small(y) = x {
                if *y < u64::from(limit) && add(*y as u32, "-") {
                    return true;
                }
            }
            if let Some(&(m, packed)) = anchors.get(x) {
                match unpack_path(packed, &long_paths) {
                    Ok(q) => return add(m, &q),
                    Err(unpack_err) => {
                        err = Some(unpack_err);
                        return true;
                    }
                }
            }
            if let Some((m, t)) = extra.get(x) {
                return add(*m, t);
            }
            false
        };

        if !check(&Rank::Small(u64::from(n)), "-") {
            if cfg.shortest_first {
                walk_smallest(e, n, cfg.cap, cfg.max_bits, cfg.max_route_len, check);
            } else {
                walk_bfs(e, n, cfg.cap, cfg.max_bits, check);
            }
        }
        if let Some(e) = err {
            return Err(e);
        }
        Ok(found)
    };

    let per_lid: Vec<Vec<Bridge>> = {
        #[cfg(not(target_arch = "wasm32"))]
        {
            if cfg.parallel && unique_pending.len() > 1 {
                unique_pending
                    .par_iter()
                    .map_init(Engine::default, |e, &n| search_one(e, n))
                    .collect::<Result<Vec<_>, _>>()?
            } else {
                unique_pending
                    .iter()
                    .map(|&n| search_one(&mut engine, n))
                    .collect::<Result<Vec<_>, _>>()?
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            unique_pending
                .iter()
                .map(|&n| search_one(&mut engine, n))
                .collect::<Result<Vec<_>, _>>()?
        }
    };

    // 4. Flatten and deduplicate undirected endpoint pairs while preserving deterministic order.
    let mut seen_pairs: HashSet<(u32, u32)> = HashSet::new();
    let mut out = Vec::new();
    for list in per_lid {
        for bridge in list {
            let key = (bridge.left.min(bridge.right), bridge.left.max(bridge.right));
            if seen_pairs.insert(key) {
                out.push(bridge);
            }
        }
    }
    Ok(out)
}

/// Independently verify every [`Bridge`] via route syntax validation and `limb_prove::meet::follow`.
pub fn verify_bridges(bridges: &[Bridge]) -> Result<(), ClassesError> {
    let mut engine = Engine::default();
    for b in bridges {
        if !validate_route(&b.path_left) || !validate_route(&b.path_right) {
            return Err(ClassesError::InvalidFormat(format!(
                "invalid bridge route syntax: '{}'",
                b.format_line()
            )));
        }
        let r_left = follow(&mut engine, u64::from(b.left), &b.path_left).ok_or_else(|| {
            ClassesError::AuditFailed(format!(
                "bridge left route failed: {} '{}'",
                b.left, b.path_left
            ))
        })?;
        let r_right = follow(&mut engine, u64::from(b.right), &b.path_right).ok_or_else(|| {
            ClassesError::AuditFailed(format!(
                "bridge right route failed: {} '{}'",
                b.right, b.path_right
            ))
        })?;
        if r_left != r_right {
            return Err(ClassesError::AuditFailed(format!(
                "bridge endpoints {} and {} do not meet at a common reduct",
                b.left, b.right
            )));
        }
    }
    Ok(())
}
