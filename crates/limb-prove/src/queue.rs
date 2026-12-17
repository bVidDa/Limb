//! Two-tier parallel divergence proving queue over large LID intervals.
//!
//! Combines `limb_eval::batch::scan` exception extraction with:
//! 1. 1-step confluence links into a verified `signs` bitmask of strictly earlier LIDs,
//! 2. Tier 1 fast prefix table proofs (`width = 32`, `cap = 256`),
//! 3. Normal-form step-budget recovery (`limits.steps < recovery_steps`),
//! 4. Tier 2 full table + periodic development retry over remaining pending exceptions.
//!
//! Parallelizes via Rayon on native targets and falls back seamlessly to sequential on `wasm32`.

use crate::fast::{Plan, Scratch, TableProof, MAX_CHECK_OPS, MAX_DEV_OPS};
use crate::signs::{SignState, TriSigns};
use limb_codec::{edges, lid, Limits, Node, Status, APP};
use limb_eval::batch::{self, ScanSeed};
use limb_eval::Engine;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use std::sync::OnceLock;

#[cfg(not(target_arch = "wasm32"))]
const PERSISTENT_SEED_LEN: usize = 1 << 24;
#[cfg(target_arch = "wasm32")]
const PERSISTENT_SEED_LEN: usize = 1 << 20;
const PERSISTENT_SEED_THRESHOLD: u64 = 131_072;

/// Configuration for [`Queue`].
#[derive(Clone, Copy, Debug)]
pub struct QueueConfig {
    /// Initial scan limits passed to `limb_eval::batch::scan`.
    pub limits: Limits,
    /// Number of complete-development rounds checked against safe tables (`0..=rounds`).
    pub rounds: usize,
    /// Tier 1 prefix table width (default `32`).
    pub width: usize,
    /// Retry fuel-exhausted prefix tables before scanning the suffix (`true` = fast priority).
    pub priority: bool,
    /// Step limit used to recover `Status::Steps` exceptions as normal forms (default `256`).
    pub recovery_steps: u64,
    /// Maximum LIDs processed per `batch::scan` chunk (default `1 << 20`).
    pub chunk_size: usize,
}

impl Default for QueueConfig {
    fn default() -> Self {
        Self {
            limits: Limits {
                context: 0,
                steps: 256,
                nodes: 4096,
            },
            rounds: 3,
            width: 32,
            priority: true,
            recovery_steps: 256,
            chunk_size: 1 << 20,
        }
    }
}

/// Resolution of a single non-normal scan exception.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Recovered as normalizing within `recovery_steps`.
    Normal,
    /// Certified divergent by a safe marking table or periodic complete development.
    Certificate(TableProof),
    /// One-step compressed-binder beta link to a strictly earlier known LID in `signs`.
    Link {
        target: u64,
        path: String,
        negative: bool,
    },
    /// Unresolved after both Tier 1 and Tier 2; candidate for route search (`routes.rs`).
    Pending,
}

/// Aggregated result for a processed LID range `[start, start + len)`.
#[derive(Clone, Debug, Default)]
pub struct ChunkResult {
    pub start: u64,
    pub len: usize,
    pub normal_count: u64,
    pub certificates: Vec<(u64, TableProof)>,
    pub links: Vec<(u64, u64, String, bool)>,
    pub pending: Vec<u64>,
    pub retried: usize,
}

impl ChunkResult {
    /// Count of links targeting a known normalizing (`negative == false`) LID.
    pub fn positive_links(&self) -> usize {
        self.links.iter().filter(|&&(_, _, _, neg)| !neg).count()
    }

    /// Count of links targeting a known divergent (`negative == true`) LID.
    pub fn negative_links(&self) -> usize {
        self.links.iter().filter(|&&(_, _, _, neg)| neg).count()
    }
}

/// Pack a sorted or unsorted list of divergent LIDs in `[0, limit)` into a frozen-contract
/// LSB-first `signs` bitmask (`limit.div_ceil(8)` bytes, `1` = divergent, `0` = normal,
/// trailing pad bits `0`).
pub fn pack_signs(limit: u64, divergent_lids: &[u64]) -> Vec<u8> {
    let bytes = usize::try_from(limit.div_ceil(8)).expect("bitmask size fits in usize");
    let mut signs = vec![0u8; bytes];
    for &lid in divergent_lids {
        if lid < limit {
            signs[(lid / 8) as usize] |= 1u8 << (lid % 8);
        }
    }
    signs
}

fn redex_path_at(tree: &[Node], pos: usize) -> Option<String> {
    if pos == 0 {
        return Some(String::from("r"));
    }
    let mut path = String::new();
    let mut i = 0;
    while i < pos {
        let n = *tree.get(i)?;
        if n.v != APP || n.right <= i {
            return None;
        }
        if pos < n.right {
            path.push('0');
            i += 1;
        } else {
            path.push('1');
            i = n.right;
        }
    }
    Some(path)
}

/// Return the compressed-binder path (`"r"` for root, or `"[01]+"`) to the
/// leftmost-outermost beta-redex in `tree`, matching `edges::positions` and `Links.lean`
/// without allocating all redex positions.
pub fn first_redex_path(tree: &[Node]) -> Option<String> {
    let pos = edges::first_redex(tree)?;
    redex_path_at(tree, pos)
}

#[derive(Default)]
struct Worker {
    engine: Engine,
    tree: Vec<Node>,
    out: Vec<Node>,
    search: Scratch,
}

impl Worker {
    /// O(1) closed-form 1-step link check before decoding `n`.
    /// Returns `Some(Some(outcome))` on a resolved link, `Some(None)` if the shortcut
    /// matched but its target is not linkable (so structural `known_decoded` can be skipped),
    /// or `None` if no shortcut applies.
    #[inline]
    fn known_shortcut(n: u64, signs: &TriSigns) -> Option<Option<Outcome>> {
        let bound = signs.limit().min(n);
        if bound == 0 {
            return None;
        }
        let (target, path) = limb_arith::shortcut_with_path(n)?;
        if target >= bound {
            return Some(None);
        }
        let negative = match signs.state(target)? {
            SignState::Negative => true,
            SignState::Positive => false,
            SignState::Open => return Some(None),
        };
        Some(Some(Outcome::Link {
            target,
            path: path.to_owned(),
            negative,
        }))
    }

    /// Closed terms only, targeting strictly earlier resolved LIDs covered by `signs`.
    /// Uses the already-decoded `self.tree` and zero-allocation bounded encoding.
    fn known_decoded(&mut self, n: u64, signs: &TriSigns) -> Option<Outcome> {
        let bound = signs.limit().min(n);
        if bound == 0 {
            return None;
        }
        let pos = edges::first_redex(&self.tree)?;
        edges::contract(&self.tree, 0, pos, &mut self.out)?;
        let target = lid::encode_bounded(&self.out, 0, bound)?;
        let negative = match signs.state(target)? {
            SignState::Negative => true,
            SignState::Positive => false,
            SignState::Open => return None,
        };
        let path = redex_path_at(&self.tree, pos)?;
        Some(Outcome::Link {
            target,
            path,
            negative,
        })
    }

    #[cfg(test)]
    fn known(&mut self, n: u64, signs: &TriSigns) -> Option<Outcome> {
        if signs.limit() == 0 {
            return None;
        }
        if let Some(outcome) = Self::known_shortcut(n, signs) {
            return outcome;
        }
        lid::decode(n, 0, &mut self.tree)?;
        self.known_decoded(n, signs)
    }

    /// Single-pass fused resolution: O(1) shortcut link -> bounded structural link ->
    /// Tier 1 prefix tables -> step-budget normal recovery -> Tier 2 continuation
    /// reusing Tier-1 `levels` and `retry` without re-decoding or recomputing developments.
    fn resolve(
        &mut self,
        n: u64,
        cause: Status,
        config: &QueueConfig,
        plan: &Plan<'_>,
        signs: &TriSigns,
    ) -> (Outcome, bool) {
        let shortcut_checked = if signs.limit() > 0 {
            match Self::known_shortcut(n, signs) {
                Some(Some(link)) => return (link, false),
                Some(None) => true,
                None => false,
            }
        } else {
            true
        };
        let decoded = lid::decode(n, 0, &mut self.tree).is_some();
        let mut tier1_depth = None;
        if decoded {
            if !shortcut_checked {
                if let Some(link) = self.known_decoded(n, signs) {
                    return (link, false);
                }
            }
            if plan.width != 0 && self.search.load_nodes(&self.tree).is_some() {
                match self
                    .search
                    .find_tier1_loaded(plan, MAX_CHECK_OPS, MAX_DEV_OPS)
                {
                    Ok(proof) => return (Outcome::Certificate(proof), false),
                    Err(depth) => tier1_depth = Some(depth),
                }
            }
        }
        // A node-budget cutoff already exceeded output size; more steps alone cannot help.
        if cause == Status::Steps
            && config.limits.steps < config.recovery_steps
            && matches!(
                self.engine.classify(
                    n,
                    Limits {
                        steps: config.recovery_steps,
                        ..config.limits
                    },
                ),
                Some((Status::Normal, _))
            )
        {
            return (Outcome::Normal, false);
        }
        let proof = if let Some(depth) = tier1_depth {
            self.search
                .continue_tier2(plan, depth, MAX_CHECK_OPS, MAX_DEV_OPS)
        } else if decoded && plan.width == 0 && self.search.load_nodes(&self.tree).is_some() {
            self.search
                .find_loaded(plan, false, MAX_CHECK_OPS, MAX_DEV_OPS)
        } else {
            None
        };
        (proof.map_or(Outcome::Pending, Outcome::Certificate), true)
    }
}

/// Two-tier proving queue over LID ranges or pre-extracted exception slices.
pub struct Queue<'a> {
    pub plan: Plan<'a>,
    pub config: QueueConfig,
    pub signs: TriSigns,
    seed: OnceLock<Option<ScanSeed>>,
}

impl<'a> Queue<'a> {
    /// Construct a queue with a caller-provided search [`Plan`], [`QueueConfig`], and 1-bit `signs`.
    pub fn new(plan: Plan<'a>, config: QueueConfig, signs: Vec<u8>) -> Self {
        let limit = (signs.len() as u64).saturating_mul(8);
        Self::with_tri_signs(plan, config, TriSigns::from_known_signs(limit, signs))
    }

    /// Construct a queue over the embedded 461-table catalog using [`crate::tables::DEFAULT_TABLE_ORDER`]
    /// and a 1-bit closed `signs` prefix.
    pub fn with_default_plan(config: QueueConfig, signs: Vec<u8>) -> Queue<'static> {
        let limit = (signs.len() as u64).saturating_mul(8);
        Self::with_default_plan_tri(config, TriSigns::from_known_signs(limit, signs))
    }

    /// Construct a queue with a caller-provided search [`Plan`], [`QueueConfig`], and 3-state [`TriSigns`].
    pub fn with_tri_signs(mut plan: Plan<'a>, config: QueueConfig, signs: TriSigns) -> Self {
        plan.priority = config.priority;
        Self {
            plan,
            config,
            signs,
            seed: OnceLock::new(),
        }
    }

    /// Construct a queue over the embedded 461-table catalog using [`crate::tables::DEFAULT_TABLE_ORDER`]
    /// and a 3-state [`TriSigns`] prefix.
    pub fn with_default_plan_tri(config: QueueConfig, signs: TriSigns) -> Queue<'static> {
        let mut plan = Plan::catalog_default(config.rounds, config.width);
        plan.priority = config.priority;
        Queue {
            plan,
            config,
            signs,
            seed: OnceLock::new(),
        }
    }

    /// Resolve a slice of `(lid, status)` scan exceptions using fused Tier 1 + Tier 2.
    /// Returns `(outcomes, retried_count)` preserving the exact input order.
    pub fn process_exceptions(&self, exceptions: &[(u64, Status)]) -> (Vec<Outcome>, usize) {
        #[cfg(not(target_arch = "wasm32"))]
        let pairs: Vec<(Outcome, bool)> = exceptions
            .par_iter()
            .with_max_len(64)
            .map_init(Worker::default, |w, &(n, cause)| {
                w.resolve(n, cause, &self.config, &self.plan, &self.signs)
            })
            .collect();
        #[cfg(target_arch = "wasm32")]
        let pairs: Vec<(Outcome, bool)> = {
            let mut worker = Worker::default();
            exceptions
                .iter()
                .map(|&(n, cause)| worker.resolve(n, cause, &self.config, &self.plan, &self.signs))
                .collect()
        };
        let mut results = Vec::with_capacity(pairs.len());
        let mut retried = 0usize;
        for (outcome, is_retried) in pairs {
            if is_retried {
                retried += 1;
            }
            results.push(outcome);
        }
        (results, retried)
    }

    /// Scan and classify the closed LID interval `[start, end)`.
    ///
    /// Enforces the sound prefix guard: returns `None` if `start > end`,
    /// `self.config.limits.context != 0`, or `self.signs.limit() > start`.
    pub fn process_range(&self, start: u64, end: u64) -> Option<ChunkResult> {
        if start > end || self.config.limits.context != 0 || self.signs.limit() > start {
            return None;
        }
        let total_len = usize::try_from(end - start).ok()?;
        let mut agg = ChunkResult {
            start,
            len: total_len,
            ..ChunkResult::default()
        };
        let step = self.config.chunk_size.max(1);
        let parallel = cfg!(not(target_arch = "wasm32"));
        let persistent_seed = if self.config.limits.steps > 0
            && (end >= PERSISTENT_SEED_THRESHOLD || self.seed.get().is_some())
        {
            self.seed
                .get_or_init(|| ScanSeed::new(PERSISTENT_SEED_LEN, self.config.limits, parallel))
                .as_ref()
        } else {
            None
        };
        let empty_seed = if self.signs.limit() > 0 && persistent_seed.is_none() {
            ScanSeed::new(0, self.config.limits, false)
        } else {
            None
        };
        let mut cursor = start;
        let mut any_direct_links = false;
        while cursor < end {
            let chunk_len = (end - cursor).min(step as u64) as usize;
            let (scan, direct_links) = if self.signs.limit() > 0 {
                let seed = persistent_seed.or(empty_seed.as_ref())?;
                batch::scan_with_seed_and_filter(
                    cursor,
                    chunk_len,
                    self.config.limits,
                    parallel,
                    seed,
                    |y| self.signs.state(y) == Some(SignState::Negative),
                )?
            } else if let Some(seed) = persistent_seed {
                (
                    batch::scan_with_seed(cursor, chunk_len, self.config.limits, parallel, seed)?,
                    Vec::new(),
                )
            } else {
                (
                    batch::scan(cursor, chunk_len, self.config.limits, parallel)?,
                    Vec::new(),
                )
            };
            let (outcomes, retried) = self.process_exceptions(&scan.exceptions);
            agg.normal_count += scan.counts[Status::Normal as usize];
            agg.retried += retried;
            if !direct_links.is_empty() {
                any_direct_links = true;
                agg.links.reserve(direct_links.len());
                for (lid, target, path) in direct_links {
                    agg.links.push((lid, target, path.to_owned(), true));
                }
            }
            for ((n, _), outcome) in scan.exceptions.into_iter().zip(outcomes) {
                match outcome {
                    Outcome::Normal => agg.normal_count += 1,
                    Outcome::Certificate(proof) => agg.certificates.push((n, proof)),
                    Outcome::Link {
                        target,
                        path,
                        negative,
                    } => agg.links.push((n, target, path, negative)),
                    Outcome::Pending => agg.pending.push(n),
                }
            }
            cursor += chunk_len as u64;
        }
        if any_direct_links {
            agg.links.sort_unstable_by_key(|l| l.0);
        }
        Some(agg)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fast::TableProof;
    use crate::trap::ProofKind;

    #[test]
    fn first_redex_path_matches_edges_positions() {
        let mut tree = Vec::new();
        for n in 0..4096u64 {
            lid::decode(n, 0, &mut tree).unwrap();
            let expected = edges::positions(&tree)
                .into_iter()
                .next()
                .map(|(mut p, _)| {
                    if p.is_empty() {
                        p.push('r');
                    }
                    p
                });
            assert_eq!(first_redex_path(&tree), expected, "LID {n}");
        }
    }

    #[test]
    fn links_recovery_and_signs_invariant() {
        let signs = pack_signs(512, &[441]);
        assert_eq!(signs.len(), 64);
        let tri = TriSigns::from_known_signs(512, signs.clone());
        let empty = TriSigns::new();
        let mut w = Worker::default();
        assert!(matches!(
            w.known(5293, &tri),
            Some(Outcome::Link {
                target: 441,
                ref path,
                negative: true
            }) if path == "r"
        ));
        assert!(matches!(
            w.known(8, &tri),
            Some(Outcome::Link {
                target: 0,
                ref path,
                negative: false
            }) if path == "r"
        ));
        assert!(w.known(5293, &empty).is_none());
        assert!(w.known(0, &tri).is_none());

        // Enforce sound prefix invariant: signs.limit() <= start.
        let q_bad = Queue::with_default_plan(QueueConfig::default(), signs.clone());
        assert!(q_bad.process_range(504, 600).is_none()); // 512 > 504
        assert!(q_bad.process_range(512, 600).is_some()); // 512 <= 512

        // Empty-table queue recovers normal form & detects periodic dev.
        let config = QueueConfig {
            limits: Limits {
                context: 0,
                steps: 1,
                nodes: 4096,
            },
            rounds: 3,
            width: 0,
            priority: true,
            recovery_steps: 256,
            chunk_size: 4096,
        };
        let queue = Queue::new(Plan::from_history(&[], "", 3, 0), config, vec![]);
        let (r, slow) = queue.process_exceptions(&[(21, Status::Steps), (441, Status::Cycle)]);
        assert_eq!(slow, 1);
        assert_eq!(
            r,
            vec![
                Outcome::Normal,
                Outcome::Certificate(TableProof {
                    rounds: 0,
                    kind: ProofKind::Periodic(1),
                }),
            ]
        );
    }

    #[test]
    fn tri_signs_skips_open_targets_while_linking_resolved() {
        // Prefix [0, 512) with 441 marked Open, 0 resolved Positive, and 500 resolved Negative.
        let mut tri = TriSigns::new();
        tri.extend_chunk(0, 512, &[441], &[441]);
        assert_eq!(tri.state(0), Some(SignState::Positive));
        assert_eq!(tri.state(441), Some(SignState::Open));

        let mut w = Worker::default();
        // 5293 steps to 441 in 1 step, which is Open -> MUST NOT link!
        assert!(w.known(5293, &tri).is_none());
        // 8 steps to 0 in 1 step, which is resolved Positive -> links cleanly!
        assert!(matches!(
            w.known(8, &tri),
            Some(Outcome::Link {
                target: 0,
                ref path,
                negative: false
            }) if path == "r"
        ));

        // End-to-end via Queue: 5293 falls through link to certificate, while 8 links to 0.
        let q = Queue::with_default_plan_tri(QueueConfig::default(), tri.clone());
        assert!(q.process_range(511, 600).is_none());
        let (outcomes, _) = q.process_exceptions(&[(8, Status::Steps), (5293, Status::Cycle)]);
        assert!(matches!(
            outcomes[0],
            Outcome::Link {
                target: 0,
                negative: false,
                ..
            }
        ));
        assert!(matches!(outcomes[1], Outcome::Certificate(_)));

        // Mark 441 resolved Negative in a fresh prefix -> 5293 links negatively as expected.
        let mut closed = TriSigns::new();
        closed.extend_chunk(0, 512, &[441], &[]);
        let q_closed = Queue::with_default_plan_tri(QueueConfig::default(), closed);
        let (outcomes2, _) =
            q_closed.process_exceptions(&[(8, Status::Steps), (5293, Status::Cycle)]);
        assert!(matches!(
            outcomes2[1],
            Outcome::Link {
                target: 441,
                negative: true,
                ..
            }
        ));
    }

    #[test]
    fn queue_range_100k_census_consistency() {
        let queue = Queue::with_default_plan(QueueConfig::default(), vec![]);
        let res = queue.process_range(0, 100_000).unwrap();
        let accounted = res.normal_count as usize
            + res.certificates.len()
            + res.links.len()
            + res.pending.len();
        assert_eq!(accounted, 100_000);
        // Almost all divergent LIDs in [0, 100_000) should be proved by the 461 tables!
        assert!(res.certificates.len() > 100);
        assert!(res.pending.len() < 10);
    }
}
