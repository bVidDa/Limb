//! Two-tier parallel divergence proving queue over large LID intervals.
//!
//! Combines `limb_eval::batch::scan` exception extraction with:
//! 1. 1-step confluence links into a verified `signs` bitmask of strictly earlier LIDs,
//! 2. Tier 1 fast prefix table proofs (`width = 32`, `cap = 256`),
//! 3. Normal-form step-budget recovery (`limits.steps < recovery_steps`),
//! 4. Tier 2 full table + periodic development retry over remaining pending exceptions.
//!
//! Parallelizes via Rayon on native targets and falls back seamlessly to sequential on `wasm32`.

use crate::fast::{Plan, Scratch, TableProof};
use limb_codec::{edges, lid, Limits, Node, Rank, Status, APP};
use limb_eval::{batch, Engine};
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;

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
                steps: 64,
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

/// Return the compressed-binder path (`"r"` for root, or `"[01]+"`) to the
/// leftmost-outermost beta-redex in `tree`, matching `edges::positions` and `Links.lean`
/// without allocating all redex positions.
pub fn first_redex_path(tree: &[Node]) -> Option<String> {
    let pos = edges::first_redex(tree)?;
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

#[derive(Default)]
struct Worker {
    engine: Engine,
    tree: Vec<Node>,
    search: Scratch,
}

impl Worker {
    /// Closed terms only, targeting strictly earlier LIDs covered by `signs`.
    /// Records the exact 1-step compressed-binder beta path verifiable by `Links.lean`.
    fn known(&mut self, n: u64, signs: &[u8]) -> Option<Outcome> {
        if signs.is_empty() {
            return None;
        }
        let Rank::Small(target) = self.engine.step(&Rank::Small(n), 0)?? else {
            return None;
        };
        let byte = *signs.get(usize::try_from(target / 8).ok()?)?;
        lid::decode(n, 0, &mut self.tree)?;
        let path = first_redex_path(&self.tree)?;
        Some(Outcome::Link {
            target,
            path,
            negative: byte & (1 << (target % 8)) != 0,
        })
    }

    fn cheap(
        &mut self,
        n: u64,
        cause: Status,
        config: &QueueConfig,
        plan: &Plan<'_>,
        signs: &[u8],
    ) -> Outcome {
        if let Some(link) = self.known(n, signs) {
            return link;
        }
        if plan.width != 0 {
            if let Some(proof) = self.search.find(n, plan, true) {
                return Outcome::Certificate(proof);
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
            return Outcome::Normal;
        }
        Outcome::Pending
    }
}

/// Two-tier proving queue over LID ranges or pre-extracted exception slices.
pub struct Queue<'a> {
    pub plan: Plan<'a>,
    pub config: QueueConfig,
    pub signs: Vec<u8>,
}

impl<'a> Queue<'a> {
    /// Construct a queue with a caller-provided search [`Plan`], [`QueueConfig`], and `signs`.
    pub fn new(mut plan: Plan<'a>, config: QueueConfig, signs: Vec<u8>) -> Self {
        plan.priority = config.priority;
        Self {
            plan,
            config,
            signs,
        }
    }

    /// Construct a queue over the embedded 461-table catalog using [`crate::tables::DEFAULT_TABLE_ORDER`].
    pub fn with_default_plan(config: QueueConfig, signs: Vec<u8>) -> Queue<'static> {
        let mut plan = Plan::catalog_default(config.rounds, config.width);
        plan.priority = config.priority;
        Queue {
            plan,
            config,
            signs,
        }
    }

    /// Resolve a slice of `(lid, status)` scan exceptions using Tier 1 + Tier 2.
    /// Returns `(outcomes, retried_count)` preserving the exact input order.
    pub fn process_exceptions(&self, exceptions: &[(u64, Status)]) -> (Vec<Outcome>, usize) {
        #[cfg(not(target_arch = "wasm32"))]
        {
            let mut results: Vec<Outcome> = exceptions
                .par_iter()
                .map_init(Worker::default, |w, &(n, cause)| {
                    w.cheap(n, cause, &self.config, &self.plan, &self.signs)
                })
                .collect();
            let mut slow: Vec<(usize, &mut Outcome)> = results
                .iter_mut()
                .enumerate()
                .filter(|(_, r)| matches!(r, Outcome::Pending))
                .collect();
            let retried = slow.len();
            slow.par_iter_mut()
                .for_each_init(Scratch::default, |work, (i, r)| {
                    if let Some(proof) = work.find(exceptions[*i].0, &self.plan, false) {
                        **r = Outcome::Certificate(proof);
                    }
                });
            (results, retried)
        }
        #[cfg(target_arch = "wasm32")]
        {
            let mut worker = Worker::default();
            let mut results: Vec<Outcome> = exceptions
                .iter()
                .map(|&(n, cause)| worker.cheap(n, cause, &self.config, &self.plan, &self.signs))
                .collect();
            let mut scratch = Scratch::default();
            let mut retried = 0;
            for (i, r) in results.iter_mut().enumerate() {
                if matches!(r, Outcome::Pending) {
                    retried += 1;
                    if let Some(proof) = scratch.find(exceptions[i].0, &self.plan, false) {
                        *r = Outcome::Certificate(proof);
                    }
                }
            }
            (results, retried)
        }
    }

    /// Scan and classify the closed LID interval `[start, end)`.
    ///
    /// Enforces the frozen `signs` contract: returns `None` if `start > end`,
    /// `self.config.limits.context != 0`, or `(self.signs.len() as u64) > start / 8`.
    pub fn process_range(&self, start: u64, end: u64) -> Option<ChunkResult> {
        if start > end || self.config.limits.context != 0 || (self.signs.len() as u64) > start / 8 {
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
        let mut cursor = start;
        while cursor < end {
            let chunk_len = (end - cursor).min(step as u64) as usize;
            let scan = batch::scan(cursor, chunk_len, self.config.limits, parallel)?;
            let (outcomes, retried) = self.process_exceptions(&scan.exceptions);
            agg.normal_count += scan.counts[Status::Normal as usize];
            agg.retried += retried;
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
        let mut w = Worker::default();
        assert!(matches!(
            w.known(5293, &signs),
            Some(Outcome::Link {
                target: 441,
                ref path,
                negative: true
            }) if path == "r"
        ));
        assert!(matches!(
            w.known(8, &signs),
            Some(Outcome::Link {
                target: 0,
                ref path,
                negative: false
            }) if path == "r"
        ));
        assert!(w.known(5293, &[]).is_none());
        assert!(w.known(0, &signs).is_none());

        // Enforce frozen invariant: signs.len() as u64 <= start / 8.
        let q_bad = Queue::with_default_plan(QueueConfig::default(), signs.clone());
        assert!(q_bad.process_range(504, 600).is_none()); // 64 > 504 / 8 = 63
        assert!(q_bad.process_range(512, 600).is_some()); // 64 <= 512 / 8 = 64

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
