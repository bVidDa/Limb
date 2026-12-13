//! Two-phase parallel Binary Lambda Calculus (BLC) exhaustive census and `BlcVerify.lean`
//! certificate emission.
//!
//! - **Phase A:** Zero-allocation `[Node; 64]` enumeration with O(1) `has_redex` normal-form
//!   bypass and fast `Machine::run` evaluation across bit-reversal-interleaved prefix chunks.
//! - **Phase B:** Survivor resolution combining Tier-1/Tier-2 safe marking tables & periodic
//!   complete developments (`Scratch::find` for `L <= 43` and direct `&[Node]` prover for
//!   `L >= 44`), `Engine::symbolic_tree`, `Engine::normalize_compact_tree`, and `RouteArena`.

use crate::enum_blc::{blc_width, enumerate_prefix, split_prefixes, MAX_BLC_BITS};
use limb_codec::{blc, lid, Node, Rank, Status};
use limb_eval::grammar::Budget;
use limb_eval::machine::Machine;
use limb_eval::Engine;
use limb_prove::fast::{
    dev, fast_catalog, read_term, FastTable, Plan, Scratch, TableProof, TermOp,
};
use limb_prove::routes::{RouteArena, RouteMode, RouteOutcome};
use limb_prove::tables::{self, format_lean_table, DEFAULT_TABLE_ORDER};
use limb_prove::trap::ProofKind;
use num_bigint::BigUint;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use smallvec::SmallVec;
use std::collections::BTreeMap;

/// Configuration for [`census_range`].
#[derive(Clone, Copy, Debug)]
pub struct CensusConfig {
    pub steps: u64,
    pub nodes: u64,
    pub grammar_budget: Budget,
    pub dev_rounds: usize,
    pub table_width: usize,
    pub emit_certs: bool,
    pub parallel: bool,
    pub target_tasks: usize,
}

impl Default for CensusConfig {
    fn default() -> Self {
        Self {
            steps: 1024,
            nodes: 4096,
            grammar_budget: Budget::default(),
            dev_rounds: 3,
            table_width: 32,
            emit_certs: false,
            parallel: true,
            target_tasks: 256,
        }
    }
}

/// Divergence certificate directly verifiable by `lean/BlcVerify.lean`:
/// `B <bitstring> <k> <idx|-p> [r<path> ...]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlcCert {
    pub blc: String,
    pub rounds: usize,
    pub kind: ProofKind,
    pub paths: Vec<String>,
}

/// Format a slice of [`BlcCert`]s with their referenced `T` table lines for `lean/BlcVerify.lean`.
pub fn format_blc_certs(certs: &[BlcCert]) -> String {
    let catalog = tables::catalog();
    let mut table_map: BTreeMap<usize, usize> = BTreeMap::new();
    let mut table_order: Vec<usize> = Vec::new();
    for cert in certs {
        if let ProofKind::Table(orig) = cert.kind {
            if let std::collections::btree_map::Entry::Vacant(e) = table_map.entry(orig) {
                let local = table_order.len();
                e.insert(local);
                table_order.push(orig);
            }
        }
    }
    let mut ordered: Vec<&BlcCert> = certs.iter().collect();
    ordered.sort_by(|a, b| {
        a.blc
            .len()
            .cmp(&b.blc.len())
            .then_with(|| a.blc.cmp(&b.blc))
    });
    ordered.dedup_by(|a, b| a.blc == b.blc);

    let mut out = String::new();
    for orig in table_order {
        out.push_str(&format_lean_table(&catalog[orig]));
        out.push('\n');
    }
    for c in ordered {
        out.push_str("B ");
        out.push_str(&c.blc);
        out.push(' ');
        out.push_str(&c.rounds.to_string());
        out.push(' ');
        match c.kind {
            ProofKind::Table(orig) => out.push_str(&table_map[&orig].to_string()),
            ProofKind::Periodic(p) => {
                out.push('-');
                out.push_str(&p.to_string());
            }
        }
        for p in &c.paths {
            out.push(' ');
            out.push_str(p);
        }
        out.push('\n');
    }
    out
}

/// Per-bit-length BLC census summary.
#[derive(Clone, Debug)]
pub struct CensusRow {
    pub bits: usize,
    pub closed: u64,
    pub normal: u64,
    pub normal_bypass: u64,
    pub normal_phase_b: u64,
    pub divergent: u64,
    pub divergent_table: u64,
    pub divergent_periodic: u64,
    pub divergent_route: u64,
    pub open: u64,
    pub beta_steps: u64,
    pub max_nf_bits: BigUint,
    pub max_nf_witness: String,
    pub max_nf_symbol: Option<String>,
}

impl CensusRow {
    fn empty(bits: usize) -> Self {
        Self {
            bits,
            closed: 0,
            normal: 0,
            normal_bypass: 0,
            normal_phase_b: 0,
            divergent: 0,
            divergent_table: 0,
            divergent_periodic: 0,
            divergent_route: 0,
            open: 0,
            beta_steps: 0,
            max_nf_bits: BigUint::ZERO,
            max_nf_witness: String::new(),
            max_nf_symbol: None,
        }
    }
}

/// Aggregated BLC census report over `[min_bits, max_bits]`.
#[derive(Clone, Debug, Default)]
pub struct CensusReport {
    pub rows: Vec<CensusRow>,
    pub certs: Vec<BlcCert>,
}

impl CensusReport {
    pub fn total_closed(&self) -> u64 {
        self.rows.iter().map(|r| r.closed).sum()
    }
    pub fn total_normal(&self) -> u64 {
        self.rows.iter().map(|r| r.normal).sum()
    }
    pub fn total_divergent(&self) -> u64 {
        self.rows.iter().map(|r| r.divergent).sum()
    }
    pub fn total_open(&self) -> u64 {
        self.rows.iter().map(|r| r.open).sum()
    }
    pub fn total_beta_steps(&self) -> u64 {
        self.rows.iter().map(|r| r.beta_steps).sum()
    }
    pub fn format_lean_certs(&self) -> String {
        format_blc_certs(&self.certs)
    }
}

/// Direct `&[Node]` safe-table + periodic complete-development prover for arbitrarily large
/// BLC bitstrings (`L >= 44` where LIDs may exceed `u64::MAX`).
///
/// Mirrors `limb_prove::fast::Scratch::find` directly over preorder `&[Node]` so the
/// coordinator can seamlessly swap this helper to `Scratch::find_nodes` once merged.
#[derive(Default)]
pub struct NodeProver {
    levels: Vec<Vec<TermOp>>,
    env: Vec<i32>,
    retry: Vec<(usize, usize)>,
}

impl NodeProver {
    fn slot(&mut self, k: usize) {
        if self.levels.len() <= k {
            self.levels.push(Vec::with_capacity(32));
        }
        self.levels[k].clear();
    }

    fn test(&mut self, tables: &[FastTable], k: usize, id: usize, cap: u32) -> bool {
        self.env.clear();
        let mut fuel = cap;
        let ok = tables[id].has(&self.levels[k], &mut self.env, 1, &mut fuel);
        if !ok && fuel == 0 && cap < 10_000 {
            self.retry.push((k, id));
        }
        ok
    }

    fn retry_exhausted(&mut self, tables: &[FastTable]) -> Option<TableProof> {
        for i in 0..self.retry.len() {
            let (k, id) = self.retry[i];
            if self.test(tables, k, id, 10_000) {
                return Some(TableProof {
                    rounds: k,
                    kind: ProofKind::Table(id),
                });
            }
        }
        self.retry.clear();
        None
    }

    /// Prove non-termination directly from a closed preorder `Node` slice without LID encoding.
    pub fn find_nodes(
        &mut self,
        tree: &[Node],
        rounds: usize,
        width: usize,
        short: bool,
    ) -> Option<TableProof> {
        const MAX_DEV_ROUNDS: usize = 64;
        const MAX_CHECK_OPS: usize = 96;
        const MAX_CYCLE_OPS: usize = 512;
        const PREFIX_CAP: u32 = 256;
        const SUFFIX_CAP: u32 = 128;

        let tables = fast_catalog();
        let width = width.min(DEFAULT_TABLE_ORDER.len());
        let max_k = rounds.min(MAX_DEV_ROUNDS);
        self.retry.clear();
        self.slot(0);
        read_term(tree, 0, 0, &mut self.levels[0])?;

        let mut depth = 0;
        for k in 0..=max_k {
            let t = &self.levels[k];
            let has_redex = t
                .windows(2)
                .any(|p| matches!(p, [TermOp::App(_), TermOp::Lam]));
            if t.len() > MAX_CYCLE_OPS || !has_redex {
                break;
            }
            if let Some(i) = self.levels[..k].iter().position(|v| v == t) {
                return Some(TableProof {
                    rounds: i,
                    kind: ProofKind::Periodic(k - i),
                });
            }
            depth = k + 1;
            if t.len() <= MAX_CHECK_OPS {
                for &id in &DEFAULT_TABLE_ORDER[..width] {
                    if self.test(tables, k, id, PREFIX_CAP) {
                        return Some(TableProof {
                            rounds: k,
                            kind: ProofKind::Table(id),
                        });
                    }
                }
            }
            if k == max_k {
                break;
            }
            self.slot(k + 1);
            let (prev, next) = self.levels.split_at_mut(k + 1);
            if dev(&prev[k], &mut next[0]).is_none() {
                break;
            }
        }
        if short {
            return None;
        }
        if let Some(proof) = self.retry_exhausted(tables) {
            return Some(proof);
        }
        for k in 0..depth.min(max_k + 1) {
            if self.levels[k].len() > MAX_CHECK_OPS {
                continue;
            }
            for &id in &DEFAULT_TABLE_ORDER[width..] {
                if self.test(tables, k, id, SUFFIX_CAP) {
                    return Some(TableProof {
                        rounds: k,
                        kind: ProofKind::Table(id),
                    });
                }
            }
        }
        if let Some(proof) = self.retry_exhausted(tables) {
            return Some(proof);
        }
        if depth != max_k + 1 {
            return None;
        }
        for k in depth..=MAX_DEV_ROUNDS {
            self.slot(k);
            let (prev, next) = self.levels.split_at_mut(k);
            dev(&prev[k - 1], &mut next[0])?;
            let t = &next[0];
            let has_redex = t
                .windows(2)
                .any(|p| matches!(p, [TermOp::App(_), TermOp::Lam]));
            if t.len() > MAX_CYCLE_OPS || !has_redex {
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
}

/// Prove divergence for a single closed preorder `Node` slice (supporting both `<= 43`-bit
/// and `>= 44`-bit terms) and optionally return a `BlcVerify.lean`-compatible [`BlcCert`].
pub fn prove_blc_divergence(
    tree: &[Node],
    dev_rounds: usize,
    table_width: usize,
) -> Option<BlcCert> {
    let plan = Plan::catalog_default(dev_rounds, table_width);
    let mut scratch = Scratch::default();
    let mut prover = NodeProver::default();
    let proof = find_table_or_periodic(tree, &plan, &mut scratch, &mut prover, false)?;
    Some(BlcCert {
        blc: blc::format_blc(tree)?,
        rounds: proof.rounds,
        kind: proof.kind,
        paths: Vec::new(),
    })
}

fn find_table_or_periodic(
    tree: &[Node],
    plan: &Plan<'_>,
    scratch: &mut Scratch,
    prover: &mut NodeProver,
    short: bool,
) -> Option<TableProof> {
    if blc_width(tree) <= 43 {
        if let Some(Rank::Small(lid)) = lid::encode(tree, 0) {
            return scratch.find(lid, plan, short);
        }
    }
    prover.find_nodes(tree, plan.rounds(), plan.width, short)
}

struct PhaseAChunk {
    closed: u64,
    normal: u64,
    normal_bypass: u64,
    beta_steps: u64,
    max_nf_bits: u64,
    max_witness: SmallVec<[Node; 16]>,
    survivors: Vec<SmallVec<[Node; 16]>>,
}

impl Default for PhaseAChunk {
    fn default() -> Self {
        Self {
            closed: 0,
            normal: 0,
            normal_bypass: 0,
            beta_steps: 0,
            max_nf_bits: 0,
            max_witness: SmallVec::new(),
            survivors: Vec::new(),
        }
    }
}

enum PhaseBOutcome {
    Normal {
        nf_bits: BigUint,
        witness_blc: String,
        symbol: Option<String>,
        steps: u64,
    },
    Divergent {
        kind: DivTag,
        cert: Option<BlcCert>,
    },
    Open,
}

#[derive(Clone, Copy)]
enum DivTag {
    Table,
    Periodic,
    Route,
}

#[derive(Default)]
struct PhaseBWorker {
    engine: Engine,
    machine: Machine,
    out: Vec<Node>,
    scratch: Scratch,
    prover: NodeProver,
}

fn resolve_survivor(
    tree: &[Node],
    cfg: &CensusConfig,
    plan: &Plan<'_>,
    w: &mut PhaseBWorker,
) -> PhaseBOutcome {
    // 1. Tier-1 fast safe-table / periodic check (~98% of divergent survivors in < 1 us).
    if let Some(proof) = find_table_or_periodic(tree, plan, &mut w.scratch, &mut w.prover, true) {
        return make_div_outcome(tree, proof, Vec::new(), cfg.emit_certs);
    }

    // 2. Symbolic Church-numeral / iteration-tower evaluation (resolves BBλ(35) = 3^27 in < 5 us).
    if let Some((sym, _)) = w.engine.symbolic_tree(tree, cfg.grammar_budget) {
        if let Some(nf_bits) = sym.blc_bits() {
            return PhaseBOutcome::Normal {
                nf_bits,
                witness_blc: blc::format_blc(tree).unwrap_or_default(),
                symbol: Some(sym.label()),
                steps: 0,
            };
        }
    }

    // 3. Tier-2 full 461-table + 64-round periodic complete-development check.
    if let Some(proof) = find_table_or_periodic(tree, plan, &mut w.scratch, &mut w.prover, false) {
        return make_div_outcome(tree, proof, Vec::new(), cfg.emit_certs);
    }

    // 4. Compact tree-grammar / DAG normalizer (handles non-symbolic large normal forms).
    if let Some(form) = w.engine.normalize_compact_tree(tree, 0, cfg.grammar_budget) {
        if let Some(nf_bits) = form.blc_bits() {
            return PhaseBOutcome::Normal {
                nf_bits,
                witness_blc: blc::format_blc(tree).unwrap_or_default(),
                symbol: None,
                steps: form
                    .steps
                    .as_ref()
                    .and_then(|s| u64::try_from(s).ok())
                    .unwrap_or(0),
            };
        }
    }

    // 5. Head-descent / structural-recurrence route search and table-after-beta search.
    let catalog = tables::catalog();
    let mut arena = RouteArena::default();
    if let Some(root) = arena.load_nodes(tree) {
        if let Some(outcome) = arena.find(0, root, RouteMode::BestFirst, 128, 256, catalog) {
            return match outcome {
                RouteOutcome::Table(c) => make_div_outcome(
                    tree,
                    TableProof {
                        rounds: c.rounds,
                        kind: c.kind,
                    },
                    c.paths,
                    cfg.emit_certs,
                ),
                RouteOutcome::Route(_) => PhaseBOutcome::Divergent {
                    kind: DivTag::Route,
                    cert: None,
                },
            };
        }
        for (mode, limit, cap) in [
            (RouteMode::HeadLinear, 256, 512),
            (RouteMode::LightLinear, 256, 512),
        ] {
            if arena.find(0, root, mode, limit, cap, &[]).is_some() {
                return PhaseBOutcome::Divergent {
                    kind: DivTag::Route,
                    cert: None,
                };
            }
        }
    }

    // 6. Deep Machine::run fallback before declaring open.
    if let Some((Status::Normal, steps)) = w.machine.run(tree, 0, 65_536, 262_144, &mut w.out) {
        return PhaseBOutcome::Normal {
            nf_bits: BigUint::from(blc_width(&w.out)),
            witness_blc: blc::format_blc(tree).unwrap_or_default(),
            symbol: None,
            steps,
        };
    }

    PhaseBOutcome::Open
}

fn make_div_outcome(
    tree: &[Node],
    proof: TableProof,
    paths: Vec<String>,
    emit_certs: bool,
) -> PhaseBOutcome {
    let kind = match proof.kind {
        ProofKind::Table(_) => DivTag::Table,
        ProofKind::Periodic(_) => DivTag::Periodic,
    };
    let cert = emit_certs.then(|| BlcCert {
        blc: blc::format_blc(tree).unwrap_or_default(),
        rounds: proof.rounds,
        kind: proof.kind,
        paths,
    });
    PhaseBOutcome::Divergent { kind, cert }
}

/// Run an exhaustive two-phase BLC census over exact bit-lengths `min_bits..=max_bits`.
pub fn census_range(min_bits: usize, max_bits: usize, cfg: CensusConfig) -> CensusReport {
    let mut report = CensusReport::default();
    if min_bits > max_bits || max_bits > MAX_BLC_BITS {
        return report;
    }
    let plan = Plan::catalog_default(cfg.dev_rounds, cfg.table_width);
    for bits in min_bits..=max_bits {
        let (row, certs) = census_bits(bits, &cfg, &plan);
        report.rows.push(row);
        if cfg.emit_certs {
            report.certs.extend(certs);
        }
    }
    if cfg.emit_certs {
        report.certs.sort_by(|a, b| {
            a.blc
                .len()
                .cmp(&b.blc.len())
                .then_with(|| a.blc.cmp(&b.blc))
        });
    }
    report
}

fn census_bits(bits: usize, cfg: &CensusConfig, plan: &Plan<'_>) -> (CensusRow, Vec<BlcCert>) {
    if bits < 4 {
        return (CensusRow::empty(bits), Vec::new());
    }
    let tasks = if cfg.parallel {
        split_prefixes(bits, cfg.target_tasks)
    } else {
        split_prefixes(bits, 1)
    };
    if tasks.is_empty() {
        return (CensusRow::empty(bits), Vec::new());
    }

    let run_chunk = |state: &crate::enum_blc::PrefixState| -> PhaseAChunk {
        let mut machine = Machine::default();
        let mut out = Vec::with_capacity(64);
        let mut chunk = PhaseAChunk::default();
        let bits_u64 = bits as u64;
        enumerate_prefix(state, &mut |tree, has_redex| {
            chunk.closed += 1;
            if !has_redex {
                chunk.normal += 1;
                chunk.normal_bypass += 1;
                if bits_u64 > chunk.max_nf_bits {
                    chunk.max_nf_bits = bits_u64;
                    chunk.max_witness.clear();
                    chunk.max_witness.extend_from_slice(tree);
                }
                return;
            }
            match machine.run(tree, 0, cfg.steps, cfg.nodes, &mut out) {
                Some((Status::Normal, steps)) => {
                    chunk.normal += 1;
                    chunk.beta_steps += steps;
                    let w = blc_width(&out);
                    if w > chunk.max_nf_bits {
                        chunk.max_nf_bits = w;
                        chunk.max_witness.clear();
                        chunk.max_witness.extend_from_slice(tree);
                    }
                }
                _ => {
                    chunk.survivors.push(SmallVec::from_slice(tree));
                }
            }
        });
        chunk
    };

    #[cfg(not(target_arch = "wasm32"))]
    let chunks: Vec<PhaseAChunk> = if cfg.parallel && tasks.len() > 1 {
        tasks.par_iter().map(run_chunk).collect()
    } else {
        tasks.iter().map(run_chunk).collect()
    };
    #[cfg(target_arch = "wasm32")]
    let chunks: Vec<PhaseAChunk> = tasks.iter().map(run_chunk).collect();

    let mut row = CensusRow::empty(bits);
    let mut best_u64 = 0u64;
    let mut best_nodes: SmallVec<[Node; 16]> = SmallVec::new();
    let mut survivors: Vec<SmallVec<[Node; 16]>> = Vec::new();
    for ch in chunks {
        row.closed += ch.closed;
        row.normal += ch.normal;
        row.normal_bypass += ch.normal_bypass;
        row.beta_steps += ch.beta_steps;
        if ch.max_nf_bits > best_u64 {
            best_u64 = ch.max_nf_bits;
            best_nodes = ch.max_witness;
        }
        survivors.extend(ch.survivors);
    }
    if best_u64 > 0 {
        row.max_nf_bits = BigUint::from(best_u64);
        row.max_nf_witness = blc::format_blc(&best_nodes).unwrap_or_default();
    }

    if survivors.is_empty() {
        return (row, Vec::new());
    }

    #[cfg(not(target_arch = "wasm32"))]
    let outcomes: Vec<PhaseBOutcome> = if cfg.parallel && survivors.len() > 16 {
        survivors
            .par_iter()
            .map_init(PhaseBWorker::default, |w, tree| {
                resolve_survivor(tree, cfg, plan, w)
            })
            .collect()
    } else {
        let mut w = PhaseBWorker::default();
        survivors
            .iter()
            .map(|tree| resolve_survivor(tree, cfg, plan, &mut w))
            .collect()
    };
    #[cfg(target_arch = "wasm32")]
    let outcomes: Vec<PhaseBOutcome> = {
        let mut w = PhaseBWorker::default();
        survivors
            .iter()
            .map(|tree| resolve_survivor(tree, cfg, plan, &mut w))
            .collect()
    };

    let mut certs = Vec::new();
    for outcome in outcomes {
        match outcome {
            PhaseBOutcome::Normal {
                nf_bits,
                witness_blc,
                symbol,
                steps,
            } => {
                row.normal += 1;
                row.normal_phase_b += 1;
                row.beta_steps = row.beta_steps.saturating_add(steps);
                if nf_bits > row.max_nf_bits {
                    row.max_nf_bits = nf_bits;
                    row.max_nf_witness = witness_blc;
                    row.max_nf_symbol = symbol;
                }
            }
            PhaseBOutcome::Divergent { kind, cert } => {
                row.divergent += 1;
                match kind {
                    DivTag::Table => row.divergent_table += 1,
                    DivTag::Periodic => row.divergent_periodic += 1,
                    DivTag::Route => row.divergent_route += 1,
                }
                if let Some(c) = cert {
                    certs.push(c);
                }
            }
            PhaseBOutcome::Open => {
                row.open += 1;
            }
        }
    }
    (row, certs)
}
