//! Two-phase parallel Binary Lambda Calculus (BLC) exhaustive census and `BlcVerify.lean`
//! certificate emission.
//!
//! - **Phase A:** Zero-allocation `[Node; 64]` enumeration with O(1) `has_redex` normal-form
//!   bypass and fast `Machine::run` evaluation across bit-reversal-interleaved prefix chunks.
//! - **Phase B:** Survivor resolution combining Tier-1/Tier-2 safe marking tables & periodic
//!   complete developments (`Scratch::find` for `L <= 43` and direct `&[Node]` prover for
//!   `L >= 44`), `Engine::symbolic_tree`, `Engine::normalize_compact_tree`, and `RouteArena`.

use crate::census_fast::{
    inline_tier1_check, lift_blc_cert_by_lams, lift_extra_line, lift_synth_cert_by_lams,
    CompactBlcCert,
};
pub use crate::certs::{format_blc_certs, prove_blc_divergence, BlcCert};
use crate::certs::{format_blc_pool, format_unitary_blc};
use crate::enum_blc::{
    a114852, blc_width, enumerate_prefix_filtered, nf_count_tables_u128, split_prefixes_filtered,
    MAX_BLC_BITS,
};
use limb_codec::{blc, Node, Status};
use limb_eval::grammar::{Budget, SizeRank};
use limb_eval::machine::Machine;
use limb_eval::Engine;
use limb_prove::extended_tables::{extended_plan, extended_tables};
use limb_prove::fast::{Plan, Scratch, TableProof};
use limb_prove::patterns::find_pattern_nodes;
use limb_prove::peel::{dead_outer_lams, peel_dead_lams};
use limb_prove::rates::find_rate_nodes;
use limb_prove::routes::{RouteArena, RouteMode, RouteOutcome};
use limb_prove::tables::{self, Table};
use limb_prove::trap::ProofKind;
use limb_prove::tree::{
    prove_tree, TableCatalog, TreeCert, TreeProof, TreeProveOpts, ARENA_RESET_CALLS,
};
use limb_prove::unitaries::find_unitary_nodes;
use num_bigint::BigUint;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use smallvec::SmallVec;
use std::ops::Range;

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
            steps: 128,
            nodes: 512,
            grammar_budget: Budget::default(),
            dev_rounds: 3,
            table_width: 32,
            emit_certs: false,
            parallel: true,
            target_tasks: 512,
        }
    }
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
    pub max_nf_bits_lb: u64,
    pub max_nf_rank: SizeRank,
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
            max_nf_bits_lb: 0,
            max_nf_rank: SizeRank::Exact(BigUint::ZERO),
            max_nf_witness: String::new(),
            max_nf_symbol: None,
        }
    }

    /// True if the winning Busy Beaver witness exceeds `2^(2^20)` bits (`max_nf_bits` unmaterialized).
    pub fn max_nf_is_astronomical(&self) -> bool {
        self.max_nf_rank.is_astronomical()
    }
}

/// Aggregated BLC census report over `[min_bits, max_bits]`.
#[derive(Clone, Debug, Default)]
pub struct CensusReport {
    pub rows: Vec<CensusRow>,
    pub certs: Vec<BlcCert>,
    pub extra_certs: Vec<String>,
    pub synth_certs: Vec<(String, Vec<String>, Table)>,
    pub open_blc: Vec<String>,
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
    pub fn total_beta_steps(&self) -> u128 {
        self.rows.iter().map(|r| u128::from(r.beta_steps)).sum()
    }
    pub fn total_certs(&self) -> usize {
        self.certs.len() + self.synth_certs.len() + self.extra_certs.len()
    }
    /// Format all certificates with a single unified deduplicated `T` table pool (`0..M`)
    /// covering curated, extended, and synthesized safe marking tables.
    pub fn format_lean_certs(&self) -> String {
        format_blc_pool(&self.certs, &self.synth_certs, &self.extra_certs)
    }
}

/// Direct `&[Node]` safe-table + periodic complete-development prover for arbitrarily large
/// BLC bitstrings (delegates directly to [`limb_prove::fast::Scratch::find_nodes`]).
#[derive(Default)]
pub struct NodeProver {
    scratch: Scratch,
}

impl NodeProver {
    /// Prove non-termination directly from a closed preorder `Node` slice without LID encoding.
    pub fn find_nodes(
        &mut self,
        tree: &[Node],
        rounds: usize,
        width: usize,
        short: bool,
    ) -> Option<TableProof> {
        let plan = Plan::catalog_default(rounds, width);
        self.scratch.find_nodes(tree, &plan, short)
    }
}

struct PhaseAChunk {
    closed: u64,
    normal: u64,
    normal_bypass: u64,
    divergent_table: u64,
    divergent_periodic: u64,
    beta_steps: u64,
    max_nf_bits: u64,
    max_witness: SmallVec<[Node; 16]>,
    tier1_certs: Vec<CompactBlcCert>,
    survivors: Vec<SmallVec<[Node; 16]>>,
}

impl Default for PhaseAChunk {
    fn default() -> Self {
        Self {
            closed: 0,
            normal: 0,
            normal_bypass: 0,
            divergent_table: 0,
            divergent_periodic: 0,
            beta_steps: 0,
            max_nf_bits: 0,
            max_witness: SmallVec::new(),
            tier1_certs: Vec::new(),
            survivors: Vec::new(),
        }
    }
}

enum PhaseBOutcome {
    Normal {
        rank: SizeRank,
        symbol: Option<String>,
        steps: u64,
    },
    Divergent {
        kind: DivTag,
        cert: Option<BlcCert>,
        extra_cert: Option<String>,
        synth_cert: Option<(String, Vec<String>, Table)>,
    },
    Open {
        blc: String,
    },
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
    scratch: Scratch,
    arena: RouteArena,
    arena_calls: u64,
}

fn make_extra_div(
    tree: &[Node],
    emit_certs: bool,
    fmt: impl FnOnce(&str) -> String,
) -> PhaseBOutcome {
    PhaseBOutcome::Divergent {
        kind: DivTag::Route,
        cert: None,
        extra_cert: emit_certs
            .then(|| blc::format_blc(tree).map(|b| fmt(&b)).unwrap_or_default())
            .filter(|s| !s.is_empty()),
        synth_cert: None,
    }
}

fn make_normal(
    _tree: &[Node],
    rank: SizeRank,
    symbol: Option<String>,
    steps: u64,
) -> PhaseBOutcome {
    PhaseBOutcome::Normal {
        rank,
        symbol,
        steps,
    }
}

fn make_route_outcome(tree: &[Node], outcome: RouteOutcome, emit_certs: bool) -> PhaseBOutcome {
    match outcome {
        RouteOutcome::Table(c) => make_div_outcome(
            tree,
            TableProof {
                rounds: c.rounds,
                kind: c.kind,
            },
            c.paths,
            emit_certs,
        ),
        RouteOutcome::Route(rc) => {
            make_extra_div(tree, emit_certs, |b| TreeCert::Route(rc).format_blc(b))
        }
    }
}

fn resolve_survivor(
    tree: &[Node],
    cfg: &CensusConfig,
    plan: &Plan<'_>,
    ext_plan: &Plan<'_>,
    w: &mut PhaseBWorker,
) -> PhaseBOutcome {
    let dead = dead_outer_lams(tree);
    if dead > 0 && dead <= 1024 {
        let peeled = peel_dead_lams(tree, dead);
        let outcome = resolve_survivor_core(&peeled, cfg, plan, ext_plan, w);
        return match outcome {
            PhaseBOutcome::Normal {
                mut rank,
                symbol,
                steps,
            } => {
                for _ in 0..dead {
                    rank = rank.add_dead_lam();
                }
                PhaseBOutcome::Normal {
                    rank,
                    symbol: symbol.map(|s| format!("L({dead},{s})")),
                    steps,
                }
            }
            PhaseBOutcome::Divergent {
                kind,
                cert,
                extra_cert,
                synth_cert,
            } => {
                if !cfg.emit_certs {
                    return PhaseBOutcome::Divergent {
                        kind,
                        cert: None,
                        extra_cert: None,
                        synth_cert: None,
                    };
                }
                let target_bits = blc_width(tree) as usize;
                let mut new_certs = Vec::new();
                let mut new_synth = Vec::new();
                let mut new_extra = Vec::new();
                if let Some(c) = cert {
                    lift_blc_cert_by_lams(&c, dead, &mut new_certs, &mut new_extra);
                }
                if let Some((b, paths, tbl)) = synth_cert {
                    lift_synth_cert_by_lams(&b, &paths, &tbl, dead, &mut new_synth, &mut new_extra);
                }
                if let Some(ec) = extra_cert {
                    new_extra.push(lift_extra_line(&ec, target_bits));
                }
                PhaseBOutcome::Divergent {
                    kind,
                    cert: new_certs.pop(),
                    extra_cert: new_extra.pop(),
                    synth_cert: new_synth.pop(),
                }
            }
            PhaseBOutcome::Open { .. } => PhaseBOutcome::Open {
                blc: blc::format_blc(tree).unwrap_or_default(),
            },
        };
    }
    resolve_survivor_core(tree, cfg, plan, ext_plan, w)
}

fn resolve_survivor_core(
    tree: &[Node],
    cfg: &CensusConfig,
    plan: &Plan<'_>,
    ext_plan: &Plan<'_>,
    w: &mut PhaseBWorker,
) -> PhaseBOutcome {
    // 1. Tier-1 fast safe-table / periodic check directly on &[Node] (~98% of divergent survivors).
    if let Some(proof) = w.scratch.find_nodes(tree, plan, true) {
        return make_div_outcome(tree, proof, Vec::new(), cfg.emit_certs);
    }

    // 1b. Medium normal-order escalation for Phase A normal survivors (preserves exact beta_steps).
    if cfg.steps < 1024 || cfg.nodes < 4096 {
        if let Some((Status::Normal, steps, width)) =
            w.machine
                .run_blc_width(tree, 0, cfg.steps.max(1024), cfg.nodes.max(4096))
        {
            return make_normal(tree, SizeRank::Exact(BigUint::from(width)), None, steps);
        }
    }

    // 2. Symbolic Church-numeral / iteration-tower / Const / dead-lambda evaluation.
    // ALWAYS counts as Normal even when `blc_bits()` is `None` (astronomical towers > 2^(2^20)).
    if let Some((sym, _)) = w.engine.symbolic_tree(tree, cfg.grammar_budget) {
        return make_normal(tree, sym.size_rank(), Some(sym.label()), 0);
    }

    // 3. Tier-2 suffix + full-fuel 461-table + 64-round periodic complete-development check.
    if let Some(proof) = w.scratch.find_tier2_nodes(tree, plan) {
        return make_div_outcome(tree, proof, Vec::new(), cfg.emit_certs);
    }

    // 4. Compact tree-grammar / DAG normalizer (ALWAYS counts as Normal even if blc_bits() == None).
    if let Some(form) = w.engine.normalize_compact_tree(tree, 0, cfg.grammar_budget) {
        let rank = if let Some(b) = form.blc_bits() {
            SizeRank::from_exact(b)
        } else if form.nodes > BigUint::ZERO {
            SizeRank::from_exact(&form.nodes * 2u8)
        } else {
            SizeRank::Unknown
        };
        let steps = form
            .steps
            .as_ref()
            .and_then(|s| u64::try_from(s).ok())
            .unwrap_or(0);
        return make_normal(tree, rank, None, steps);
    }

    // 5. Head-descent / structural-recurrence route search and table-after-beta search.
    let catalog = tables::catalog();
    w.arena_calls += 1;
    if w.arena_calls > ARENA_RESET_CALLS {
        w.arena = RouteArena::default();
        w.arena_calls = 0;
    }
    if let Some(root) = w.arena.load_nodes(tree) {
        if let Some(outcome) = w
            .arena
            .find(0, root, RouteMode::BestFirst, 128, 256, catalog)
        {
            return make_route_outcome(tree, outcome, cfg.emit_certs);
        }
        for (mode, limit, cap) in [
            (RouteMode::HeadLinear, 256, 512),
            (RouteMode::LightLinear, 256, 512),
        ] {
            if let Some(RouteOutcome::Route(rc)) = w.arena.find(0, root, mode, limit, cap, &[]) {
                return make_extra_div(tree, cfg.emit_certs, |b| TreeCert::Route(rc).format_blc(b));
            }
        }
    }

    // 6. Tier-3 extended safe marking tables (all 2,000 tables, BlcVerify.lean-compatible).
    if let Some(mut proof) = w.scratch.find_nodes(tree, ext_plan, false) {
        if let ProofKind::Table(idx) = proof.kind {
            proof.kind = ProofKind::Table(catalog.len() + idx);
        }
        return make_div_outcome(tree, proof, Vec::new(), cfg.emit_certs);
    }

    // 7. FullStrategies + affine rates + DAG patterns + unitaries/nested-rates fallback.
    if let Some(root) = w.arena.load_nodes(tree) {
        if let Some(outcome) = w
            .arena
            .find(0, root, RouteMode::FullStrategies, 128, 1024, catalog)
        {
            return make_route_outcome(tree, outcome, cfg.emit_certs);
        }
    }
    if let Some(rc) = find_rate_nodes(tree, 6) {
        return make_extra_div(tree, cfg.emit_certs, |b| TreeCert::Rate(rc).format_blc(b));
    }
    if let Some(pc) = find_pattern_nodes(tree, false) {
        return make_extra_div(tree, cfg.emit_certs, |b| {
            TreeCert::Pattern(pc).format_blc(b)
        });
    }
    if let Some(uc) = find_unitary_nodes(tree, 6) {
        return make_extra_div(tree, cfg.emit_certs, |b| format_unitary_blc(b, &uc));
    }

    // 8. Deep zero-allocation Machine::run_blc_width fallback.
    if let Some((Status::Normal, steps, width)) = w.machine.run_blc_width(tree, 0, 65_536, 262_144)
    {
        return make_normal(tree, SizeRank::Exact(BigUint::from(width)), None, steps);
    }

    // 9. Deep arbitrary-term prover (`schemes`, extended `RouteArena`, CDCL `SynthTable`).
    let deep_opts = TreeProveOpts {
        max_steps: 65_536,
        max_nodes: 262_144,
        dev_rounds: cfg.dev_rounds.max(4),
        grammar_work: cfg.grammar_budget.work.max(320_000),
        grammar_bits: cfg.grammar_budget.bits,
        deep: true,
    };
    match prove_tree(tree, &deep_opts) {
        TreeProof::Normal { steps, nf_tree, .. } => make_normal(
            tree,
            SizeRank::Exact(BigUint::from(blc_width(&nf_tree))),
            None,
            steps,
        ),
        TreeProof::NormalSymbolic { symbol, .. } => {
            make_normal(tree, symbol.size_rank(), Some(symbol.label()), 0)
        }
        TreeProof::NormalCompact {
            method,
            nodes,
            steps,
            ..
        } => {
            let s = steps
                .as_ref()
                .and_then(|k| u64::try_from(k).ok())
                .unwrap_or(0);
            let rank = if matches!(
                method,
                "simple_type" | "iterate_classes" | "endo_classes" | "exponent_stack"
            ) {
                SizeRank::Unknown
            } else if method == "demand" {
                if nodes > BigUint::ZERO {
                    SizeRank::from_exact(nodes)
                } else {
                    SizeRank::Unknown
                }
            } else if nodes > BigUint::ZERO {
                SizeRank::from_exact(nodes * 2u8)
            } else {
                SizeRank::Unknown
            };
            make_normal(tree, rank, None, s)
        }
        TreeProof::Divergent { cert } => match cert {
            TreeCert::TableOrPeriodic {
                catalog: cat,
                rounds,
                mut kind,
                paths,
            } => {
                if let (TableCatalog::Extended, ProofKind::Table(idx)) = (cat, &mut kind) {
                    *idx += catalog.len();
                }
                make_div_outcome(tree, TableProof { rounds, kind }, paths, cfg.emit_certs)
            }
            TreeCert::SynthTable { table, paths } => PhaseBOutcome::Divergent {
                kind: DivTag::Table,
                cert: None,
                extra_cert: None,
                synth_cert: cfg
                    .emit_certs
                    .then(|| blc::format_blc(tree).map(|b| (b, paths, table)))
                    .flatten(),
            },
            other => make_extra_div(tree, cfg.emit_certs, |b| other.format_blc(b)),
        },
        TreeProof::Unknown => PhaseBOutcome::Open {
            blc: blc::format_blc(tree).unwrap_or_default(),
        },
    }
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
    PhaseBOutcome::Divergent {
        kind,
        cert,
        extra_cert: None,
        synth_cert: None,
    }
}

fn trivial_normal_blc(bits: usize) -> String {
    if bits < 4 {
        return String::new();
    }
    if bits.is_multiple_of(2) {
        let mut s = "00".repeat(bits / 2 - 1);
        s.push_str("10");
        s
    } else if bits >= 7 {
        let mut s = "00".repeat((bits - 3) / 2);
        s.push_str("110");
        s
    } else {
        String::new()
    }
}

fn update_max_nf(
    row: &mut CensusRow,
    rank: SizeRank,
    witness: String,
    symbol: Option<String>,
) -> bool {
    if rank > row.max_nf_rank {
        match &rank {
            SizeRank::Exact(b) => {
                row.max_nf_bits_lb = b.bits();
                row.max_nf_bits = b.clone();
            }
            _ => {
                row.max_nf_bits = BigUint::ZERO;
                row.max_nf_bits_lb = rank.bits_lower_bound();
            }
        }
        row.max_nf_rank = rank;
        row.max_nf_witness = witness;
        row.max_nf_symbol = symbol;
        true
    } else {
        false
    }
}

struct PrevBits<'a> {
    row: &'a CensusRow,
    open: &'a [String],
    certs: &'a [BlcCert],
    synth_certs: &'a [(String, Vec<String>, Table)],
    extra_certs: &'a [String],
}

struct BitsResult {
    row: CensusRow,
    certs: Vec<BlcCert>,
    extra_certs: Vec<String>,
    synth_certs: Vec<(String, Vec<String>, Table)>,
    open_blc: Vec<String>,
}

/// Run an exhaustive two-phase BLC census over exact bit-lengths `min_bits..=max_bits`.
pub fn census_range(min_bits: usize, max_bits: usize, cfg: CensusConfig) -> CensusReport {
    let mut report = CensusReport::default();
    if min_bits > max_bits || max_bits > MAX_BLC_BITS {
        return report;
    }
    let plan = Plan::catalog_default(cfg.dev_rounds, cfg.table_width);
    let ext_plan = extended_plan(4, extended_tables().len());
    let (nf_tbl, _) = nf_count_tables_u128(max_bits);
    let mut open_by_bits: Vec<Vec<String>> = vec![Vec::new(); max_bits + 1];
    let mut cert_ranges: Vec<(Range<usize>, Range<usize>, Range<usize>)> = Vec::new();

    for bits in min_bits..=max_bits {
        let prev = if bits >= 13 && min_bits <= bits - 2 {
            let idx = bits - 2 - min_bits;
            let (cr, sr, er) = if cfg.emit_certs {
                (
                    cert_ranges[idx].0.clone(),
                    cert_ranges[idx].1.clone(),
                    cert_ranges[idx].2.clone(),
                )
            } else {
                (0..0, 0..0, 0..0)
            };
            Some(PrevBits {
                row: &report.rows[idx],
                open: open_by_bits[bits - 2].as_slice(),
                certs: &report.certs[cr],
                synth_certs: &report.synth_certs[sr],
                extra_certs: &report.extra_certs[er],
            })
        } else {
            None
        };
        let res = census_bits(bits, &cfg, &plan, &ext_plan, &nf_tbl, prev);
        open_by_bits[bits] = res.open_blc.clone();
        report.open_blc.extend(res.open_blc);
        report.rows.push(res.row);
        if cfg.emit_certs {
            let c0 = report.certs.len();
            let s0 = report.synth_certs.len();
            let e0 = report.extra_certs.len();
            report.certs.extend(res.certs);
            report.synth_certs.extend(res.synth_certs);
            report.extra_certs.extend(res.extra_certs);
            cert_ranges.push((
                c0..report.certs.len(),
                s0..report.synth_certs.len(),
                e0..report.extra_certs.len(),
            ));
        } else {
            cert_ranges.push((0..0, 0..0, 0..0));
        }
    }
    report
        .open_blc
        .sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    report.open_blc.dedup();
    if cfg.emit_certs {
        report.certs.sort_by(|a, b| {
            a.blc
                .len()
                .cmp(&b.blc.len())
                .then_with(|| a.blc.cmp(&b.blc))
        });
        report.extra_certs.sort();
        report.extra_certs.dedup();
    }
    report
}

fn census_bits(
    bits: usize,
    cfg: &CensusConfig,
    plan: &Plan<'_>,
    ext_plan: &Plan<'_>,
    nf_tbl: &[Vec<u128>],
    prev: Option<PrevBits<'_>>,
) -> BitsResult {
    let empty_res = |row| BitsResult {
        row,
        certs: Vec::new(),
        extra_certs: Vec::new(),
        synth_certs: Vec::new(),
        open_blc: Vec::new(),
    };
    if bits < 4 {
        return empty_res(CensusRow::empty(bits));
    }

    let mut row = CensusRow::empty(bits);
    let mut open_blc = Vec::new();
    let mut certs = Vec::new();
    let mut extra_certs = Vec::new();
    let mut synth_certs = Vec::new();
    let mut inherited_winner = false;
    let skip_normal = bits >= 13;
    let skip_dead_outer = prev.is_some();

    if let Some(ref pb) = prev {
        let p = pb.row;
        // Exact dead-outer-lambda bijection: M (bits-2) <-> \x. M (bits).
        row.closed = p.closed;
        row.normal = p.normal;
        row.normal_bypass = p.normal_bypass;
        row.normal_phase_b = p.normal_phase_b;
        row.divergent = p.divergent;
        row.divergent_table = p.divergent_table;
        row.divergent_periodic = p.divergent_periodic;
        row.divergent_route = p.divergent_route;
        row.open = p.open;
        row.beta_steps = p.beta_steps;
        for s in pb.open {
            open_blc.push(format!("00{s}"));
        }
        if cfg.emit_certs {
            certs.reserve(pb.certs.len());
            for c in pb.certs {
                lift_blc_cert_by_lams(c, 1, &mut certs, &mut extra_certs);
            }
            for (b, paths, tbl) in pb.synth_certs {
                lift_synth_cert_by_lams(b, paths, tbl, 1, &mut synth_certs, &mut extra_certs);
            }
            for ec in pb.extra_certs {
                extra_certs.push(lift_extra_line(ec, bits));
            }
        }
        if p.max_nf_rank > SizeRank::Exact(BigUint::ZERO) {
            let lifted = p.max_nf_rank.add_dead_lam();
            match &lifted {
                SizeRank::Exact(b) => {
                    row.max_nf_bits = b.clone();
                    row.max_nf_bits_lb = b.bits();
                }
                _ => {
                    row.max_nf_bits = BigUint::ZERO;
                    row.max_nf_bits_lb = lifted.bits_lower_bound();
                }
            }
            row.max_nf_rank = lifted;
            row.max_nf_witness = format!("00{}", p.max_nf_witness);
            inherited_winner = true;
        }
        // Live beta-normal forms of exact length `bits`.
        let live_nf = (nf_tbl[bits][0] - nf_tbl[bits - 2][0]) as u64;
        row.closed += live_nf;
        row.normal += live_nf;
        row.normal_bypass += live_nf;
    } else if skip_normal {
        let all_nf = nf_tbl[bits][0] as u64;
        row.closed += all_nf;
        row.normal += all_nf;
        row.normal_bypass += all_nf;
        if all_nf > 0 {
            let b = BigUint::from(bits as u64);
            row.max_nf_bits_lb = b.bits();
            row.max_nf_rank = SizeRank::Exact(b.clone());
            row.max_nf_bits = b;
            row.max_nf_witness = trivial_normal_blc(bits);
        }
    }

    let tasks = if cfg.parallel {
        split_prefixes_filtered(bits, cfg.target_tasks, skip_normal, skip_dead_outer)
    } else {
        split_prefixes_filtered(bits, 1, skip_normal, skip_dead_outer)
    };

    let run_chunk = |state: &crate::enum_blc::PrefixState| -> PhaseAChunk {
        let mut machine = Machine::default();
        let mut scratch = Scratch::default();
        let mut chunk = PhaseAChunk::default();
        let bits_u64 = bits as u64;
        enumerate_prefix_filtered(
            state,
            skip_normal,
            skip_dead_outer,
            &mut |tree, has_redex| {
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
                match machine.run_blc_width(tree, 0, cfg.steps, cfg.nodes) {
                    Some((Status::Normal, steps, w)) => {
                        chunk.normal += 1;
                        chunk.beta_steps += steps;
                        if w > chunk.max_nf_bits {
                            chunk.max_nf_bits = w;
                            chunk.max_witness.clear();
                            chunk.max_witness.extend_from_slice(tree);
                        }
                    }
                    _ => {
                        if let Some(compact) = inline_tier1_check(tree, bits, plan, &mut scratch) {
                            if compact.is_table() {
                                chunk.divergent_table += 1;
                            } else {
                                chunk.divergent_periodic += 1;
                            }
                            if cfg.emit_certs {
                                chunk.tier1_certs.push(compact);
                            }
                        } else {
                            chunk.survivors.push(SmallVec::from_slice(tree));
                        }
                    }
                }
            },
        );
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

    let mut best_u64 = 0u64;
    let mut best_nodes: SmallVec<[Node; 16]> = SmallVec::new();
    let mut survivors: Vec<SmallVec<[Node; 16]>> = Vec::new();
    for ch in chunks {
        row.closed += ch.closed;
        row.normal += ch.normal;
        row.normal_bypass += ch.normal_bypass;
        row.divergent += ch.divergent_table + ch.divergent_periodic;
        row.divergent_table += ch.divergent_table;
        row.divergent_periodic += ch.divergent_periodic;
        row.beta_steps += ch.beta_steps;
        if ch.max_nf_bits > best_u64 {
            best_u64 = ch.max_nf_bits;
            best_nodes = ch.max_witness;
        }
        if cfg.emit_certs {
            certs.extend(ch.tier1_certs.into_iter().map(CompactBlcCert::to_blc_cert));
        }
        survivors.extend(ch.survivors);
    }
    if best_u64 > 0
        && update_max_nf(
            &mut row,
            SizeRank::Exact(BigUint::from(best_u64)),
            blc::format_blc(&best_nodes).unwrap_or_default(),
            None,
        )
    {
        inherited_winner = false;
    }

    if !survivors.is_empty() {
        #[cfg(not(target_arch = "wasm32"))]
        let outcomes: Vec<PhaseBOutcome> = if cfg.parallel && survivors.len() > 16 {
            survivors
                .par_iter()
                .map_init(PhaseBWorker::default, |w, tree| {
                    resolve_survivor(tree, cfg, plan, ext_plan, w)
                })
                .collect()
        } else {
            let mut w = PhaseBWorker::default();
            survivors
                .iter()
                .map(|tree| resolve_survivor(tree, cfg, plan, ext_plan, &mut w))
                .collect()
        };
        #[cfg(target_arch = "wasm32")]
        let outcomes: Vec<PhaseBOutcome> = {
            let mut w = PhaseBWorker::default();
            survivors
                .iter()
                .map(|tree| resolve_survivor(tree, cfg, plan, ext_plan, &mut w))
                .collect()
        };

        for (tree, outcome) in survivors.iter().zip(outcomes) {
            match outcome {
                PhaseBOutcome::Normal {
                    rank,
                    symbol,
                    steps,
                } => {
                    row.normal += 1;
                    row.normal_phase_b += 1;
                    row.beta_steps = row.beta_steps.saturating_add(steps);
                    if rank > row.max_nf_rank {
                        let witness_blc = blc::format_blc(tree).unwrap_or_default();
                        if update_max_nf(&mut row, rank, witness_blc, symbol) {
                            inherited_winner = false;
                        }
                    }
                }
                PhaseBOutcome::Divergent {
                    kind,
                    cert,
                    extra_cert,
                    synth_cert,
                } => {
                    row.divergent += 1;
                    match kind {
                        DivTag::Table => row.divergent_table += 1,
                        DivTag::Periodic => row.divergent_periodic += 1,
                        DivTag::Route => row.divergent_route += 1,
                    }
                    if let Some(c) = cert {
                        certs.push(c);
                    }
                    if let Some(ec) = extra_cert {
                        extra_certs.push(ec);
                    }
                    if let Some(sc) = synth_cert {
                        synth_certs.push(sc);
                    }
                }
                PhaseBOutcome::Open { blc } => {
                    row.open += 1;
                    open_blc.push(blc);
                }
            }
        }
    }

    if inherited_winner {
        if let Some(pb) = prev {
            if pb.row.max_nf_symbol.is_some() {
                if let Some(t) = blc::parse_blc(&row.max_nf_witness) {
                    let mut eng = Engine::default();
                    row.max_nf_symbol = eng
                        .symbolic_tree(&t, cfg.grammar_budget)
                        .map(|(s, _)| s.label());
                }
            }
        }
    }

    debug_assert_eq!(row.closed as u128, a114852(bits));
    debug_assert_eq!(row.closed, row.normal + row.divergent + row.open);

    BitsResult {
        row,
        certs,
        extra_certs,
        synth_certs,
        open_blc,
    }
}
