//! Two-phase parallel Binary Lambda Calculus (BLC) exhaustive census and `BlcVerify.lean`
//! certificate emission.
//!
//! - **Phase A:** Zero-allocation `[Node; 64]` enumeration with O(1) `has_redex` normal-form
//!   bypass and fast `Machine::run` evaluation across bit-reversal-interleaved prefix chunks.
//! - **Phase B:** Survivor resolution combining Tier-1/Tier-2 safe marking tables & periodic
//!   complete developments (`Scratch::find` for `L <= 43` and direct `&[Node]` prover for
//!   `L >= 44`), `Engine::symbolic_tree`, `Engine::normalize_compact_tree`, and `RouteArena`.

use crate::enum_blc::{
    a114852, blc_width, enumerate_prefix_filtered, nf_count_tables_u128, split_prefixes_filtered,
    MAX_BLC_BITS,
};
use limb_codec::{blc, Node, Status};
use limb_eval::grammar::Budget;
use limb_eval::machine::Machine;
use limb_eval::Engine;
use limb_prove::extended_tables::{extended_plan, extended_tables};
use limb_prove::fast::{Plan, Scratch, TableProof};
use limb_prove::patterns::find_pattern_nodes;
use limb_prove::rates::find_rate_nodes;
use limb_prove::routes::{RouteArena, RouteMode, RouteOutcome};
use limb_prove::tables::{self, format_lean_table, Table};
use limb_prove::trap::ProofKind;
use limb_prove::tree::{prove_tree, TableCatalog, TreeCert, TreeProof, TreeProveOpts};
use limb_prove::unitaries::{find_unitary_nodes, UnitaryCert, UnitaryKind};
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
/// Supports both curated (`0..461`) and extended (`461..`) table indices seamlessly.
pub fn format_blc_certs(certs: &[BlcCert]) -> String {
    format_blc_pool(certs, &[], &[])
}

fn format_blc_pool(
    certs: &[BlcCert],
    synth_certs: &[(String, Vec<String>, Table)],
    extra_certs: &[String],
) -> String {
    let curated = tables::catalog();
    let ext = extended_tables();
    let mut pool_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut pool_lines: Vec<String> = Vec::new();
    let mut intern_table = |tbl: &Table| -> usize {
        let line = format_lean_table(tbl);
        if let Some(&idx) = pool_map.get(&line) {
            idx
        } else {
            let idx = pool_lines.len();
            pool_map.insert(line.clone(), idx);
            pool_lines.push(line);
            idx
        }
    };

    struct BEntry<'a> {
        blc: &'a str,
        rounds: usize,
        tbl_idx: Option<usize>,
        period: usize,
        paths: &'a [String],
    }
    let mut b_entries: Vec<BEntry<'_>> = Vec::with_capacity(certs.len() + synth_certs.len());
    for c in certs {
        match c.kind {
            ProofKind::Table(orig) => {
                let tbl = if orig < curated.len() {
                    &curated[orig]
                } else {
                    &ext[orig - curated.len()]
                };
                let idx = intern_table(tbl);
                b_entries.push(BEntry {
                    blc: &c.blc,
                    rounds: c.rounds,
                    tbl_idx: Some(idx),
                    period: 0,
                    paths: &c.paths,
                });
            }
            ProofKind::Periodic(p) => {
                b_entries.push(BEntry {
                    blc: &c.blc,
                    rounds: c.rounds,
                    tbl_idx: None,
                    period: p,
                    paths: &c.paths,
                });
            }
        }
    }
    for (blc_str, paths, tbl) in synth_certs {
        let idx = intern_table(tbl);
        b_entries.push(BEntry {
            blc: blc_str,
            rounds: 0,
            tbl_idx: Some(idx),
            period: 0,
            paths,
        });
    }
    b_entries.sort_by(|a, b| a.blc.len().cmp(&b.blc.len()).then_with(|| a.blc.cmp(b.blc)));
    b_entries.dedup_by(|a, b| a.blc == b.blc);

    let mut out = String::new();
    for line in &pool_lines {
        out.push_str(line);
        out.push('\n');
    }
    for e in &b_entries {
        out.push_str("B ");
        out.push_str(e.blc);
        out.push(' ');
        out.push_str(&e.rounds.to_string());
        out.push(' ');
        if let Some(idx) = e.tbl_idx {
            out.push_str(&idx.to_string());
        } else {
            out.push('-');
            out.push_str(&e.period.to_string());
        }
        for p in e.paths {
            out.push(' ');
            out.push_str(p);
        }
        out.push('\n');
    }
    if !extra_certs.is_empty() {
        let mut extra = extra_certs.to_vec();
        extra.sort();
        extra.dedup();
        for line in extra {
            out.push_str(&line);
            out.push('\n');
        }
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
    pub max_nf_bits_lb: u64,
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
            max_nf_witness: String::new(),
            max_nf_symbol: None,
        }
    }

    /// True if the winning Busy Beaver witness exceeds `2^(2^20)` bits (`max_nf_bits` unmaterialized).
    pub fn max_nf_is_astronomical(&self) -> bool {
        self.max_nf_bits == BigUint::ZERO && self.max_nf_bits_lb > 0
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
    pub fn total_beta_steps(&self) -> u64 {
        self.rows.iter().map(|r| r.beta_steps).sum()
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

/// Prove divergence for a single closed preorder `Node` slice (supporting both `<= 43`-bit
/// and `>= 44`-bit terms) and optionally return a `BlcVerify.lean`-compatible [`BlcCert`].
pub fn prove_blc_divergence(
    tree: &[Node],
    dev_rounds: usize,
    table_width: usize,
) -> Option<BlcCert> {
    let plan = Plan::catalog_default(dev_rounds, table_width);
    let mut scratch = Scratch::default();
    let proof = scratch.find_nodes(tree, &plan, false)?;
    Some(BlcCert {
        blc: blc::format_blc(tree)?,
        rounds: proof.rounds,
        kind: proof.kind,
        paths: Vec::new(),
    })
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
        nf_bits: Option<BigUint>,
        bits_lb: u64,
        witness_blc: String,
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
}

fn format_unitary_blc(blc_str: &str, uc: &UnitaryCert) -> String {
    let pre = if uc.pre.is_empty() {
        "-".to_owned()
    } else {
        uc.pre.join(",")
    };
    match uc.kind {
        UnitaryKind::Unitary => format!("BU {blc_str} {pre} {} {}", uc.lams, uc.extra),
        UnitaryKind::NestedRate { p, a, b } => {
            format!("BNR {blc_str} {pre} {} {} {p} {a} {b}", uc.lams, uc.extra)
        }
    }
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
    tree: &[Node],
    nf_bits: Option<BigUint>,
    bits_lb: u64,
    symbol: Option<String>,
    steps: u64,
) -> PhaseBOutcome {
    PhaseBOutcome::Normal {
        nf_bits,
        bits_lb,
        witness_blc: blc::format_blc(tree).unwrap_or_default(),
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
            let nf = BigUint::from(width);
            let lb = nf.bits();
            return make_normal(tree, Some(nf), lb, None, steps);
        }
    }

    // 2. Symbolic Church-numeral / iteration-tower / Const / dead-lambda evaluation.
    // ALWAYS counts as Normal even when `blc_bits()` is `None` (astronomical towers > 2^(2^20)).
    if let Some((sym, _)) = w.engine.symbolic_tree(tree, cfg.grammar_budget) {
        let nf_bits = sym.blc_bits();
        let lb = nf_bits
            .as_ref()
            .map_or_else(|| sym.blc_bits_lower_bound(), BigUint::bits);
        return make_normal(tree, nf_bits, lb, Some(sym.label()), 0);
    }

    // 3. Tier-2 suffix + full-fuel 461-table + 64-round periodic complete-development check.
    if let Some(proof) = w.scratch.find_tier2_nodes(tree, plan) {
        return make_div_outcome(tree, proof, Vec::new(), cfg.emit_certs);
    }

    // 4. Compact tree-grammar / DAG normalizer (ALWAYS counts as Normal even if blc_bits() == None).
    if let Some(form) = w.engine.normalize_compact_tree(tree, 0, cfg.grammar_budget) {
        let nf_bits = form.blc_bits();
        let lb = nf_bits
            .as_ref()
            .map_or_else(|| form.nodes.bits().saturating_add(1), BigUint::bits);
        let steps = form
            .steps
            .as_ref()
            .and_then(|s| u64::try_from(s).ok())
            .unwrap_or(0);
        return make_normal(tree, nf_bits, lb, None, steps);
    }

    // 5. Head-descent / structural-recurrence route search and table-after-beta search.
    let catalog = tables::catalog();
    let mut arena = RouteArena::default();
    if let Some(root) = arena.load_nodes(tree) {
        if let Some(outcome) = arena.find(0, root, RouteMode::BestFirst, 128, 256, catalog) {
            return make_route_outcome(tree, outcome, cfg.emit_certs);
        }
        for (mode, limit, cap) in [
            (RouteMode::HeadLinear, 256, 512),
            (RouteMode::LightLinear, 256, 512),
        ] {
            if let Some(RouteOutcome::Route(rc)) = arena.find(0, root, mode, limit, cap, &[]) {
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
    if let Some(root) = arena.load_nodes(tree) {
        if let Some(outcome) = arena.find(0, root, RouteMode::FullStrategies, 128, 1024, catalog) {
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
        let nf = BigUint::from(width);
        let lb = nf.bits();
        return make_normal(tree, Some(nf), lb, None, steps);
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
        TreeProof::Normal { steps, nf_tree, .. } => {
            let nf = BigUint::from(blc_width(&nf_tree));
            let lb = nf.bits();
            make_normal(tree, Some(nf), lb, None, steps)
        }
        TreeProof::NormalSymbolic { symbol, .. } => {
            let nf_bits = symbol.blc_bits();
            let lb = nf_bits
                .as_ref()
                .map_or_else(|| symbol.blc_bits_lower_bound(), BigUint::bits);
            make_normal(tree, nf_bits, lb, Some(symbol.label()), 0)
        }
        TreeProof::NormalCompact { nodes, steps, .. } => {
            let s = steps
                .as_ref()
                .and_then(|k| u64::try_from(k).ok())
                .unwrap_or(0);
            make_normal(tree, None, nodes.bits().saturating_add(1), None, s)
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
    nf_bits: Option<BigUint>,
    bits_lb: u64,
    witness: String,
    symbol: Option<String>,
) -> bool {
    let cur_astro = row.max_nf_is_astronomical();
    let better = match &nf_bits {
        None => !cur_astro || bits_lb > row.max_nf_bits_lb,
        Some(b) => !cur_astro && *b > row.max_nf_bits,
    };
    if better {
        match nf_bits {
            Some(b) => {
                row.max_nf_bits_lb = b.bits();
                row.max_nf_bits = b;
            }
            None => {
                row.max_nf_bits = BigUint::ZERO;
                row.max_nf_bits_lb = bits_lb.max(1);
            }
        }
        row.max_nf_witness = witness;
        row.max_nf_symbol = symbol;
    }
    better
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

    for bits in min_bits..=max_bits {
        let prev = if !cfg.emit_certs && bits >= 13 && min_bits <= bits - 2 {
            Some((
                &report.rows[bits - 2 - min_bits],
                open_by_bits[bits - 2].as_slice(),
            ))
        } else {
            None
        };
        let res = census_bits(bits, &cfg, &plan, &ext_plan, &nf_tbl, prev);
        open_by_bits[bits] = res.open_blc.clone();
        report.open_blc.extend(res.open_blc);
        report.rows.push(res.row);
        if cfg.emit_certs {
            report.certs.extend(res.certs);
            report.extra_certs.extend(res.extra_certs);
            report.synth_certs.extend(res.synth_certs);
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
    prev: Option<(&CensusRow, &[String])>,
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
    let mut inherited_winner = false;
    let skip_normal = bits >= 13;
    let skip_dead_outer = prev.is_some();

    if let Some((p, prev_open)) = prev {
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
        for s in prev_open {
            open_blc.push(format!("00{s}"));
        }
        if p.max_nf_is_astronomical() {
            row.max_nf_bits_lb = p.max_nf_bits_lb;
            row.max_nf_witness = format!("00{}", p.max_nf_witness);
            inherited_winner = true;
        } else if p.max_nf_bits > BigUint::ZERO {
            row.max_nf_bits = &p.max_nf_bits + 2u8;
            row.max_nf_bits_lb = row.max_nf_bits.bits();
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
                        chunk.survivors.push(SmallVec::from_slice(tree));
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
        row.beta_steps += ch.beta_steps;
        if ch.max_nf_bits > best_u64 {
            best_u64 = ch.max_nf_bits;
            best_nodes = ch.max_witness;
        }
        survivors.extend(ch.survivors);
    }
    if best_u64 > 0 {
        let b = BigUint::from(best_u64);
        let lb = b.bits();
        if update_max_nf(
            &mut row,
            Some(b),
            lb,
            blc::format_blc(&best_nodes).unwrap_or_default(),
            None,
        ) {
            inherited_winner = false;
        }
    }

    let mut certs = Vec::new();
    let mut extra_certs = Vec::new();
    let mut synth_certs = Vec::new();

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

        for outcome in outcomes {
            match outcome {
                PhaseBOutcome::Normal {
                    nf_bits,
                    bits_lb,
                    witness_blc,
                    symbol,
                    steps,
                } => {
                    row.normal += 1;
                    row.normal_phase_b += 1;
                    row.beta_steps = row.beta_steps.saturating_add(steps);
                    if update_max_nf(&mut row, nf_bits, bits_lb, witness_blc, symbol) {
                        inherited_winner = false;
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
        if let Some((p, _)) = prev {
            if p.max_nf_symbol.is_some() {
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
