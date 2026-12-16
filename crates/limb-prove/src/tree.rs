//! Arbitrary-term normalization and Lean-verifiable divergence prover on `&[Node]`.
//!
//! Operates directly on closed preorder `limb_codec::Node` slices with zero `u64` LID
//! ceiling (supporting `> 43`-bit and `> 200`-bit BLC / `.lam` terms), and formats
//! self-contained `lean/BlcVerify.lean` certificate payloads (`T`+`B`, `BN`, `BH`/`BR`,
//! `BP`, `BA`, `BU`/`BNR`, `BS`, `BI`). Pure core; compiles cleanly on `wasm32-unknown-unknown`.

use crate::cert::unitary_path;
use crate::counter_marks::{self, CounterMarkCert};
use crate::counter_marks_synth;
use crate::demand_pos::{self, DemandStatus};
use crate::extended_tables::{extended_fast_catalog, extended_plan, extended_tables};
use crate::fast::{self, fast_catalog, FastTable, Plan, Scratch, TermOp};
use crate::ind_schemes::{self, IndMode, IndSchemeCert};
use crate::indexed_marks::{self, IndexedMarkCert};
use crate::patterns::{self, PatternCert, PatternKind};
use crate::rates::{self, RateCert};
use crate::routes::{RouteArena, RouteCert, RouteKind, RouteMode, RouteOutcome};
use crate::schemes::{self, SchemeCert, SchemeMode};
use crate::synth_safe::{self, InterCert, SynthCert};
use crate::tables::{self, format_lean_table, Table, DEFAULT_TABLE_ORDER};
use crate::towers2::{self, Towers2Cert};
use crate::trap::ProofKind;
use crate::unitaries::{self, UnitaryCert, UnitaryKind};
use limb_codec::{blc, edges, Limits, Node, Status};
use limb_eval::grammar::{Budget, Normal as CompactNormal, Symbol};
use limb_eval::Engine;
use num_bigint::BigUint;

const WIDE_MIN_OPS: usize = 96;
const WIDE_MAX_OPS: usize = 1024;
const WIDE_PRIORITY_FUEL: u32 = 4_096;
const WIDE_SUFFIX_FUEL: u32 = 1_024;
const NORMAL_CERT_MAX_STEPS: u64 = 4_096;
const NORMAL_CERT_MAX_NODES: usize = 16_384;
const DEEP_DEMAND_WORK: usize = 400_000;

/// Number of Stage-3 arena lookups before [`TreeProver`] resets its warm curated `RouteArena`.
pub const ARENA_RESET_CALLS: u64 = 2_048;

/// Persistent warm 8-stage prover amortizing `Engine`, `Scratch`, curated `RouteArena`, and
/// `Plan::catalog_default(3, 32)` across repeated [`TreeProver::prove`] calls.
pub struct TreeProver {
    engine: Engine,
    scratch: Scratch,
    curated_arena: RouteArena,
    curated_plan: Plan<'static>,
    arena_calls: u64,
}

impl Default for TreeProver {
    fn default() -> Self {
        Self::new()
    }
}

impl TreeProver {
    /// Create a warm prover with prebuilt `Plan::catalog_default(3, 32)` and reusable buffers.
    pub fn new() -> Self {
        Self {
            engine: Engine::default(),
            scratch: Scratch::default(),
            curated_arena: RouteArena::default(),
            curated_plan: Plan::catalog_default(3, 32),
            arena_calls: 0,
        }
    }

    /// Run the 8-stage normalization and divergence proving cascade on `input` (`context = 0`),
    /// matching [`prove_tree`] 1:1 while reusing warm internal state.
    pub fn prove(&mut self, input: &[Node], opts: &TreeProveOpts) -> TreeProof {
        prove_tree_inner(
            &mut self.engine,
            &mut self.scratch,
            &mut self.curated_arena,
            Some(&self.curated_plan),
            Some(&mut self.arena_calls),
            input,
            opts,
        )
    }
}

/// Configuration for [`prove_tree`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TreeProveOpts {
    pub max_steps: u64,
    pub max_nodes: u64,
    pub dev_rounds: usize,
    pub grammar_work: usize,
    pub grammar_bits: u64,
    pub deep: bool,
}

impl Default for TreeProveOpts {
    fn default() -> Self {
        Self {
            max_steps: 4_096,
            max_nodes: 100_000,
            dev_rounds: 3,
            grammar_work: 320_000,
            grammar_bits: 65_536,
            deep: false,
        }
    }
}

/// Safe marking table catalog referenced by a [`TreeCert::TableOrPeriodic`] witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableCatalog {
    Curated,
    Extended,
}

/// Lean-verifiable certificate targeting `lean/BlcVerify.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeCert {
    Normal {
        nf_blc: Option<String>,
        paths: Vec<String>,
    },
    TableOrPeriodic {
        catalog: TableCatalog,
        rounds: usize,
        kind: ProofKind,
        paths: Vec<String>,
    },
    Route(RouteCert),
    Pattern(PatternCert),
    Rate(RateCert),
    Unitary(UnitaryCert),
    Scheme(SchemeCert),
    SynthTable {
        table: Table,
        paths: Vec<String>,
    },
    Inter(InterCert),
    CounterMark(CounterMarkCert),
    IndexedMark(IndexedMarkCert),
    IndScheme(IndSchemeCert),
    Towers2(Towers2Cert),
}

fn append_paths(out: &mut String, paths: &[String]) {
    for p in paths {
        out.push(' ');
        out.push_str(p);
    }
}

fn join_or_dash(xs: &[String]) -> String {
    if xs.is_empty() {
        "-".to_owned()
    } else {
        xs.join(",")
    }
}

fn fmt_codes(xs: &[usize]) -> String {
    if xs.is_empty() {
        "-".to_owned()
    } else {
        xs.iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
}

impl TreeCert {
    /// Short human-readable tag identifying the certificate kind.
    pub fn kind_name(&self) -> &'static str {
        match self {
            Self::Normal { .. } => "normal",
            Self::TableOrPeriodic {
                kind: ProofKind::Table(_),
                catalog: TableCatalog::Curated,
                ..
            } => "table(curated)",
            Self::TableOrPeriodic {
                kind: ProofKind::Table(_),
                catalog: TableCatalog::Extended,
                ..
            } => "table(extended)",
            Self::TableOrPeriodic {
                kind: ProofKind::Periodic(_),
                ..
            } => "periodic",
            Self::Route(r) if r.kind == RouteKind::Head => "route(H)",
            Self::Route(_) => "route(R)",
            Self::Pattern(p) if p.kind == PatternKind::Head => "pattern(H)",
            Self::Pattern(_) => "pattern(R)",
            Self::Rate(_) => "rate",
            Self::Unitary(u) if u.kind == UnitaryKind::Unitary => "unitary",
            Self::Unitary(_) => "nested_rate",
            Self::Scheme(s) if s.mode == SchemeMode::H => "scheme(H)",
            Self::Scheme(_) => "scheme(R)",
            Self::SynthTable { .. } => "table(synth)",
            Self::Inter(_) => "intersection",
            Self::CounterMark(_) => "counter_mark",
            Self::IndexedMark(_) => "indexed_mark",
            Self::IndScheme(s) if s.mode == IndMode::H => "ind_scheme(H)",
            Self::IndScheme(_) => "ind_scheme(R)",
            Self::Towers2(_) => "towers2",
        }
    }

    /// Format a self-contained `lean/BlcVerify.lean` certificate payload for `blc_bits`.
    pub fn format_blc(&self, blc_bits: &str) -> String {
        match self {
            Self::Normal { nf_blc, paths } => {
                let mut out = format!("BN {blc_bits} {}", nf_blc.as_deref().unwrap_or("-"));
                append_paths(&mut out, paths);
                out
            }
            Self::TableOrPeriodic {
                catalog,
                rounds,
                kind,
                paths,
            } => {
                let mut out = match kind {
                    ProofKind::Table(idx) => {
                        let table = match catalog {
                            TableCatalog::Curated => &tables::catalog()[*idx],
                            TableCatalog::Extended => &extended_tables()[*idx],
                        };
                        format!("{}\nB {blc_bits} {rounds} 0", format_lean_table(table))
                    }
                    ProofKind::Periodic(period) => format!("B {blc_bits} {rounds} -{period}"),
                };
                append_paths(&mut out, paths);
                out
            }
            Self::Route(route) => {
                let tag = if route.kind == RouteKind::Head {
                    "BH"
                } else {
                    "BR"
                };
                let mut out = format!("{tag} {blc_bits} {}", route.prefix_paths.len());
                append_paths(&mut out, &route.prefix_paths);
                if route.left_depth > 0 || !route.select_path.is_empty() {
                    out.push_str(" p");
                    out.push_str(&route.select_path);
                    out.push_str(" q");
                    out.extend(std::iter::repeat_n('0', route.left_depth));
                }
                append_paths(&mut out, &route.cycle_paths);
                out
            }
            Self::Pattern(pat) => {
                let tag = if pat.kind == PatternKind::Head {
                    "H"
                } else {
                    "R"
                };
                let mut out = format!(
                    "BP {blc_bits} {tag} {} {} {}",
                    fmt_codes(&pat.before),
                    fmt_codes(&pat.stem),
                    fmt_codes(&pat.cycle),
                );
                for &(op, i, j) in &pat.rules {
                    out.push_str(&format!(" {op},{i},{j}"));
                }
                out
            }
            Self::Rate(rate) => format!(
                "BA {blc_bits} {} {} {} {} {} {}",
                join_or_dash(&rate.pre),
                rate.lams,
                rate.extra,
                rate.p,
                rate.a,
                rate.b
            ),
            Self::Unitary(u) => match u.kind {
                UnitaryKind::Unitary => format!(
                    "BU {blc_bits} {} {} {}",
                    join_or_dash(&u.pre),
                    u.lams,
                    u.extra
                ),
                UnitaryKind::NestedRate { p, a, b } => format!(
                    "BNR {blc_bits} {} {} {} {p} {a} {b}",
                    join_or_dash(&u.pre),
                    u.lams,
                    u.extra
                ),
            },
            Self::Scheme(sc) => {
                let tag = if sc.mode == SchemeMode::H { "H" } else { "R" };
                let mut out = format!(
                    "BS {tag} {blc_bits} {} {} {} {} {} {} {} {}",
                    join_or_dash(&sc.prefix),
                    sc.required,
                    sc.spine,
                    sc.pattern,
                    sc.initial,
                    join_or_dash(&sc.steps),
                    sc.ret,
                    sc.next
                );
                for ph in &sc.rest {
                    out.push_str(&format!(
                        " {} {} {} {}",
                        ph.pattern,
                        join_or_dash(&ph.steps),
                        ph.ret,
                        ph.next
                    ));
                }
                out
            }
            Self::SynthTable { table, paths } => {
                let mut out = format!("{}\nB {blc_bits} 0 0", format_lean_table(table));
                append_paths(&mut out, paths);
                out
            }
            Self::Inter(ic) => {
                let mut out = format!("BI {blc_bits} {}", join_or_dash(&ic.paths));
                for (f, a, b) in &ic.rows {
                    let args = if a.is_empty() {
                        "-".to_owned()
                    } else {
                        a.iter().map(u32::to_string).collect::<Vec<_>>().join(",")
                    };
                    out.push_str(&format!(" {f}:{args}:{b}"));
                }
                out
            }
            Self::CounterMark(cm) => cm.format_blc(blc_bits),
            Self::IndexedMark(im) => im.format_blc(blc_bits),
            Self::IndScheme(ind) => ind.format_blc(blc_bits),
            Self::Towers2(t2) => t2.format_blc(blc_bits),
        }
    }
}

/// Outcome of the 8-stage arbitrary-term prover [`prove_tree`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeProof {
    Normal {
        steps: u64,
        nf_tree: Vec<Node>,
        cert: Option<TreeCert>,
    },
    NormalSymbolic {
        symbol: Symbol,
        work: usize,
    },
    NormalCompact {
        method: &'static str,
        rules: usize,
        nodes: BigUint,
        binders: BigUint,
        height: BigUint,
        steps: Option<BigUint>,
        work: usize,
    },
    Divergent {
        cert: TreeCert,
    },
    Unknown,
}

fn compact_proof(form: CompactNormal) -> TreeProof {
    TreeProof::NormalCompact {
        method: form.method,
        rules: form.rules().len(),
        nodes: form.nodes,
        binders: form.binders,
        height: form.height,
        steps: form.steps,
        work: form.work,
    }
}

fn route_outcome_to_cert(outcome: RouteOutcome, catalog: TableCatalog) -> TreeCert {
    match outcome {
        RouteOutcome::Route(cert) => TreeCert::Route(cert),
        RouteOutcome::Table(d) => TreeCert::TableOrPeriodic {
            catalog,
            rounds: d.rounds,
            kind: d.kind,
            paths: d.paths,
        },
    }
}

fn build_normal_cert(tree: &[Node], max_steps: usize, max_nodes: usize) -> Option<TreeCert> {
    let mut cur = tree.to_vec();
    let mut out = Vec::new();
    let mut paths = Vec::new();
    for _ in 0..max_steps {
        let Some(pos) = edges::first_redex(&cur) else {
            return Some(TreeCert::Normal {
                nf_blc: blc::format_blc(&cur),
                paths,
            });
        };
        if cur.len() > max_nodes {
            return None;
        }
        paths.push(unitary_path(&cur, pos)?);
        edges::contract(&cur, 0, pos, &mut out)?;
        std::mem::swap(&mut cur, &mut out);
    }
    (edges::first_redex(&cur).is_none() && cur.len() <= max_nodes).then(|| TreeCert::Normal {
        nf_blc: blc::format_blc(&cur),
        paths,
    })
}

/// Safe-table search for wide terms (`96 < ops.len() <= 1024`) skipped by `Scratch::find_nodes`.
pub fn wide_table_search(
    tree: &[Node],
    tables: &[FastTable],
    catalog: TableCatalog,
    rounds: usize,
) -> Option<TreeCert> {
    let mut cur = Vec::new();
    fast::read_term(tree, 0, 0, &mut cur)?;
    let (mut next, mut env) = (Vec::new(), Vec::new());
    for k in 0..=rounds {
        let has_redex = cur
            .windows(2)
            .any(|p| matches!(p, [TermOp::App(_), TermOp::Lam]));
        if cur.len() > WIDE_MAX_OPS || !has_redex {
            break;
        }
        if cur.len() > WIDE_MIN_OPS {
            let mut try_id = |id: usize, cap: u32| -> Option<TreeCert> {
                env.clear();
                let mut fuel = cap;
                tables.get(id)?.has(&cur, &mut env, 1, &mut fuel).then(|| {
                    TreeCert::TableOrPeriodic {
                        catalog,
                        rounds: k,
                        kind: ProofKind::Table(id),
                        paths: Vec::new(),
                    }
                })
            };
            if catalog == TableCatalog::Curated {
                for &id in DEFAULT_TABLE_ORDER {
                    if let Some(c) = try_id(id, WIDE_PRIORITY_FUEL) {
                        return Some(c);
                    }
                }
            }
            for id in 0..tables.len() {
                if let Some(c) = try_id(id, WIDE_SUFFIX_FUEL) {
                    return Some(c);
                }
            }
        }
        if k == rounds {
            break;
        }
        next.clear();
        fast::dev(&cur, &mut next)?;
        std::mem::swap(&mut cur, &mut next);
    }
    None
}

/// Run the 8-stage arbitrary-term normalization and divergence proving cascade on a closed
/// preorder `Node` slice (`context = 0`).
///
/// Never reports [`TreeProof::Divergent`] without an independently Lean-verifiable [`TreeCert`].
pub fn prove_tree(tree: &[Node], opts: &TreeProveOpts) -> TreeProof {
    let mut engine = Engine::default();
    let mut scratch = Scratch::default();
    let mut curated_arena = RouteArena::default();
    prove_tree_inner(
        &mut engine,
        &mut scratch,
        &mut curated_arena,
        None,
        None,
        tree,
        opts,
    )
}

fn prove_tree_inner(
    engine: &mut Engine,
    scratch: &mut Scratch,
    curated_arena: &mut RouteArena,
    warm_plan: Option<&Plan<'static>>,
    arena_calls: Option<&mut u64>,
    tree: &[Node],
    opts: &TreeProveOpts,
) -> TreeProof {
    // Stage 0: Fast strong normal-order evaluation.
    // Soundness rule: NEVER convert `Status::Cycle` into `Divergent` without a Lean `TreeCert`.
    let limits = Limits {
        context: 0,
        steps: opts.max_steps,
        nodes: opts.max_nodes,
    };
    let mut nf_tree = Vec::new();
    if let Some((Status::Normal, steps)) = engine.normalize_tree(tree, limits, &mut nf_tree) {
        let node_cap = usize::try_from(opts.max_nodes)
            .unwrap_or(NORMAL_CERT_MAX_NODES)
            .min(NORMAL_CERT_MAX_NODES);
        let cert = (steps <= NORMAL_CERT_MAX_STEPS)
            .then(|| build_normal_cert(tree, steps as usize, node_cap))
            .flatten();
        return TreeProof::Normal {
            steps,
            nf_tree,
            cert,
        };
    }

    // Stage 1: Curated 461 safe tables + 64-round periodic complete developments + wide search.
    let custom_plan;
    let curated_plan = match warm_plan {
        Some(plan) if opts.dev_rounds == 3 => plan,
        _ => {
            custom_plan = Plan::catalog_default(opts.dev_rounds, 32);
            &custom_plan
        }
    };
    if let Some(tp) = scratch.find_nodes(tree, curated_plan, false) {
        return table_div(TableCatalog::Curated, tp.rounds, tp.kind);
    }
    if let Some(cert) =
        wide_table_search(tree, fast_catalog(), TableCatalog::Curated, opts.dev_rounds)
    {
        return TreeProof::Divergent { cert };
    }

    // Stage 2: Symbolic partial evaluator (Church numerals & neutral iteration towers).
    let full_budget = Budget {
        work: opts.grammar_work,
        bits: opts.grammar_bits,
    };
    if let Some((symbol, work)) = engine.symbolic_tree(tree, full_budget) {
        return TreeProof::NormalSymbolic { symbol, work };
    }

    // Stage 3: Curated RouteArena (`HeadLinear`, `LightLinear`, `BestFirst`).
    if let Some(calls) = arena_calls {
        *calls += 1;
        if *calls > ARENA_RESET_CALLS {
            *curated_arena = RouteArena::default();
            *calls = 0;
        }
    }
    if let Some(root) = curated_arena.load_nodes(tree) {
        let chain = [
            (RouteMode::HeadLinear, 256, 2048),
            (RouteMode::LightLinear, 256, 2048),
            (RouteMode::BestFirst, 96, 1024),
        ];
        if let Some(out) = curated_arena.find_chain(0, root, &chain, tables::catalog()) {
            return TreeProof::Divergent {
                cert: route_outcome_to_cert(out, TableCatalog::Curated),
            };
        }
    }

    // Stage 4: Cheap compact tree grammar normalization.
    let cheap_work = 16_384.min(opts.grammar_work);
    if cheap_work > 0 {
        let cheap_budget = Budget {
            work: cheap_work,
            bits: opts.grammar_bits,
        };
        if let Some(form) = engine.normalize_compact_tree(tree, 0, cheap_budget) {
            return compact_proof(form);
        }
    }

    // Stage 5: Affine-rate wrappers, unitaries/nested-λ rates, and DAG pattern recurrences.
    if let Some(cert) = rates::find_rate_nodes(tree, if opts.deep { 12 } else { 6 }) {
        return TreeProof::Divergent {
            cert: TreeCert::Rate(cert),
        };
    }
    if let Some(cert) = unitaries::find_unitary_nodes(tree, if opts.deep { 8 } else { 4 }) {
        return TreeProof::Divergent {
            cert: TreeCert::Unitary(cert),
        };
    }
    if let Some(cert) = counter_marks::find_counter_mark_nodes(tree) {
        return TreeProof::Divergent {
            cert: TreeCert::CounterMark(cert),
        };
    }
    if let Some(cert) = indexed_marks::find_indexed_mark_nodes(tree) {
        return TreeProof::Divergent {
            cert: TreeCert::IndexedMark(cert),
        };
    }
    if let Some(cert) = towers2::find_towers2_nodes(tree) {
        return TreeProof::Divergent {
            cert: TreeCert::Towers2(cert),
        };
    }
    if let Some(cert) = patterns::find_pattern_nodes(tree, opts.deep) {
        return TreeProof::Divergent {
            cert: TreeCert::Pattern(cert),
        };
    }

    // Stage 6: Tier-3 extended 2,000 tables (+ fresh RouteArena on `--deep`).
    let ext_rounds = opts.dev_rounds.max(4);
    if let Some(tp) = scratch.find_nodes(tree, &extended_plan(ext_rounds, 2000), false) {
        return table_div(TableCatalog::Extended, tp.rounds, tp.kind);
    }
    if opts.deep {
        if let Some(cert) = wide_table_search(
            tree,
            &extended_fast_catalog()[..320],
            TableCatalog::Extended,
            ext_rounds,
        ) {
            return TreeProof::Divergent { cert };
        }
        // Fresh RouteArena prevents memo-cache aliasing between curated and extended catalogs.
        let mut ext_arena = RouteArena::default();
        if let Some(root) = ext_arena.load_nodes(tree) {
            let ext_chain = [
                (RouteMode::BestFirst, 96, 2048),
                (RouteMode::FullStrategies, 128, 2048),
            ];
            if let Some(out) = ext_arena.find_chain(0, root, &ext_chain, &extended_tables()[..320])
            {
                return TreeProof::Divergent {
                    cert: route_outcome_to_cert(out, TableCatalog::Extended),
                };
            }
        }
    }

    // Stage 7: Parametric divergence schemes (single-/multi-phase) + deep CDCL SAT safe/inter tables.
    let (limit, cap) = if opts.deep { (128, 4096) } else { (64, 2048) };
    if let Some(cert) = schemes::find_scheme_nodes(tree, limit, cap, opts.deep) {
        return TreeProof::Divergent {
            cert: TreeCert::Scheme(cert),
        };
    }
    if opts.deep {
        if let Some(cert) = ind_schemes::find_ind_scheme_nodes(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::IndScheme(cert),
            };
        }
        if let Some(cert) = counter_marks_synth::synth_counter_mark_nodes(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::CounterMark(cert),
            };
        }
        if let Some(cert) = indexed_marks::sat::synth_tag_i_nodes(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::IndexedMark(cert),
            };
        }
        match synth_safe::synth_safe_nodes_deep(tree, 3) {
            Some(SynthCert::Safe { paths, table, .. }) => {
                return TreeProof::Divergent {
                    cert: TreeCert::SynthTable { table, paths },
                };
            }
            Some(SynthCert::Inter(ic)) => {
                return TreeProof::Divergent {
                    cert: TreeCert::Inter(ic),
                };
            }
            None => {}
        }
        if let DemandStatus::HeadLoop(w) | DemandStatus::NfLoop(w) =
            demand_pos::demand_status_nodes(tree, 50_000)
        {
            if let Some(cert) = patterns::find_pattern_demand_guided_nodes(tree, w) {
                return TreeProof::Divergent {
                    cert: TreeCert::Pattern(cert),
                };
            }
        }
    } else {
        if let Some(cert) = counter_marks_synth::synth_counter_mark_fast_nodes(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::CounterMark(cert),
            };
        }
        if let Some(cert) = indexed_marks::sat::synth_tag_i_fast_nodes(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::IndexedMark(cert),
            };
        }
        match synth_safe::synth_safe_nodes(tree, 2) {
            Some(SynthCert::Safe { paths, table, .. }) => {
                return TreeProof::Divergent {
                    cert: TreeCert::SynthTable { table, paths },
                };
            }
            Some(SynthCert::Inter(ic)) => {
                return TreeProof::Divergent {
                    cert: TreeCert::Inter(ic),
                };
            }
            None => {}
        }
    }

    // Stage 8: Full compact tree grammar normalization + deep closure-interned demand normalizer.
    if opts.grammar_work > cheap_work {
        if let Some(form) = engine.normalize_compact_tree(tree, 0, full_budget) {
            return compact_proof(form);
        }
    }
    if opts.deep {
        if let Some(bits) = demand_pos::prove_normal_demand_nodes_with_bits(tree, DEEP_DEMAND_WORK)
        {
            return TreeProof::NormalCompact {
                method: "demand",
                rules: 0,
                nodes: bits.unwrap_or_default(),
                binders: BigUint::from(0u8),
                height: BigUint::from(0u8),
                steps: None,
                work: DEEP_DEMAND_WORK,
            };
        }
    }

    TreeProof::Unknown
}

fn table_div(catalog: TableCatalog, rounds: usize, kind: ProofKind) -> TreeProof {
    TreeProof::Divergent {
        cert: TreeCert::TableOrPeriodic {
            catalog,
            rounds,
            kind,
            paths: Vec::new(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use limb_codec::lid;

    #[test]
    fn formats_unitary_nested_rate_and_inter_blc_certs() {
        let u = UnitaryCert {
            lid: 0,
            pre: Vec::new(),
            lams: 0,
            extra: 0,
            kind: UnitaryKind::Unitary,
        };
        assert_eq!(TreeCert::Unitary(u).kind_name(), "unitary");
        let nr = UnitaryCert {
            lid: 0,
            pre: vec!["r".to_owned()],
            lams: 2,
            extra: 1,
            kind: UnitaryKind::NestedRate { p: 0, a: 1, b: 0 },
        };
        assert_eq!(TreeCert::Unitary(nr.clone()).kind_name(), "nested_rate");
        assert_eq!(
            TreeCert::Unitary(nr).format_blc("0010"),
            "BNR 0010 r 2 1 0 1 0"
        );

        let ic = InterCert {
            lid: 0,
            paths: vec!["r0".to_owned()],
            rows: vec![(1, vec![0], 1), (0, vec![], 0), (2, vec![2, 3], 1)],
        };
        assert_eq!(TreeCert::Inter(ic.clone()).kind_name(), "intersection");
        assert_eq!(
            TreeCert::Inter(ic).format_blc("0010"),
            "BI 0010 r0 1:0:1 0:-:0 2:2,3:1"
        );

        // Unitary LID 31_818_537 proves divergent cleanly via prove_tree.
        let mut tree = Vec::new();
        lid::decode(31_818_537, 0, &mut tree).unwrap();
        assert!(matches!(
            prove_tree(&tree, &TreeProveOpts::default()),
            TreeProof::Divergent { .. }
        ));
    }

    #[test]
    fn tree_prover_matches_prove_tree_across_all_verdicts() {
        let mut prover = TreeProver::default();
        let default_opts = TreeProveOpts::default();

        // 1. Normal: (\x. x) (\y. y) -> \y. y
        let normal_tree = limb_codec::parse_lam("(\\x. x) (\\y. y)").unwrap();
        let expected_norm = prove_tree(&normal_tree, &default_opts);
        assert!(matches!(expected_norm, TreeProof::Normal { .. }));
        assert_eq!(prover.prove(&normal_tree, &default_opts), expected_norm);

        // 2. Symbolic: (3 3) 2 = 2^27 exceeds Stage-0 node cap, proved by Stage-2 symbolic_tree.
        let sym_tree =
            limb_codec::parse_lam("(\\t. t t (\\f x. f (f x))) (\\f x. f (f (f x)))").unwrap();
        let expected_sym = prove_tree(&sym_tree, &default_opts);
        assert!(matches!(expected_sym, TreeProof::NormalSymbolic { .. }));
        assert_eq!(prover.prove(&sym_tree, &default_opts), expected_sym);

        // 3. Divergent (Stage-1 table: Omega LID 441; Stage-5 unitary: LID 31_818_537).
        let mut omega = Vec::new();
        lid::decode(441, 0, &mut omega).unwrap();
        let expected_omega = prove_tree(&omega, &default_opts);
        assert!(matches!(expected_omega, TreeProof::Divergent { .. }));
        assert_eq!(prover.prove(&omega, &default_opts), expected_omega);

        // Custom dev_rounds != 3 must also match prove_tree 1:1.
        let custom_opts = TreeProveOpts {
            dev_rounds: 2,
            ..default_opts
        };
        assert_eq!(
            prover.prove(&omega, &custom_opts),
            prove_tree(&omega, &custom_opts)
        );

        let mut unitary = Vec::new();
        lid::decode(31_818_537, 0, &mut unitary).unwrap();
        let expected_unitary = prove_tree(&unitary, &default_opts);
        assert!(matches!(expected_unitary, TreeProof::Divergent { .. }));
        assert_eq!(prover.prove(&unitary, &default_opts), expected_unitary);

        // 4. Unknown: tight budget on a 3-step normalizer with grammar disabled.
        let tight_tree = limb_codec::parse_lam("(\\x. x) ((\\y. y) ((\\z. z) (\\w. w)))").unwrap();
        let tight_opts = TreeProveOpts {
            max_steps: 1,
            max_nodes: 16,
            dev_rounds: 0,
            grammar_work: 0,
            grammar_bits: 64,
            deep: false,
        };
        let expected_unk = prove_tree(&tight_tree, &tight_opts);
        assert_eq!(expected_unk, TreeProof::Unknown);
        assert_eq!(prover.prove(&tight_tree, &tight_opts), expected_unk);

        // Repeat in reverse order on the same warm TreeProver to verify state reuse parity.
        assert_eq!(prover.prove(&unitary, &default_opts), expected_unitary);
        assert_eq!(prover.prove(&omega, &default_opts), expected_omega);
        assert_eq!(prover.prove(&sym_tree, &default_opts), expected_sym);
        assert_eq!(prover.prove(&normal_tree, &default_opts), expected_norm);
    }
}
