//! Arbitrary-term normalization and Lean-verifiable divergence prover on `&[Node]`.
//!
//! Operates directly on closed preorder `limb_codec::Node` slices with zero `u64` LID
//! ceiling (supporting `> 43`-bit and `> 200`-bit BLC / `.lam` terms), and formats
//! self-contained `lean/BlcVerify.lean` certificate payloads (`T`+`B`, `BN`, `BH`/`BR`,
//! `BP`, `BA`, `BU`/`BNR`, `BS`, `BI`, `BInd`, `BC`, `BIx`, `BT2`, `BLI`, `BCTL`, `BRy`,
//! `BW`). Pure core; compiles cleanly on `wasm32-unknown-unknown`.

use crate::cert::unitary_path;
use crate::counter_marks;
use crate::counter_marks_synth;
use crate::ctl;
use crate::demand_pos::{self, DemandStatus};
use crate::endo_classes;
use crate::exponent_stack;
use crate::extended_tables::{extended_fast_catalog, extended_plan, extended_tables};
use crate::fast::{self, fast_catalog, FastTable, Plan, Scratch, TermOp};
use crate::hole_return;
use crate::ind_schemes;
use crate::indexed_marks;
use crate::isolated_pump;
use crate::lambda_i;
use crate::patterns;
use crate::peel;
use crate::rates;
use crate::relay;
use crate::routes::{RouteArena, RouteMode, RouteOutcome};
use crate::schemes;
use crate::synth_safe::{self, SynthCert};
use crate::tables::{self, DEFAULT_TABLE_ORDER};
use crate::tau_marks;
use crate::towers2;
use crate::trap::ProofKind;
use crate::tree_cert::table_is_unit_from1;
pub use crate::tree_cert::{TableCatalog, TreeCert};
use crate::typed;
use crate::unitaries;
use crate::word_machines;
use limb_codec::{blc, edges, Limits, Node, Status, APP};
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

    fn prove_mode(
        &mut self,
        input: &[Node],
        opts: &TreeProveOpts,
        run_sat: bool,
        fast_peel: bool,
    ) -> TreeProof {
        prove_tree_inner(
            &mut self.engine,
            &mut self.scratch,
            &mut self.curated_arena,
            Some(&self.curated_plan),
            Some(&mut self.arena_calls),
            input,
            opts,
            0,
            run_sat,
            fast_peel,
        )
    }

    /// Run the 8-stage normalization and divergence proving cascade on `input` (`context = 0`),
    /// matching [`prove_tree`] 1:1 while reusing warm internal state.
    pub fn prove(&mut self, input: &[Node], opts: &TreeProveOpts) -> TreeProof {
        self.prove_mode(input, opts, true, false)
    }

    /// Run [`Self::prove`] without Stage-7 CDCL SAT synthesis (for fast subterm peeling).
    pub fn prove_no_sat(&mut self, input: &[Node], opts: &TreeProveOpts) -> TreeProof {
        self.prove_mode(input, opts, false, false)
    }

    /// Fast peel prover for non-root subterms: skips SAT, deep `indexed_marks`,
    /// `extended_plan(4, 2000)`, and `schemes` while preserving all fast Stage-0..5 provers.
    pub fn prove_fast_peel(&mut self, input: &[Node], opts: &TreeProveOpts) -> TreeProof {
        self.prove_mode(input, opts, false, true)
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
        0,
        true,
        false,
    )
}

fn lift_dead_lams_proof(peeled: &[Node], dead: usize, proof: TreeProof) -> TreeProof {
    match proof {
        TreeProof::Normal {
            steps,
            mut nf_tree,
            cert,
        } => {
            if !nf_tree.is_empty() {
                nf_tree[0].k += dead as u64;
                for node in &mut nf_tree {
                    if node.v != APP {
                        node.v += dead as u64;
                    }
                }
            }
            let lifted_cert = cert.map(|c| match c {
                TreeCert::Normal { nf_blc, paths } => {
                    let zeros = "0".repeat(dead);
                    let lifted_nf = nf_blc.map(|b| format!("{}{b}", "00".repeat(dead)));
                    let lifted_paths = paths
                        .into_iter()
                        .map(|p| format!("r{zeros}{}", p.strip_prefix('r').unwrap_or(&p)))
                        .collect();
                    TreeCert::Normal {
                        nf_blc: lifted_nf,
                        paths: lifted_paths,
                    }
                }
                other => other,
            });
            TreeProof::Normal {
                steps,
                nf_tree,
                cert: lifted_cert,
            }
        }
        TreeProof::NormalSymbolic { symbol, work } => match symbol.add_dead_lams(dead as u64) {
            Some(lifted) => TreeProof::NormalSymbolic {
                symbol: lifted,
                work,
            },
            None => TreeProof::Unknown,
        },
        TreeProof::NormalCompact {
            method,
            rules,
            mut nodes,
            binders,
            height,
            steps,
            work,
        } => {
            if method == "demand" && nodes > BigUint::ZERO {
                nodes += BigUint::from(2u64 * dead as u64);
            }
            TreeProof::NormalCompact {
                method,
                rules,
                nodes,
                binders: binders + BigUint::from(dead as u64),
                height: height + BigUint::from(dead as u64),
                steps,
                work,
            }
        }
        TreeProof::Divergent { cert } => {
            let direct = match &cert {
                TreeCert::TableOrPeriodic {
                    catalog,
                    kind,
                    paths,
                    ..
                } if paths.is_empty() => match kind {
                    ProofKind::Periodic(_) => true,
                    ProofKind::Table(idx) => table_is_unit_from1(*catalog, *idx),
                },
                _ => false,
            };
            if direct {
                TreeProof::Divergent { cert }
            } else if let Some(inner_blc) = blc::format_blc(peeled) {
                let req_path = format!("r{}", "0".repeat(dead));
                match TreeCert::try_req_wrap(Vec::new(), req_path, inner_blc, cert) {
                    Some(wrapped) => TreeProof::Divergent { cert: wrapped },
                    None => TreeProof::Unknown,
                }
            } else {
                TreeProof::Unknown
            }
        }
        TreeProof::Unknown => TreeProof::Unknown,
    }
}

#[allow(clippy::too_many_arguments)]
fn prove_tree_inner(
    engine: &mut Engine,
    scratch: &mut Scratch,
    curated_arena: &mut RouteArena,
    warm_plan: Option<&Plan<'static>>,
    mut arena_calls: Option<&mut u64>,
    tree: &[Node],
    opts: &TreeProveOpts,
    depth: u8,
    run_sat: bool,
    fast_peel: bool,
) -> TreeProof {
    // Entry: peel dead outer lambdas and lift the inner proof back cleanly.
    let dead = peel::dead_outer_lams(tree);
    if dead > 0 && dead <= 1024 {
        let peeled = peel::peel_dead_lams(tree, dead);
        let inner = prove_tree_inner(
            engine,
            scratch,
            curated_arena,
            warm_plan,
            arena_calls.as_deref_mut(),
            &peeled,
            opts,
            depth,
            run_sat,
            fast_peel,
        );
        return lift_dead_lams_proof(&peeled, dead, inner);
    }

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

    // Stage 2: Symbolic partial evaluator (Church numerals, EvenBlocks, neutral iteration towers).
    let full_budget = Budget {
        work: opts.grammar_work,
        bits: opts.grammar_bits,
    };
    if let Some((symbol, work)) = engine.symbolic_tree(tree, full_budget) {
        return TreeProof::NormalSymbolic { symbol, work };
    }

    // Stage 3: Curated RouteArena (`HeadLinear`, `LightLinear`, plus `BestFirst` on full runs).
    if let Some(calls) = arena_calls.as_deref_mut() {
        *calls += 1;
        if *calls > ARENA_RESET_CALLS {
            *curated_arena = RouteArena::default();
            *calls = 0;
        }
    }
    if let Some(root) = curated_arena.load_nodes(tree) {
        const FULL_CHAIN: &[(RouteMode, usize, usize)] = &[
            (RouteMode::HeadLinear, 256, 2048),
            (RouteMode::LightLinear, 256, 2048),
            (RouteMode::BestFirst, 96, 1024),
        ];
        let chain = if fast_peel {
            &FULL_CHAIN[..2]
        } else {
            FULL_CHAIN
        };
        if let Some(out) = curated_arena.find_chain(0, root, chain, tables::catalog()) {
            return TreeProof::Divergent {
                cert: route_outcome_to_cert(out, TableCatalog::Curated),
            };
        }
    }

    // Stage 4: Cheap compact tree grammar normalization (skipped in `fast_peel` divergence probe).
    let cheap_work = if fast_peel {
        0
    } else {
        16_384.min(opts.grammar_work)
    };
    if cheap_work > 0 {
        let cheap_budget = Budget {
            work: cheap_work,
            bits: opts.grammar_bits,
        };
        if let Some(form) = engine.normalize_compact_tree(tree, 0, cheap_budget) {
            return compact_proof(form);
        }
    }

    // Stage 4.5: Pure-beta ExponentStack (`BExp`) and fast EndoClasses (`BEndo`) after exact-size grammar.
    if !fast_peel && opts.grammar_work > 0 {
        if let Some(es) = exponent_stack::prove_exponent_stack_nodes(tree) {
            return TreeProof::NormalCompact {
                method: "exponent_stack",
                rules: es.rounds,
                nodes: BigUint::ZERO,
                binders: BigUint::ZERO,
                height: BigUint::ZERO,
                steps: Some(BigUint::from(es.cut)),
                work: es.init_len,
            };
        }
        if let Some(ec) = endo_classes::prove_endo_fast_nodes(tree) {
            return TreeProof::NormalCompact {
                method: "endo_classes",
                rules: ec.invariants,
                nodes: BigUint::ZERO,
                binders: BigUint::ZERO,
                height: BigUint::ZERO,
                steps: None,
                work: ec.judgments,
            };
        }
    }

    // Stage 5: Sub-ms provers (rates, unitaries, counter_marks, Towers2, Relay, LambdaI, CTL)
    // BEFORE heavier indexed_marks GFP and pattern search.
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
    if let Some(cert) = towers2::find_towers2_nodes(tree) {
        return TreeProof::Divergent {
            cert: TreeCert::Towers2(cert),
        };
    }
    if let Some(cert) = relay::find_relay_nodes(tree) {
        return TreeProof::Divergent {
            cert: TreeCert::Relay(cert),
        };
    }
    if let Some(cert) = lambda_i::find_lambda_i_nodes(tree, false) {
        return TreeProof::Divergent {
            cert: TreeCert::LambdaI(cert),
        };
    }
    if let Some(cert) = ctl::find_ctl_nodes(tree, false) {
        return TreeProof::Divergent {
            cert: TreeCert::Ctl(cert),
        };
    }
    if let Some(cert) = word_machines::find_word_machine_nodes(tree) {
        return TreeProof::Divergent {
            cert: TreeCert::WordMachine(cert),
        };
    }
    if let Some(cert) = tau_marks::prove_tau_marks_nodes(tree) {
        return TreeProof::Divergent {
            cert: TreeCert::TauMarks(cert),
        };
    }
    if let Some(cert) = isolated_pump::prove_isolated_pump_fast(tree) {
        return TreeProof::Divergent {
            cert: TreeCert::IsoPump(cert),
        };
    }
    if let Some(cert) = (!fast_peel)
        .then(|| crate::bohm_loop::find_bohm_loop_fast_nodes(tree))
        .flatten()
    {
        return TreeProof::Divergent {
            cert: TreeCert::BohmLoop(cert),
        };
    }
    if let Some(cert) = (!fast_peel)
        .then(|| hole_return::find_hole_return_nodes(tree))
        .flatten()
    {
        return TreeProof::Divergent {
            cert: TreeCert::HoleReturn(cert),
        };
    }
    let im_hit = if fast_peel {
        indexed_marks::find_indexed_mark_fast_nodes(tree)
    } else {
        indexed_marks::find_indexed_mark_nodes(tree)
    };
    if let Some(cert) = im_hit {
        return TreeProof::Divergent {
            cert: TreeCert::IndexedMark(cert),
        };
    }
    if let Some(cert) = (!fast_peel)
        .then(|| crate::eta_postpone::find_eta_div_default_nodes(tree, 4))
        .flatten()
    {
        return TreeProof::Divergent {
            cert: TreeCert::EtaPostpone(cert),
        };
    }
    if let Some(cert) = (!fast_peel)
        .then(|| patterns::find_pattern_nodes(tree, opts.deep))
        .flatten()
    {
        return TreeProof::Divergent {
            cert: TreeCert::Pattern(cert),
        };
    }

    // Stage 6: Tier-3 extended 2,000 tables (+ fresh RouteArena on `--deep`).
    if !fast_peel {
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
                if let Some(out) =
                    ext_arena.find_chain(0, root, &ext_chain, &extended_tables()[..320])
                {
                    return TreeProof::Divergent {
                        cert: route_outcome_to_cert(out, TableCatalog::Extended),
                    };
                }
            }
        }
    }

    // Stage 7: Parametric schemes, deep CDCL SAT, deep LambdaI/CTL, and required-subterm `BW` wrap.
    if !fast_peel {
        let (limit, cap) = if opts.deep { (128, 4096) } else { (64, 2048) };
        if let Some(cert) = schemes::find_scheme_nodes(tree, limit, cap, opts.deep) {
            return TreeProof::Divergent {
                cert: TreeCert::Scheme(cert),
            };
        }
    }
    if opts.deep {
        if let Some(cert) = ind_schemes::find_ind_scheme_nodes(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::IndScheme(cert),
            };
        }
        if let Some(cert) = lambda_i::find_lambda_i_nodes(tree, true) {
            return TreeProof::Divergent {
                cert: TreeCert::LambdaI(cert),
            };
        }
        if let Some(cert) = ctl::find_ctl_nodes(tree, true) {
            return TreeProof::Divergent {
                cert: TreeCert::Ctl(cert),
            };
        }
        if let Some(cert) = isolated_pump::prove_isolated_pump_deep(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::IsoPump(cert),
            };
        }
        if run_sat {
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
        if let Some(cert) = hole_return::find_hole_return_nodes_deep(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::HoleReturn(cert),
            };
        }
        if let Some(cert) = crate::bohm_loop::find_bohm_loop_nodes(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::BohmLoop(cert),
            };
        }
        if let Some(cert) = crate::counter_loop::ind_peel::find_ind_peel_nodes(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::CounterLoopIndPeel(cert),
            };
        }
        if let Some(cert) = crate::krivine_param::find_krivine_param_nodes(tree) {
            return TreeProof::Divergent {
                cert: TreeCert::KrivineParam(cert),
            };
        }
        if depth == 0 {
            let sub_opts = TreeProveOpts {
                dev_rounds: opts.dev_rounds.min(3),
                grammar_work: opts.grammar_work.min(16_384),
                deep: false,
                ..*opts
            };
            for (pre_paths, req_path, sub) in peel::find_required_closed_subterms(tree, 2)
                .into_iter()
                .take(16)
            {
                if pre_paths.is_empty() && req_path == "r" {
                    continue;
                }
                if let TreeProof::Divergent { cert } = prove_tree_inner(
                    engine,
                    scratch,
                    curated_arena,
                    warm_plan,
                    arena_calls.as_deref_mut(),
                    &sub,
                    &sub_opts,
                    depth + 1,
                    false,
                    true,
                ) {
                    if let Some(inner_blc) = blc::format_blc(&sub) {
                        if let Some(wrapped) =
                            TreeCert::try_req_wrap(pre_paths, req_path, inner_blc, cert)
                        {
                            return TreeProof::Divergent { cert: wrapped };
                        }
                    }
                }
            }
        }
    } else if run_sat {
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

    // Stage 8: Full compact tree grammar, deep demand normalizer, and strictly-last STLC typing.
    if fast_peel {
        return TreeProof::Unknown;
    }
    if opts.grammar_work > cheap_work {
        if let Some(form) = engine.normalize_compact_tree(tree, 0, full_budget) {
            return compact_proof(form);
        }
    }
    if opts.deep {
        if opts.grammar_work > 0 {
            if let Some(ec) = endo_classes::prove_endo_nodes(tree) {
                return TreeProof::NormalCompact {
                    method: "endo_classes",
                    rules: ec.invariants,
                    nodes: BigUint::ZERO,
                    binders: BigUint::ZERO,
                    height: BigUint::ZERO,
                    steps: None,
                    work: ec.judgments,
                };
            }
        }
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
    if opts.grammar_work > 0 {
        if let Some(stlc) = typed::prove_simple_type_nodes(tree, opts.dev_rounds.max(4)) {
            return TreeProof::NormalCompact {
                method: "simple_type",
                rules: stlc.rounds(),
                nodes: BigUint::ZERO,
                binders: BigUint::ZERO,
                height: BigUint::ZERO,
                steps: None,
                work: stlc.rounds(),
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
    use crate::synth_safe::InterCert;
    use crate::unitaries::{UnitaryCert, UnitaryKind};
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
