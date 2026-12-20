//! Sound beta-equivalence meets, rigid Ω destinations, large-scale divergence proving
//! (461 safe marking tables, periodic complete developments, two-tier parallel queue with
//! three-state `TriSigns` prefixes, head-descent / structural-recurrence route search,
//! parametric schemes, and WHNF divergence memory), and Lean 4.37.0 certificate emission.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible. Every certificate emitted by this crate
//! is independently checkable by `lean/{Verify,Links,Routes,Theory/Schemes,Theory/Memory}.lean`.

pub(crate) mod cdcl;
pub mod cert;
pub mod counter_ir;
pub mod demand_pos;
pub mod extended_tables;
pub mod fast;
pub mod meet;
pub mod memory;
pub mod patterns;
mod patterns_gen;
pub mod queue;
pub mod rates;
pub mod rigid;
pub mod routes;
pub mod schemes;
pub mod signs;
pub mod synth_safe;
pub mod tables;
pub mod trap;
pub mod tree;
pub mod tree_cert;
pub mod unitaries;

pub use cert::{
    format_destination, format_link, format_one_way_link, format_route_batch, format_route_cert,
    CertBatch, DivergenceCert, NormalCert,
};
pub use counter_ir::{
    extract_counter_ir_lid, extract_counter_ir_nodes, format_head_symbol, trace_head_events,
    BlindHint, CounterIr, Differences, ExtractOpts, ModelKind, TraceEvent, TraceMode, TraceProfile,
    Transition,
};
pub use demand_pos::{
    demand_eval_nodes, prove_normal_demand, prove_normal_demand_nodes,
    prove_normal_demand_nodes_with_bits, DemandStatus,
};
pub use extended_tables::{
    extended_fast_catalog, extended_plan, extended_tables, format_lean_certs, EXTENDED_TABLES,
};
pub use fast::{fast_catalog, FastTable, Plan, Scratch, TableProof, TermOp};
pub use meet::{follow, Groups, Link};
pub use memory::{DivergenceMemory, MemoryEntry};
pub use patterns::{
    find_pattern, find_pattern_nodes, format_pattern_batch, solve_pattern, Generalize, PatternCert,
    PatternKind,
};
pub use queue::{first_redex_path, pack_signs, ChunkResult, Outcome, Queue, QueueConfig};
pub use rates::{find_rate, find_rate_nodes, format_rate_batch, RateCert};
pub use rigid::{rigid_destination, Destination};
pub use routes::{
    find_fast_chain, search_route, RouteArena, RouteCert, RouteKind, RouteMode, RouteOutcome,
};
pub use schemes::{
    find_scheme, find_scheme_multiphase, find_scheme_nodes, find_scheme_with_opts,
    format_scheme_batch, SchemeCert, SchemeMode, SchemePhase,
};
pub use signs::{SignState, TriSigns};
pub use synth_safe::{
    format_inter_batch, format_synth_safe_batch, synth_safe, synth_safe_deep, synth_safe_nodes,
    synth_safe_nodes_deep, InterCert, SynthCert,
};
pub use tables::{expand_table, is_safe, RuleRow, Table, CURATED_TABLES, DEFAULT_TABLE_ORDER};
pub use trap::{prove_divergence, prove_rigid_divergence, ProofKind};
pub use tree::{prove_tree, wide_table_search, TableCatalog, TreeCert, TreeProof, TreeProveOpts};
pub use unitaries::{
    find_unitary, find_unitary_nodes, format_unitary_batch, UnitaryCert, UnitaryKind,
};

pub mod app_rep_peel;
pub mod bohm_loop;
pub mod counter_loop;
pub mod counter_marks;
pub mod counter_marks_synth;
pub mod ctl;
pub mod dag_norm;
pub mod demand_norm;
pub mod endo_classes;
pub mod endo_classes_cert;
pub mod endo_classes_union;
pub mod eta_postpone;
pub mod exponent_stack;
pub mod hole_return;
pub mod ind_schemes;
pub mod indexed_marks;
pub mod isolated_pump;
pub mod iterate_classes;
pub mod k_algebra;
pub mod k_conveyor;
pub mod krivine_param;
pub mod krivine_pds;
pub mod krivine_steps;
pub mod lambda_i;
pub mod non_erasing_peel;
pub mod peel;
pub mod pretrap;
pub mod relay;
pub mod system_f;
pub mod tau_marks;
pub mod towers2;
pub mod typed;
pub mod word_machines;
