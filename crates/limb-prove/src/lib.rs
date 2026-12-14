//! Sound beta-equivalence meets, rigid Ω destinations, large-scale divergence proving
//! (461 safe marking tables, periodic complete developments, two-tier parallel queue with
//! three-state `TriSigns` prefixes, head-descent / structural-recurrence route search,
//! parametric schemes, and WHNF divergence memory), and Lean 4.36.0 certificate emission.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible. Every certificate emitted by this crate
//! is independently checkable by `lean/{Verify,Links,Routes,Theory/Schemes,Theory/Memory}.lean`.

pub mod cert;
pub mod extended_tables;
pub mod fast;
pub mod meet;
pub mod memory;
pub mod patterns;
pub mod queue;
pub mod rates;
pub mod rigid;
pub mod routes;
pub mod schemes;
pub mod signs;
pub mod tables;
pub mod trap;
pub mod tree;

pub use cert::{
    format_destination, format_link, format_one_way_link, format_route_batch, format_route_cert,
    CertBatch, DivergenceCert, NormalCert,
};
pub use extended_tables::{
    extended_fast_catalog, extended_plan, extended_tables, format_lean_certs, EXTENDED_TABLES,
};
pub use fast::{fast_catalog, FastTable, Plan, Scratch, TableProof, TermOp};
pub use meet::{follow, Groups, Link};
pub use memory::{DivergenceMemory, MemoryEntry};
pub use patterns::{
    find_pattern, format_pattern_batch, solve_pattern, Generalize, PatternCert, PatternKind,
};
pub use queue::{first_redex_path, pack_signs, ChunkResult, Outcome, Queue, QueueConfig};
pub use rates::{find_rate, format_rate_batch, RateCert};
pub use rigid::{rigid_destination, Destination};
pub use routes::{
    find_fast_chain, search_route, RouteArena, RouteCert, RouteKind, RouteMode, RouteOutcome,
};
pub use schemes::{
    find_scheme, find_scheme_multiphase, find_scheme_nodes, find_scheme_with_opts,
    format_scheme_batch, SchemeCert, SchemeMode, SchemePhase,
};
pub use signs::{SignState, TriSigns};
pub use tables::{expand_table, is_safe, RuleRow, Table, CURATED_TABLES, DEFAULT_TABLE_ORDER};
pub use trap::{prove_divergence, prove_rigid_divergence, ProofKind};
pub use tree::{prove_tree, TableCatalog, TreeCert, TreeProof, TreeProveOpts};
