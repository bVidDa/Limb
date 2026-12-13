//! Sound beta-equivalence meets, rigid Ω destinations, large-scale divergence proving
//! (461 safe marking tables, periodic complete developments, two-tier parallel queue,
//! and head-descent / structural-recurrence route search), and Lean 4.36.0 certificate emission.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible. Every certificate emitted by this crate
//! is independently checkable by `lean/{Verify,Links,Routes}.lean`.

pub mod cert;
pub mod fast;
pub mod meet;
pub mod queue;
pub mod rigid;
pub mod routes;
pub mod signs;
pub mod tables;
pub mod trap;

pub use cert::{
    format_destination, format_link, format_one_way_link, format_route_batch, format_route_cert,
    CertBatch, DivergenceCert, NormalCert,
};
pub use fast::{fast_catalog, FastTable, Plan, Scratch, TableProof, TermOp};
pub use meet::{follow, Groups, Link};
pub use queue::{first_redex_path, pack_signs, ChunkResult, Outcome, Queue, QueueConfig};
pub use rigid::{rigid_destination, Destination};
pub use routes::{search_route, RouteArena, RouteCert, RouteKind, RouteMode, RouteOutcome};
pub use signs::{SignState, TriSigns};
pub use tables::{expand_table, is_safe, RuleRow, Table, CURATED_TABLES, DEFAULT_TABLE_ORDER};
pub use trap::{prove_divergence, ProofKind};
