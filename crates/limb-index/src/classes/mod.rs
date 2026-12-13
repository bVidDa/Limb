//! Immutable binary equivalence-class index (`NL-classes-1`) and independent auditor.
//!
//! Core modules (`sha256`, `format`, `reader`, `builder`, `audit`) are 100% pure Rust and
//! `wasm32-unknown-unknown` compatible with zero OS filesystem or `mmap` dependencies.
//! Native disk persistence lives behind `#[cfg(not(target_arch = "wasm32"))]` in [`fs`].

pub mod audit;
pub mod bridges;
pub mod builder;
mod forest;
pub mod format;
#[cfg(not(target_arch = "wasm32"))]
pub mod fs;
mod manifest;
pub mod omit;
pub mod reader;
pub mod sha256;
mod text;

pub use audit::{
    audit_bytes, audit_links, audit_manifest, audit_manifest_bytes, audit_positives,
    resolve_late_independent, AuditReport, LinkAudit, PositiveAudit,
};
pub use bridges::{find_bridges, verify_bridges, walk_bfs, walk_smallest, Bridge, BridgeConfig};
pub use builder::{build, resolve_late_lids, BuildConfig, BuildOutput, LateInput, DEFAULT_LIMITS};
pub use format::{
    format_late, parse_late, parse_links, prefix_rank, preorder_rank, validate_route, ClassesError,
    Fact, FormsEncoder, FormsTable, InverseTable, LateKey, LinkRow, Manifest, COMPACT_SENTINEL,
    FORMAT_ID, NEG,
};
#[cfg(not(target_arch = "wasm32"))]
pub use fs::{audit_dir, build_to_dir, open_dir};
pub use omit::{cross_against_resolved, ComponentStatus, OpenForest, OpenForestOutput, OMIT};
pub use reader::ClassIndex;
pub use sha256::{digest as sha256_digest, sha256_hex, Sha256};

#[cfg(test)]
mod bridges_tests;
#[cfg(test)]
mod tests;
