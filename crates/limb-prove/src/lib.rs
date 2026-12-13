//! Sound beta-equivalence meets, rigid Ω destinations, divergence proving (marked trap
//! tables + periodic complete developments), and Lean 4.36.0 certificate emission.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible. Every divergence proof emitted by
//! this crate is independently checkable by `lean/Verify.lean`.

pub mod cert;
pub mod meet;
pub mod rigid;
pub mod tables;
pub mod trap;

pub use cert::{CertBatch, DivergenceCert, NormalCert};
pub use meet::{follow, Groups, Link};
pub use rigid::{rigid_destination, Destination};
pub use tables::{expand_table, is_safe, RuleRow, Table, CURATED_TABLES};
pub use trap::{prove_divergence, ProofKind};
