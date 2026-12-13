//! Inverse beta indexing, minimum direct-predecessor extraction (up to 128-bit ranks),
//! and minimum-witness synthesis over closed natural ranks.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible (sequential fallback on `wasm32`).

pub mod extract;
pub mod inverse;
pub mod synthesis;

pub use extract::{best_expansion, best_expansions, Error as ExtractError};
pub use inverse::InverseIndex;
pub use synthesis::{routes, search, Search};
