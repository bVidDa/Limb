//! Native Binary Lambda Calculus (BLC) Exhaustive Census & Algorithmic Information Theory Engine.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible, zero floating-point operations in AIT metrics:
//! - [`enum_blc`]: Zero-allocation `[Node; 64]` closed-BLC enumerator up to `130` bits with
//!   O(1) `has_redex` bypass, exact `A114852` count DP, and bit-reversal prefix splitting.
//! - [`census`]: Two-phase parallel BLC exhaustive census + `BlcVerify.lean` certificate emission.
//! - [`bb`]: Exact Busy Beaver `BBλ(n)` (`OEIS A333479`) tracker in `BigUint` (resolves
//!   `BBλ(35) = 5 * 3^27 + 6 = 38,127,987,424,941` inline without unfolding).
//! - [`omega`]: Certified Chaitin's Omega `Ω_λ` in exact `2^{-128}` fixed-point (`u128`) using
//!   `BigUint::sqrt` tail bounds and a monotone structural fixed-point solver.
//! - [`solomonoff`]: Exact Solomonoff universal prior `m(x)`, prefix Kolmogorov complexity `K(x)`,
//!   and Levin speed prior `S(x)`.

pub mod bb;
pub mod census;
pub mod census_fast;
pub mod certs;
pub mod enum_blc;
pub mod omega;
mod omega_div;
mod omega_norm;
pub mod solomonoff;

pub use bb::{bb_range, eval_bb_witness, BbEntry, BB35_EXPECTED_BITS, BB35_WITNESS};
pub use census::{census_range, CensusConfig, CensusReport, CensusRow, NodeProver};
pub use census_fast::{
    inline_tier1_check, lift_dead_outer_cert, pack_blc_bits, table_is_unit_from1, unpack_blc_bits,
    CompactBlcCert,
};
pub use certs::{format_blc_certs, format_blc_pool, prove_blc_divergence, write_blc_pool, BlcCert};
pub use enum_blc::{
    a114852, a114852_table, blc_width, count_table_u128, enumerate_closed, enumerate_prefix,
    split_prefixes, PrefixState, MAX_BLC_BITS,
};
pub use limb_eval::grammar::SizeRank;
pub use omega::{
    certify_omega, certify_omega_from_census, format_q128_binary, format_q128_decimal,
    k_closed_bounds, k_depth_bounds, q128_mul_floor, OmegaCert,
};
pub use solomonoff::{solomonoff_distribution, ExactRatio, SolomonoffEntry, SolomonoffReport};
