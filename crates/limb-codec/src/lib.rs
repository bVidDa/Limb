//! Exact `nuevo-lambda` bijective codec (`N <-> Lambda`), Binary Lambda Calculus (BLC)
//! interop, preorder compressed tree representation, and leftmost/indexed beta contractions.
//!
//! Pure Rust, zero OS/FS dependencies, `wasm32-unknown-unknown` compatible.

pub mod blc;
mod blocks;
pub mod boxchar;
pub mod edges;
pub mod lambda;
pub mod lid;
pub mod partial;
pub mod prelude;

pub use blc::{format_blc, format_into, parse_blc, parse_into};
pub use lambda::{
    ast_nodes, blc_bit_len, format_db, format_lam, parse_lam, parse_lam_with_prelude, LamError,
};
pub use lid::{decode, decode_big, encode, encode_dag, prefix, signature};

use num_bigint::{BigInt, BigUint, Sign};
use num_traits::ToPrimitive;

/// Format identifier for the bijective enumeration (`docs/FORMAT.md`).
pub const FORMAT_ID: &str = "nuevo-lambda";

/// Threshold of consecutive lambdas before switching to Elias-gamma run-length encoding.
pub const GAMMA: u64 = 8;

/// Sentinel value in [`Node::v`] denoting an application node.
pub const APP: u64 = u64::MAX;

/// Preorder node in a compressed λ-term tape.
///
/// - `k`: number of λ-abstractions immediately wrapping this node.
/// - `v == APP`: binary application; left child is at `index + 1`, right child at `right`.
/// - `v != APP`: bound variable encoded as a 0-based De Bruijn level (`0 <= v < depth`).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Node {
    pub k: u64,
    pub v: u64,
    pub right: usize,
}

impl Node {
    #[inline]
    pub const fn var(k: u64, level: u64) -> Self {
        Self {
            k,
            v: level,
            right: 0,
        }
    }

    #[inline]
    pub const fn app(k: u64, right: usize) -> Self {
        Self { k, v: APP, right }
    }

    #[inline]
    pub const fn is_app(self) -> bool {
        self.v == APP
    }
}

/// Topological DAG node with 0-based De Bruijn indices, shared between `limb-codec::encode_dag`
/// and `limb-eval::dag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DagTerm {
    Var(u32),
    Lam(u32),
    App(u32, u32),
}

/// Non-negative bijective rank (`N`) with inline fast path for 64-bit values.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Rank {
    Small(u64),
    Big(BigUint),
}

impl From<u64> for Rank {
    #[inline]
    fn from(value: u64) -> Self {
        Self::Small(value)
    }
}

impl From<BigUint> for Rank {
    #[inline]
    fn from(value: BigUint) -> Self {
        value.to_u64().map_or_else(|| Self::Big(value), Self::Small)
    }
}

impl Rank {
    /// Decode this rank at binder depth `context` into a reusable preorder `Node` buffer.
    pub fn decode(&self, context: u64, out: &mut Vec<Node>) -> Option<()> {
        match self {
            Self::Small(n) => lid::decode(*n, context, out),
            Self::Big(n) => lid::decode_big(n, context, out),
        }
    }

    /// Convert to an arbitrary-precision `BigUint`.
    pub fn to_biguint(&self) -> BigUint {
        match self {
            Self::Small(n) => BigUint::from(*n),
            Self::Big(n) => n.clone(),
        }
    }

    /// Encode a signed integer `z` via zigzag bijection (`z >= 0 -> 2z`, `z < 0 -> -2z - 1`).
    pub fn from_signed(z: &BigInt) -> Self {
        let nat = match z.sign() {
            Sign::Minus => (z.magnitude() << 1usize) - 1u32,
            Sign::NoSign | Sign::Plus => z.magnitude() << 1usize,
        };
        Self::from(nat)
    }

    /// Decode this natural rank back into a signed integer via inverse zigzag.
    pub fn to_signed(&self) -> BigInt {
        match self {
            Self::Small(n) => {
                if n & 1 == 0 {
                    BigInt::from(n >> 1)
                } else {
                    -BigInt::from((n >> 1) + 1)
                }
            }
            Self::Big(n) => {
                if !n.bit(0) {
                    BigInt::from_biguint(Sign::Plus, n >> 1usize)
                } else {
                    BigInt::from_biguint(Sign::Minus, (n >> 1usize) + 1u32)
                }
            }
        }
    }
}

/// Evaluation termination status.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Status {
    Normal,
    Steps,
    Nodes,
    Cycle,
}

/// Result row returned by bounded normalization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResultRow {
    pub status: Status,
    pub rank: Option<Rank>,
    pub steps: u64,
}

/// Resource and binder-depth limits for evaluation.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    pub context: u64,
    pub steps: u64,
    pub nodes: u64,
}
