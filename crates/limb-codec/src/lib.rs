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

/// Iteratively unfold a topologically ordered [`DagTerm`] slice (0-based De Bruijn indices,
/// root at the last element) into compressed preorder [`Node`]s (0-based De Bruijn levels),
/// collapsing consecutive `Lam` binders into `Node::k`.
///
/// Returns `None` if `dag` is empty, `max_nodes == 0`, the unfolded `Node` count would exceed
/// `max_nodes`, any child index is out of bounds or non-topological (`child >= parent`), any
/// variable index is out of scope for `context`, or binder depth overflows `u64`.
pub fn dag_to_nodes(dag: &[DagTerm], context: u64, max_nodes: u64) -> Option<Vec<Node>> {
    if dag.is_empty() || max_nodes == 0 {
        return None;
    }
    enum Frame {
        Visit(usize, u64),
        PatchRight(usize),
    }
    let mut nodes: Vec<Node> = Vec::new();
    let mut stack = vec![Frame::Visit(dag.len() - 1, context)];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::PatchRight(app_idx) => {
                nodes[app_idx].right = nodes.len();
            }
            Frame::Visit(mut cur, depth) => {
                if (nodes.len() as u64) >= max_nodes {
                    return None;
                }
                let mut k = 0u64;
                while let DagTerm::Lam(body) = *dag.get(cur)? {
                    let next = body as usize;
                    if next >= cur {
                        return None;
                    }
                    k = k.checked_add(1)?;
                    cur = next;
                }
                let d_in = depth.checked_add(k)?;
                match *dag.get(cur)? {
                    DagTerm::Var(idx) => {
                        let level = d_in.checked_sub(u64::from(idx))?.checked_sub(1)?;
                        nodes.push(Node::var(k, level));
                    }
                    DagTerm::App(l, r) => {
                        let (li, ri) = (l as usize, r as usize);
                        if li >= cur || ri >= cur {
                            return None;
                        }
                        let app_idx = nodes.len();
                        nodes.push(Node::app(k, 0));
                        stack.push(Frame::Visit(ri, d_in));
                        stack.push(Frame::PatchRight(app_idx));
                        stack.push(Frame::Visit(li, d_in));
                    }
                    DagTerm::Lam(_) => unreachable!(),
                }
            }
        }
    }
    Some(nodes)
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dag_to_nodes_shared_multibinder_context_and_limits() {
        // Multi-binder variable: \a b c. a  (k = 3, level = 0, ast_nodes = 4).
        let multi = vec![
            DagTerm::Var(2),
            DagTerm::Lam(0),
            DagTerm::Lam(1),
            DagTerm::Lam(2),
        ];
        let nodes = dag_to_nodes(&multi, 0, 16).unwrap();
        assert_eq!(nodes, vec![Node::var(3, 0)]);
        assert_eq!(ast_nodes(&nodes), 4);
        assert_eq!(
            encode(&nodes, 0),
            encode_dag(&multi, (multi.len() - 1) as u32, 0)
        );

        // Multi-binder >= GAMMA (k = 10) wrapping an application.
        let mut deep_lam = vec![DagTerm::Var(0), DagTerm::Var(9), DagTerm::App(0, 1)];
        let mut cur = 2u32;
        for _ in 0..10 {
            let next = deep_lam.len() as u32;
            deep_lam.push(DagTerm::Lam(cur));
            cur = next;
        }
        let deep_nodes = dag_to_nodes(&deep_lam, 0, 16).unwrap();
        assert_eq!(
            deep_nodes,
            vec![Node::app(10, 2), Node::var(0, 9), Node::var(0, 0)]
        );
        assert_eq!(ast_nodes(&deep_nodes), 13);
        assert_eq!(encode(&deep_nodes, 0), encode_dag(&deep_lam, cur, 0));

        // Free variables with context > 0: under context=3 and 2 lambdas (d_in=5),
        // Var(0)->4 (innermost lam), Var(1)->3, Var(2)->2 (innermost free), Var(4)->0 (outermost free).
        let open = vec![
            DagTerm::Var(0),
            DagTerm::Var(4),
            DagTerm::App(0, 1),
            DagTerm::Lam(2),
            DagTerm::Lam(3),
        ];
        let open_nodes = dag_to_nodes(&open, 3, 16).unwrap();
        assert_eq!(
            open_nodes,
            vec![Node::app(2, 2), Node::var(0, 4), Node::var(0, 0)]
        );
        assert_eq!(
            encode(&open_nodes, 3),
            encode_dag(&open, (open.len() - 1) as u32, 3)
        );
        // Same DAG under context=2 has Var(4) out of scope (d_in=4, 4 - 4 - 1 underflows).
        assert_eq!(dag_to_nodes(&open, 2, 16), None);

        // Shared DAG: depth-6 doubling spine -> 2^7 - 1 = 127 compressed nodes.
        let mut shared = vec![DagTerm::Var(0)];
        let mut id = 0u32;
        for _ in 0..6 {
            let lam = shared.len() as u32;
            shared.push(DagTerm::Lam(id));
            let app_id = shared.len() as u32;
            shared.push(DagTerm::App(lam, lam));
            id = app_id;
        }
        let unfolded = dag_to_nodes(&shared, 1, 127).unwrap();
        assert_eq!(unfolded.len(), 127);
        assert_eq!(encode(&unfolded, 1), encode_dag(&shared, id, 1));
        // Exact max_nodes cutoff: 126 fails, 127 succeeds.
        assert_eq!(dag_to_nodes(&shared, 1, 126), None);
        assert_eq!(dag_to_nodes(&shared, 1, 0), None);

        // Exponentially shared DAG (2^31 - 1 nodes) aborts cleanly at max_nodes.
        let mut huge = vec![DagTerm::Var(0)];
        let mut hid = 0u32;
        for _ in 0..30 {
            let next = huge.len() as u32;
            huge.push(DagTerm::App(hid, hid));
            hid = next;
        }
        assert_eq!(dag_to_nodes(&huge, 1, 1_024), None);

        // Malformed / non-topological / cyclic DAGs return None without looping.
        assert_eq!(dag_to_nodes(&[], 0, 16), None);
        assert_eq!(dag_to_nodes(&[DagTerm::Lam(0)], 0, 16), None);
        assert_eq!(
            dag_to_nodes(&[DagTerm::Lam(1), DagTerm::Var(0)], 0, 16),
            None
        );
        assert_eq!(dag_to_nodes(&[DagTerm::App(0, 0)], 1, 16), None);
        assert_eq!(dag_to_nodes(&[DagTerm::Var(0)], 0, 16), None);
    }
}
