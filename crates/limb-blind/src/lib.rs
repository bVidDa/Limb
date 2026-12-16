//! Opt-in standalone `Blind` acceleration bridge for pure-β Church CPS `Limb` terms.
//!
//! Recognizes canonical `Blind` PIDs compiled to `limb_codec::Node` tapes (including
//! `peid-to-lid` / `pid-to-lid` terms matching `pimp-codec::pid_compile`) and accelerates
//! single-tick and multi-tick evaluation via `blind_core::Pool::evaluate` with 100% pure-β
//! parity against `limb-eval`.
//!
//! Pure Rust, zero floating-point arithmetic, `wasm32-unknown-unknown` compatible.

mod cursor;
pub mod eval;
pub mod recognize;
mod synth;

pub use blind_bigint::BitBudget;
pub use blind_core::PoolConfig;
pub use eval::{try_eval_compiled_pid, BlindSession, EvalOutcome};
pub use limb_codec::{Limits, Node, Status};
pub use recognize::{recognize_compiled_pid, CompiledPid};
