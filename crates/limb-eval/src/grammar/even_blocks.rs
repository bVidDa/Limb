//! Pure-beta even-block iterator recognizers (`EvenBlockPre` and `EvenBlockPost`).
//!
//! Recognizes the two infinite-counter-growth / decreasing-operand-count families from
//! `rain-1/lambweh` (note 26 & `score43.md`), strictly under pure beta-reduction (zero eta):
//!
//! - `EvenBlockKind::Pre(k)` (`k >= 1`, numeral `D = C_{2k}`):
//!   `(λx. x x) F` or `F F`, where `F = λx. x (λy. y C_{2k} x)`.
//!   Normalizes to `λz. Upre(2k, M_k)`; at `k = 1` (`BB_λ(43)` winner),
//!   `blc_bits = (M + 56) * 2^(M - 1) - 24 > 2^^^^4`.
//!
//! - `EvenBlockKind::Post` (`k = 1`, numeral `D = C_2`):
//!   `(λx. x x) J` or `J J`, where `J = λx. x C_2 (λy. y x)`.
//!   Normalizes to `C_{2^Y}` (`Y = R^(H_5 / 2)(2)`), with
//!   `blc_bits = 5 * 2^Y + 6 > 2^^^(2^65535)`.
//!
//! Zero floating-point operations; `wasm32-unknown-unknown` clean.

use super::{
    nat::Nat,
    self_iter::{HyperExpr, SizeRank, StepExpr},
    symbol::{literal, SymbolCore},
    Id, Symbol, Term,
};
use Term::*;

/// Recognized pure-beta even-block family.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum EvenBlockKind {
    /// `F = λx. x (λy. y C_{2k} x)` with `k >= 1` (`D = C_{2k}`).
    Pre(u64),
    /// `J = λx. x C_2 (λy. y x)` (`k = 1`, `D = C_2`).
    Post,
}

impl EvenBlockKind {
    /// Parameter `k` (`k >= 1` for `Pre(k)`, `1` for `Post`).
    pub fn param(self) -> u64 {
        match self {
            Self::Pre(k) => k,
            Self::Post => 1,
        }
    }

    /// Canonical `BE` Lean certificate tag (`"pre"` or `"post"`).
    pub fn tag(self) -> &'static str {
        match self {
            Self::Pre(_) => "pre",
            Self::Post => "post",
        }
    }

    /// Format a Lean `lean/Theory/DecoratedChurch.lean` `BE` certificate line.
    pub fn format_blc_cert(self, blc_bits: &str) -> String {
        format!("BE {} {blc_bits} {}", self.tag(), self.param())
    }

    /// Human-readable symbolic label.
    pub fn label(self) -> String {
        match self {
            Self::Pre(k) => format!("EB_pre({k})"),
            Self::Post => "EB_post(1)".to_owned(),
        }
    }

    /// Sound total-order [`SizeRank`] lower bound separating `BB_λ(43)` winner (`Pre`)
    /// from runner-up (`Post`), with zero floats.
    pub fn size_rank(self) -> SizeRank {
        match self {
            Self::Pre(_) => SizeRank::Hyper {
                arrows: 4,
                count: 4,
                dead_lams: 0,
            },
            Self::Post => SizeRank::Hyper {
                arrows: 3,
                count: u64::MAX,
                dead_lams: 0,
            },
        }
    }

    /// Structural token query at unitary path `rest` (after peeling `dead_lams`).
    pub fn token(self, rest: &str) -> Option<u64> {
        match self {
            Self::Post => {
                // Normal form is Church numeral `C_{2^Y}` with `2^Y >> rest.len()`.
                if rest.is_empty() {
                    return Some(0);
                }
                let rest = rest.strip_prefix('0')?;
                if rest.is_empty() {
                    return Some(0);
                }
                let rest = rest.strip_prefix('0')?;
                let right = rest.bytes().take_while(|&b| b == b'1').count();
                match &rest[right..] {
                    "" => Some(1),
                    "0" => Some(3),
                    _ => None,
                }
            }
            Self::Pre(_) => {
                // Normal form is `λz. Upre(2k, M)` with `M > 2^^^^4 >> rest.len()`.
                if rest.is_empty() {
                    return Some(0);
                }
                let rest = rest.strip_prefix('0')?;
                let left = rest.bytes().take_while(|&b| b == b'0').count();
                match &rest[left..] {
                    "" => Some(1),
                    "1" => Some(0),
                    "10" => Some(1),
                    "100" => Some(1),
                    "1000" => Some(2),
                    _ => None,
                }
            }
        }
    }
}

/// Construct an astronomical placeholder `Nat` (`bits_lower_bound() == u64::MAX`)
/// so `Symbol::count()` never triggers finite unfolding in `classify.rs`.
pub(super) fn symbolic_count(kind: EvenBlockKind) -> Nat {
    let base = match kind {
        EvenBlockKind::Pre(k) => k.saturating_mul(2).max(2),
        EvenBlockKind::Post => 2,
    };
    let step = StepExpr::pow(StepExpr::constant(Nat::new(base)), StepExpr::var());
    Nat::hyper(HyperExpr::Iter {
        step,
        count: Nat::new(u64::MAX),
        seed: Nat::new(base),
    })
}

fn is_delta(ts: &[Term], id: Id) -> bool {
    let Lam(b) = ts[id as usize] else {
        return false;
    };
    let App(f, a) = ts[b as usize] else {
        return false;
    };
    ts[f as usize] == Var(0) && ts[a as usize] == Var(0)
}

fn terms_eq(ts: &[Term], a: Id, b: Id, fuel: &mut usize) -> bool {
    let mut stack = vec![(a, b)];
    while let Some((x, y)) = stack.pop() {
        if x == y {
            continue;
        }
        let Some(next_fuel) = fuel.checked_sub(1) else {
            return false;
        };
        *fuel = next_fuel;
        match (ts[x as usize], ts[y as usize]) {
            (Var(i), Var(j)) if i == j => {}
            (Lam(bx), Lam(by)) => stack.push((bx, by)),
            (App(fx, ax), App(fy, ay)) => {
                stack.push((ax, ay));
                stack.push((fx, fy));
            }
            _ => return false,
        }
    }
    true
}

/// Match `F = λx. x (λy. y C_{2k} x)` (`k >= 1`) or `J = λx. x C_2 (λy. y x)`.
fn match_even_block_fn(ts: &[Term], f_id: Id) -> Option<EvenBlockKind> {
    let Lam(body) = ts[f_id as usize] else {
        return None;
    };
    let App(lhs, rhs) = ts[body as usize] else {
        return None;
    };
    // Case 1: Pre — `λx. x (λy. y C_{2k} x)`
    if ts[lhs as usize] == Var(0) {
        if let Lam(t_body) = ts[rhs as usize] {
            if let App(yd, vx1) = ts[t_body as usize] {
                if ts[vx1 as usize] == Var(1) {
                    if let App(vy, d_id) = ts[yd as usize] {
                        if ts[vy as usize] == Var(0) {
                            let n = literal(ts, d_id)?;
                            if n >= 2 && n.is_multiple_of(2) {
                                return Some(EvenBlockKind::Pre(n / 2));
                            }
                        }
                    }
                }
            }
        }
    }
    // Case 2: Post — `λx. x C_2 (λy. y x)`
    if let App(vx, d_id) = ts[lhs as usize] {
        if ts[vx as usize] == Var(0) && literal(ts, d_id) == Some(2) {
            if let Lam(q_body) = ts[rhs as usize] {
                if let App(vy, vx1) = ts[q_body as usize] {
                    if ts[vy as usize] == Var(0) && ts[vx1 as usize] == Var(1) {
                        return Some(EvenBlockKind::Post);
                    }
                }
            }
        }
    }
    None
}

/// Detect an even-block normal form `(λ^d. δ F)` or `(λ^d. F F)` directly on a prepared DAG.
///
/// Every matched `F` is strictly closed, so any peeled outer lambdas `0..=64` are guaranteed dead.
pub(super) fn detect_even_block(ts: &[Term], mut id: Id) -> Option<Symbol> {
    let mut dead_lams = 0u64;
    while let Lam(b) = ts[id as usize] {
        if dead_lams >= 64 {
            return None;
        }
        dead_lams += 1;
        id = b;
    }
    let App(f, a) = ts[id as usize] else {
        return None;
    };
    let kind = if is_delta(ts, f) {
        match_even_block_fn(ts, a)?
    } else {
        let mut fuel = 256usize;
        if !terms_eq(ts, f, a, &mut fuel) {
            return None;
        }
        match_even_block_fn(ts, f)?
    };
    let count = symbolic_count(kind);
    Symbol::wrapped(Nat::new(dead_lams), SymbolCore::EvenBlock(kind, count))
}
