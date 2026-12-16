//! Exact Busy Beaver `BBλ(n)` (`OEIS A333479`) tracker in arbitrary-precision `BigUint`.
//!
//! Uses `Symbol::blc_bits` and `Normal::blc_bits` to measure astronomical normal forms
//! (including `BBλ(35) = 5 * 3^27 + 6 = 38,127,987,424,941` bits) inline without unfolding.

use crate::census::{census_range, CensusConfig};
use crate::enum_blc::blc_width;
use limb_codec::{blc, Status};
use limb_eval::grammar::{Budget, SizeRank};
use limb_eval::machine::Machine;
use limb_eval::Engine;
use num_bigint::BigUint;

/// Canonical 35-bit BLC witness for `BBλ(35)`: `(λa. a a a) (λf.λx. f (f (f x)))` = `3^27`.
pub const BB35_WITNESS: &str = "01000101101010000001110011100111010";

/// Exact `BBλ(35)` normal-form size in BLC bits: `5 * 3^27 + 6 = 38,127,987,424,941`.
pub const BB35_EXPECTED_BITS: u64 = 38_127_987_424_941;

/// Known exact OEIS `A333479(n)` milestone values `(n, BBλ(n))`.
pub const KNOWN_A333479_MILESTONES: &[(usize, u64)] = &[
    (4, 4),
    (5, 0),
    (6, 6),
    (7, 7),
    (8, 8),
    (9, 9),
    (10, 10),
    (28, 58),
    (29, 223),
    (30, 160),
    (31, 267),
    (32, 298),
    (35, BB35_EXPECTED_BITS),
];

/// Exact Busy Beaver record for closed BLC terms of exact bit-length `bits`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BbEntry {
    pub bits: usize,
    pub closed: u64,
    pub open: u64,
    pub bb_bits: BigUint,
    pub bb_bits_lb: u64,
    pub bb_rank: SizeRank,
    pub cumulative_max: BigUint,
    pub cumulative_rank: SizeRank,
    pub witness_blc: String,
    pub symbol: Option<String>,
}

/// Evaluate a single closed BLC bitstring and return its exact normal-form BLC bit-length
/// (and optional symbolic label) without unfolding large Church numerals or iteration towers.
pub fn eval_bb_witness(blc_bits: &str) -> Option<(BigUint, Option<String>)> {
    let tree = blc::parse_blc(blc_bits)?;
    let mut engine = Engine::default();
    if let Some((sym, _)) = engine.symbolic_tree(&tree, Budget::default()) {
        if let Some(bits) = sym.blc_bits() {
            return Some((bits, Some(sym.label())));
        }
    }
    if let Some(form) = engine.normalize_compact_tree(&tree, 0, Budget::default()) {
        if let Some(bits) = form.blc_bits() {
            return Some((bits, None));
        }
    }
    let mut machine = Machine::default();
    let mut out = Vec::new();
    let (status, _) = machine.run(&tree, 0, 65_536, 262_144, &mut out)?;
    if status == Status::Normal {
        Some((BigUint::from(blc_width(&out)), None))
    } else {
        None
    }
}

/// Shared wire representation. Never export the internal zero placeholder for a
/// symbolic size as an exact count. A missing measurement has neither field.
pub fn size_fields(rank: &SizeRank) -> (Option<&BigUint>, Option<String>) {
    match rank {
        SizeRank::Exact(n) => (Some(n), None),
        SizeRank::Unknown => (None, None),
        _ => (None, Some(rank.format_short())),
    }
}

/// Compute exact Busy Beaver `BBλ(n)` (`OEIS A333479`) across `min_bits..=max_bits`.
pub fn bb_range(min_bits: usize, max_bits: usize, cfg: CensusConfig) -> Vec<BbEntry> {
    let report = census_range(min_bits, max_bits, cfg);
    let mut entries = Vec::with_capacity(report.rows.len());
    let mut running_rank = SizeRank::Exact(BigUint::ZERO);
    for row in report.rows {
        if row.max_nf_rank > running_rank {
            running_rank = row.max_nf_rank.clone();
        }
        entries.push(BbEntry {
            bits: row.bits,
            closed: row.closed,
            open: row.open,
            bb_bits: row.max_nf_bits,
            bb_bits_lb: row.max_nf_bits_lb,
            bb_rank: row.max_nf_rank,
            cumulative_max: match &running_rank {
                SizeRank::Exact(n) => n.clone(),
                _ => BigUint::ZERO,
            },
            cumulative_rank: running_rank.clone(),
            witness_blc: row.max_nf_witness,
            symbol: row.max_nf_symbol,
        });
    }
    entries
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_zero_and_symbolic_bounds_are_distinct() {
        let zero = SizeRank::Exact(BigUint::ZERO);
        assert_eq!(size_fields(&zero), (Some(&BigUint::ZERO), None));
        assert_eq!(size_fields(&SizeRank::Unknown), (None, None));
        let tower = SizeRank::from_hyper(3, 17, 0);
        assert_eq!(size_fields(&tower), (None, Some(tower.format_short())));
    }

    #[test]
    fn bb35_witness_resolves_inline_without_unfolding() {
        assert_eq!(BB35_WITNESS.len(), 35);
        let (bits, label) = eval_bb_witness(BB35_WITNESS).unwrap();
        assert_eq!(bits, BigUint::from(BB35_EXPECTED_BITS));
        assert_eq!(label.as_deref(), Some("N(7625597484987)"));
    }
}
