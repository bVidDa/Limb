//! End-to-end verification tests for `limb-ait`:
//! - Exhaustive `4..=32` bits BLC census (`0` open terms, exact `A114852` totals, exact `blam`
//!   parity counts, and `BlcVerify.lean` cert emission including a `> 43`-bit divergent term).
//! - Busy Beaver `BBλ(n)` (`OEIS A333479`) including inline `BBλ(35) = 38,127,987,424,941` (`5*3^27+6`).
//! - Certified Chaitin's Omega `Ω_λ` proving at least 9 leading binary digits (`0.001000000...`).
//! - Exact Solomonoff universal prior, prefix Kolmogorov complexity, and Levin speed prior.

use limb_ait::{
    a114852_table, census_range, certify_omega_from_census, eval_bb_witness, format_blc_certs,
    prove_blc_divergence, solomonoff_distribution, CensusConfig, BB35_EXPECTED_BITS, BB35_WITNESS,
};
use limb_codec::blc;
use num_bigint::BigUint;
use std::time::Instant;

#[test]
fn census_4_to_32_zero_open_exact_a114852_and_omega_9_bits() {
    let cfg = CensusConfig {
        emit_certs: true,
        ..Default::default()
    };
    let report = census_range(4, 32, cfg);

    // Exact A114852 per-row closed counts.
    let expected = a114852_table(32);
    for row in &report.rows {
        assert_eq!(
            BigUint::from(row.closed),
            expected[row.bits],
            "A114852 mismatch at {} bits",
            row.bits
        );
        assert_eq!(row.open, 0, "unexpected open terms at {} bits", row.bits);
    }

    // Exact parity against known 4..=32 BLC census totals.
    assert_eq!(report.total_closed(), 2_148_823);
    assert_eq!(report.total_normal(), 2_143_179);
    assert_eq!(report.total_divergent(), 5_644);
    assert_eq!(report.total_open(), 0);
    assert_eq!(report.total_beta_steps(), 3_242_723);

    // Spot-check OEIS A333479 milestones for 28..=32.
    let by_bits = |b: usize| report.rows.iter().find(|r| r.bits == b).unwrap();
    let max_4_28 = report
        .rows
        .iter()
        .filter(|r| r.bits <= 28)
        .map(|r| r.max_nf_bits.clone())
        .max()
        .unwrap();
    assert_eq!(max_4_28, BigUint::from(58u64));
    assert_eq!(by_bits(29).max_nf_bits, BigUint::from(223u64));
    assert_eq!(by_bits(30).max_nf_bits, BigUint::from(160u64));
    assert_eq!(by_bits(31).max_nf_bits, BigUint::from(267u64));
    assert_eq!(by_bits(32).max_nf_bits, BigUint::from(298u64));

    // Every table/periodic divergence emits a BlcVerify.lean B-certificate.
    let route_count: u64 = report.rows.iter().map(|r| r.divergent_route).sum();
    assert_eq!(report.certs.len() as u64 + route_count, 5_644);
    assert!(report.certs.len() >= 5_643);
    let text = report.format_lean_certs();
    assert!(text.contains("T "));
    assert!(text.contains("B 010001101000011010 "));

    // Certified Chaitin's Omega proves at least 9 leading binary digits: 0.001000000...
    let omega = certify_omega_from_census(&report);
    assert!(omega.lower_q128 < omega.upper_q128);
    assert!(
        omega.certified_digits >= 9,
        "expected >= 9 certified binary digits, got {} ({})",
        omega.certified_digits,
        omega.certified_binary
    );
    assert!(
        omega.certified_binary.starts_with("0.001000000"),
        "unexpected omega prefix: {}",
        omega.certified_binary
    );
}

#[test]
fn bb35_resolves_inline_fast_and_wide_term_cert_works() {
    // BBλ(35) = 5 * 3^27 + 6 = 38,127,987,424,941 bits inline without unfolding.
    let t0 = Instant::now();
    let (bits, label) = eval_bb_witness(BB35_WITNESS).unwrap();
    let elapsed = t0.elapsed();
    assert_eq!(bits, BigUint::from(BB35_EXPECTED_BITS));
    assert_eq!(label.as_deref(), Some("N(7625597484987)"));
    // Generous CI margin while ensuring zero unfolding (typically < 5 us in release).
    assert!(
        elapsed.as_millis() < 50,
        "BBλ(35) symbolic evaluation unexpectedly slow: {elapsed:?}"
    );

    // Prove divergence directly on a > 43-bit closed BLC term (46 bits: λ^{14}. Ω)
    // exercising the direct &[Node] prover path bypassing u64 LID encoding.
    let wide_blc = "0000000000000000000000000000010001101000011010";
    assert!(wide_blc.len() > 43);
    let tree = blc::parse_blc(wide_blc).unwrap();
    let cert = prove_blc_divergence(&tree, 3, 32).unwrap();
    assert_eq!(cert.blc, wide_blc);
    let formatted = format_blc_certs(&[cert]);
    assert!(formatted.contains(&format!("B {wide_blc} ")));
}

#[test]
fn solomonoff_exact_prior_and_compression() {
    let rep = solomonoff_distribution(22, 16, CensusConfig::default());
    assert_eq!(rep.entries[0].nf_blc, "0010");
    assert_eq!(rep.entries[0].k_bits, 4);
    assert!(rep.compressed_count >= 1);
    let ratio = rep.entries[0].prior_ratio();
    assert!(ratio.num > BigUint::ZERO && ratio.den > ratio.num);
    for e in &rep.entries {
        assert!(e.speed_prior_lo_q128 <= e.speed_prior_hi_q128);
        assert!(e.speed_prior_hi_q128 <= e.prior_q128);
    }
}
