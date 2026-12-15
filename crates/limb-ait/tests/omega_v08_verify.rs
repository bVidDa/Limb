//! Wave 1 (v0.8.0) verification tests for Chaitin's Omega (`omega_norm` v3 + `omega_div` `R_v7`).

use limb_ait::{
    census_range, certify_omega, certify_omega_from_census, format_q128_binary,
    format_q128_decimal, k_closed_bounds, CensusConfig, CensusReport,
};

/// Build a synthetic `CensusReport` whose last row has `bits = max_bits` and zero counts,
/// exercising `norm_prefix_dp(max_bits)` & `div_prefix_dp(max_bits)` in `< 2 s`.
fn report_with_max_bits(max_bits: usize) -> CensusReport {
    let mut row = census_range(4, 4, CensusConfig::default()).rows[0].clone();
    row.bits = max_bits;
    row.normal = 0;
    row.divergent = 0;
    row.open = 0;
    CensusReport {
        rows: vec![row],
        ..Default::default()
    }
}

#[test]
fn omega_v08_norm_v3_and_div_rv7_tails_40_41_42() {
    let cert40 = certify_omega_from_census(&report_with_max_bits(40));
    let cert41 = certify_omega_from_census(&report_with_max_bits(41));
    let cert42 = certify_omega_from_census(&report_with_max_bits(42));
    eprintln!(
        "norm_tot={} (q={}) | norm_t40={} (q={}) norm_t41={} (q={}) norm_t42={} (q={})",
        format_q128_decimal(cert42.structural_total_lo_q128, 12),
        cert42.structural_total_lo_q128,
        format_q128_decimal(cert40.structural_tail_lo_q128, 12),
        cert40.structural_tail_lo_q128,
        format_q128_decimal(cert41.structural_tail_lo_q128, 12),
        cert41.structural_tail_lo_q128,
        format_q128_decimal(cert42.structural_tail_lo_q128, 12),
        cert42.structural_tail_lo_q128,
    );
    eprintln!(
        "div_tot={} (q={}) | div_t40={} (q={}) div_t41={} (q={}) div_t42={} (q={})",
        format_q128_decimal(cert42.div_structural_total_lo_q128, 12),
        cert42.div_structural_total_lo_q128,
        format_q128_decimal(cert40.div_structural_tail_lo_q128, 12),
        cert40.div_structural_tail_lo_q128,
        format_q128_decimal(cert41.div_structural_tail_lo_q128, 12),
        cert41.div_structural_tail_lo_q128,
        format_q128_decimal(cert42.div_structural_tail_lo_q128, 12),
        cert42.div_structural_tail_lo_q128,
    );

    // Target 1: omega_norm v3 tail(>42) >= 1529.0e-6.
    let norm_t42_dec = format_q128_decimal(cert42.structural_tail_lo_q128, 12);
    assert!(
        norm_t42_dec.as_str() >= "0.001529000000",
        "omega_norm v3 tail(>42) below 1529.0e-6: {norm_t42_dec}"
    );
    // Target 2: R_v7 div_tail(>42) >= 5.38e-6.
    let div_t42_dec = format_q128_decimal(cert42.div_structural_tail_lo_q128, 12);
    assert!(
        div_t42_dec.as_str() >= "0.000005380000",
        "omega_div R_v7 tail(>42) below 5.38e-6: {div_t42_dec}"
    );
    // Monotone tail shrinkage 40 -> 41 -> 42.
    assert!(cert40.structural_tail_lo_q128 > cert41.structural_tail_lo_q128);
    assert!(cert41.structural_tail_lo_q128 > cert42.structural_tail_lo_q128);
    assert!(cert40.div_structural_tail_lo_q128 > cert41.div_structural_tail_lo_q128);
    assert!(cert41.div_structural_tail_lo_q128 > cert42.div_structural_tail_lo_q128);
}

#[test]
fn omega_v08_35b_zero_overcount_and_25_to_28_div_coverage() {
    let report = census_range(4, 35, CensusConfig::default());
    let cert = certify_omega_from_census(&report);
    let (k_lo, k_hi) = k_closed_bounds();
    assert_eq!(cert.k_closed_lo, k_lo);
    assert_eq!(cert.k_closed_hi, k_hi);
    assert!(cert.lower_q128 < cert.upper_q128);
    assert!(cert.structural_total_lo_q128 > cert.structural_prefix_q128);
    assert!(cert.div_structural_total_lo_q128 > cert.div_structural_prefix_q128);
    assert!(cert.structural_total_lo_q128 + cert.div_structural_total_lo_q128 < k_lo);

    // Verify 25..=27b = 100% and 28b >= 99% divergent DP coverage via prefix differences.
    let mut prev_div_prefix = 0u128;
    for bits in 4..=28 {
        let c = certify_omega_from_census(&report_with_max_bits(bits));
        let delta = c.div_structural_prefix_q128 - prev_div_prefix;
        let dp_cnt = delta >> (128 - bits);
        let census_div = report.rows[bits - 4].divergent;
        assert!(
            dp_cnt <= u128::from(census_div),
            "div DP overcounted at {bits}b: {dp_cnt} > {census_div}"
        );
        if (25..=27).contains(&bits) {
            assert_eq!(
                dp_cnt,
                u128::from(census_div),
                "expected 100% div DP coverage at {bits}b: got {dp_cnt}/{census_div}"
            );
        }
        if bits == 28 {
            eprintln!("28b div DP coverage: {dp_cnt}/{census_div}");
            assert!(
                dp_cnt * 100 >= u128::from(census_div) * 99,
                "expected >= 99% div DP coverage at 28b: got {dp_cnt}/{census_div}"
            );
        }
        prev_div_prefix = c.div_structural_prefix_q128;
    }

    // Strict improvement over v0.7.0 at 35b ([0.12565158, 0.12598200]).
    let lo_dec = cert.lower_decimal(12);
    let hi_dec = cert.upper_decimal(12);
    assert!(lo_dec.as_str() > "0.125684000000", "35b lo={lo_dec}");
    assert!(hi_dec.as_str() < "0.125980600000", "35b hi={hi_dec}");

    // Confirm exact parity with certify_omega(35).
    let c35 = certify_omega(35, CensusConfig::default());
    assert_eq!(c35.lower_q128, cert.lower_q128);
    assert_eq!(c35.upper_q128, cert.upper_q128);
    eprintln!(
        "35b: lo={} ({}) hi={} ({})",
        lo_dec,
        format_q128_binary(cert.lower_q128, 16),
        hi_dec,
        format_q128_binary(cert.upper_q128, 16),
    );
}
