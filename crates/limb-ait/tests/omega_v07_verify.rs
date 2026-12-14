//! Wave 1 (v0.7.0) verification tests for Chaitin's Omega (`omega_norm` v2 + `omega_div` `R_v6`).

use limb_ait::{
    census_range, certify_omega, certify_omega_from_census, format_q128_decimal, k_closed_bounds,
    CensusConfig, CensusReport,
};

#[test]
fn omega_v07_35b_strictly_improves_v06_bounds() {
    let cert = certify_omega(35, CensusConfig::default());
    let (k_lo, k_hi) = k_closed_bounds();

    assert_eq!(cert.k_closed_lo, k_lo);
    assert_eq!(cert.k_closed_hi, k_hi);
    assert!(cert.lower_q128 < cert.upper_q128);
    assert!(cert.upper_q128 < k_hi);
    assert!(cert.certified_digits >= 9);
    assert!(cert.certified_binary.starts_with("0.001000000"));

    // v0.6.0 baseline at 35b was [0.1254883032, 0.1259835136] with div_tot = 0.0000180932.
    let lo_dec = cert.lower_decimal(12);
    let hi_dec = cert.upper_decimal(12);
    let norm_tot = format_q128_decimal(cert.structural_total_lo_q128, 10);
    let div_tot = format_q128_decimal(cert.div_structural_total_lo_q128, 10);
    assert!(
        lo_dec.as_str() > "0.125650000000",
        "35b omega_lower regressed: {lo_dec}"
    );
    assert!(
        hi_dec.as_str() < "0.125982100000",
        "35b omega_upper regressed: {hi_dec}"
    );
    assert!(
        norm_tot.as_str() > "0.1255400000",
        "omega_norm v2 total regressed: {norm_tot}"
    );
    assert!(
        div_tot.as_str() > "0.0000198000",
        "omega_div R_v6 total regressed: {div_tot}"
    );
    // Exact dyadic lower bound: lower(35b) > 257/2048 = 0.12548828125 and > 514/4096.
    assert!(cert.lower_q128 > (1u128 << 125));
    assert!((cert.lower_q128 >> 116) >= 514);
}

#[test]
fn omega_v07_monotone_interval_narrowing_30_to_35() {
    let report = census_range(4, 35, CensusConfig::default());
    let mut prev_lo = 0u128;
    let mut prev_hi = u128::MAX;
    for bits in 30..=35 {
        let sub = CensusReport {
            rows: report
                .rows
                .iter()
                .filter(|r| r.bits <= bits)
                .cloned()
                .collect(),
            ..Default::default()
        };
        let cert = certify_omega_from_census(&sub);
        assert!(
            cert.lower_q128 >= prev_lo,
            "lower bound decreased at {bits}b"
        );
        assert!(
            cert.upper_q128 <= prev_hi,
            "upper bound increased at {bits}b"
        );
        assert!(cert.structural_total_lo_q128 > cert.structural_prefix_q128);
        assert!(cert.div_structural_total_lo_q128 > cert.div_structural_prefix_q128);
        assert!(
            cert.structural_total_lo_q128 + cert.div_structural_total_lo_q128 < cert.k_closed_lo
        );
        prev_lo = cert.lower_q128;
        prev_hi = cert.upper_q128;
    }
}

#[test]
fn omega_v07_exact_q128_accounting_identities() {
    let cert = certify_omega(32, CensusConfig::default());
    assert_eq!(
        cert.structural_tail_lo_q128,
        cert.structural_total_lo_q128 - cert.structural_prefix_q128
    );
    assert_eq!(
        cert.div_structural_tail_lo_q128,
        cert.div_structural_total_lo_q128 - cert.div_structural_prefix_q128
    );
    assert_eq!(
        cert.lower_q128,
        cert.census_normal_q128 + cert.structural_tail_lo_q128
    );
    assert_eq!(
        cert.upper_q128,
        cert.k_closed_hi - cert.census_divergent_q128 - cert.div_structural_tail_lo_q128
    );
}

#[test]
#[ignore = "runs exhaustive 4..=41 bit BLC census (~3 min in release)"]
fn bench_omega_v07_35_40_41() {
    let report = census_range(4, 41, CensusConfig::default());
    for bits in [35usize, 40, 41] {
        let sub = CensusReport {
            rows: report
                .rows
                .iter()
                .filter(|r| r.bits <= bits)
                .cloned()
                .collect(),
            ..Default::default()
        };
        let c = certify_omega_from_census(&sub);
        eprintln!(
            "{bits}b: lo_q128={} hi_q128={} | lo={} ({}) hi={} ({}) | cert_bits={} | norm_tot={} div_tot={} norm_tail={} div_tail={}",
            c.lower_q128,
            c.upper_q128,
            c.lower_decimal(14),
            c.lower_binary(16),
            c.upper_decimal(14),
            c.upper_binary(16),
            c.certified_digits,
            format_q128_decimal(c.structural_total_lo_q128, 12),
            format_q128_decimal(c.div_structural_total_lo_q128, 12),
            format_q128_decimal(c.structural_tail_lo_q128, 12),
            format_q128_decimal(c.div_structural_tail_lo_q128, 12),
        );
    }
}
