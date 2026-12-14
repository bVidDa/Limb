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
use limb_codec::{blc, lid};
use limb_prove::extended_tables::{extended_plan, extended_tables};
use limb_prove::fast::Scratch;
use limb_prove::tables;
use limb_prove::trap::ProofKind;
use num_bigint::BigUint;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

fn run_lean_blc_verify(payload: &str, expected: usize) {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates")
        .parent()
        .expect("workspace")
        .to_path_buf();
    let olean_dir = root.join("target").join("lean");
    if !olean_dir.join("Audit.olean").exists() {
        return;
    }
    let cnt = expected.to_string();
    let mut child = Command::new("lean")
        .env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(root.join("lean").join("Audit.lean"))
        .args(["blc", "-", &cnt])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn lean Audit.lean blc");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(payload.as_bytes())
        .expect("write blc certs");
    let out = child.wait_with_output().expect("wait lean");
    assert!(
        out.status.success(),
        "BlcVerify.lean rejected batch:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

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

    // Every divergent term (table, periodic, and route/rate/pattern) emits a BlcVerify.lean cert.
    let route_count: u64 = report.rows.iter().map(|r| r.divergent_route).sum();
    assert_eq!(report.certs.len() as u64 + route_count, 5_644);
    assert_eq!(report.certs.len() + report.extra_certs.len(), 5_644);
    let text = report.format_lean_certs();
    assert!(text.contains("T "));
    assert!(text.contains("B 010001101000011010 "));
    run_lean_blc_verify(&text, 5_644);

    // Certified Chaitin's Omega proves at least 9 leading binary digits: 0.001000000...
    let omega = certify_omega_from_census(&report);
    assert!(omega.lower_q128 < omega.upper_q128);
    assert!(
        omega.div_structural_prefix_q128 <= omega.census_divergent_q128,
        "divergent structural DP must never exceed exhaustive census divergent mass"
    );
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

#[test]
fn census_4_to_35_zero_open_and_omega_upper_beats_blam_41bit() {
    let t0 = Instant::now();
    let cfg = CensusConfig {
        emit_certs: false,
        ..Default::default()
    };
    let report = census_range(4, 35, cfg);
    let elapsed = t0.elapsed();

    assert_eq!(report.total_closed(), 13_177_198);
    assert_eq!(
        report.total_open(),
        0,
        "4..=35 BLC census must have 0 open terms"
    );

    let omega = certify_omega_from_census(&report);
    let lo_dec = omega.lower_decimal(10);
    let hi_dec = omega.upper_decimal(10);
    eprintln!(
        "BLC 4..=35: closed={} normal={} div={} open={} time={:.3}s | omega=[{lo_dec}, {hi_dec}] bits={} | div_census={} div_tot={} div_pre={} div_tail={}",
        report.total_closed(),
        report.total_normal(),
        report.total_divergent(),
        report.total_open(),
        elapsed.as_secs_f64(),
        omega.certified_digits,
        limb_ait::format_q128_decimal(omega.census_divergent_q128, 10),
        limb_ait::format_q128_decimal(omega.div_structural_total_lo_q128, 10),
        limb_ait::format_q128_decimal(omega.div_structural_prefix_q128, 10),
        limb_ait::format_q128_decimal(omega.div_structural_tail_lo_q128, 10),
    );
    assert!(omega.lower_q128 < omega.upper_q128);
    assert!(
        omega.div_structural_prefix_q128 <= omega.census_divergent_q128,
        "divergent structural prefix exceeded census divergent mass at 35 bits"
    );
    assert!(
        omega.div_structural_tail_lo_q128 > 0,
        "divergent structural tail must be positive"
    );
    // Exact Q0.128 comparison: omega_upper(35) < 0.125985 (zero floats!).
    // 0.125985 = 125985 / 1_000_000 => upper_q128 * 1_000_000 < 125985 * 2^128.
    let lhs = BigUint::from(omega.upper_q128) * 1_000_000u64;
    let rhs = BigUint::from(125_985u64) << 128;
    assert!(
        lhs < rhs,
        "expected omega_upper(35) < 0.125985, got {hi_dec}"
    );

    // Verify LID 11160297 (35-bit Tier-3 extended-table term) emits a valid BlcVerify.lean cert!
    let mut tree = Vec::new();
    lid::decode(11_160_297, 0, &mut tree).expect("decode 11160297");
    let blc_str = blc::format_blc(&tree).expect("format blc 11160297");
    let ext_plan = extended_plan(4, extended_tables().len());
    let mut scratch = Scratch::default();
    let mut proof = scratch
        .find_nodes(&tree, &ext_plan, false)
        .expect("11160297 proved by Tier-3 extended tables");
    if let ProofKind::Table(i) = proof.kind {
        proof.kind = ProofKind::Table(tables::catalog().len() + i);
    }
    let cert = limb_ait::BlcCert {
        blc: blc_str,
        rounds: proof.rounds,
        kind: proof.kind,
        paths: Vec::new(),
    };
    let formatted = format_blc_certs(&[cert]);
    run_lean_blc_verify(&formatted, 1);
}

#[test]
fn fast_bijection_matches_full_mode_4_to_32_bit_for_bit() {
    let fast = census_range(
        4,
        32,
        CensusConfig {
            emit_certs: false,
            ..Default::default()
        },
    );
    let full = census_range(
        4,
        32,
        CensusConfig {
            emit_certs: true,
            ..Default::default()
        },
    );
    assert_eq!(fast.rows.len(), full.rows.len());
    assert_eq!(fast.open_blc, full.open_blc);
    for (a, b) in fast.rows.iter().zip(&full.rows) {
        assert_eq!(a.bits, b.bits);
        assert_eq!(a.closed, b.closed, "closed mismatch at {}", a.bits);
        assert_eq!(a.normal, b.normal, "normal mismatch at {}", a.bits);
        assert_eq!(
            a.normal_bypass, b.normal_bypass,
            "normal_bypass mismatch at {}",
            a.bits
        );
        assert_eq!(
            a.normal_phase_b, b.normal_phase_b,
            "normal_phase_b mismatch at {}",
            a.bits
        );
        assert_eq!(a.divergent, b.divergent, "divergent mismatch at {}", a.bits);
        assert_eq!(a.open, b.open, "open mismatch at {}", a.bits);
        assert_eq!(
            a.beta_steps, b.beta_steps,
            "beta_steps mismatch at {}",
            a.bits
        );
        assert_eq!(
            a.max_nf_bits, b.max_nf_bits,
            "max_nf_bits mismatch at {}",
            a.bits
        );
        assert_eq!(
            a.max_nf_rank, b.max_nf_rank,
            "max_nf_rank mismatch at {}",
            a.bits
        );
    }
}

#[test]
fn unified_table_pool_and_bu_bnr_bi_verify_in_lean() {
    use limb_ait::CensusReport;
    let omega_blc = "010001101000011010".to_owned();
    let wide_blc = "0000000000000000000000000000010001101000011010".to_owned();
    let mut rep = CensusReport::default();
    let omega_tbl = tables::catalog()[0].clone();
    // Put a curated cert AND a synth cert using the exact same table -> must deduplicate to 1 T line.
    rep.certs.push(limb_ait::BlcCert {
        blc: omega_blc,
        rounds: 0,
        kind: ProofKind::Table(0),
        paths: Vec::new(),
    });
    rep.synth_certs.push((wide_blc, Vec::new(), omega_tbl));
    rep.extra_certs
        .push("BU 01000110100001100001011100011001100111010 r 0 0".to_owned());
    rep.extra_certs
        .push("BNR 0100011010000110000111000011100111000110 r 0 0 0 1 0".to_owned());
    rep.extra_certs
        .push("BI 00010001101000011010 - 1:0:1 0:-:0 0:1:1 0:1:2 2:2:1".to_owned());
    let formatted = rep.format_lean_certs();
    let t_lines = formatted.lines().filter(|l| l.starts_with("T ")).count();
    assert_eq!(
        t_lines, 1,
        "unified T pool must deduplicate identical tables:\n{formatted}"
    );
    run_lean_blc_verify(&formatted, 5);
}

#[test]
fn size_rank_total_order_invariants_and_bb_ranks() {
    use limb_ait::{bb_range, SizeRank};

    let unk = SizeRank::Unknown;
    let ex0 = SizeRank::Exact(BigUint::ZERO);
    let ex_bb35 = SizeRank::Exact(BigUint::from(BB35_EXPECTED_BITS));
    let ex_max = SizeRank::Exact((BigUint::from(1u8) << (1 << 20)) - 1u8);
    let tower1 = SizeRank::from_exp_tower(1, 12_086_286_978_762, 0);
    let tower1_dl = tower1.add_dead_lam();
    let tower2 = SizeRank::from_exp_tower(2, 2059, 0);
    let tower33 = SizeRank::from_exp_tower(29, 262_144, 0);
    let hyper3 = SizeRank::from_hyper(3, 17, 0);
    let hyper3_dl = hyper3.add_dead_lam();
    let hyper4 = SizeRank::from_hyper(4, 4, 0);

    // Strict total order: Unknown < Exact < ExpTower < Hyper + dead_lams tie-break.
    assert!(unk < ex0);
    assert!(ex0 < ex_bb35);
    assert!(ex_bb35 < ex_max);
    assert!(ex_max < tower1);
    assert!(tower1 < tower1_dl);
    assert!(tower1_dl < tower2);
    assert!(tower2 < tower33);
    assert!(tower33 < hyper3);
    assert!(hyper3 < hyper3_dl);
    assert!(hyper3_dl < hyper4);

    // Formatting checks: never emits u64::MAX saturation string.
    assert_eq!(tower1.format_short(), ">2^12086286978762");
    assert_eq!(tower2.format_short(), ">2^(2^2059)");
    assert_eq!(tower33.format_short(), ">2^^33");
    assert_eq!(hyper3.format_short(), ">2^^^17");
    assert_eq!(hyper4.format_short(), ">2^^^^4");
    for r in [&tower1, &tower2, &tower33, &hyper3, &hyper4] {
        assert!(!r.format_short().contains("18446744073709551615"));
    }

    // Canonical normalization of boundary inputs.
    assert!(matches!(
        SizeRank::from_exp_tower(2, 18, 0),
        SizeRank::Exact(_)
    ));
    assert!(matches!(
        SizeRank::from_hyper(3, 4, 0),
        SizeRank::ExpTower {
            height: 65_532,
            top: 65_536,
            dead_lams: 0
        }
    ));
    assert_eq!(SizeRank::from_hyper(4, 3, 0), SizeRank::from_hyper(3, 4, 0));

    // Verify BbEntry carries synchronized bb_rank and cumulative_rank.
    let entries = bb_range(4, 30, CensusConfig::default());
    let e29 = entries.iter().find(|e| e.bits == 29).unwrap();
    let e30 = entries.iter().find(|e| e.bits == 30).unwrap();
    assert_eq!(e29.bb_rank, SizeRank::Exact(BigUint::from(223u64)));
    assert_eq!(e29.cumulative_rank, SizeRank::Exact(BigUint::from(223u64)));
    assert_eq!(e30.bb_rank, SizeRank::Exact(BigUint::from(160u64)));
    assert_eq!(e30.cumulative_rank, SizeRank::Exact(BigUint::from(223u64)));
}
