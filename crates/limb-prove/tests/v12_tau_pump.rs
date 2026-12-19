use limb_codec::{decode, format_blc, parse_blc};
use limb_prove::isolated_pump::{
    prove_isolated_pump_blc, prove_isolated_pump_deep, prove_isolated_pump_fast,
    verify_isolated_pump_nodes, IsoPumpCert, DEEP_MAX_NODES,
};
use limb_prove::tau_marks::{
    prove_tau_marks_blc, prove_tau_marks_nodes, verify_comp_loop, CompDir,
};

const ROW5_BITS: &str = "01000101101010000110011000000001111100110110";
const LID_789383673_BITS: &str = "01000110100001100110000110000000011111100110110";
const LID_956651505_BITS: &str = "0100010110100010000110011000000001111100110110";
const ROW12_BITS: &str = "01000110100001100110000111000000111001111010";

const BLC45_ROW50_BITS: &str = "010001101000011000010111000000111001111010110";
const BLC45_LINE50_BITS: &str = "010001101000011000010110001110010111010000010";
const LID_579602745_BITS: &str = "01000110100001100000000101111010011101110";

#[test]
fn isolated_pump_closes_row5_and_target_lids() {
    let cases = [
        (
            239_162_577u64,
            ROW5_BITS,
            79_458usize,
            35_698usize,
            2_087usize,
        ),
        (789_383_673u64, LID_789383673_BITS, 57_276, 8_384, 550),
        (956_651_505u64, LID_956651505_BITS, 79_490, 35_698, 2_087),
    ];

    for (lid, bits, exp_start, exp_period, exp_growth) in cases {
        let mut decoded = Vec::new();
        assert!(
            decode(lid, 0, &mut decoded).is_some(),
            "decode failed for LID {lid}"
        );
        assert_eq!(
            format_blc(&decoded).unwrap(),
            bits,
            "BLC mismatch for LID {lid}"
        );

        let (cert, wire) = prove_isolated_pump_blc(bits, true)
            .unwrap_or_else(|| panic!("deep isolated_pump failed on LID {lid}"));
        assert_eq!(cert.start, exp_start, "start mismatch for LID {lid}");
        assert_eq!(cert.period, exp_period, "period mismatch for LID {lid}");
        assert_eq!(cert.growth, exp_growth, "growth mismatch for LID {lid}");
        assert_eq!(
            wire,
            format!("BIP {bits} {exp_start} {exp_period} {exp_growth}")
        );
        assert!(verify_isolated_pump_nodes(
            &decoded,
            &cert,
            DEEP_MAX_NODES * 2
        ));

        // Tampered witnesses must be rejected by the independent stack-drop verifier.
        let bad_growth = IsoPumpCert {
            growth: cert.growth + 1,
            ..cert
        };
        assert!(!verify_isolated_pump_nodes(
            &decoded,
            &bad_growth,
            DEEP_MAX_NODES * 2
        ));
        let bad_period = IsoPumpCert { period: 0, ..cert };
        assert!(!verify_isolated_pump_nodes(
            &decoded,
            &bad_period,
            DEEP_MAX_NODES * 2
        ));
    }

    // Fast tier (5k steps) must cleanly give up on Row 5, while closing Omega (LID 441) immediately.
    let row5_nodes = parse_blc(ROW5_BITS).unwrap();
    assert!(prove_isolated_pump_fast(&row5_nodes).is_none());
    let mut omega = Vec::new();
    assert!(decode(441, 0, &mut omega).is_some());
    let omega_cert =
        prove_isolated_pump_fast(&omega).expect("fast tier must close Omega (LID 441)");
    assert_eq!(
        omega_cert,
        IsoPumpCert {
            start: 0,
            period: 1,
            growth: 0
        }
    );
}

#[test]
fn tau_marks_closes_row12() {
    let mut decoded = Vec::new();
    assert!(decode(262_326_393, 0, &mut decoded).is_some());
    assert_eq!(format_blc(&decoded).unwrap(), ROW12_BITS);

    let (cert, wire) = prove_tau_marks_blc(ROW12_BITS).expect("tau_marks must close BLC 44 Row 12");
    assert_eq!(cert.pre, vec!["r".to_string()]);
    assert_eq!(cert.site, "r");
    assert_eq!(cert.dir, CompDir::Rev);
    assert!(cert.law.is_empty());
    assert_eq!(cert.depth, 8);
    assert_eq!(cert.start, 53);
    assert_eq!(cert.path.len(), 71);
    assert!(verify_comp_loop(true, cert.depth, cert.start, &cert.path));

    let expected_prefix = format!("BTM C {ROW12_BITS} r r rev - 8 53 ");
    assert!(
        wire.starts_with(&expected_prefix),
        "unexpected BTM wire format: {wire}"
    );

    // Corrupted paths must be rejected by independent replay.
    assert!(!verify_comp_loop(true, cert.depth, cert.start, &[0, 0]));
    assert!(!verify_comp_loop(
        true,
        cert.depth,
        cert.path.len(),
        &cert.path
    ));
    assert_eq!(prove_tau_marks_nodes(&decoded), Some(cert));
}

#[test]
fn negative_controls_return_none() {
    let blc_negatives = [
        ("I", "0010"),
        ("K Omega", "01000010010001101000011010"),
        ("c2 c2", "0100000111001110100000011100111010"),
        ("BLC 45 Row 50", BLC45_ROW50_BITS),
        ("BLC 45 Line 50", BLC45_LINE50_BITS),
        ("LID 579602745", LID_579602745_BITS),
    ];

    for (label, bits) in blc_negatives {
        let nodes = parse_blc(bits).unwrap_or_else(|| panic!("parse failed on {label}"));
        assert!(
            prove_isolated_pump_deep(&nodes).is_none(),
            "isolated_pump false hit on {label}"
        );
        assert!(
            prove_tau_marks_nodes(&nodes).is_none(),
            "tau_marks false hit on {label}"
        );
    }

    for lid in [0u64, 1, 2, 21_185, 579_602_745] {
        let mut nodes = Vec::new();
        assert!(decode(lid, 0, &mut nodes).is_some());
        assert!(
            prove_isolated_pump_deep(&nodes).is_none(),
            "isolated_pump false hit on LID {lid}"
        );
        assert!(
            prove_tau_marks_nodes(&nodes).is_none(),
            "tau_marks false hit on LID {lid}"
        );
    }
}
