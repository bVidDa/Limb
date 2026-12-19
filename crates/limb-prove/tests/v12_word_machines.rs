//! Integration tests for `limb_prove::word_machines` (`BWM`: RB, FC, TL, RS, UP, DC).

use limb_codec::{blc, lid};
use limb_prove::word_machines::{
    find_word_machine_blc, find_word_machine_lid, find_word_machine_nodes, WordMachineCert,
};

/// All 7 BLC 44 WordMachines targets (Rows 1, 2, 3, 6, 7, 8, 10) covering all 6 modes.
const BLC44_TARGETS: &[(&str, &str, &str)] = &[
    (
        "Row 1",
        "RB",
        "00010001101000010110000101110001100111010110",
    ),
    (
        "Row 2",
        "UP",
        "01000101101010000001011000011100111000110110",
    ),
    (
        "Row 3",
        "FC",
        "01000101101010000110000001111001100111000110",
    ),
    (
        "Row 6",
        "TL",
        "01000110011010000101100000000111110011101010",
    ),
    (
        "Row 7",
        "DC",
        "01000110011010000110000001111001100110001110",
    ),
    (
        "Row 8",
        "FC",
        "01000110011010000110000001111001100111000110",
    ),
    (
        "Row 10",
        "RS",
        "01000110100001011000011100000011110011101010",
    ),
];

#[test]
fn proves_all_seven_blc44_targets_across_all_six_modes() {
    let mut lines = Vec::new();
    for &(label, expected_mode, bits) in BLC44_TARGETS {
        let cert = find_word_machine_blc(bits)
            .unwrap_or_else(|| panic!("{label} ({expected_mode}) failed to prove"));
        assert_eq!(
            cert.mode(),
            expected_mode,
            "{label} mode mismatch: {cert:?}"
        );
        let line = cert.format_blc(bits);
        assert!(line.starts_with(&format!("BWM {expected_mode} {bits} ")));
        lines.push(line);
    }

    // Spot-check exact canonical parameters on each mode.
    assert_eq!(
        find_word_machine_blc(BLC44_TARGETS[0].2),
        Some(WordMachineCert::RB {
            nl: 1,
            cut: 1,
            outer: 1,
            rigid: 0,
            inner: 1,
            pop: 1
        })
    );
    assert_eq!(
        find_word_machine_blc(BLC44_TARGETS[2].2),
        Some(WordMachineCert::FC {
            is_left: true,
            cut: 1,
            outer: 1,
            inner: 2
        })
    );
    assert_eq!(
        find_word_machine_blc(BLC44_TARGETS[3].2),
        Some(WordMachineCert::TL {
            cut: 1,
            outer: 1,
            inner: 3
        })
    );
    assert_eq!(
        find_word_machine_blc(BLC44_TARGETS[4].2),
        Some(WordMachineCert::DC {
            cut: 1,
            outer: 1,
            inner: 2,
            pref_n: 65,
            start_i: 6,
            end_j: 22
        })
    );
    assert_eq!(
        find_word_machine_blc(BLC44_TARGETS[5].2),
        Some(WordMachineCert::FC {
            is_left: false,
            cut: 1,
            outer: 1,
            inner: 2
        })
    );
    assert_eq!(
        find_word_machine_blc(BLC44_TARGETS[6].2),
        Some(WordMachineCert::RS {
            cut: 1,
            site: "-".into(),
            outer: 1,
            inner: 1
        })
    );

    // UP certificate must emit non-empty seed, block, and facts matching Lean parser.
    let Some(WordMachineCert::UP {
        cut,
        outer,
        inner,
        seed,
        block,
        facts,
    }) = find_word_machine_blc(BLC44_TARGETS[1].2)
    else {
        panic!("expected UP cert on Row 2");
    };
    assert_eq!((cut, outer, inner), (1, 2, 1));
    assert!(!seed.is_empty() && !block.is_empty() && !facts.is_empty());
    assert_eq!(lines.len(), 7);
    for l in &lines {
        println!("CERT: {l}");
    }
}

#[test]
fn proves_three_new_1b_lid_targets() {
    // LID 274586193 (DC = Row 7), 358566945 (FC L = Row 3), 358566993 (FC R = Row 8).
    let expected: &[(u64, &str)] = &[
        (274_586_193, "DC"),
        (358_566_945, "FC"),
        (358_566_993, "FC"),
    ];
    for &(id, mode) in expected {
        let cert = find_word_machine_lid(id)
            .unwrap_or_else(|| panic!("LID {id} ({mode}) failed to prove"));
        assert_eq!(cert.mode(), mode);
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).expect("valid LID");
        let bits = blc::format_blc(&nodes).expect("valid BLC");
        assert!(cert
            .format_blc(&bits)
            .starts_with(&format!("BWM {mode} {bits} ")));
    }
}

#[test]
fn rejects_normalizers_and_negative_controls() {
    // I = λ.0
    assert_eq!(find_word_machine_blc("0010"), None);
    // c2 c2 = (λ.λ.1 (1 0)) (λ.λ.1 (1 0))
    assert_eq!(
        find_word_machine_blc("010000011001101000000110011010"),
        None
    );
    // F F F with F = I (normalizing triple application): (I I) I
    assert_eq!(find_word_machine_blc("0101001000100010"), None);
    // LID 421127865 (known normalizer / negative control)
    assert_eq!(find_word_machine_lid(421_127_865), None);
    // Also verify nodes API rejects small normalizers
    for id in 0..32u64 {
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).expect("valid LID");
        assert_eq!(
            find_word_machine_nodes(&nodes),
            None,
            "unexpected cert on LID {id}"
        );
    }
}
