//! Wave 3 integration tests for `exponent_stack` (`BExp`) and `endo_classes` (`BEndo`).

use limb_codec::{blc, lid, Node};
use limb_prove::endo_classes::{
    prove_endo_blc, prove_endo_fast_nodes, prove_endo_nodes, prove_endo_with_config, EndoConfig,
    EndoPolicy,
};
use limb_prove::exponent_stack::{prove_exponent_stack_blc, prove_exponent_stack_nodes, MAX_CUT};

const ROW11_BLC: &str = "01000110100001100110000001100001011110101110";
const ROW11_LID: u64 = 421_127_865;

const LEGACY_IC_LIDS: &[u64] = &[
    280_291_785,
    469_159_161,
    479_058_081,
    501_437_337,
    501_468_441,
    623_394_177,
    623_394_225,
    673_561_113,
    673_561_305,
    868_623_945,
];

const NEW_1B_SINK_LIDS: &[u64] = &[501_126_297, 761_504_661, 811_377_105, 848_644_569];

const NEW_45B_HIT: &str = "010001101000010110000000011001111001111011010";
const NEW_46B_SINK_HIT: &str = "0100010101011010101010000001110000111100111010";
const EARLY_45B_HIT: &str = "010001011010100000000111100101111001111011010";

const DIVERGENT_44B: &[(&str, &str)] = &[
    (
        "r1_rigid_branch",
        "00010001101000010110000101110001100111010110",
    ),
    (
        "r2_unary_pump",
        "01000101101010000001011000011100111000110110",
    ),
    (
        "r3_forcing_L",
        "01000101101010000110000001111001100111000110",
    ),
    (
        "r4_passing_div",
        "01000101101010000110000110000001111100111010",
    ),
    (
        "r5_deep_pump",
        "01000101101010000110011000000001111100110110",
    ),
    (
        "r6_three_layers",
        "01000110011010000101100000000111110011101010",
    ),
    (
        "r7_erase_cycle",
        "01000110011010000110000001111001100110001110",
    ),
    (
        "r8_forcing_R",
        "01000110011010000110000001111001100111000110",
    ),
    (
        "r9_turn_periodL",
        "01000110100001011000011100000011110011011010",
    ),
    (
        "r10_restart",
        "01000110100001011000011100000011110011101010",
    ),
    (
        "r12_box_cycle",
        "01000110100001100110000111000000111001111010",
    ),
    (
        "r13_turn_periodR",
        "01000110100001100110000111000000111100110110",
    ),
];

fn decode_lid(id: u64) -> Vec<Node> {
    let mut nodes = Vec::new();
    lid::decode(id, 0, &mut nodes).expect("decode LID");
    nodes
}

#[test]
fn row11_exponent_stack() {
    let p = prove_exponent_stack_blc(ROW11_BLC).expect("Row 11 must prove via ExponentStack");
    assert_eq!(p.cut, 7);
    assert_eq!(p.to_wire(), format!("BExp {ROW11_BLC} 7"));
    let nodes = decode_lid(ROW11_LID);
    assert_eq!(blc::format_blc(&nodes).as_deref(), Some(ROW11_BLC));
    assert_eq!(prove_exponent_stack_nodes(&nodes), Some(p));
    assert_eq!(MAX_CUT, 40);
}

#[test]
fn legacy_v110_ic_lids_fast_tier() {
    for &id in LEGACY_IC_LIDS {
        let nodes = decode_lid(id);
        let p = prove_endo_fast_nodes(&nodes)
            .unwrap_or_else(|| panic!("legacy IC LID {id} failed fast tier"));
        assert!(p.cert.wire.starts_with("BEndo "));
        assert!(p.cert.pruned_vals > 0 && p.cert.pruned_steps > 0);
    }
}

#[test]
fn new_1b_sink_collapse_lids() {
    for &id in NEW_1B_SINK_LIDS {
        let nodes = decode_lid(id);
        let p = prove_endo_nodes(&nodes)
            .unwrap_or_else(|| panic!("new 1B Sink-Collapse LID {id} failed"));
        assert!(p.cert.wire.starts_with("BEndo "));
        assert!(p.sink_collapses > 0, "LID {id} expected sink_collapses > 0");
    }
}

#[test]
fn new_45b_and_46b_hits() {
    let p45 = prove_endo_blc(NEW_45B_HIT).expect("new 45b hit must prove");
    assert!(p45.cert.wire.starts_with(&format!("BEndo {NEW_45B_HIT} ")));
    assert_eq!(p45.policy, EndoPolicy::Early);

    let p46 = prove_endo_blc(NEW_46B_SINK_HIT).expect("new 46b Sink-Collapse hit must prove");
    assert!(p46
        .cert
        .wire
        .starts_with(&format!("BEndo {NEW_46B_SINK_HIT} ")));
    assert!(p46.sink_collapses > 0);
}

#[test]
fn early_policy_emits_valid_cert() {
    let bits = "0000010111011010"; // λs x. (s s) x
    let nodes = blc::parse_blc(bits).expect("parse early test term");
    let cfg = EndoConfig {
        name: "early_only",
        policy: EndoPolicy::Early,
        sink_collapse: false,
        endo_mode: false,
        limit: 3_000,
        max_pending: 512,
        probe_budget: 0,
    };
    let p = prove_endo_with_config(&nodes, cfg).expect("early test term must prove");
    assert!(p.cert.wire.starts_with(&format!("BEndo {bits} ")));
    assert!(
        p.cert.wire.contains(" e "),
        "expected wEarly witness in cert"
    );

    let p45 = prove_endo_blc(EARLY_45B_HIT).expect("45b early term must prove");
    assert_eq!(p45.policy, EndoPolicy::Early);
    assert!(p45.cert.wire.contains(" e "));
}

#[test]
fn divergent_canaries_rejected() {
    // Omega, H H (test_clean_sink), G G (F∘B self-app), (λy. y (λz. y z))^2
    let extra_canaries = [
        ("Omega", "010001101000011010"),
        (
            "H_H",
            "0100000111001110000111100001111001110100000011100111000011110000111100111010",
        ),
        (
            "G_G",
            "0100010001100110000111000000111100111010010000000111100111010100001000110011000011100000011110011101001000000011110011101010",
        ),
        ("S_comp_E_self", "01000110000111010000110000111010"),
    ];
    for (name, bits) in extra_canaries.iter().chain(DIVERGENT_44B.iter()) {
        assert!(
            prove_exponent_stack_blc(bits).is_none(),
            "ExponentStack false positive on {name}"
        );
        assert!(
            prove_endo_blc(bits).is_none(),
            "EndoClasses false positive on {name}"
        );
    }
}

#[test]
#[ignore]
fn dump_certs_for_lean_roundtrip() {
    let p_exp = prove_exponent_stack_blc(ROW11_BLC).unwrap();
    println!("EXP:{}", p_exp.to_wire());
    let p_ic = prove_endo_fast_nodes(&decode_lid(LEGACY_IC_LIDS[0])).unwrap();
    println!("LEGACY_IC:{}", p_ic.cert.wire);
    let p_sink = prove_endo_nodes(&decode_lid(NEW_1B_SINK_LIDS[0])).unwrap();
    println!("SINK_1B:{}", p_sink.cert.wire);
    let p_early = prove_endo_blc(EARLY_45B_HIT).unwrap();
    println!("EARLY_45B:{}", p_early.cert.wire);
}
