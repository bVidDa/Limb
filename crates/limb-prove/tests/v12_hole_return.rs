use limb_codec::blc::{format_blc, parse_blc};
use limb_codec::{decode, Node};
use limb_prove::hole_return::{
    find_hole_return_blc, find_hole_return_blc_deep, find_hole_return_nodes,
    find_hole_return_nodes_deep,
};

fn decode_lid(lid: u64) -> Vec<Node> {
    let mut tree = Vec::new();
    decode(lid, 0, &mut tree).expect("valid closed LID");
    tree
}

const BLC44_ROW09: &str = "01000110100001011000011100000011110011011010";
const BLC44_ROW13: &str = "01000110100001100110000111000000111100110110";

const BLC45_TARGETS: &[(&str, &str)] = &[
    ("Row07", "010001010110101010000001100111000011100110110"),
    ("Row10", "010001011001101010000001100111000011100110110"),
    (
        "Row34_400090833",
        "010001100110100001100000011110000111100110110",
    ),
    ("Row41", "010001101000010110000001111000011110011011010"),
    ("Row50", "010001101000011000010111000000111001111010110"),
];

const ONE_B_FAST_TARGETS: &[u64] = &[
    288_701_577,
    400_090_833,
    531_957_897,
    532_165_257,
    555_085_017,
    591_172_449,
    591_173_073,
    832_626_897,
];

#[test]
fn blc45_fast_targets() {
    for &(name, bits) in BLC45_TARGETS {
        let cert = find_hole_return_blc(bits)
            .unwrap_or_else(|| panic!("fast HoleReturn missed BLC45 {name}"));
        let wire = cert.format_blc(bits);
        assert!(
            wire.starts_with("BHR "),
            "bad wire prefix for {name}: {wire}"
        );
        assert!(cert.period >= 1);
        assert!(cert.pat_nodes >= 1);
        println!("BLC45 {name}: {wire}");
    }
}

#[test]
fn one_billion_fast_targets() {
    for &lid in ONE_B_FAST_TARGETS {
        let tree = decode_lid(lid);
        let bits = format_blc(&tree).expect("valid closed BLC");
        let cert = find_hole_return_nodes(&tree)
            .unwrap_or_else(|| panic!("fast HoleReturn missed LID {lid}"));
        let wire = cert.format_blc(&bits);
        assert!(wire.starts_with("BHR "), "bad wire prefix for LID {lid}");
        assert!(cert.period >= 1);
        println!("1B {lid}: {wire}");
    }
}

#[test]
fn blc44_deep_row09_and_row13() {
    let cert9 = find_hole_return_blc_deep(BLC44_ROW09).expect("deep HoleReturn missed BLC44 Row09");
    assert!(cert9.period >= 1);
    println!(
        "BLC44 Row09: pre={} period={} pat_nodes={}",
        cert9.format_pre(),
        cert9.period,
        cert9.pat_nodes
    );

    let cert13 =
        find_hole_return_blc_deep(BLC44_ROW13).expect("deep HoleReturn missed BLC44 Row13");
    assert!(cert13.period >= 1);
    println!(
        "BLC44 Row13: pre={} period={} pat_nodes={}",
        cert13.format_pre(),
        cert13.period,
        cert13.pat_nodes
    );

    // Confirm 1B LID 213555321 decodes to the exact same BLC44 Row13 term.
    let tree_213 = decode_lid(213_555_321);
    assert_eq!(format_blc(&tree_213).as_deref(), Some(BLC44_ROW13));
    let cert_213 =
        find_hole_return_nodes_deep(&tree_213).expect("deep HoleReturn missed LID 213555321");
    assert_eq!(cert_213.period, cert13.period);
    assert_eq!(cert_213.pre, cert13.pre);
}

#[test]
fn negative_controls() {
    let controls: &[(&str, &str)] = &[
        ("I", "0010"),
        ("c2 c2", "0100000111001110100000011100111010"),
        ("false false false", "0101000010000010000010"),
        ("F_I F_I F_I", "0101000001101100000011011000000110110"),
    ];
    for &(name, bits) in controls {
        let tree = parse_blc(bits).unwrap_or_else(|| panic!("bad BLC for {name}"));
        assert!(
            find_hole_return_nodes(&tree).is_none(),
            "fast HoleReturn falsely accepted {name}"
        );
        assert!(
            find_hole_return_nodes_deep(&tree).is_none(),
            "deep HoleReturn falsely accepted {name}"
        );
    }

    let tree_421 = decode_lid(421_127_865);
    assert!(
        find_hole_return_nodes(&tree_421).is_none(),
        "fast HoleReturn falsely accepted 421127865"
    );
}
