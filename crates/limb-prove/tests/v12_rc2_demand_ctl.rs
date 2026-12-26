use limb_codec::{blc, lid};
use limb_prove::ctl::{find_ctl_extended, find_ctl_extended_nodes};
use limb_prove::demand_norm::{prove_demand_norm, prove_demand_norm_nodes};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

const NEW_1B_BCTL_LIDS: &[u64] = &[
    255_923_793,
    282_124_089,
    423_185_553,
    423_802_809,
    503_200_593,
    553_122_513,
    569_751_849,
    578_856_249,
    635_703_585,
    697_515_633,
    751_891_353,
];

const NEW_BLC45_BCTL: &[&str] = &[
    "010001011010100001100000011001100111100111010",
    "010001100110100000010111000111001011101000110",
];

const NEW_BLC46_BCTL: &[&str] = &[
    "0100010101100110101010000001110000110011110110",
    "0100010110101000011000000111100101111010001110",
    "0100011001101000011000000101111001111000110110",
    "0100011010000110011000000001011111010011101110",
    "0100011010000110011000000111100101111010001110",
];

const BDEM_TARGETS: &[(&str, &str, bool)] = &[
    (
        "open46#10",
        "0100010110100110100000011100111001011100011010",
        false,
    ),
    (
        "open46#2",
        "0100010101101010100000011100111001011100011010",
        false,
    ),
    (
        "open46#7",
        "0100010110011010100000011100111001011100011010",
        false,
    ),
    (
        "open46#9",
        "0100010110100001101100001100000011001100111010",
        true,
    ),
];

const LID_710270649: u64 = 710_270_649;
const OMEGA_BLC: &str = "010001101000011010";
const C2_C2_BLC: &str = "0100000111001110100000011100111010";
const ID_BLC: &str = "0010";
const BLC45_DIV: &str = "010001101000011000010111000000111001111010110";

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

fn find_limb_verify() -> PathBuf {
    let local = repo_root()
        .join("target")
        .join("lean")
        .join("limb_verify.exe");
    if local.exists() {
        return local;
    }
    let fallback = PathBuf::from(
        r"C:\Users\bvidd\Documents\Claude\Source\WorldEnd\Limb\target\lean\limb_verify.exe",
    );
    assert!(
        fallback.exists(),
        "limb_verify.exe not found at {local:?} or {fallback:?}"
    );
    fallback
}

fn verify_bctl_with_limb_verify(lines: &[String]) {
    let exe = find_limb_verify();
    let payload = format!("{}\n", lines.join("\n"));
    let mut child = Command::new(&exe)
        .args(["blc", "-", &lines.len().to_string()])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn limb_verify.exe");
    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(payload.as_bytes())
        .expect("write BCTL certs");
    let out = child.wait_with_output().expect("wait limb_verify.exe");
    assert!(
        out.status.success(),
        "limb_verify.exe rejected BCTL batch!\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

fn verify_bdem_with_lean(lines: &[String]) {
    let root = repo_root();
    let lean_path = root.join("target").join("lean");
    assert!(
        lean_path.join("Theory").join("DemandNorm.olean").exists(),
        "DemandNorm.olean missing in {lean_path:?}"
    );
    let mut script = String::from("import Theory.DemandNorm\n#eval (do\n");
    for line in lines {
        script.push_str(&format!(
            "  unless Limb.Theory.DemandNorm.verifyBlcDemandLine (\"{line}\".splitOn \" \") do\n    throw (IO.userError \"REJECTED: {line}\")\n"
        ));
    }
    script.push_str("  IO.println \"BDEM_OK\"\n  : IO Unit)\n");

    let mut child = Command::new("lean")
        .current_dir(&root)
        .env("LEAN_PATH", &lean_path)
        .args(["-R", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn lean --stdin");
    child
        .stdin
        .as_mut()
        .expect("stdin")
        .write_all(script.as_bytes())
        .expect("write lean script");
    let out = child.wait_with_output().expect("wait lean --stdin");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("BDEM_OK"),
        "lean --stdin rejected BDem batch!\nstdout: {stdout}\nstderr: {stderr}"
    );
}

#[test]
fn bctl_extended_proves_all_18_targets_and_verifies_in_lean() {
    let mut lines_1b = Vec::new();
    for &id in NEW_1B_BCTL_LIDS {
        let mut tree = Vec::new();
        lid::decode(id, 0, &mut tree).expect("decode LID");
        let bits = blc::format_blc(&tree).expect("format BLC");
        let cert = find_ctl_extended(id).unwrap_or_else(|| panic!("extended CTL missed LID {id}"));
        lines_1b.push(cert.format_blc(&bits));
    }
    let mut lines_45 = Vec::new();
    for &bits in NEW_BLC45_BCTL {
        let tree = blc::parse_blc(bits).expect("parse BLC45");
        let cert = find_ctl_extended_nodes(&tree)
            .unwrap_or_else(|| panic!("extended CTL missed BLC45 {bits}"));
        lines_45.push(cert.format_blc(bits));
    }
    let mut lines_46 = Vec::new();
    for &bits in NEW_BLC46_BCTL {
        let tree = blc::parse_blc(bits).expect("parse BLC46");
        let cert = find_ctl_extended_nodes(&tree)
            .unwrap_or_else(|| panic!("extended CTL missed BLC46 {bits}"));
        lines_46.push(cert.format_blc(bits));
    }
    assert_eq!(lines_1b.len(), 11);
    assert_eq!(lines_45.len(), 2);
    assert_eq!(lines_46.len(), 5);
    verify_bctl_with_limb_verify(&lines_1b);
    verify_bctl_with_limb_verify(&lines_45);
    verify_bctl_with_limb_verify(&lines_46);
}

#[test]
fn bdem_proves_all_5_targets_and_verifies_in_lean() {
    let mut bdem_lines = Vec::new();
    for &(label, bits, deep) in BDEM_TARGETS {
        let tree = blc::parse_blc(bits).expect("parse BDem target");
        let cert = prove_demand_norm_nodes(&tree, deep)
            .unwrap_or_else(|| panic!("BDem missed {label} (deep={deep})"));
        let wire = cert.format_blc(bits);
        assert!(wire.len() <= 80, "BDem cert unexpectedly long: {wire}");
        bdem_lines.push(wire);
    }
    let mut tree710 = Vec::new();
    lid::decode(LID_710270649, 0, &mut tree710).expect("decode 710270649");
    let bits710 = blc::format_blc(&tree710).expect("format 710270649");
    let cert710 = prove_demand_norm(LID_710270649, true).expect("BDem missed LID 710270649");
    let wire710 = cert710.format_blc(&bits710);
    assert!(
        wire710.len() <= 80,
        "BDem cert unexpectedly long: {wire710}"
    );
    bdem_lines.push(wire710);

    assert_eq!(bdem_lines.len(), 5);
    verify_bdem_with_lean(&bdem_lines);
}

#[test]
fn negative_controls_for_bctl_and_bdem() {
    let omega = blc::parse_blc(OMEGA_BLC).unwrap();
    let c2_c2 = blc::parse_blc(C2_C2_BLC).unwrap();
    let id = blc::parse_blc(ID_BLC).unwrap();
    let div45 = blc::parse_blc(BLC45_DIV).unwrap();

    // BCTL must accept Omega and reject normal terms (I, c2 c2).
    assert!(
        find_ctl_extended_nodes(&omega).is_some(),
        "Omega must diverge in CTL"
    );
    assert!(
        find_ctl_extended_nodes(&id).is_none(),
        "I must not be proved divergent"
    );
    assert!(
        find_ctl_extended_nodes(&c2_c2).is_none(),
        "c2 c2 must not be proved divergent"
    );

    // BDem must reject Omega & BLC45 diverger and accept normal terms (I, c2 c2).
    assert!(
        prove_demand_norm_nodes(&omega, false).is_none(),
        "Omega must not normalize"
    );
    assert!(
        prove_demand_norm_nodes(&div45, false).is_none(),
        "BLC45 div must not normalize"
    );
    let id_cert = prove_demand_norm_nodes(&id, false).expect("I must normalize");
    let c2_cert = prove_demand_norm_nodes(&c2_c2, false).expect("c2 c2 must normalize");
    verify_bdem_with_lean(&[id_cert.format_blc(ID_BLC), c2_cert.format_blc(C2_C2_BLC)]);
}

#[test]
fn extended_ctl_closes_two_more_frontier_terms() {
    // Both are in the v1.2.2 open catalogue. Exercise both entry points.
    let bits45 = "010001011010100000010111010000111001100011110";
    let bits46 = "0100011010000100010110100011000000111100111010";
    let mut tree = Vec::new();
    lid::decode(385_353_321, 0, &mut tree).unwrap();
    assert_eq!(blc::format_blc(&tree).unwrap(), bits45);
    let a = find_ctl_extended(385_353_321).expect("BLC45 root, intermediate depth");
    let b = find_ctl_extended_nodes(&blc::parse_blc(bits46).unwrap())
        .expect("BLC46 pre-reduction without forwarding");
    assert!(a.pre.is_empty() && a.forward && a.depth == 5);
    assert!(b.pre == ["r10"] && !b.forward && b.depth == 3);
    assert!(a.full && b.full);
}
