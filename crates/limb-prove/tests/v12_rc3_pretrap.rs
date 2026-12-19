//! Integration tests & live Lean 4.37.0 roundtrip for `limb_prove::pretrap` (`BPT`).

use limb_codec::{blc, lid};
use limb_prove::pretrap::{find_pretrap_blc, find_pretrap_lid, verify_pretrap_nodes};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

/// All 8 newly closed RC3 survivors (`523137321`, `o45#8/15/16`, `o46#11/28/32/57`)
/// plus `H_nf H_nf` and `(A A) @ (A A)` (`T_AA`).
const RC3_HITS: &[(&str, bool, &str)] = &[
    (
        "LID_523137321",
        false,
        "01000110100001100001110000001111100111001111010",
    ),
    (
        "o45#8",
        false,
        "010001100110100000000111100101111010011110110",
    ),
    (
        "o45#15",
        false,
        "010001101000011000000101111001100010011110110",
    ),
    (
        "o45#16",
        false,
        "010001101000011000000101111010010111101100010",
    ),
    (
        "o46#11",
        true,
        "0100010110101000000111001011010000101100010110",
    ),
    (
        "o46#28",
        false,
        "0100011010000001011100000011001111101100111010",
    ),
    (
        "o46#32",
        false,
        "0100011010000001100111001110000001110011111010",
    ),
    (
        "o46#57",
        false,
        "0100011010000110011000000001100101111101101110",
    ),
];

const BENCHMARKS: &[(&str, bool, &str)] = &[
    (
        "H_nf_H_nf",
        false,
        "0100000111001110000111100001111001110100000011100111000011110000111100111010",
    ),
    (
        "T_AA",
        true,
        "0100010000000111100111100001111100111100111010010000000111100111100001111100111100111010100001000000011110011110000111110011110011101001000000011110011110000111110011110011101010",
    ),
];

/// 30 normalizing negative controls (λI + erasing); every entry MUST return `None`.
const NEG_CONTROLS: &[(&str, &str)] = &[
    ("I", "0010"),
    ("I_I", "0100100010"),
    ("c2", "0000011100111010"),
    ("c3", "000001110011100111010"),
    ("c2_c2", "0100000111001110100000011100111010"),
    ("c2_c3", "010000011100111010000001110011100111010"),
    ("c3_c2", "010000011100111001110100000011100111010"),
    ("Delta_I", "01000110100010"),
    ("false_3", "0101000010000010000010"),
    ("F_I_3", "0101000001101100000011011000000110110"),
    ("LID_421127865", "01000110100001100110000001100001011110101110"),
    ("F_J", "01000110011000011100000011110011101000000100011001100001110000001111001110100111010"),
    ("H_H_J", "01000100011001100001110000001111001110100100000001111001110101001000100011001100001110000001111001110100100000001111001110101000000100011001100001110000001111001110100111010"),
    ("A_G_A", "0100000001111001111000011111001111001110100100010001100110000111000000111100111010010000000111100111010100000000111100111100001111100111100111010"),
    ("K_I_Omega", "010100001100010010001101000011010"),
    ("NEW_45B_HIT", "010001101000010110000000011001111001111011010"),
    ("NEW_46B_SINK", "0100010101011010101010000001110000111100111010"),
    ("EARLY_45B_HIT", "010001011010100000000111100101111001111011010"),
    ("IC_280291785", "0100010110101000000111001110000101111011010"),
    ("IC_469159161", "0100010110101000000000011100111110011111001111101110"),
    ("IC_479058081", "0100010101101010100000000111100111100110011101110"),
    ("IC_501437337", "010001011010100000000111100110011110011110011101110"),
    ("IC_501468441", "0100010110101000000001100110011110011110011101110"),
    ("IC_623394177", "0100010110101000010110000001110011101010"),
    ("IC_623394225", "0100011001101000010110000001110011101010"),
    ("N45_1", "000100011100101010110101010100000011100111010"),
    ("N45_2", "000100011100101011001101010100000011100111010"),
    ("N45_3", "010001010110100001110011010100000011100111010"),
    ("N46_1", "0001000111001010110101010000001110011100111010"),
    ("N46_6", "0100000111011000010110000110000001110011101010"),
];

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn proves_all_eight_rc3_hits_benchmarks_and_lid() {
    let t0 = Instant::now();
    for &(label, deep, bits) in RC3_HITS.iter().chain(BENCHMARKS.iter()) {
        let ts = Instant::now();
        let cert = find_pretrap_blc(bits, deep)
            .unwrap_or_else(|| panic!("{label} (deep={deep}) failed to synthesize PreTrap"));
        let nodes = blc::parse_blc(bits).expect("valid BLC");
        assert!(verify_pretrap_nodes(&nodes, &cert), "{label} failed verify");
        let wire = cert.format_blc(bits);
        assert!(wire.starts_with(&format!("BPT {bits} 0 - ")));
        println!(
            "PROVED {label:14} (m={}, edges={:?}, {} ms): {wire}",
            cert.m,
            cert.edges,
            ts.elapsed().as_millis()
        );
    }
    println!("All 10 targets proved in {} ms", t0.elapsed().as_millis());

    // Verify LID 523137321 decodes to the exact bitstring and produces the same cert.
    let mut nodes = Vec::new();
    lid::decode(523_137_321, 0, &mut nodes).expect("valid LID 523137321");
    assert_eq!(blc::format_blc(&nodes).as_deref(), Some(RC3_HITS[0].2));
    let lid_cert = find_pretrap_lid(523_137_321, false).expect("LID 523137321 missed");
    assert_eq!(Some(lid_cert), find_pretrap_blc(RC3_HITS[0].2, false));
}

#[test]
fn rejects_all_thirty_normalizing_negative_controls() {
    assert_eq!(NEG_CONTROLS.len(), 30);
    let t0 = Instant::now();
    for &(name, bits) in NEG_CONTROLS {
        let res = find_pretrap_blc(bits, true);
        assert!(
            res.is_none(),
            "FALSE POSITIVE on normalizing control {name}: {res:?}"
        );
    }
    println!(
        "30/30 negative controls rejected (deep=true) in {} ms",
        t0.elapsed().as_millis()
    );
}

#[test]
fn lean_stdin_roundtrip_all_eight_rc3_bpt_lines() {
    let olean_dir = workspace_root().join("target").join("lean");
    assert!(
        olean_dir.join("Theory").join("PreTrap.olean").exists(),
        "missing compiled Theory/PreTrap.olean in {}",
        olean_dir.display()
    );

    let mut script = String::from("import Theory.PreTrap\n");
    for &(label, deep, bits) in RC3_HITS.iter().chain(BENCHMARKS.iter()) {
        let cert = find_pretrap_blc(bits, deep)
            .unwrap_or_else(|| panic!("{label} failed before Lean roundtrip"));
        let line = cert.format_blc(bits);
        script.push_str(&format!(
            "#guard Limb.Theory.PreTrap.verifyBlcPreTrapLine (\"{line}\".splitOn \" \") == true\n"
        ));
    }

    let mut child = Command::new("lean")
        .current_dir(workspace_root())
        .env("LEAN_PATH", &olean_dir)
        .arg("--stdin")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn lean --stdin");
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(script.as_bytes())
            .expect("write lean stdin");
    }
    let out = child.wait_with_output().expect("wait lean");
    assert!(
        out.status.success(),
        "Lean roundtrip failed!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    println!(
        "Lean --stdin roundtrip verified {}/{} Rust-emitted BPT lines (8 RC3 + 2 benchmarks)!",
        RC3_HITS.len() + BENCHMARKS.len(),
        RC3_HITS.len() + BENCHMARKS.len()
    );
}
