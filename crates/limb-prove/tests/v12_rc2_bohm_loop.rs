//! Integration tests & live Lean 4.37.0 roundtrip for `limb_prove::bohm_loop` (`BBL`).

use limb_codec::{blc, lid};
use limb_prove::bohm_loop::{find_bohm_loop_blc, find_bohm_loop_lid};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

const POSITIVE_TARGETS: &[(&str, &str, &str)] = &[
    (
        "LID_347369505",
        "IF",
        "01000101101010000110000001111001111001111000110",
    ),
    (
        "LID_347369553",
        "IF",
        "01000110011010000110000001111001111001111000110",
    ),
    (
        "BLC45_R1",
        "RB1B",
        "000100011010000110000101011100011001110101110",
    ),
    (
        "WM_Row1_RB",
        "RB1A",
        "00010001101000010110000101110001100111010110",
    ),
    (
        "W_22",
        "PL",
        "00000100000001111001111000011111001111001110100100010000000111100111100001111100111100111010010000010001000000011110011110000111110011110011101001000100000001111001111000011111001111001110100100000111111111100111010101001110101001000000011110011101010",
    ),
    (
        "A_L_AA_B",
        "PL",
        "00010000000111100111100001111100111100111010010001000000011110011110000111110011110011101001000001000100000001111001111000011111001111001110100100000001111001111000011111001111001110101001110101001000000011110011101010",
    ),
    (
        "A_L_AA_BB",
        "PL",
        "00010000000111100111100001111100111100111010010001000000011110011110000111110011110011101001000001000100000001111001111000011111001111001110100100000001111001111000011111001111001110101001110101001000000011110011101001000000011110011101010",
    ),
];

/// All 40 normalizing negative controls (`neg_controls.tsv`); every entry MUST return `None`.
const NEG_CONTROLS: &[(&str, &str)] = &[
    ("I", "0010"),
    ("c2_c2", "0100000111001110100000011100111010"),
    ("false_3", "0101000010000010000010"),
    ("F_I_3", "0101000001101100000011011000000110110"),
    ("LID_421127865", "01000110100001100110000001100001011110101110"),
    ("F_J", "01000110011000011100000011110011101000000100011001100001110000001111001110100111010"),
    ("H_H_J", "01000100011001100001110000001111001110100100000001111001110101001000100011001100001110000001111001110100100000001111001110101000000100011001100001110000001111001110100111010"),
    ("P_ALmB", "000001000000011110011110000111110011110011101001000000011110011110000111110011110011101001000001000100000001111001111000011111001111001110100100000111111110011101010011101001000000011110011101010"),
    ("A_G_A", "0100000001111001111000011111001111001110100100010001100110000111000000111100111010010000000111100111010100000000111100111100001111100111100111010"),
    ("R2_ALLALAB_BB", "0001000000011110011110000111110011110011101001000100000001111001111000011111001111001110100100000100010000000111100111100001111100111100111010010000010001000000011110011110000111110011110011101001000100000001111001111000011111001111001110100100000100000001111001111000011111001111001110100111010100100000001111001110101001110101001110101001000000011110011101001000000011110011101010"),
    ("HA_ALAB", "00010000000111100111100001111100111100111010010001000000011110011110000111110011110011101001000001000000011110011110000111110011110011101001110101001000000011110011101010"),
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
    ("IC_673561113", "01000101011010101000011001100000011100111010"),
    ("IC_673561305", "01000110010110101000011001100000011100111010"),
    ("IC_868623945", "01000101101010000001110000101111001111011010"),
    ("SINK_501126297", "01000101101010000000011110011110011110011110011101110"),
    ("SINK_761504661", "010001101001000110011010000001100001011110101110"),
    ("SINK_811377105", "010001010110101010000001110000110011110011110110"),
    ("SINK_848644569", "01000110100001100110011000000111001111000011101110"),
    ("N45_1", "000100011100101010110101010100000011100111010"),
    ("N45_2", "000100011100101011001101010100000011100111010"),
    ("N45_3", "010001010110100001110011010100000011100111010"),
    ("N45_4", "010001011001100001110011010100000011100111010"),
    ("N45_5", "010001011010000011000010110000001110011101010"),
    ("N45_6", "010001011010100000000110011110011110011110110"),
    ("N46_1", "0001000111001010110101010000001110011100111010"),
    ("N46_2", "0001000111001011001101010000001110011100111010"),
    ("N46_3", "0001010001011010100001011000000111001110101010"),
    ("N46_4", "0001010001100110100001011000000111001110101010"),
    ("N46_5", "0001010001101000010110011000000111001110101010"),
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
fn proves_all_seven_targets_and_lids() {
    let t0 = Instant::now();
    for &(label, expected_mode, bits) in POSITIVE_TARGETS {
        let cert = find_bohm_loop_blc(bits)
            .unwrap_or_else(|| panic!("{label} ({expected_mode}) failed to prove"));
        assert_eq!(
            cert.mode(),
            expected_mode,
            "{label} mode mismatch: {cert:?}"
        );
        let wire = cert.format_blc(bits);
        assert!(wire.starts_with(&format!("BBL {expected_mode} {bits} ")));
        println!("PROVED {label}: {wire}");
    }
    let elapsed_us = t0.elapsed().as_micros();
    println!(
        "7 positive targets proved in {elapsed_us} us ({} us/term)",
        elapsed_us / POSITIVE_TARGETS.len() as u128
    );

    // Verify LID entrypoints decode to the exact BLC bitstrings and emit identical IF certs.
    for &(id, expected_bits) in &[
        (347_369_505u64, POSITIVE_TARGETS[0].2),
        (347_369_553u64, POSITIVE_TARGETS[1].2),
    ] {
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).expect("valid LID");
        assert_eq!(blc::format_blc(&nodes).as_deref(), Some(expected_bits));
        let cert = find_bohm_loop_lid(id).unwrap_or_else(|| panic!("LID {id} missed"));
        assert_eq!(cert.mode(), "IF");
        assert_eq!(Some(cert), find_bohm_loop_blc(expected_bits));
    }
}

#[test]
fn rejects_all_forty_normalizing_negative_controls() {
    assert_eq!(NEG_CONTROLS.len(), 40);
    let t0 = Instant::now();
    for &(name, bits) in NEG_CONTROLS {
        let res = find_bohm_loop_blc(bits);
        assert!(
            res.is_none(),
            "FALSE POSITIVE on normalizing control {name}: {res:?}"
        );
    }
    let elapsed_us = t0.elapsed().as_micros();
    println!(
        "40/40 negative controls rejected in {elapsed_us} us ({} us/term)",
        elapsed_us / 40
    );
}

#[test]
fn lean_stdin_roundtrip_all_emitted_bbl_lines() {
    let olean_dir = workspace_root().join("target").join("lean");
    assert!(
        olean_dir.join("Theory").join("BohmLoop.olean").exists(),
        "missing compiled Theory/BohmLoop.olean in {}",
        olean_dir.display()
    );

    let mut script = String::from("import Theory.BohmLoop\n");
    for &(label, _, bits) in POSITIVE_TARGETS {
        let cert = find_bohm_loop_blc(bits)
            .unwrap_or_else(|| panic!("{label} failed before Lean roundtrip"));
        let line = cert.format_blc(bits);
        script.push_str(&format!(
            "#guard Limb.Theory.BohmLoop.verifyBlcBohmLoopLine (\"{line}\".splitOn \" \") == true\n"
        ));
    }

    let mut child = Command::new("lean")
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
        "Lean --stdin roundtrip verified {}/{} Rust-emitted BBL lines!",
        POSITIVE_TARGETS.len(),
        POSITIVE_TARGETS.len()
    );
}
