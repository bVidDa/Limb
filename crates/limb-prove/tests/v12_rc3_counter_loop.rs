//! Integration tests & live Lean 4.37.0 roundtrip for `limb_prove::counter_loop` (`BCL`).

use limb_codec::{blc, lid};
use limb_prove::counter_loop::{find_counter_loop_blc, find_counter_loop_lid};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

/// 14 newly closed real open frontier targets across 1B (2), BLC 45 (4), and BLC 46 (9).
/// Note: `B46_21_sub` is the required rigid subterm `F I F` exposed under `BW` (`lam -> l -> r`).
const POSITIVE_TARGETS: &[(&str, &str, &str)] = &[
    (
        "LID_699505641",
        "S1",
        "010001101000010101100000101000000101101101110",
    ),
    (
        "LID_905624505_B45_26",
        "S1",
        "010001101000011001011000110000101100010001110",
    ),
    (
        "B45_05",
        "S1",
        "010001100011000010101101000110000101100010110",
    ),
    (
        "B45_07",
        "S1",
        "010001100011000010110100001100001111001100010",
    ),
    (
        "B45_08",
        "S1",
        "010001100011000010110100001100101100010001110",
    ),
    (
        "B46_03",
        "S1",
        "0100010110001101000000101011010001110000110110",
    ),
    (
        "B46_04",
        "S2",
        "0100010110011010100000010110110000101100010110",
    ),
    (
        "B46_06",
        "S2",
        "0100010110100000110000001010111010110000110110",
    ),
    (
        "B46_10",
        "S1",
        "0100010110101000000101110100001011000110001110",
    ),
    (
        "B46_12",
        "S1",
        "0100010110101000000111001011010000101100010110",
    ),
    (
        "B46_21_sub",
        "S2",
        "010100000101011010110000110110001000000101011010110000110110",
    ),
    (
        "B46_29",
        "S1",
        "0100011010000001011100000011001111101100111010",
    ),
    (
        "B46_47",
        "S1",
        "0100011010000101100110001000010110000110111010",
    ),
    (
        "B46_62",
        "S2",
        "0101000110100000010101110101100001101100000110",
    ),
];

/// All 40 normalizing controls (`neg_controls.tsv`) + GAL normalizers `523469097`, `558284841`.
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
    ("GAL_523469097", "010001101000011000011100000011100111001111010"),
    ("GAL_558284841", "010001101000011000011100111001100000011110001110"),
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
fn proves_all_fourteen_frontier_targets_and_lids() {
    let t0 = Instant::now();
    for &(label, expected_mode, bits) in POSITIVE_TARGETS {
        let cert = find_counter_loop_blc(bits)
            .unwrap_or_else(|| panic!("{label} ({expected_mode}) failed to prove"));
        assert_eq!(
            cert.mode(),
            expected_mode,
            "{label} mode mismatch: {cert:?}"
        );
        let wire = cert.format_blc(bits);
        assert!(wire.starts_with(&format!("BCL {expected_mode} {bits} ")));
        println!("PROVED {label} ({}): {} bytes", cert.mode(), wire.len());
    }
    let elapsed_us = t0.elapsed().as_micros();
    println!(
        "14/14 positive targets proved in {elapsed_us} us ({} us/term)",
        elapsed_us / POSITIVE_TARGETS.len() as u128
    );

    // Verify LID entrypoints for 1B closures 699505641 & 905624505.
    for &(id, expected_bits) in &[
        (699_505_641u64, POSITIVE_TARGETS[0].2),
        (905_624_505u64, POSITIVE_TARGETS[1].2),
    ] {
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).expect("valid LID");
        assert_eq!(blc::format_blc(&nodes).as_deref(), Some(expected_bits));
        let cert = find_counter_loop_lid(id).unwrap_or_else(|| panic!("LID {id} missed"));
        assert_eq!(Some(cert), find_counter_loop_blc(expected_bits));
    }
}

#[test]
fn rejects_all_fortytwo_normalizing_controls() {
    assert_eq!(NEG_CONTROLS.len(), 42);
    let t0 = Instant::now();
    for &(name, bits) in NEG_CONTROLS {
        let res = find_counter_loop_blc(bits);
        assert!(
            res.is_none(),
            "FALSE POSITIVE on normalizing control {name}: {res:?}"
        );
    }
    let elapsed_us = t0.elapsed().as_micros();
    println!(
        "42/42 negative controls rejected in {elapsed_us} us ({} us/term)",
        elapsed_us / 42
    );
}

#[test]
fn lean_stdin_roundtrip_all_emitted_bcl_lines() {
    let olean_dir = workspace_root().join("target").join("lean");
    assert!(
        olean_dir.join("Theory").join("CounterLoop.olean").exists(),
        "missing compiled Theory/CounterLoop.olean in {}",
        olean_dir.display()
    );
    let mut lean_path = olean_dir.display().to_string();
    let main_olean =
        PathBuf::from(r"C:\Users\bvidd\Documents\Claude\Source\WorldEnd\Limb\target\lean");
    if main_olean.exists() {
        lean_path.push(';');
        lean_path.push_str(&main_olean.display().to_string());
    }

    let mut script = String::from("import Theory.CounterLoop\n");
    for &(label, _, bits) in POSITIVE_TARGETS {
        let cert = find_counter_loop_blc(bits)
            .unwrap_or_else(|| panic!("{label} failed before Lean roundtrip"));
        let line = cert.format_blc(bits);
        script.push_str(&format!(
            "#guard Limb.Theory.CounterLoop.verifyBlcCounterLoopLine (\"{line}\".splitOn \" \") == true\n"
        ));
    }

    let mut child = Command::new("lean")
        .env("LEAN_PATH", &lean_path)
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
        "Lean --stdin roundtrip verified {}/{} Rust-emitted BCL lines!",
        POSITIVE_TARGETS.len(),
        POSITIVE_TARGETS.len()
    );
}
