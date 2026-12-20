//! Integration tests & live Lean 4.37.0 roundtrip for Wave-3 Option 3A:
//! `limb_prove::krivine_param` (`BKP`) and `limb_prove::counter_loop::ind_peel` (`BCL S4C/D/E`).

use limb_codec::{blc, lid};
use limb_prove::counter_loop::ind_peel::{find_ind_peel_blc, find_ind_peel_lid};
use limb_prove::krivine_param::{find_krivine_param_blc, find_krivine_param_lid};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// All 6 `KrivineParam` (`BKP`) targets across `[0, 1B)`, `BLC 45`, and `BLC 46`.
const BKP_TARGETS: &[(&str, u64, &str)] = &[
    (
        "LID_527171373",
        527_171_373,
        "010001100011000010110100001011011000000111011110",
    ),
    (
        "LID_861601581",
        861_601_581,
        "010001100011000010110100001011011000000001111110111110",
    ),
    (
        "B45_5_8319096621",
        8_319_096_621,
        "010001100011000010110100001010110110000011010",
    ),
    (
        "B45_11_1293943689",
        1_293_943_689,
        "010001101000011000000101011100011100011110110",
    ),
    (
        "B46_13_1288408077",
        1_288_408_077,
        "0100011000110000000010101111011000011011101110",
    ),
    (
        "B46_15_2586007341",
        2_586_007_341,
        "0100011000110000101101000010101101100000110110",
    ),
];

/// All 3 `CounterLoopIndPeel` (`BCL S4C/S4D/S4E`) targets across `BLC 45` and `BLC 46`.
const IND_PEEL_TARGETS: &[(&str, &str, u64, &str)] = &[
    (
        "B46_F5_5278649517",
        "S4C",
        5_278_649_517,
        "0100011000110000101100110100001100101101100010",
    ),
    (
        "B45_F7_15986962665",
        "S4D",
        15_986_962_665,
        "010001101000011000010101011000110001110001010",
    ),
    (
        "B45_F7_9613938741",
        "S4E",
        9_613_938_741,
        "010001011000001010000101101000010110011011010",
    ),
];

/// 3 closed-BLC normalizer canaries + 4 open-frontier normalizer LID canaries = 7 total.
const NEG_BLC_CANARIES: &[(&str, &str)] = &[
    ("I", "0010"),
    ("c2_c2", "0100000111001110100000011100111010"),
    ("K_I_Omega", "010100001100010010001101000011010"),
];

const NEG_LID_CANARIES: &[(&str, u64)] = &[
    ("NORM_3703063497", 3_703_063_497),
    ("NORM_3703063689", 3_703_063_689),
    ("GAL_523469097", 523_469_097),
    ("GAL_558284841", 558_284_841),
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
fn krivine_param_proves_all_six_targets() {
    for &(label, id, expected_bits) in BKP_TARGETS {
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).unwrap_or_else(|| panic!("bad LID {id}"));
        assert_eq!(
            blc::format_blc(&nodes).as_deref(),
            Some(expected_bits),
            "{label} LID/BLC mismatch"
        );
        let cert = find_krivine_param_blc(expected_bits)
            .unwrap_or_else(|| panic!("{label} failed KrivineParam synthesis"));
        let cert_lid = find_krivine_param_lid(id)
            .unwrap_or_else(|| panic!("{label} failed KrivineParam LID synthesis"));
        assert_eq!(cert, cert_lid, "{label} non-deterministic synthesis");
        let wire = cert.format_blc(expected_bits);
        assert!(wire.starts_with(&format!("BKP {expected_bits} ")));
        println!("PROVED BKP {label}: {} bytes", wire.len());
    }
}

#[test]
fn ind_peel_proves_all_three_targets() {
    for &(label, expected_mode, id, expected_bits) in IND_PEEL_TARGETS {
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).unwrap_or_else(|| panic!("bad LID {id}"));
        assert_eq!(
            blc::format_blc(&nodes).as_deref(),
            Some(expected_bits),
            "{label} LID/BLC mismatch"
        );
        let cert = find_ind_peel_blc(expected_bits)
            .unwrap_or_else(|| panic!("{label} ({expected_mode}) failed IndPeel synthesis"));
        assert_eq!(cert.mode(), expected_mode, "{label} mode mismatch");
        let cert_lid =
            find_ind_peel_lid(id).unwrap_or_else(|| panic!("{label} failed IndPeel LID synthesis"));
        assert_eq!(cert, cert_lid, "{label} non-deterministic synthesis");
        let wire = cert.format_blc(expected_bits);
        assert!(wire.starts_with(&format!("BCL {expected_mode} {expected_bits} ")));
        println!("PROVED BCL {} {label}: {} bytes", cert.mode(), wire.len());
    }
}

#[test]
fn zero_false_positives_on_all_seven_normalizer_canaries() {
    assert_eq!(NEG_BLC_CANARIES.len() + NEG_LID_CANARIES.len(), 7);
    for &(name, bits) in NEG_BLC_CANARIES {
        assert!(
            find_krivine_param_blc(bits).is_none(),
            "BKP false positive on {name}"
        );
        assert!(
            find_ind_peel_blc(bits).is_none(),
            "IndPeel false positive on {name}"
        );
    }
    for &(name, id) in NEG_LID_CANARIES {
        assert!(
            find_krivine_param_lid(id).is_none(),
            "BKP false positive on {name} ({id})"
        );
        assert!(
            find_ind_peel_lid(id).is_none(),
            "IndPeel false positive on {name} ({id})"
        );
    }
}

#[test]
fn lean_stdin_roundtrip_all_nine_emitted_certificates() {
    let lean_path = std::env::var("LEAN_PATH").unwrap_or_else(|_| {
        let local = workspace_root().join("target").join("lean");
        if local.join("Theory").join("KrivineParam.olean").exists()
            && local
                .join("Theory")
                .join("CounterLoopIndPeel.olean")
                .exists()
        {
            local.display().to_string()
        } else {
            r"C:\Users\bvidd\Documents\Claude\Source\WorldEnd\Limb\target\lean".to_string()
        }
    });

    let mut script = String::from("import Theory.KrivineParam\nimport Theory.CounterLoopIndPeel\n");
    for &(label, _, bits) in BKP_TARGETS {
        let cert = find_krivine_param_blc(bits)
            .unwrap_or_else(|| panic!("{label} failed before Lean roundtrip"));
        let line = cert.format_blc(bits);
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts[0], "BKP");
        assert_eq!(parts[1], bits);
        let rest_joined = parts[2..].join(" ");
        script.push_str(&format!(
            "#guard match Limb.Theory.DecoratedChurch.parseBlc \"{bits}\" with\n\
             | some t => Limb.Theory.KrivineParam.verifyKrivineParamTerm t (\"{rest_joined}\".splitOn \" \")\n\
             | none => false\n"
        ));
    }
    for &(label, mode, _, bits) in IND_PEEL_TARGETS {
        let cert = find_ind_peel_blc(bits)
            .unwrap_or_else(|| panic!("{label} failed before Lean roundtrip"));
        let line = cert.format_blc(bits);
        let parts: Vec<&str> = line.split_whitespace().collect();
        assert_eq!(parts[0], "BCL");
        assert_eq!(parts[1], mode);
        assert_eq!(parts[2], bits);
        let rest_joined = parts[3..].join(" ");
        script.push_str(&format!(
            "#guard match Limb.Theory.DecoratedChurch.parseBlc \"{bits}\" with\n\
             | some t => Limb.Theory.CounterLoop.IndPeel.verifyIndPeelTerm \"{mode}\" t (\"{rest_joined}\".splitOn \" \")\n\
             | none => false\n"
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
        "Lean roundtrip failed (LEAN_PATH={lean_path})!\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    println!("Lean 4.37.0 live roundtrip verified 9/9 certificates (6 BKP + 3 BCL S4C/D/E)!");
}
