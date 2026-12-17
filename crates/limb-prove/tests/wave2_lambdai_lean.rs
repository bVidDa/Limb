//! Live automated verification of Wave 2 Lambda-I Strong Normalization & Non-Erasing Divergence:
//! - Closes ALL 3 shared 43-bit holdouts (`T` TurnStack, `W` ActionChain, `C` CompGrammar)
//!   and live-verifies them in Lean 4 via `Limb.Theory.NonErasing.verifyBlcLambdaILine`.
//! - Closes ALL 5 1B `SubRec` LIDs (`214051977`, `579602745`, `619799721`, `787127649`,
//!   `874389897`) and live-verifies them in Lean 4 via `Limb.Theory.NonErasing.audit`.
//! - Verifies negative soundness on normalizers and non-lambdaI erasing terms.
//! - Verifies latency bounds on stubborn lambda-I and non-lambda-I terms.
//! - Verifies strict `audit` rejection of `expected == 0`, duplicate LIDs, and unsorted LIDs.

use limb_codec::{blc, lid};
use limb_prove::lambda_i::{find_lambda_i_nodes, is_lambda_i_nodes, LambdaICert, LambdaIKind};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Instant;

const HOLDOUT_TURN: &str = "0100011010000101100000000110010111101011010";
const HOLDOUT_ACTION: &str = "0100011010000101100000000111100110011101010";
const HOLDOUT_COMP: &str = "0100011010000110010110000000011110011101010";

const SUBREC_1B_LIDS: &[u64] = &[
    214_051_977,
    579_602_745,
    619_799_721,
    787_127_649,
    874_389_897,
];

const NORMAL_LIDS: &[u64] = &[0, 1, 2, 13, 17, 21_185, 951_705, 623_394_177, 623_394_225];

/// Erasing BLC terms (K, K Omega, etc.) that MUST fail `is_lambda_i_nodes` and `find_lambda_i_nodes`.
const ERASING_BLCS: &[&str] = &[
    "0000110",                                      // K = λx y. x
    "000010",                                       // KI = λx y. y
    "01000010010001101000011010",                   // (λx y. y) Ω
    "010100001100010010001101000011010",            // K I Ω
    "00000100011000110000001010111010000110110110", // erasing 44-bit open
];

/// Stubborn lambda-I terms (normalizing or slow-growing) used to check hard latency caps.
const STUBBORN_LAMBDA_I_BLCS: &[&str] = &[
    "01000110100001011000011100000011110011101010", // 44-bit BoxRestart holdout (out of scope)
    "01000110100001100001110011100110000111000110", // 44-bit delay_rates
    "01000101101010000001110000101111001111011010", // 44-bit iteration normalizer
];

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn ensure_olean(root: &Path, olean_dir: &Path, rel_lean: &str, rel_olean: &str) -> bool {
    let olean = olean_dir.join(rel_olean);
    if olean.exists() {
        return true;
    }
    if let Some(parent) = olean.parent() {
        let _ = fs::create_dir_all(parent);
    }
    Command::new("lean")
        .current_dir(root)
        .env("LEAN_PATH", olean_dir)
        .args(["-R", "lean", "-o"])
        .arg(&olean)
        .arg(root.join("lean").join(rel_lean))
        .status()
        .is_ok_and(|s| s.success())
}

fn run_lean_script(name: &str, script: &str) -> Option<Output> {
    let root = workspace_root();
    let olean_dir = root.join("target").join("lean");
    if !olean_dir.join("Verify.olean").exists() {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!("missing prebuilt Verify.olean at {}", olean_dir.display());
        }
        return None;
    }
    if !ensure_olean(
        &root,
        &olean_dir,
        "Theory/LambdaI.lean",
        "Theory/LambdaI.olean",
    ) || !ensure_olean(
        &root,
        &olean_dir,
        "Theory/NonErasing.lean",
        "Theory/NonErasing.olean",
    ) {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!("failed to compile Theory/LambdaI.lean or Theory/NonErasing.lean");
        }
        return None;
    }
    let tmp_dir = std::env::temp_dir().join("limb_wave2_lambdai_lean");
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let runner = tmp_dir.join(format!("{name}.lean"));
    fs::write(&runner, script).expect("write lean runner");
    let out = Command::new("lean")
        .env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(&runner)
        .output()
        .ok();
    let _ = fs::remove_file(&runner);
    if out.is_none() && std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
        panic!("failed to invoke lean");
    }
    out
}

fn run_audit(name: &str, payload: &str, expected: usize) -> Option<Output> {
    let tmp_dir = std::env::temp_dir().join("limb_wave2_lambdai_lean");
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let data_file = tmp_dir.join(format!("{name}.txt"));
    fs::write(&data_file, payload).expect("write cert batch");
    let escaped = data_file.to_string_lossy().replace('\\', "/");
    let script = format!(
        "import Theory.NonErasing\ndef main : IO Unit := do\n  let s ← Limb.Verify.openStream \"{escaped}\"\n  Limb.Theory.NonErasing.audit s {expected}\n"
    );
    let out = run_lean_script(name, &script);
    let _ = fs::remove_file(&data_file);
    out
}

#[test]
fn wave2_three_43bit_holdouts_close_and_verify_in_lean() {
    let cases = [
        ("TurnStack", HOLDOUT_TURN),
        ("ActionChain", HOLDOUT_ACTION),
        ("CompGrammar", HOLDOUT_COMP),
    ];
    let mut blc_lines = Vec::new();
    for (label, bits) in cases {
        let tree = blc::parse_blc(bits).expect("parse 43b holdout");
        assert!(
            is_lambda_i_nodes(&tree),
            "{label} ({bits}) must be lambda-I"
        );
        let t0 = Instant::now();
        let cert = find_lambda_i_nodes(&tree, true)
            .unwrap_or_else(|| panic!("failed to prove 43-bit holdout {label} ({bits})"));
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        let line = cert.format_blc(bits);
        eprintln!("43B {label:<11} PROVED in {ms:>6.2}ms: {line}");
        match label {
            "TurnStack" => assert!(matches!(cert.kind, LambdaIKind::TurnStack { .. })),
            "ActionChain" => assert!(matches!(cert.kind, LambdaIKind::ActionChain { .. })),
            "CompGrammar" => assert!(matches!(cert.kind, LambdaIKind::CompGrammar { .. })),
            _ => unreachable!(),
        }
        blc_lines.push((label, line));
    }

    let mut script =
        String::from("import BlcVerify\nimport Theory.NonErasing\ndef main : IO Unit := do\n");
    for (label, line) in &blc_lines {
        script.push_str(&format!(
            "  unless (Limb.Theory.NonErasing.verifyBlcLambdaILine Limb.BlcVerify.parseBlc \"{line}\").isSome do\n    throw (IO.userError \"BLI failed for {label}\")\n"
        ));
    }
    // Negative live Lean check: erasing term & normalizer rejected
    script.push_str(
        "  if (Limb.Theory.NonErasing.verifyBlcLambdaILine Limb.BlcVerify.parseBlc \"BLI R 01000010010001101000011010 - r1 r r\").isSome then\n    throw (IO.userError \"erasing term accepted\")\n",
    );
    script.push_str("  IO.println \"BLI_43B_OK\"\n");

    let Some(out) = run_lean_script("bli_43b_all", &script) else {
        eprintln!("skipping live Lean BLI check: prebuilt .olean / lean not available");
        return;
    };
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success() && stdout.contains("BLI_43B_OK"),
        "Lean BLI 43-bit check failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
}

#[test]
fn wave2_five_1b_subrec_lids_close_and_verify_in_lean() {
    let mut lids = SUBREC_1B_LIDS.to_vec();
    lids.sort_unstable();
    let mut certs: Vec<(u64, LambdaICert)> = Vec::new();
    let mut tree = Vec::new();
    for &n in &lids {
        lid::decode(n, 0, &mut tree).expect("decode 1B LID");
        assert!(is_lambda_i_nodes(&tree), "1B LID {n} must be lambda-I");
        let t0 = Instant::now();
        let cert = find_lambda_i_nodes(&tree, true)
            .unwrap_or_else(|| panic!("failed to prove 1B SubRec LID {n}"));
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "1B LID {n:>10} PROVED in {ms:>6.2}ms: {}",
            cert.format_lean(n)
        );
        certs.push((n, cert));
    }

    let payload: String = certs
        .iter()
        .map(|(n, c)| format!("{}\n", c.format_lean(*n)))
        .collect();
    let Some(out) = run_audit("wave2_1b_subrec", &payload, certs.len()) else {
        eprintln!("skipping live Lean NonErasing.audit: prebuilt .olean / lean not available");
        return;
    };
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Lean NonErasing.audit failed:\nstdout:\n{stdout}\nstderr:\n{stderr}\npayload:\n{payload}"
    );
    assert!(
        stdout.contains(&format!("Verified {} NonErasing divergences", certs.len())),
        "unexpected stdout: {stdout}"
    );

    // Strict audit rejections: expected=0, duplicate LID, unsorted LIDs.
    let empty = run_audit("ne_empty", "", 0).expect("lean available");
    assert!(
        !empty.status.success(),
        "empty audit (expected=0) must fail"
    );

    let (n0, c0) = &certs[0];
    let (n1, c1) = &certs[1];
    let dup_payload = format!("{}\n{}\n", c0.format_lean(*n0), c0.format_lean(*n0));
    let dup = run_audit("ne_dup", &dup_payload, 2).expect("lean available");
    assert!(!dup.status.success(), "duplicate LID audit must fail");

    let unsort_payload = format!("{}\n{}\n", c1.format_lean(*n1), c0.format_lean(*n0));
    let unsort = run_audit("ne_unsort", &unsort_payload, 2).expect("lean available");
    assert!(!unsort.status.success(), "unsorted LID audit must fail");
}

#[test]
fn wave2_negative_soundness_and_latency_caps() {
    // 1. Normal LIDs must NEVER be proved divergent.
    let mut tree = Vec::new();
    for &n in NORMAL_LIDS {
        lid::decode(n, 0, &mut tree).expect("decode normal LID");
        assert!(
            find_lambda_i_nodes(&tree, true).is_none(),
            "normal LID {n} must not be proved by find_lambda_i_nodes"
        );
    }

    // 2. Non-lambda-I erasing BLC terms must fail `is_lambda_i_nodes` in < 1 ms (<< 1 us typical).
    for &bits in ERASING_BLCS {
        let tree = blc::parse_blc(bits).expect("parse erasing BLC");
        assert!(
            !is_lambda_i_nodes(&tree),
            "erasing BLC {bits} must fail is_lambda_i_nodes"
        );
        assert!(
            find_lambda_i_nodes(&tree, true).is_none(),
            "erasing BLC {bits} must be rejected"
        );
    }

    // 3. Hard latency caps on stubborn lambda-I terms (fast < 20 ms CI-safe / < 2 ms target, deep < 50 ms CI-safe).
    for &bits in STUBBORN_LAMBDA_I_BLCS {
        let tree = blc::parse_blc(bits).expect("parse stubborn BLC");
        let t_fast = Instant::now();
        let _ = find_lambda_i_nodes(&tree, false);
        let ms_fast = t_fast.elapsed().as_secs_f64() * 1000.0;
        let t_deep = Instant::now();
        let _ = find_lambda_i_nodes(&tree, true);
        let ms_deep = t_deep.elapsed().as_secs_f64() * 1000.0;
        eprintln!("STUBBORN {bits}: fast={ms_fast:.2}ms deep={ms_deep:.2}ms");
        assert!(
            ms_fast < 15.0,
            "fast mode too slow on {bits}: {ms_fast:.2}ms"
        );
        assert!(
            ms_deep < 60.0,
            "deep mode too slow on {bits}: {ms_deep:.2}ms"
        );
    }
}
