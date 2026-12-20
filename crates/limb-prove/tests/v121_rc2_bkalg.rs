//! Integration tests for `KAlgebraNorm` (`BKAlg`) and the `k_algebra.rs` synthesizer.
//!
//! Verifies:
//! 1. `LID 558284841` (`K^98171(W)`) synthesized in `< 20 ms` and live-verified in Lean 4.37.0
//!    in `<= 5 s` with default `maxRecDepth`/`maxHeartbeats` and standard axioms only.
//! 2. Exact serialized `BKAlg <bits> <payload>` wire format accepted by `verifyBlcKAlgLine`.
//! 3. Zero false positives on `Omega`, `557953065`, `685355049`, `273275001`, and canaries.

#[path = "../src/k_algebra.rs"]
mod k_algebra;

use k_algebra::prove_k_algebra_nodes;
use limb_codec::{blc, lid, Rank};
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

const BLC_558284841: &str = "010001101000011000011100111001100000011110001110";
const BLC_OMEGA: &str = "010001101000011010";
const BLC_ID: &str = "0010";
const BLC_C2_C2: &str = "0100000111001110100000011100111010";
const BLC_523469097: &str = "010001101000011000011100000011100111001111010";
const BLC_273275001: &str = "01000110100001100110000111000000111100111010";
const DIVERGER_LIDS: &[u64] = &[557_953_065, 685_355_049, 273_275_001];

fn find_lean_exe() -> Option<PathBuf> {
    let fixed = PathBuf::from(r"C:\Users\bvidd\.elan\toolchains\leanprover--lean4---v4.37.0\bin\lean.exe");
    fixed.exists().then_some(fixed)
}

#[test]
fn proves_558284841_fast_and_verifies_live_in_lean() {
    let mut nodes = Vec::new();
    lid::decode(558_284_841, 0, &mut nodes).expect("decode LID 558284841");
    assert_eq!(lid::encode(&nodes, 0), Some(Rank::Small(558_284_841)));
    let bits = blc::format_blc(&nodes).expect("format BLC 558284841");
    assert_eq!(bits, BLC_558284841);

    let t0 = Instant::now();
    let cert = prove_k_algebra_nodes(&nodes).expect("k_algebra must close LID 558284841");
    let synth_ms = t0.elapsed();
    assert_eq!((cert.mode, cert.g, cert.p, cert.q, cert.r), (0, 1, 2, 1, 1));
    assert_eq!(cert.k_height, 98_171);
    assert!(
        synth_ms.as_millis() < 20,
        "synthesis took {synth_ms:?}, expected < 20 ms"
    );

    let wire = cert.format_blc(&bits);
    assert!(
        wire.starts_with(&format!("BKAlg {bits} 0 1 2 1 1 ")),
        "bad wire prefix: {}",
        &wire[..wire.len().min(80)]
    );
    let tokens: Vec<&str> = wire.split(' ').collect();
    assert!(tokens.len() > 10 && tokens.contains(&"|"));
    let tok_lit = tokens
        .iter()
        .map(|s| format!("\"{s}\""))
        .collect::<Vec<_>>()
        .join(", ");

    let lean_exe = find_lean_exe().expect("Lean 4.37.0 binary not found");
    let ws = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let lean_code = format!(
        "import Theory.KAlgebraNorm\n\
         open Limb.Theory.KAlgebraNorm Limb.Trap\n\
         def c558 : KAlgCert := {}\n\
         theorem c558_ok : verifyKAlgCert \"{bits}\" c558 = true := by decide\n\
         theorem c558_nf : ∃ t, Limb.Theory.DecoratedChurch.parseBlc \"{bits}\" = some t ∧ HasNormalForm t :=\n\
           verifyKAlgCert_sound c558_ok\n\
         #print axioms c558_nf\n\
         #eval verifyBlcKAlgLine [{tok_lit}]\n",
        cert.format_lean_cert()
    );
    let tmp = ws.join(format!("_tmp_bkalg_test_{}.lean", std::process::id()));
    std::fs::write(&tmp, lean_code).expect("write temp lean file");

    let tl = Instant::now();
    let out = Command::new(&lean_exe)
        .current_dir(ws.join("lean"))
        .env("LEAN_PATH", ws.join("target").join("lean"))
        .arg(format!("--root={}", ws.display()))
        .arg(&tmp)
        .output()
        .expect("run lean.exe");
    let lean_ms = tl.elapsed();
    let _ = std::fs::remove_file(&tmp);

    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Lean rejected BKAlg cert!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        lean_ms.as_millis() <= 5_000,
        "Lean verification took {lean_ms:?}, expected <= 5 s"
    );
    assert!(
        stdout.contains("[propext, Classical.choice, Quot.sound]"),
        "unexpected axioms: {stdout}"
    );
    assert!(
        !stdout.contains("sorryAx") && !stdout.contains("ofReduceBool"),
        "forbidden axiom in stdout: {stdout}"
    );
    assert!(
        stdout.lines().any(|l| l.trim() == "true"),
        "verifyBlcKAlgLine did not evaluate to true:\n{stdout}"
    );
    println!(
        "BKAlg 558284841: synth={synth_ms:?}, nodes={}, steps={}, k={}, lean={lean_ms:?}",
        cert.nodes.len(),
        cert.steps.len(),
        cert.k_height
    );
}

#[test]
fn zero_false_positives_on_omega_diverters_and_canaries() {
    for (name, bits) in [
        ("Omega", BLC_OMEGA),
        ("I", BLC_ID),
        ("c2_c2", BLC_C2_C2),
        ("523469097", BLC_523469097),
        ("273275001", BLC_273275001),
    ] {
        let nodes = blc::parse_blc(bits).unwrap_or_else(|| panic!("parse {name}"));
        assert!(
            prove_k_algebra_nodes(&nodes).is_none(),
            "FALSE POSITIVE on {name}"
        );
    }
    for &id in DIVERGER_LIDS {
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).unwrap_or_else(|| panic!("decode LID {id}"));
        assert!(
            prove_k_algebra_nodes(&nodes).is_none(),
            "FALSE POSITIVE on LID {id}"
        );
    }
}
