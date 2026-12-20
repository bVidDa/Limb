//! Integration test for `v1.2.1-rc2` `BKS` (`KrivineParamSteps`) and `BAR` (`AppRepPeel`).
//!
//! Live-verifies all 5 target closures (`546503145`, `2153055849`, `8839717953`, `8839718001`,
//! `6181530345`) in Lean 4.37.0 against `target/lean` oleans, and checks `0/7` false positives
//! on the normalizer canaries.

#[path = "../src/app_rep_peel.rs"]
mod app_rep_peel;
#[path = "../src/krivine_steps/mod.rs"]
mod krivine_steps;

use limb_codec::{blc, lid, Node};
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

fn decode_lid_blc(id: u64) -> (Vec<Node>, String) {
    let mut nodes = Vec::new();
    lid::decode(id, 0, &mut nodes).expect("decode LID");
    let bits = blc::format_blc(&nodes).expect("format BLC");
    (nodes, bits)
}

fn load_canaries() -> Vec<(String, String, Vec<Node>)> {
    let mut out = Vec::new();
    for (name, expr) in [
        ("I", r"\x. x"),
        ("c2 c2", r"(\f x. f (f x)) (\f x. f (f x))"),
        (
            "(K I) Omega",
            r"((\x y. x) (\z. z)) ((\x. x x) (\x. x x))",
        ),
    ] {
        let nodes = limb_codec::parse_lam(expr).expect(name);
        let bits = blc::format_blc(&nodes).expect(name);
        out.push((name.to_string(), bits, nodes));
    }
    for id in [523469097u64, 558284841, 3703063497, 3703063689] {
        let (nodes, bits) = decode_lid_blc(id);
        out.push((format!("LID:{id}"), bits, nodes));
    }
    out
}

fn lean_live_verify(cert_lines: &[String]) {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let lean_root = manifest_dir.join("../../lean");
    let lean_path = manifest_dir.join("../../target/lean");
    let lean_bin = PathBuf::from(
        r"C:\Users\bvidd\.elan\toolchains\leanprover--lean4---v4.37.0\bin\lean.exe",
    );
    assert!(lean_bin.exists(), "Lean 4.37.0 not found at {lean_bin:?}");

    let mut src = String::from(
        "import Theory.KrivineParamSteps\n\
         import Theory.AppRepPeel\n\
         open Limb.Theory.KrivineParamSteps\n\
         open Limb.Theory.AppRepPeel\n\
         def tok (s : String) : List String := (s.splitOn \" \").filter (fun t => !t.isEmpty)\n",
    );
    for (i, line) in cert_lines.iter().enumerate() {
        let fn_name = if line.starts_with("BKS ") {
            "verifyBlcStepsLine"
        } else if line.starts_with("BAR ") {
            "verifyBlcBarLine"
        } else {
            panic!("unexpected tag in line: {line}");
        };
        let escaped = line.replace('\\', "\\\\").replace('"', "\\\"");
        src.push_str(&format!("#guard {fn_name} (tok \"{escaped}\") == true\n"));
        let _ = i;
    }
    src.push_str("#print axioms Limb.Theory.KrivineParamSteps.verifyBlcStepsLine_sound\n");
    src.push_str("#print axioms Limb.Theory.AppRepPeel.verifyBlcBarLine_sound\n");

    let tmp_name = "__test_v121_rc2_bks_bar_tmp.lean";
    let tmp_path = lean_root.join(tmp_name);
    std::fs::write(&tmp_path, &src).expect("write tmp lean verifier");
    let output = Command::new(&lean_bin)
        .current_dir(&lean_root)
        .env("LEAN_PATH", &lean_path)
        .arg(tmp_name)
        .output()
        .expect("run lean.exe");
    let _ = std::fs::remove_file(&tmp_path);

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "Lean live verification failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stderr.is_empty(),
        "unexpected Lean warnings/stderr:\n{stderr}"
    );
}

#[test]
fn bks_and_bar_close_all_5_and_reject_canaries() {
    let mut verified_lines = Vec::new();
    let mut missing = Vec::new();

    for id in [546503145u64, 2153055849, 8839717953, 8839718001] {
        let (nodes, bits) = decode_lid_blc(id);
        let t0 = Instant::now();
        if let Some(cert) = krivine_steps::find_krivine_steps_nodes(&nodes) {
            let dt = t0.elapsed();
            let line = cert.format_blc(&bits);
            assert!(line.starts_with("BKS "));
            assert!(matches!(
                cert.mode(),
                krivine_steps::LoopMode::WMode | krivine_steps::LoopMode::KMode
            ));
            println!("BKS CLOSED {id}: mode={:?} lemmas={} ({dt:?})", cert.mode(), cert.num_lemmas());
            verified_lines.push(line);
        } else {
            println!("BKS MISS   {id} ({bits}) ({:?})", t0.elapsed());
            missing.push(id);
        }
    }

    {
        let id = 6181530345u64;
        let (nodes, bits) = decode_lid_blc(id);
        let t0 = Instant::now();
        let cert = app_rep_peel::find_app_rep_peel_nodes(&nodes)
            .unwrap_or_else(|| panic!("BAR failed to close LID {id} ({bits})"));
        let dt = t0.elapsed();
        let line = cert.format_blc(&bits);
        assert!(line.starts_with("BAR "));
        println!("BAR CLOSED {id}: {line} ({dt:?})");
        verified_lines.push(line);
    }

    let canaries = load_canaries();
    assert_eq!(canaries.len(), 7);
    for (name, _bits, nodes) in &canaries {
        let tb = Instant::now();
        assert!(
            krivine_steps::find_krivine_steps_nodes(nodes).is_none(),
            "BKS false positive on canary {name}"
        );
        let db = tb.elapsed();
        let tr = Instant::now();
        assert!(
            app_rep_peel::find_app_rep_peel_nodes(nodes).is_none(),
            "BAR false positive on canary {name}"
        );
        let dr = tr.elapsed();
        println!("CANARY OK {name}: BKS={db:?} BAR={dr:?}");
    }

    let tl = Instant::now();
    lean_live_verify(&verified_lines);
    println!("Lean 4.37.0 live-verified {}/5 certs in {:?}", verified_lines.len(), tl.elapsed());
    assert!(missing.is_empty(), "BKS missed targets: {missing:?}");
}
