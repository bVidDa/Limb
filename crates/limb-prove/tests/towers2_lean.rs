//! Live automated verification of Wave 3 Towers2 + IndexedMarks extensions:
//! - Closes ALL 7 new IndexedMarks targets (`278224425`, `258269481`, `197623593`,
//!   `982190889`, `1345224705`, `1345224753`, `198745929`) and live-verifies in Lean 4
//!   via `Limb.Theory.IndexedMarks.audit`.
//! - Closes ALL 6 Towers2 targets (`112762809`, `182216745`, `170740665`, `183057849`
//!   via `MaxDrop` at root; `182655441` via `Flip-GR2`; `165275433` via `CFMark`) and
//!   live-verifies in Lean 4 via `Limb.Theory.Towers2.audit`.
//! - Verifies `verifyBlcTowers2Line` (`BT2`), strict `audit` rejection (empty/dup/unsorted),
//!   normal-term rejection, and `< 50 ms` latency for `find_towers2`.

use limb_codec::lid;
use limb_prove::indexed_marks::{
    find_indexed_mark, find_indexed_mark_nodes, format_indexed_mark_batch, IndexedMarkCert,
};
use limb_prove::towers2::{
    find_towers2, find_towers2_nodes, format_towers2_batch, Towers2Cert, Towers2Kind,
};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Instant;

const IM_TARGETS: &[u64] = &[
    197_623_593,
    198_745_929,
    258_269_481,
    278_224_425,
    982_190_889,
    1_345_224_705,
    1_345_224_753,
];

const MAXDROP_TARGETS: &[u64] = &[112_762_809, 170_740_665, 182_216_745, 183_057_849];
const FLIP_TARGET: u64 = 182_655_441;
const CF_TARGET: u64 = 165_275_433;

const NORMAL_LIDS: &[u64] = &[0, 1, 2, 13, 17, 21_185, 951_705, 623_394_177, 623_394_225];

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
    if !olean_dir.join("Theory").join("CounterMarks.olean").exists() {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!(
                "missing prebuilt CounterMarks.olean at {}",
                olean_dir.display()
            );
        }
        return None;
    }
    if !ensure_olean(
        &root,
        &olean_dir,
        "Theory/IndexedMarks.lean",
        "Theory/IndexedMarks.olean",
    ) || !ensure_olean(
        &root,
        &olean_dir,
        "Theory/Towers2.lean",
        "Theory/Towers2.olean",
    ) {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!("failed to compile Theory/IndexedMarks.lean or Theory/Towers2.lean");
        }
        return None;
    }
    let tmp_dir = std::env::temp_dir().join("limb_towers2_lean");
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

fn run_audit(module: &str, name: &str, payload: &str, expected: usize) -> Option<Output> {
    let tmp_dir = std::env::temp_dir().join("limb_towers2_lean");
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let data_file = tmp_dir.join(format!("{name}.txt"));
    fs::write(&data_file, payload).expect("write cert batch");
    let escaped = data_file.to_string_lossy().replace('\\', "/");
    let script = format!(
        "import Theory.{module}\ndef main : IO Unit := do\n  let s ← Limb.Verify.openStream \"{escaped}\"\n  Limb.Theory.{module}.audit s {expected}\n"
    );
    let out = run_lean_script(name, &script);
    let _ = fs::remove_file(&data_file);
    out
}

#[test]
fn wave3_indexed_marks_targets_close_and_verify_in_lean() {
    let mut targets = IM_TARGETS.to_vec();
    targets.sort_unstable();
    let mut certs: Vec<IndexedMarkCert> = Vec::new();
    let mut missed: Vec<u64> = Vec::new();
    for &n in &targets {
        let t0 = Instant::now();
        match find_indexed_mark(n) {
            Some(c) => {
                eprintln!(
                    "IM PROVED {n:>10} in {:>6.1}ms: {}",
                    t0.elapsed().as_secs_f64() * 1000.0,
                    c.format_lean()
                );
                certs.push(c);
            }
            None => {
                eprintln!(
                    "IM MISSED {n:>10} in {:>6.1}ms",
                    t0.elapsed().as_secs_f64() * 1000.0
                );
                missed.push(n);
            }
        }
    }
    assert!(missed.is_empty(), "missed Wave 3 IM targets: {missed:?}");

    let mut tree = Vec::new();
    for &n in &[982_190_889, 278_224_425, 258_269_481, 197_623_593] {
        lid::decode(n, 0, &mut tree).expect("decode lid");
        assert!(
            find_indexed_mark_nodes(&tree).is_some(),
            "find_indexed_mark_nodes failed on {n}"
        );
    }

    let payload = format_indexed_mark_batch(&certs);
    let Some(out) = run_audit("IndexedMarks", "wave3_im_all", &payload, certs.len()) else {
        eprintln!("skipping live Lean IndexedMarks audit: prebuilt .olean / lean not available");
        return;
    };
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Lean IndexedMarks.audit failed:\nstdout:\n{stdout}\nstderr:\n{stderr}\npayload:\n{payload}"
    );
    assert!(
        stdout.contains(&format!(
            "Verified {} indexed-mark divergences",
            certs.len()
        )),
        "unexpected stdout: {stdout}"
    );
}

#[test]
fn wave3_towers2_targets_close_and_verify_in_lean() {
    let mut targets: Vec<u64> = Vec::new();
    targets.extend_from_slice(MAXDROP_TARGETS);
    targets.push(FLIP_TARGET);
    targets.push(CF_TARGET);
    targets.sort_unstable();

    let mut certs: Vec<Towers2Cert> = Vec::new();
    let mut missed: Vec<u64> = Vec::new();
    for &n in &targets {
        let t0 = Instant::now();
        match find_towers2(n) {
            Some(c) => {
                let ms = t0.elapsed().as_secs_f64() * 1000.0;
                eprintln!("T2 PROVED {n:>10} in {:>6.2}ms: {}", ms, c.format_lean());
                assert!(ms < 50.0, "find_towers2({n}) took {ms:.2}ms >= 50ms");
                if MAXDROP_TARGETS.contains(&n) {
                    assert!(
                        c.pre.is_empty() && matches!(c.kind, Towers2Kind::MaxDrop { .. }),
                        "MaxDrop target {n} must prove at root with MaxDrop, got {c:?}"
                    );
                }
                certs.push(c);
            }
            None => {
                eprintln!(
                    "T2 MISSED {n:>10} in {:>6.2}ms",
                    t0.elapsed().as_secs_f64() * 1000.0
                );
                missed.push(n);
            }
        }
    }
    assert!(
        missed.is_empty(),
        "missed Wave 3 Towers2 targets: {missed:?}"
    );

    let mut tree = Vec::new();
    for &n in &targets {
        lid::decode(n, 0, &mut tree).expect("decode lid");
        assert!(
            find_towers2_nodes(&tree).is_some(),
            "find_towers2_nodes failed on {n}"
        );
    }

    let payload = format_towers2_batch(&certs);
    let Some(out) = run_audit("Towers2", "wave3_t2_all", &payload, certs.len()) else {
        eprintln!("skipping live Lean Towers2 audit: prebuilt .olean / lean not available");
        return;
    };
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "Lean Towers2.audit failed:\nstdout:\n{stdout}\nstderr:\n{stderr}\npayload:\n{payload}"
    );
    assert!(
        stdout.contains(&format!("Verified {} Towers2 divergences", certs.len())),
        "unexpected stdout: {stdout}"
    );
}

#[test]
fn towers2_blc_and_strict_audit_rejections() {
    let c_m = find_towers2(112_762_809).expect("MaxDrop target");
    let c_f = find_towers2(FLIP_TARGET).expect("Flip target");
    let c_c = find_towers2(CF_TARGET).expect("CF target");
    let b_m = c_m.format_blc("112762809");
    let b_f = c_f.format_blc("182655441");
    let b_c = c_c.format_blc("165275433");
    let script = format!(
        concat!(
            "import Theory.Towers2\n",
            "def dec (s : String) : Option Limb.Trap.Term := s.toNat?.bind Limb.Theory.Schemes.readLid\n",
            "def main : IO Unit := do\n",
            "  unless (Limb.Theory.Towers2.verifyBlcTowers2Line dec \"{b_m}\").isSome do throw (IO.userError \"BT2 M failed\")\n",
            "  unless (Limb.Theory.Towers2.verifyBlcTowers2Line dec \"{b_f}\").isSome do throw (IO.userError \"BT2 F failed\")\n",
            "  unless (Limb.Theory.Towers2.verifyBlcTowers2Line dec \"{b_c}\").isSome do throw (IO.userError \"BT2 C failed\")\n",
            "  IO.println \"BT2_OK\"\n"
        ),
        b_m = b_m,
        b_f = b_f,
        b_c = b_c,
    );
    let Some(out) = run_lean_script("bt2_check", &script) else {
        eprintln!("skipping live Lean BT2 check: prebuilt .olean / lean not available");
        return;
    };
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).contains("BT2_OK"),
        "BT2 check failed:\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    // Empty audit (expected == 0) must reject.
    let empty = run_audit("Towers2", "t2_empty", "", 0).expect("lean available");
    assert!(!empty.status.success(), "empty audit must fail");

    // Duplicate LID must reject.
    let dup_payload = format!("{}\n{}\n", c_m.format_lean(), c_m.format_lean());
    let dup = run_audit("Towers2", "t2_dup", &dup_payload, 2).expect("lean available");
    assert!(!dup.status.success(), "duplicate audit must fail");

    // Unsorted LIDs must reject.
    let unsort_payload = format!("{}\n{}\n", c_f.format_lean(), c_m.format_lean());
    let unsort = run_audit("Towers2", "t2_unsort", &unsort_payload, 2).expect("lean available");
    assert!(!unsort.status.success(), "unsorted audit must fail");
}

#[test]
fn towers2_rejects_normal_terms_fast() {
    for &n in NORMAL_LIDS {
        let t0 = Instant::now();
        assert!(
            find_towers2(n).is_none(),
            "normal LID {n} must not be proved by find_towers2"
        );
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert!(ms < 50.0, "normal LID {n} took {ms:.2}ms >= 50ms");
    }
}
