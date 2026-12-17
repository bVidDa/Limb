//! Live automated verification of Wave 3 Generalized Indexed Safe Marking Theory:
//! - Closes ALL 4 remaining `< 100M` open LIDs (`28228617`, `38700297`, `70571529`, `99145737`)
//! - Closes BLC 40b #3 (`113554665`) in 0 pre-steps
//! - Closes 11 `< 200M` K-unwrapping tower & λI holdouts (16/43 total `< 200M` open LIDs)
//! - Verifies ALL 16 emitted certs live in Lean 4 via `Limb.Theory.IndexedMarks.audit`
//! - Verifies `verifyBlcIndexedLine` (`BIx`) and strict `audit` rejection (empty/dup/unsorted)
//! - Rejects normal LIDs and satisfies bounded latency smoke test on stubborn LIDs.

use limb_codec::lid;
use limb_prove::indexed_marks::{
    find_indexed_mark, find_indexed_mark_nodes, format_indexed_mark_batch, IndexedMarkCert,
};
use rayon::prelude::*;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Instant;

const OPEN_100M: &[u64] = &[28_228_617, 38_700_297, 70_571_529, 99_145_737];
const BLC_40B_3: u64 = 113_554_665;
const TOWERS_200M: &[u64] = &[
    111_414_633,
    111_414_825,
    115_115_937,
    115_115_985,
    120_790_017,
    124_353_825,
    127_049_517,
    148_085_289,
    151_269_561,
    157_172_841,
    169_372_089,
];
const NORMAL_LIDS: &[u64] = &[0, 1, 2, 13, 17, 21_185, 951_705, 623_394_177, 623_394_225];
const STUBBORN_LIDS: &[u64] = &[
    115_115_937,
    111_414_633,
    123_607_329,
    169_647_081,
    275_369_577,
];

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn ensure_indexed_olean(root: &Path, olean_dir: &Path) -> bool {
    let olean = olean_dir.join("Theory").join("IndexedMarks.olean");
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
        .arg(root.join("lean").join("Theory").join("IndexedMarks.lean"))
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
    if !ensure_indexed_olean(&root, &olean_dir) {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!("failed to compile Theory/IndexedMarks.lean");
        }
        return None;
    }
    let tmp_dir = std::env::temp_dir().join("limb_indexed_marks_lean");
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

fn run_indexed_audit(name: &str, payload: &str, expected: usize) -> Option<Output> {
    let tmp_dir = std::env::temp_dir().join("limb_indexed_marks_lean");
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let data_file = tmp_dir.join(format!("{name}.txt"));
    fs::write(&data_file, payload).expect("write cert batch");
    let escaped = data_file.to_string_lossy().replace('\\', "/");
    let script = format!(
        "import Theory.IndexedMarks\ndef main : IO Unit := do\n  let s ← Limb.Verify.openStream \"{escaped}\"\n  Limb.Theory.IndexedMarks.audit s {expected}\n"
    );
    let out = run_lean_script(name, &script);
    let _ = fs::remove_file(&data_file);
    out
}

#[test]
fn indexed_marks_closes_all_targets_and_verifies_in_lean() {
    let mut targets: Vec<u64> = Vec::new();
    targets.extend_from_slice(OPEN_100M);
    targets.push(BLC_40B_3);
    targets.extend_from_slice(TOWERS_200M);
    targets.sort_unstable();
    targets.dedup();

    let results: Vec<(u64, Option<IndexedMarkCert>, f64)> = targets
        .par_iter()
        .map(|&n| {
            let t0 = Instant::now();
            let hit = find_indexed_mark(n);
            (n, hit, t0.elapsed().as_secs_f64() * 1000.0)
        })
        .collect();
    let mut certs: Vec<IndexedMarkCert> = Vec::new();
    let mut missed: Vec<u64> = Vec::new();
    for (n, hit, ms) in results {
        match hit {
            Some(c) => {
                eprintln!("PROVED {n:>10} in {ms:>6.1}ms: {}", c.format_lean());
                if n == BLC_40B_3 {
                    assert!(
                        c.pre.is_empty(),
                        "BLC 40b #3 (113554665) must prove in 0 pre-steps"
                    );
                }
                certs.push(c);
            }
            None => {
                eprintln!("MISSED {n:>10} in {ms:>6.1}ms");
                missed.push(n);
            }
        }
    }
    assert!(
        missed.is_empty(),
        "failed to prove required targets: {missed:?}"
    );

    // Also test find_indexed_mark_nodes on BLC 40b #3 and Tag I targets.
    let mut tree = Vec::new();
    for &n in &[BLC_40B_3, 38_700_297, 70_571_529] {
        lid::decode(n, 0, &mut tree).expect("decode lid");
        assert!(
            find_indexed_mark_nodes(&tree).is_some(),
            "find_indexed_mark_nodes failed on {n}"
        );
    }

    let batch = format_indexed_mark_batch(&certs);
    let Some(out) = run_indexed_audit("all_targets", &batch, certs.len()) else {
        eprintln!("skipping live Lean IndexedMarks audit: prebuilt .olean / lean not available");
        return;
    };
    assert!(
        out.status.success(),
        "Lean audit failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains(&format!(
            "Verified {} indexed-mark divergences",
            certs.len()
        )),
        "unexpected Lean audit output: {stdout}"
    );

    // Check BIx format via verifyBlcIndexedLine on both Tag R and Tag I certs.
    let mut bix_checks = String::from(
        "import Theory.IndexedMarks\nopen Limb.Theory.IndexedMarks in\ndef main : IO Unit := do\n",
    );
    for c in [&certs[0], &certs[1], &certs[2]] {
        let line = c.format_blc(&c.lid.to_string());
        bix_checks.push_str(&format!(
            "  let some _ := verifyBlcIndexedLine (fun s => s.toNat?.bind Limb.Theory.Schemes.readLid) \"{line}\" | throw (IO.userError \"BIx rejected: {line}\")\n"
        ));
    }
    bix_checks.push_str("  IO.println \"BIx OK\"\n");
    let bix_out = run_lean_script("bix_check", &bix_checks).expect("lean available");
    assert!(
        bix_out.status.success(),
        "verifyBlcIndexedLine failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&bix_out.stdout),
        String::from_utf8_lossy(&bix_out.stderr)
    );
}

#[test]
fn indexed_marks_audit_rejects_empty_duplicates_and_unsorted() {
    // Empty file with expected == 0 must be rejected.
    let Some(empty_out) = run_indexed_audit("reject_empty", "", 0) else {
        eprintln!(
            "skipping live Lean IndexedMarks rejection audit: prebuilt .olean / lean not available"
        );
        return;
    };
    assert!(
        !empty_out.status.success(),
        "audit must reject expected == 0"
    );

    let c1 = find_indexed_mark(28_228_617).expect("prove 28228617");
    let c2 = find_indexed_mark(113_554_665).expect("prove 113554665");

    // Duplicate LID must be rejected.
    let dup = format!("{}\n{}\n", c1.format_lean(), c1.format_lean());
    let dup_out = run_indexed_audit("reject_dup", &dup, 2).expect("lean available");
    assert!(
        !dup_out.status.success(),
        "audit must reject duplicate LIDs"
    );

    // Unsorted LIDs must be rejected.
    let unsorted = format!("{}\n{}\n", c2.format_lean(), c1.format_lean());
    let uns_out = run_indexed_audit("reject_unsorted", &unsorted, 2).expect("lean available");
    assert!(!uns_out.status.success(), "audit must reject unsorted LIDs");
}

#[test]
fn indexed_marks_rejects_normal_terms() {
    NORMAL_LIDS.par_iter().for_each(|&n| {
        assert!(
            find_indexed_mark(n).is_none(),
            "soundness breach: normal LID {n} received an indexed-mark cert!"
        );
    });
}

#[test]
#[ignore = "stubborn latency benchmark (up to 120s); run explicitly with --ignored"]
fn indexed_marks_latency_smoke_on_stubborn_lids() {
    for &n in STUBBORN_LIDS {
        let t0 = Instant::now();
        let res = find_indexed_mark(n);
        let ms = t0.elapsed().as_millis();
        eprintln!(
            "STUBBORN {n:>10}: {:>4}ms ({})",
            ms,
            if res.is_some() { "PROVED" } else { "open" }
        );
        assert!(
            ms < 120_000,
            "latency budget exceeded on stubborn LID {n}: {ms} ms >= 120000 ms"
        );
    }
}
