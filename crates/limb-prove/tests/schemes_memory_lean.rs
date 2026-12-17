//! Parametric scheme prover (`schemes.rs`), WHNF divergence memory (`memory.rs`),
//! and live Lean 4.37.0 kernel roundtrip verification via `lean/Audit.lean`.

use limb_prove::memory::DivergenceMemory;
use limb_prove::schemes::{
    find_scheme, find_scheme_with_opts, format_scheme_batch, SchemeCert, SchemeMode,
};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn run_lean_audit_raw(args: &[&str], stdin_data: &str) -> Option<Output> {
    let root = workspace_root();
    let olean_dir = root.join("target").join("lean");
    if !olean_dir.join("Audit.olean").exists() {
        return None;
    }
    let audit_lean = root.join("lean").join("Audit.lean");
    let mut cmd = Command::new("lean");
    cmd.env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(&audit_lean)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().ok()?;
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(stdin_data.as_bytes())
            .expect("write stdin to lean");
    }
    Some(child.wait_with_output().expect("wait lean"))
}

fn run_lean_audit(args: &[&str], stdin_data: &str) -> Option<String> {
    let output = run_lean_audit_raw(args, stdin_data)?;
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(
        output.status.success(),
        "Lean Audit {:?} failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
        args
    );
    Some(stdout)
}

#[test]
fn golden_schemes_and_lean_roundtrip() {
    // Positive / normalizing terms and non-single-phase tower cases must return None.
    for lid in [0u64, 21_185, 951_705, 19_071_981, 31_498_029] {
        assert!(
            find_scheme(lid, 16, 1024).is_none(),
            "expected None for LID {lid}"
        );
    }

    // Golden single-phase schemes from esquemas.py & Schemes.lean (exact wire parity).
    let expected_golden = [
        (
            26_026_629u64,
            SchemeMode::H,
            "H 26026629 r r r aallaav1v1av0v0llaav1v1av0v0v0 lllaav1v1av0v0 r0,r r av0v0",
        ),
        (
            86_857_281u64,
            SchemeMode::R,
            "R 86857281 r,r r001 r aaalllav0aaav2v2lv2v2lllav0aaav2v2lv2v2v0lllav0aaav2v2lv2v2 lv2 r00,r0,r,r,r00100000,r0010000,r001000,r001000,r00100,r0010,r0010 r0011 lv3",
        ),
        (
            13_927_852_403u64,
            SchemeMode::H,
            "H 13927852403 - r r aallaav1v1av0v0llaav1v1av0v0v0 lv0 r0,r r av0v0",
        ),
    ];

    let mut certs: Vec<SchemeCert> = Vec::new();
    for &(lid, expected_mode, expected_line) in &expected_golden {
        let cert = find_scheme(lid, 16, 1024)
            .unwrap_or_else(|| panic!("expected parametric scheme for golden LID {lid}"));
        assert_eq!(cert.mode, expected_mode);
        assert_eq!(cert.format_lean(), expected_line);
        certs.push(cert);
    }

    // Range sweep over [0, 5000) (pasos=8, nodos=1024): 8 schemes (including 4761).
    let mut range_lids = Vec::new();
    for lid in 0..5_000u64 {
        if let Some(cert) = find_scheme(lid, 8, 1024) {
            range_lids.push(lid);
            certs.push(cert);
        }
    }
    assert_eq!(
        range_lids,
        vec![883, 1305, 3033, 3475, 3921, 3969, 4113, 4761]
    );

    // Growing-only mode (`allow_fixed = false`) retains strictly growing families
    // and rejects fixed-parameter schemes such as 883.
    assert!(find_scheme_with_opts(26_026_629, 16, 1024, false).is_some());
    assert!(find_scheme_with_opts(86_857_281, 16, 1024, false).is_some());
    assert!(find_scheme_with_opts(883, 16, 1024, false).is_none());

    // Live Lean 4.37.0 kernel verification of all 10 emitted schemes.
    let batch = format_scheme_batch(&certs);
    let expected = certs.len().to_string();
    if let Some(out) = run_lean_audit(&["schemes", "-", &expected], &batch) {
        assert!(
            out.contains(&format!("Verified {} divergence schemes", certs.len())),
            "unexpected Lean output: {out}"
        );
    }

    // Invalid scheme must be rejected by Lean 4.37.0.
    let bad = "H 0 - r r v0 lv0 - r v0\n";
    if let Some(output) = run_lean_audit_raw(&["schemes", "-", "1"], bad) {
        assert!(
            !output.status.success(),
            "expected Lean to reject invalid scheme"
        );
    }
}

#[test]
fn golden_divergence_memory_and_lean_roundtrip() {
    let mut mem = DivergenceMemory::new();
    assert!(mem.is_empty());

    // Exact sequence from memoria.py & Memory.lean:
    // 25347033 must stay None because 126124 is only F (¬HasNormalForm), not W (NoWHNF),
    // and 21185 normalizes.
    let lids = [441u64, 883, 21_020, 126_124, 25_347_033, 26_026_629, 21_185];
    for &lid in &lids {
        let entry = mem.propose(lid, 16, 1024, true);
        if lid == 25_347_033 || lid == 21_185 {
            assert!(
                entry.is_none(),
                "expected None for LID {lid}, got {entry:?}"
            );
        } else {
            assert!(
                entry.is_some(),
                "expected divergence memory entry for LID {lid}"
            );
        }
    }
    assert_eq!(mem.len(), 5);

    // Re-proposing an already-cached LID returns the same entry without duplicating rows.
    let e441 = mem.propose(441, 16, 1024, true).expect("cached 441");
    assert_eq!(mem.len(), 5);
    assert_eq!(e441.line, "S 441 r r");
    assert!(e441.head);
    assert_eq!(e441.source, None);

    let e883 = mem.get(883).expect("883 entry");
    assert_eq!(e883.line, "W 883 441 r r0");
    assert!(e883.head);
    assert_eq!(e883.source, Some(441));

    let e21020 = mem.get(21_020).expect("21020 entry");
    assert_eq!(e21020.line, "F 21020 441 r0 r");
    assert!(!e21020.head);
    assert_eq!(e21020.source, Some(441));

    let e126124 = mem.get(126_124).expect("126124 entry");
    assert_eq!(e126124.line, "F 126124 441 r01 r");
    assert!(!e126124.head);
    assert_eq!(e126124.source, Some(441));

    let e26m = mem.get(26_026_629).expect("26026629 entry");
    assert_eq!(
        e26m.line,
        "H 26026629 r r r aallaav1v1av0v0llaav1v1av0v0v0 lllaav1v1av0v0 r0,r r av0v0"
    );
    assert!(e26m.head);
    assert_eq!(e26m.source, None);

    // Zero-step cache-only lookup on a fresh memory seeded with 441.
    let mut cache_only = DivergenceMemory::new();
    assert!(cache_only.propose(441, 1, 1024, false).is_some());
    assert_eq!(
        cache_only
            .propose(883, 0, 1024, false)
            .expect("0-step W")
            .line,
        "W 883 441 r r0"
    );
    assert_eq!(
        cache_only
            .propose(126_124, 0, 1024, false)
            .expect("0-step F")
            .line,
        "F 126124 441 r01 r"
    );
    assert!(cache_only.propose(25_347_033, 0, 1024, false).is_none());
    assert!(cache_only.propose(21_185, 0, 1024, false).is_none());

    // Live Lean 4.37.0 audit of the golden memory batch.
    let batch = mem.format_lean();
    assert!(batch.starts_with("5\n"));
    if let Some(out) = run_lean_audit(&["memory", "-"], &batch) {
        assert!(
            out.contains("Memory verified: 5 entries (3 NoWHNF, 2 non-normalizing)"),
            "unexpected Lean output:\n{out}"
        );
    }

    // Sweep over [0, 5000) (pasos=8, nodos=1024, multiphase=true):
    // 12 entries (including 4761 and multiphase H/R), all audited live in Lean 4.37.0.
    let mut sweep = DivergenceMemory::new();
    for lid in 0..5_000u64 {
        sweep.propose(lid, 8, 1024, true);
    }
    assert_eq!(sweep.len(), 12);
    let heads = sweep.entries().iter().filter(|e| e.head).count();
    let non_heads = sweep.len() - heads;
    assert!(heads >= 10, "expected >= 10 NoWHNF entries, got {heads}");
    if let Some(out) = run_lean_audit(&["memory", "-"], &sweep.format_lean()) {
        assert!(
            out.contains(&format!(
                "Memory verified: 12 entries ({heads} NoWHNF, {non_heads} non-normalizing)"
            )),
            "unexpected Lean output:\n{out}"
        );
    }

    // Invalid memory row (normalizing 21185 claimed as S) must be rejected by Lean.
    let bad_mem = "1\nS 21185 r1 r1\n";
    if let Some(output) = run_lean_audit_raw(&["memory", "-"], bad_mem) {
        assert!(
            !output.status.success(),
            "expected Lean to reject invalid memory batch"
        );
    }
}
