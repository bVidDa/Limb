//! Live Lean 4.36.0 native verifier (`target/lean/limb_verify.exe`) integration tests
//! covering the 3 formerly hanging table-231 depth-25 LIDs, golden regular & `with_paths`
//! certificates, negative rejection, and the frozen Wave 1 fast-prover APIs.

use limb_codec::lid;
use limb_prove::cert::{CertBatch, DivergenceCert};
use limb_prove::fast::{Plan, Scratch};
use limb_prove::queue::{Queue, QueueConfig};
use limb_prove::routes::{find_fast_chain, RouteKind, RouteMode, RouteOutcome};
use limb_prove::tables;
use limb_prove::trap::{prove_rigid_divergence, ProofKind};
use std::collections::HashSet;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::time::Instant;

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn verifier_exe() -> Option<PathBuf> {
    let exe_name = if cfg!(windows) {
        "limb_verify.exe"
    } else {
        "limb_verify"
    };
    let path = workspace_root().join("target").join("lean").join(exe_name);
    path.exists().then_some(path)
}

fn run_limb_verify(args: &[&str], stdin_data: &str) -> (bool, String, String, f64) {
    let exe = verifier_exe().expect("target/lean/limb_verify.exe must exist");
    let t0 = Instant::now();
    let mut child = Command::new(&exe)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn limb_verify");
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(stdin_data.as_bytes())
            .expect("write stdin to limb_verify");
    }
    let output = child.wait_with_output().expect("wait limb_verify");
    let elapsed = t0.elapsed().as_secs_f64();
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    (output.status.success(), stdout, stderr, elapsed)
}

#[test]
fn table231_depth25_and_golden_certs_verify_fast_in_lean() {
    let Some(_) = verifier_exe() else {
        return;
    };

    let mut batch = CertBatch::default();
    let mut seen: HashSet<u64> = HashSet::new();

    // 1. The 3 formerly hanging table-231 depth-25 with_paths certificates.
    for (lid, paths) in [
        (
            690_384_465u64,
            ["r", "r", "r10010001", "r10010001", "r10010001"],
        ),
        (
            827_226_513u64,
            ["r", "r", "r10001001", "r10001001", "r10001001"],
        ),
        (
            960_942_609u64,
            ["r", "r", "r10000101", "r10000101", "r10000101"],
        ),
    ] {
        seen.insert(lid);
        batch.divergences.push(DivergenceCert {
            lid,
            rounds: 0,
            kind: ProofKind::Table(231),
            paths: paths.into_iter().map(str::to_owned).collect(),
        });
    }

    // 2. Live with_paths table certificate generated via BestFirst (5293 -> 1 step -> Omega).
    let bf = find_fast_chain(
        5293,
        &[(RouteMode::BestFirst, 32, 64)],
        &tables::catalog()[..4],
    )
    .expect("BestFirst table cert for 5293");
    let RouteOutcome::Table(bf_cert) = bf else {
        panic!("expected BestFirst Table outcome for 5293");
    };
    assert!(!bf_cert.paths.is_empty());
    seen.insert(bf_cert.lid);
    batch.divergences.push(bf_cert);

    // 3. Live rigid-Omega certificate via prove_rigid_divergence (880599).
    let rigid = prove_rigid_divergence(880_599, 6, 8192).expect("rigid Omega cert for 880599");
    assert_eq!(rigid.kind, ProofKind::Periodic(1));
    assert!(!rigid.paths.is_empty());
    seen.insert(rigid.lid);
    batch.divergences.push(rigid);

    // 4. Golden regular & deep C certs via Scratch::find_nodes / Scratch::find_deep.
    let plan = Plan::catalog_default(3, 32);
    let mut scratch = Scratch::default();
    let mut tree = Vec::new();
    for lid in [441u64, 1521, 3033, 735_273, 397_160_083, 974_332_833] {
        if !seen.insert(lid) {
            continue;
        }
        lid::decode(lid, 0, &mut tree).expect("decode golden lid");
        let proof = scratch
            .find_nodes(&tree, &plan, false)
            .or_else(|| scratch.find_deep(lid, &plan, 256, 8192))
            .unwrap_or_else(|| panic!("expected fast/deep proof for golden LID {lid}"));
        batch.divergences.push(proof.into_cert(lid));
    }

    // 5. All Queue certificates in [0, 10_000) to exercise Tier-1 fastCheck at scale.
    let queue = Queue::with_default_plan(QueueConfig::default(), vec![]);
    let chunk = queue.process_range(0, 10_000).expect("queue [0, 10_000)");
    for (lid, proof) in chunk.certificates {
        if seen.insert(lid) {
            batch.divergences.push(proof.into_cert(lid));
        }
    }

    let cert_text = batch.format_lean().expect("format cert batch");
    let expected = batch.total().to_string();
    let (ok, stdout, stderr, elapsed) =
        run_limb_verify(&["certs", "-", "1000000000", &expected], &cert_text);
    assert!(
        ok,
        "limb_verify rejected valid batch:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("Lean 4.36.0 verified:"),
        "unexpected stdout: {stdout}"
    );
    assert!(
        elapsed < 1.0,
        "expected < 1.0s verification, took {elapsed:.3}s for {expected} certs"
    );

    // 6. Soundness negative check: normalizing LID 21185 MUST be rejected under table 231.
    let bad_batch = format!(
        "{}\nC 21185 0 0\n",
        tables::format_lean_table(&tables::catalog()[231])
    );
    let (bad_ok, _, _, _) = run_limb_verify(&["certs", "-", "100000", "1"], &bad_batch);
    assert!(!bad_ok, "limb_verify MUST reject invalid C cert for 21185");
}

#[test]
fn frozen_fast_apis_and_single_arena_chain() {
    let plan = Plan::catalog_default(3, 32);
    let mut scratch = Scratch::default();
    let mut tree = Vec::new();

    // find_nodes matches find across [0, 2048) and landmarks.
    for lid in (0..2048u64).chain([21_185, 735_273, 951_705, 974_332_833]) {
        lid::decode(lid, 0, &mut tree).expect("decode lid");
        assert_eq!(
            scratch.find_nodes(&tree, &plan, true),
            scratch.find(lid, &plan, true),
            "short find_nodes mismatch on LID {lid}"
        );
        let full = scratch.find(lid, &plan, false);
        assert_eq!(
            scratch.find_nodes(&tree, &plan, false),
            full,
            "full find_nodes mismatch on LID {lid}"
        );
        if scratch.find_nodes(&tree, &plan, true).is_none() {
            assert_eq!(
                scratch.find_tier2_nodes(&tree, &plan).is_some(),
                full.is_some(),
                "tier2 coverage mismatch on LID {lid}"
            );
        }
    }

    // find_deep proves known divergent LIDs and rejects normalizing LIDs.
    for lid in [441u64, 735_273, 974_332_833] {
        assert!(
            scratch.find_deep(lid, &plan, 256, 8192).is_some(),
            "find_deep failed on LID {lid}"
        );
    }
    for lid in [0u64, 1, 2, 21_185, 951_705] {
        assert!(
            scratch.find_deep(lid, &plan, 256, 8192).is_none(),
            "find_deep soundness bug on normal LID {lid}"
        );
    }

    // prove_rigid_divergence proves Omega variants and rejects normals.
    for lid in [441u64, 5293, 880_599] {
        assert!(prove_rigid_divergence(lid, 6, 8192).is_some());
    }
    for lid in [0u64, 1, 21_185, 951_705] {
        assert!(prove_rigid_divergence(lid, 6, 8192).is_none());
    }

    // find_fast_chain shares a single RouteArena across strategies.
    let steps = [
        (RouteMode::HeadLinear, 48, 1024),
        (RouteMode::LightLinear, 48, 1024),
        (RouteMode::BestFirst, 32, 512),
    ];
    let r1 = find_fast_chain(7_349_841, &steps, tables::catalog()).expect("recurrence 7349841");
    assert!(matches!(
        r1,
        RouteOutcome::Route(c) if c.kind == RouteKind::Recurrence
    ));
    for lid in [0u64, 21_185, 951_705] {
        assert!(find_fast_chain(lid, &steps, tables::catalog()).is_none());
    }
}
