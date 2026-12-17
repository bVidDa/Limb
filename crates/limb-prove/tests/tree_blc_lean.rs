//! End-to-end arbitrary-term `prove_tree` + live Lean 4.37.0 `BlcVerify.lean` verification
//! covering `> 60`-bit and `> 200`-bit terms across `BN`, `B` (curated, extended, periodic),
//! `BH`, `BR`, `BP`, `BA`, `BS`, plus rejection of tampered and normalizing terms.

use limb_codec::{blc, lambda::parse_lam, lid, Node};
use limb_prove::extended_tables::extended_tables;
use limb_prove::patterns::{find_pattern, PatternCert, PatternKind};
use limb_prove::rates::{find_rate, RateCert};
use limb_prove::routes::{RouteArena, RouteKind, RouteMode, RouteOutcome};
use limb_prove::schemes::find_scheme_nodes;
use limb_prove::trap::ProofKind;
use limb_prove::tree::{prove_tree, TableCatalog, TreeCert, TreeProof, TreeProveOpts};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};

fn limb_verify_exe() -> Option<PathBuf> {
    let exe = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .join("target")
        .join("lean")
        .join(if cfg!(windows) {
            "limb_verify.exe"
        } else {
            "limb_verify"
        });
    if exe.exists() {
        return Some(exe);
    }
    if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
        panic!("missing compiled Lean verifier at {}", exe.display());
    }
    None
}

fn verify_blc_stream(payload: &str, expected: Option<usize>) -> Option<Output> {
    let exe = limb_verify_exe()?;
    let mut cmd = Command::new(exe);
    cmd.arg("blc").arg("-");
    if let Some(n) = expected {
        cmd.arg(n.to_string());
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn limb_verify");
    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(payload.as_bytes())
        .expect("write payload");
    Some(child.wait_with_output().expect("wait limb_verify"))
}

fn assert_lean_accepts(label: &str, payload: &str, expected: usize) {
    let Some(out) = verify_blc_stream(&format!("{payload}\n"), Some(expected)) else {
        return;
    };
    assert!(
        out.status.success(),
        "{label} rejected by Lean:\nstdout: {}\nstderr: {}\npayload:\n{payload}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn assert_lean_rejects(label: &str, payload: &str) {
    let Some(out) = verify_blc_stream(&format!("{payload}\n"), None) else {
        return;
    };
    assert!(
        !out.status.success(),
        "{label} was UNEXPECTEDLY ACCEPTED by Lean:\nstdout: {}\npayload:\n{payload}",
        String::from_utf8_lossy(&out.stdout),
    );
}

fn wrap_lams(n: usize, body: &str) -> (Vec<Node>, String) {
    let mut src = String::with_capacity(n * 4 + body.len());
    for _ in 0..n {
        src.push_str(r"\a. ");
    }
    src.push_str(body);
    let tree = parse_lam(&src).expect("valid lambda term");
    let bits = blc::format_blc(&tree).expect("valid BLC");
    (tree, bits)
}

fn lid_tree_and_blc(n: u64) -> (Vec<Node>, String) {
    let mut tree = Vec::new();
    lid::decode(n, 0, &mut tree).expect("decode LID");
    let bits = blc::format_blc(&tree).expect("format BLC");
    (tree, bits)
}

#[test]
fn lean_verifies_bn_and_b_curated_extended_periodic_wide_terms() {
    let opts = TreeProveOpts::default();

    // BN: > 60-bit and > 200-bit normalizing terms.
    for lams in [30usize, 105] {
        let (tree, bits) = wrap_lams(lams, r"(\x. x) (\y. y)");
        assert!(bits.len() > if lams == 30 { 60 } else { 200 });
        match prove_tree(&tree, &opts) {
            TreeProof::Normal {
                steps: 1,
                cert: Some(c),
                ..
            } => {
                let payload = c.format_blc(&bits);
                assert!(payload.starts_with("BN "));
                assert_lean_accepts(&format!("BN({lams})"), &payload, 1);
            }
            other => panic!("expected Normal with BN cert, got {other:?}"),
        }
    }

    // B (curated table): > 60-bit and > 200-bit (> 96 TermOps wide fallback) Omega terms.
    for lams in [25usize, 100] {
        let (tree, bits) = wrap_lams(lams, r"(\x. x x) (\x. x x)");
        assert!(bits.len() > if lams == 25 { 60 } else { 200 });
        match prove_tree(&tree, &opts) {
            TreeProof::Divergent { cert } => {
                let payload = cert.format_blc(&bits);
                assert!(payload.contains(&format!("B {bits} ")));
                assert_lean_accepts(&format!("B-curated({lams})"), &payload, 1);
            }
            other => panic!("expected Divergent for wide Omega({lams}), got {other:?}"),
        }
    }

    // B (periodic complete development): > 60-bit and > 200-bit terms.
    for lams in [25usize, 100] {
        let (_, bits) = wrap_lams(lams, r"(\x. x x) (\x. x x)");
        let cert = TreeCert::TableOrPeriodic {
            catalog: TableCatalog::Curated,
            rounds: 0,
            kind: ProofKind::Periodic(1),
            paths: Vec::new(),
        };
        let payload = cert.format_blc(&bits);
        assert_eq!(payload, format!("B {bits} 0 -1"));
        assert_lean_accepts(&format!("B-periodic({lams})"), &payload, 1);
    }

    // B (extended 2,000-table catalog): verify a real extended table entry on > 60-bit Omega.
    let ext = extended_tables();
    assert_eq!(ext.len(), 2000);
    let (_, bits68) = wrap_lams(25, r"(\x. x x) (\x. x x)");
    let ext_cert = TreeCert::TableOrPeriodic {
        catalog: TableCatalog::Extended,
        rounds: 0,
        kind: ProofKind::Table(0),
        paths: Vec::new(),
    };
    assert_lean_accepts("B-extended(68b)", &ext_cert.format_blc(&bits68), 1);
}

#[test]
fn lean_verifies_bh_br_bp_ba_bs_across_wide_and_canonical_terms() {
    // BH (> 60-bit and > 200-bit) via RouteArena::load_nodes.
    for lams in [25usize, 100] {
        let (tree, bits) = wrap_lams(lams, r"(\x. x x) (\x. x x)");
        let mut arena = RouteArena::default();
        let root = arena.load_nodes(&tree).expect("load BH tree");
        let RouteOutcome::Route(route) = arena
            .find(0, root, RouteMode::HeadLinear, 64, 512, &[])
            .expect("BH route")
        else {
            panic!("expected RouteOutcome::Route");
        };
        assert_eq!(route.kind, RouteKind::Head);
        let payload = TreeCert::Route(route).format_blc(&bits);
        assert!(payload.starts_with("BH "));
        assert_lean_accepts(&format!("BH({lams})"), &payload, 1);
    }

    // BR (> 60-bit and > 200-bit) via RouteArena::load_nodes.
    for lams in [25usize, 100] {
        let (tree, bits) = wrap_lams(lams, r"(\x y. x x) (\x y. x x)");
        assert!(bits.len() > if lams == 25 { 60 } else { 200 });
        let mut arena = RouteArena::default();
        let root = arena.load_nodes(&tree).expect("load BR tree");
        let RouteOutcome::Route(route) = arena
            .find(0, root, RouteMode::BestFirst, 64, 512, &[])
            .expect("BR route")
        else {
            panic!("expected RouteOutcome::Route");
        };
        assert_eq!(route.kind, RouteKind::Recurrence);
        let payload = TreeCert::Route(route).format_blc(&bits);
        assert!(payload.starts_with("BR "));
        assert_lean_accepts(&format!("BR({lams})"), &payload, 1);
    }

    // BP: > 60-bit and > 200-bit (empty rules, NO trailing space!) + canonical non-empty DAG rules.
    for lams in [25usize, 100] {
        let (_, bits) = wrap_lams(lams, r"(\x. x x) (\x. x x)");
        let pat = PatternCert {
            lid: 0,
            kind: PatternKind::Head,
            before: vec![1; lams],
            stem: Vec::new(),
            cycle: vec![0],
            rules: Vec::new(),
        };
        let payload = TreeCert::Pattern(pat).format_blc(&bits);
        assert!(!payload.ends_with(' '), "BP must not have trailing space");
        assert_lean_accepts(&format!("BP-empty-rules({lams})"), &payload, 1);
    }
    let (_, pat_bits) = lid_tree_and_blc(100_809_177);
    let pat_cert = find_pattern(100_809_177, false).expect("pattern cert for 100809177");
    assert!(!pat_cert.rules.is_empty());
    assert_lean_accepts(
        "BP-dag-rules(100809177)",
        &TreeCert::Pattern(pat_cert).format_blc(&pat_bits),
        1,
    );

    // BA: > 60-bit and > 200-bit affine-rate wrappers + canonical LID 5_877_801.
    for lams in [20usize, 90] {
        let (_, bits) = wrap_lams(lams, r"(\x. x (\y. x y)) (\x. x (\y. x y))");
        assert!(bits.len() > if lams == 20 { 60 } else { 200 });
        let rate = RateCert {
            lid: 0,
            pre: Vec::new(),
            lams,
            extra: 0,
            p: 0,
            a: 1,
            b: 0,
        };
        assert_lean_accepts(
            &format!("BA({lams})"),
            &TreeCert::Rate(rate).format_blc(&bits),
            1,
        );
    }
    let (_, rate_bits) = lid_tree_and_blc(5_877_801);
    let rate_cert = find_rate(5_877_801, 6).expect("rate cert for 5877801");
    assert_lean_accepts(
        "BA(5877801)",
        &TreeCert::Rate(rate_cert).format_blc(&rate_bits),
        1,
    );

    // BS: > 60-bit and > 200-bit H schemes via `find_scheme_nodes`, plus R and multi-phase H.
    for lams in [20usize, 90] {
        let (tree, bits) = wrap_lams(lams, r"(\x y. x x (y y)) (\x y. x x (y y)) (\z. z)");
        assert!(bits.len() > if lams == 20 { 60 } else { 200 });
        let sc = find_scheme_nodes(&tree, 64, 2048, false).expect("BS H scheme");
        let payload = TreeCert::Scheme(sc).format_blc(&bits);
        assert!(payload.starts_with("BS H "));
        assert_lean_accepts(&format!("BS-H({lams})"), &payload, 1);
    }
    let (r_tree, r_bits) = lid_tree_and_blc(86_857_281);
    let r_sc = find_scheme_nodes(&r_tree, 64, 2048, false).expect("BS R scheme");
    assert_lean_accepts(
        "BS-R(86857281)",
        &TreeCert::Scheme(r_sc).format_blc(&r_bits),
        1,
    );

    let (mp_tree, mp_bits) = lid_tree_and_blc(13_927_852_403);
    let mp_sc = find_scheme_nodes(&mp_tree, 64, 2048, true).expect("BS multi-phase H scheme");
    assert_lean_accepts(
        "BS-multiphase(13927852403)",
        &TreeCert::Scheme(mp_sc).format_blc(&mp_bits),
        1,
    );
}

#[test]
fn lean_rejects_tampered_and_normal_certificates_and_prove_tree_is_sound() {
    let (_, norm68) = wrap_lams(29, r"(\x. x) (\y. y)");
    let omega_blc = "010001101000011010";
    let omega_t = "T 1 0 1 0 -1 0 0 1 1 0 1 2 2 2 1";

    // Reject tampered / normalizing claims across every tag.
    assert_lean_rejects("BN-wrong-target", &format!("BN {norm68} 0010 r"));
    assert_lean_rejects("BN-omega-claimed-normal", &format!("BN {omega_blc} - r"));
    assert_lean_rejects(
        "B-normal-claimed-table",
        &format!("{omega_t}\nB {norm68} 0 0"),
    );
    assert_lean_rejects("B-normal-claimed-periodic", &format!("B {norm68} 0 -1"));
    assert_lean_rejects("BH-normal-claimed-route", &format!("BH {norm68} 0 r"));
    assert_lean_rejects("BR-normal-claimed-route", &format!("BR {norm68} 0 r"));
    assert_lean_rejects("BP-normal-claimed-pattern", &format!("BP {norm68} H - - 0"));
    assert_lean_rejects(
        "BA-normal-claimed-rate",
        &format!("BA {norm68} - 29 0 0 1 0"),
    );
    assert_lean_rejects(
        "BS-normal-claimed-scheme",
        &format!("BS H {norm68} - r r aallaav1v1av0v0llaav1v1av0v0v0 lv0 r0,r r av0v0"),
    );
    assert_lean_rejects(
        "duplicate-blc",
        &format!("B {omega_blc} 0 -1\nB {omega_blc} 0 -1"),
    );

    // Soundness of `prove_tree`: never returns `Divergent` on normalizing terms, even under tiny budgets.
    let tiny = TreeProveOpts {
        max_steps: 1,
        max_nodes: 8,
        grammar_work: 2048,
        ..TreeProveOpts::default()
    };
    for lid in [0u64, 1, 2, 13, 17, 21_185, 951_705] {
        let (tree, _) = lid_tree_and_blc(lid);
        assert!(
            !matches!(prove_tree(&tree, &tiny), TreeProof::Divergent { .. }),
            "soundness violation: proved normalizing LID {lid} divergent"
        );
    }

    // Symbolic BB_lambda(35) = 3^27 = 7625597484987 and compact grammar normalizer.
    let bb35 = parse_lam(r"((\x. x x) (\f x. f (f (f x)))) (\f x. f (f (f x)))").unwrap();
    match prove_tree(
        &bb35,
        &TreeProveOpts {
            max_steps: 64,
            ..TreeProveOpts::default()
        },
    ) {
        TreeProof::NormalSymbolic { symbol, .. } => {
            assert_eq!(symbol.label(), "N(7625597484987)");
        }
        other => panic!("expected NormalSymbolic for 3^27, got {other:?}"),
    }

    let (compact_tree, _) = lid_tree_and_blc(50_118_297);
    match prove_tree(
        &compact_tree,
        &TreeProveOpts {
            max_steps: 8,
            max_nodes: 32,
            ..TreeProveOpts::default()
        },
    ) {
        TreeProof::NormalCompact { method, .. } => assert_eq!(method, "passive"),
        other => panic!("expected NormalCompact for 50118297, got {other:?}"),
    }
}
