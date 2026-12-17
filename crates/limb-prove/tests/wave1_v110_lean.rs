//! Wave 1 v1.1.0 end-to-end verification suite:
//! - All 4 normalizing 43-bit frontier terms (2 STLC `BT` + 2 EvenBlock `BE` with exact
//!   `SizeRank` separation of `BB_λ(43)` winner vs runner-up).
//! - All 4 normalizing 44-bit frontier terms (2 STLC `BT` + 2 IterateClasses).
//! - Dead-lambda peeling and required-position subterm extraction (`peel`, `BW`) on 43b/44b/1B.
//! - All 8 STLC 1B LIDs (incl. `822553413` via `BT G`) and 6 new IterateClasses 1B LIDs.
//! - Negative soundness checks on Ω and divergent 43b/44b/1B terms.
//! - Live Lean 4.37.0 verification of emitted `BT` and `BE` certificates.

use limb_codec::{blc, lid};
use limb_eval::grammar::{Budget, EvenBlockKind, SizeRank};
use limb_eval::Engine;
use limb_prove::iterate_classes::{prove_iterate_class_nodes, IteratePolicy};
use limb_prove::peel::{
    dead_outer_lams, find_required_closed_subterms, peel_dead_lams, ReqWrapCert,
};
use limb_prove::typed::{prove_simple_type_nodes, SimpleTypeCert};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BLC43_STLC_1: &str = "0100010110101000000111001110000101111011010";
const BLC43_STLC_2: &str = "0100011010000110011000000111001110000111010";
const BLC43_EB_WINNER: &str = "0100011010000110000101100000011100111010110";
const BLC43_EB_RUNNER: &str = "0100011010000101100000011100111010000110110";

const BLC44_STLC_1: &str = "01000101101010000001110000101111001111011010";
const BLC44_STLC_2: &str = "01000110100001100110000001110000101111011010";
const BLC44_IC_1: &str = "01000101011010101000011001100000011100111010";
const BLC44_IC_2: &str = "01000101101010000101100110000001110011101010";

const OMEGA_BLC: &str = "010001101000011010";

const STLC_1B_LIDS: &[u64] = &[
    280_291_785,
    291_361_977,
    822_553_413,
    866_788_809,
    868_623_945,
    913_753_017,
    975_139_665,
    975_139_809,
];

const NEW_IC_1B_LIDS: &[u64] = &[
    469_159_161,
    479_058_081,
    501_437_337,
    501_468_441,
    673_561_113,
    673_561_305,
];

const DIVERGENT_BLCS: &[&str] = &[
    OMEGA_BLC,
    "0001000101101010000001100101101100110001110", // 43b nf_flow
    "0001100100011010000110000111001011100011010", // 43b weight
    "0100011010000101100001011100011001110100010", // 43b relay
    "0100011010000110000101011100011001110100010", // 43b relay
    "0100011010000101100000000110010111101011010", // 43b open_both (divergent)
    "0100011010000110010110000000011110011101010", // 43b open_both (divergent)
];

const DIVERGENT_LIDS: &[u64] = &[441, 1521, 3033, 735_273, 181_875_897, 904_651_292];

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
        "Theory/SimpleTypes.lean",
        "Theory/SimpleTypes.olean",
    ) || !ensure_olean(
        &root,
        &olean_dir,
        "Theory/DecoratedChurch.lean",
        "Theory/DecoratedChurch.olean",
    ) {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!("failed to compile SimpleTypes.lean or DecoratedChurch.lean");
        }
        return None;
    }
    let tmp_dir = std::env::temp_dir().join("limb_wave1_v110_lean");
    fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let runner = tmp_dir.join(format!("{name}.lean"));
    fs::write(&runner, script).expect("write lean runner");
    let out = Command::new("lean")
        .env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(&runner)
        .output()
        .expect("invoke lean --run");
    Some(out)
}

#[test]
fn four_normalizing_43b_terms_and_bb43_size_rank() {
    let mut engine = Engine::default();
    let budget = Budget::default();

    // 1. Two 43b STLC terms (homogeneous tower, zero annotations).
    let t1 = blc::parse_blc(BLC43_STLC_1).unwrap();
    let c1 = prove_simple_type_nodes(&t1, 4).expect("43b STLC #1");
    assert_eq!(c1, SimpleTypeCert::Homogeneous { rounds: 1 });
    assert_eq!(
        c1.format_blc(BLC43_STLC_1),
        format!("BT H {BLC43_STLC_1} 1")
    );

    let t2 = blc::parse_blc(BLC43_STLC_2).unwrap();
    let c2 = prove_simple_type_nodes(&t2, 4).expect("43b STLC #2");
    assert_eq!(c2, SimpleTypeCert::Homogeneous { rounds: 3 });
    assert_eq!(
        c2.format_blc(BLC43_STLC_2),
        format!("BT H {BLC43_STLC_2} 3")
    );

    // 2. Two 43b EvenBlock terms + exact SizeRank separating BB_lambda(43) winner from runner-up.
    let w_tree = blc::parse_blc(BLC43_EB_WINNER).unwrap();
    let (w_sym, _) = engine
        .symbolic_tree(&w_tree, budget)
        .expect("43b EvenBlockPre winner");
    assert_eq!(w_sym.even_block(), Some(EvenBlockKind::Pre(1)));
    assert_eq!(
        w_sym.size_rank(),
        SizeRank::Hyper {
            arrows: 4,
            count: 4,
            dead_lams: 0,
        }
    );
    assert_eq!(w_sym.blc_bits(), None);
    assert_eq!(w_sym.blc_bits_lower_bound(), u64::MAX);

    let r_tree = blc::parse_blc(BLC43_EB_RUNNER).unwrap();
    let (r_sym, _) = engine
        .symbolic_tree(&r_tree, budget)
        .expect("43b EvenBlockPost runner-up");
    assert_eq!(r_sym.even_block(), Some(EvenBlockKind::Post));
    assert_eq!(
        r_sym.size_rank(),
        SizeRank::Hyper {
            arrows: 3,
            count: u64::MAX,
            dead_lams: 0,
        }
    );
    assert_eq!(r_sym.blc_bits(), None);

    // Winner strictly beats runner-up under total-order SizeRank!
    assert!(w_sym.size_rank() > r_sym.size_rank());
}

#[test]
fn four_normalizing_44b_terms() {
    let t1 = blc::parse_blc(BLC44_STLC_1).unwrap();
    let c1 = prove_simple_type_nodes(&t1, 4).expect("44b STLC #1");
    assert_eq!(c1, SimpleTypeCert::Homogeneous { rounds: 1 });

    let t2 = blc::parse_blc(BLC44_STLC_2).unwrap();
    let c2 = prove_simple_type_nodes(&t2, 4).expect("44b STLC #2");
    assert_eq!(c2, SimpleTypeCert::Homogeneous { rounds: 3 });

    let ic1 = blc::parse_blc(BLC44_IC_1).unwrap();
    let p1 = prove_iterate_class_nodes(&ic1).expect("44b IC #1");
    assert_eq!(p1.policy, IteratePolicy::Lazy);
    assert!(p1.invariants >= 1);

    let ic2 = blc::parse_blc(BLC44_IC_2).unwrap();
    let p2 = prove_iterate_class_nodes(&ic2).expect("44b IC #2");
    assert_eq!(p2.policy, IteratePolicy::Lazy);
    assert!(p2.invariants >= 1);
}

#[test]
fn stlc_and_iterate_classes_1b_lids() {
    let mut tree = Vec::new();
    for &id in STLC_1B_LIDS {
        lid::decode(id, 0, &mut tree).unwrap();
        let cert = prove_simple_type_nodes(&tree, 4)
            .unwrap_or_else(|| panic!("expected STLC proof for 1B LID {id}"));
        if id == 822_553_413 {
            assert!(
                matches!(cert, SimpleTypeCert::General { rounds: 3, .. }),
                "LID 822553413 should emit General STLC cert at k=3, got {cert:?}"
            );
        }
    }

    for &id in NEW_IC_1B_LIDS {
        lid::decode(id, 0, &mut tree).unwrap();
        let proof = prove_iterate_class_nodes(&tree)
            .unwrap_or_else(|| panic!("expected IterateClasses proof for 1B LID {id}"));
        assert!(proof.judgments > 0);
    }

    // Pure-beta check: C_0 = λf x. x is NOT a positive Church numeral (`N`), so `C_0 (λy. Ω)`
    // erases its closure argument cleanly to `I` instead of forming `P(λy. Ω)` (which would loop).
    let c0_lam_omega = blc::parse_blc(&format!("0100001000{OMEGA_BLC}")).unwrap();
    let c0_proof = prove_iterate_class_nodes(&c0_lam_omega)
        .expect("pure-beta C_0 (λy. Ω) must normalize via closure erasure");
    assert_eq!(c0_proof.policy, IteratePolicy::Lazy);
    assert_eq!(c0_proof.invariants, 0);
}

#[test]
fn peel_dead_lams_and_required_positions_43b_44b_1b() {
    // 1. Dead outer lambdas wrapping 43b winner & Ω.
    let wrapped_winner = format!("0000{BLC43_EB_WINNER}");
    let ww_tree = blc::parse_blc(&wrapped_winner).unwrap();
    assert_eq!(dead_outer_lams(&ww_tree), 2);
    let peeled = peel_dead_lams(&ww_tree, 2);
    assert_eq!(blc::format_blc(&peeled).unwrap(), BLC43_EB_WINNER);
    let mut engine = Engine::default();
    let (sym, _) = engine
        .symbolic_tree(&ww_tree, Budget::default())
        .expect("wrapped EvenBlockPre");
    assert_eq!(sym.even_block(), Some(EvenBlockKind::Pre(1)));
    assert_eq!(
        sym.size_rank(),
        SizeRank::Hyper {
            arrows: 4,
            count: 4,
            dead_lams: 2,
        }
    );

    // 2. Neutral spine extraction on λx. x Ω (required right child `r01` = Ω).
    let lam_x_omega = format!("000110{OMEGA_BLC}");
    let lxo_tree = blc::parse_blc(&lam_x_omega).unwrap();
    assert_eq!(dead_outer_lams(&lxo_tree), 0);
    let subs = find_required_closed_subterms(&lxo_tree, 2);
    let omega_hit = subs
        .iter()
        .find(|(pre, req, sub)| {
            pre.is_empty() && req == "r01" && blc::format_blc(sub).as_deref() == Some(OMEGA_BLC)
        })
        .expect("expected required closed subterm Ω at r01");
    let wrap = ReqWrapCert {
        pre_paths: omega_hit.0.clone(),
        req_path: omega_hit.1.clone(),
    };
    assert_eq!(
        wrap.format_blc(&lam_x_omega, "B 010001101000011010 0 -1"),
        format!("BW {lam_x_omega} - r01 | B {OMEGA_BLC} 0 -1")
    );

    // 3. 43b / 44b targets with 1-2 leftmost-outermost steps.
    let t43 = blc::parse_blc(BLC43_STLC_1).unwrap();
    let subs43 = find_required_closed_subterms(&t43, 2);
    assert!(
        subs43.iter().any(|(pre, _, _)| pre.len() == 1),
        "43b STLC #1 should expose required subterms after 1 step"
    );
    let t44 = blc::parse_blc(BLC44_IC_1).unwrap();
    let subs44 = find_required_closed_subterms(&t44, 2);
    assert!(!subs44.is_empty());

    // 4. 1B open LIDs with dead outer lambda (`904651292`) and neutral required subterms.
    let mut tree = Vec::new();
    lid::decode(904_651_292, 0, &mut tree).unwrap();
    assert_eq!(dead_outer_lams(&tree), 1);
    let peeled_1b = peel_dead_lams(&tree, 1);
    assert_eq!(dead_outer_lams(&peeled_1b), 0);
    let subs_1b = find_required_closed_subterms(&tree, 2);
    assert!(
        subs_1b
            .iter()
            .any(|(pre, req, sub)| pre.is_empty() && req == "r0" && *sub == peeled_1b),
        "LID 904651292 should yield peeled body at r0"
    );
    for id in [328_464_081u64, 659_301_777u64] {
        lid::decode(id, 0, &mut tree).unwrap();
        assert!(!find_required_closed_subterms(&tree, 2).is_empty());
    }
}

#[test]
fn negative_soundness_rejects_omega_and_divergers() {
    let mut engine = Engine::default();
    let budget = Budget::default();

    for &bits in DIVERGENT_BLCS {
        let tree = blc::parse_blc(bits).unwrap();
        assert!(
            prove_simple_type_nodes(&tree, 4).is_none(),
            "STLC soundness violation on divergent BLC {bits}"
        );
        assert!(
            prove_iterate_class_nodes(&tree).is_none(),
            "IterateClasses soundness violation on divergent BLC {bits}"
        );
        assert!(
            engine
                .symbolic_tree(&tree, budget)
                .and_then(|(s, _)| s.even_block())
                .is_none(),
            "EvenBlock soundness violation on divergent BLC {bits}"
        );
    }

    let mut tree = Vec::new();
    for &id in DIVERGENT_LIDS {
        lid::decode(id, 0, &mut tree).unwrap();
        assert!(
            prove_simple_type_nodes(&tree, 4).is_none(),
            "STLC soundness violation on divergent LID {id}"
        );
        assert!(
            prove_iterate_class_nodes(&tree).is_none(),
            "IterateClasses soundness violation on divergent LID {id}"
        );
        assert!(
            engine
                .symbolic_tree(&tree, budget)
                .and_then(|(s, _)| s.even_block())
                .is_none(),
            "EvenBlock soundness violation on divergent LID {id}"
        );
    }
}

#[test]
fn live_lean_verifies_emitted_bt_and_be_certs() {
    let mut bt_lines: Vec<String> = Vec::new();
    let mut be_lines: Vec<String> = Vec::new();

    // Collect BT certs from 43b, 44b, and all 8 STLC 1B LIDs (incl. 822553413 BT G).
    for &bits in &[BLC43_STLC_1, BLC43_STLC_2, BLC44_STLC_1, BLC44_STLC_2] {
        let tree = blc::parse_blc(bits).unwrap();
        let cert = prove_simple_type_nodes(&tree, 4).expect("STLC cert");
        bt_lines.push(cert.format_blc(bits));
    }
    let mut tree = Vec::new();
    for &id in STLC_1B_LIDS {
        lid::decode(id, 0, &mut tree).unwrap();
        let bits = blc::format_blc(&tree).unwrap();
        let cert = prove_simple_type_nodes(&tree, 4).expect("1B STLC cert");
        bt_lines.push(cert.format_blc(&bits));
    }
    // Also add K I (`BT G` at k=0).
    let ki_bits = "0100001100010";
    let ki_tree = blc::parse_blc(ki_bits).unwrap();
    let ki_cert = prove_simple_type_nodes(&ki_tree, 0).expect("K I general STLC cert");
    assert!(matches!(ki_cert, SimpleTypeCert::General { rounds: 0, .. }));
    bt_lines.push(ki_cert.format_blc(ki_bits));

    // Collect BE certs from both 43b EvenBlock terms + EvenBlockPre(2) (`D = C_4`).
    let mut engine = Engine::default();
    let budget = Budget::default();
    let eb_pre2 = "01000110100001100001011000000111001110011100111010110";
    for &bits in &[BLC43_EB_WINNER, BLC43_EB_RUNNER, eb_pre2] {
        let eb_tree = blc::parse_blc(bits).unwrap();
        let (sym, _) = engine
            .symbolic_tree(&eb_tree, budget)
            .unwrap_or_else(|| panic!("expected EvenBlock symbol for {bits}"));
        let kind = sym.even_block().expect("EvenBlockKind");
        be_lines.push(kind.format_blc_cert(bits));
    }

    let mut script = String::from(
        "import Theory.SimpleTypes\nimport Theory.DecoratedChurch\n\ndef main : IO Unit := do\n",
    );
    for (idx, line) in bt_lines.iter().enumerate() {
        script.push_str(&format!(
            "  unless Limb.Theory.SimpleTypes.verifyBlcSimpleTypeLine (\"{line}\".splitOn \" \") do\n    throw (IO.userError \"BT rejected #{idx}: {line}\")\n"
        ));
    }
    for (idx, line) in be_lines.iter().enumerate() {
        script.push_str(&format!(
            "  unless Limb.Theory.DecoratedChurch.verifyBlcEvenBlockLine (\"{line}\".splitOn \" \") do\n    throw (IO.userError \"BE rejected #{idx}: {line}\")\n"
        ));
    }
    // Negative Lean rejections on Ω.
    script.push_str(&format!(
        "  if Limb.Theory.SimpleTypes.verifyBlcSimpleTypeLine (\"BT H {OMEGA_BLC} 0\".splitOn \" \") then\n    throw (IO.userError \"BT H accepted Omega\")\n"
    ));
    script.push_str(&format!(
        "  if Limb.Theory.DecoratedChurch.verifyBlcEvenBlockLine (\"BE pre {OMEGA_BLC} 1\".splitOn \" \") then\n    throw (IO.userError \"BE pre accepted Omega\")\n"
    ));
    script.push_str(&format!(
        "  IO.println \"OK: {} BT + {} BE verified in Lean 4.37.0\"\n",
        bt_lines.len(),
        be_lines.len()
    ));

    let Some(out) = run_lean_script("wave1_v110_certs", &script) else {
        return;
    };
    assert!(
        out.status.success(),
        "Lean live cert check failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains(&format!(
            "OK: {} BT + {} BE verified in Lean 4.37.0",
            bt_lines.len(),
            be_lines.len()
        )),
        "unexpected Lean output: {stdout}"
    );
}
