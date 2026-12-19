//! Wave 4 v1.2.0 performance & coverage regression suite for `TreeProver`,
//! `indexed_marks::gfp`, and `synth_safe`.

use limb_codec::{blc, lid};
use limb_prove::ctl;
use limb_prove::indexed_marks;
use limb_prove::lambda_i;
use limb_prove::peel;
use limb_prove::relay;
use limb_prove::synth_safe;
use limb_prove::tree::{TreeProof, TreeProveOpts, TreeProver};
use std::time::Instant;

#[test]
fn ctl_192451257_proves_under_200ms_and_181875897_under_2s() {
    let mut prover = TreeProver::new();
    let mut tree = Vec::new();

    // 1. 192451257 must prove via `ctl` in < 200 ms (fast Stage-5 ordering ahead of indexed_marks).
    lid::decode(192_451_257, 0, &mut tree).expect("decode 192451257");
    let t0 = Instant::now();
    let proof = prover.prove(&tree, &TreeProveOpts::default());
    let ms = t0.elapsed().as_millis();
    match proof {
        TreeProof::Divergent { cert } => {
            assert_eq!(cert.kind_name(), "ctl", "192451257 must prove via ctl");
        }
        other => panic!("expected Divergent(ctl) for 192451257, got {other:?}"),
    }
    assert!(
        ms < 200,
        "192451257 TreeProver::prove took {ms} ms (>= 200 ms)"
    );

    // 2. 181875897 must finish TreeProver::prove in < 2 s (both default and deep).
    lid::decode(181_875_897, 0, &mut tree).expect("decode 181875897");
    let t1 = Instant::now();
    let p_fast = prover.prove(&tree, &TreeProveOpts::default());
    let ms_fast = t1.elapsed().as_millis();
    assert!(
        ms_fast < 2_000,
        "181875897 default TreeProver::prove took {ms_fast} ms (>= 2000 ms), proof={p_fast:?}"
    );

    let deep_opts = TreeProveOpts {
        deep: true,
        ..TreeProveOpts::default()
    };
    let t2 = Instant::now();
    let p_deep = prover.prove(&tree, &deep_opts);
    let ms_deep = t2.elapsed().as_millis();
    assert!(
        matches!(p_deep, TreeProof::Divergent { ref cert } if cert.kind_name() == "ctl"),
        "expected Divergent(ctl) for 181875897 deep, got {p_deep:?}"
    );
    assert!(
        ms_deep < 2_000,
        "181875897 deep TreeProver::prove took {ms_deep} ms (>= 2000 ms)"
    );
}

#[test]
fn deep_subterm_recursion_stays_bounded_on_wide_terms() {
    let mut prover = TreeProver::new();
    // 200+ bit term with dead outer lambdas + neutral spine wrapping Omega: must not explode.
    let wide = format!("{}000110010001101000011010", "00".repeat(90));
    let tree = blc::parse_blc(&wide).expect("parse wide BLC");
    assert!(wide.len() > 200);
    let deep_opts = TreeProveOpts {
        deep: true,
        ..TreeProveOpts::default()
    };
    let t0 = Instant::now();
    let proof = prover.prove(&tree, &deep_opts);
    assert!(
        matches!(proof, TreeProof::Divergent { .. }),
        "expected Divergent on wide wrapped Omega, got {proof:?}"
    );
    assert!(
        t0.elapsed().as_millis() < 2_000,
        "deep subterm recursion exceeded 2 s"
    );
}

#[test]
fn core_prover_hits_preserve_full_coverage() {
    let mut tree = Vec::new();

    // Relay, LambdaI, and CTL 1B hits.
    lid::decode(205_275_177, 0, &mut tree).unwrap();
    assert!(relay::find_relay_nodes(&tree).is_some());

    lid::decode(214_051_977, 0, &mut tree).unwrap();
    assert!(lambda_i::find_lambda_i_nodes(&tree, true).is_some());

    lid::decode(192_451_257, 0, &mut tree).unwrap();
    assert!(ctl::find_ctl_nodes(&tree, false).is_some());

    // IndexedMarks hits (Tag R + Tag I GFP).
    for &id in &[
        28_228_617u64,
        38_700_297,
        70_571_529,
        113_554_665,
        115_115_937,
        120_790_017,
    ] {
        lid::decode(id, 0, &mut tree).unwrap();
        assert!(
            indexed_marks::find_indexed_mark_nodes(&tree).is_some(),
            "indexed_marks lost coverage on {id}"
        );
    }

    // SynthSafe hits (ordinary Safe + 2-mark Intersection).
    assert!(synth_safe::synth_safe(441, 0).is_some());
    assert!(synth_safe::synth_safe_deep(19_071_981, 3).is_some());

    // All 4 [0, 1B) BW peel hits (dead outer lam + required subterms).
    let mut prover = TreeProver::new();
    let peel_opts = TreeProveOpts {
        dev_rounds: 3,
        grammar_work: 16_384,
        deep: false,
        ..TreeProveOpts::default()
    };
    for &id in &[437_598_585u64, 646_039_593, 668_762_777, 904_651_292] {
        lid::decode(id, 0, &mut tree).unwrap();
        let dead = peel::dead_outer_lams(&tree);
        let hit_dead = dead > 0
            && matches!(
                prover.prove_no_sat(&peel::peel_dead_lams(&tree, dead), &peel_opts),
                TreeProof::Divergent { .. }
            );
        let hit_sub = hit_dead
            || peel::find_required_closed_subterms(&tree, 2)
                .into_iter()
                .take(16)
                .any(|(pre, req, sub)| {
                    if req == "r" {
                        pre.len() == 2 && indexed_marks::find_indexed_mark_nodes(&sub).is_some()
                    } else {
                        matches!(
                            prover.prove_no_sat(&sub, &peel_opts),
                            TreeProof::Divergent { .. }
                        )
                    }
                });
        assert!(hit_sub, "BW peel lost coverage on {id}");
    }
}
