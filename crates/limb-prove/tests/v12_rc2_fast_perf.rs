//! v1.2.0-rc2 fast-path performance and coverage regression tests for `prove_fast_peel`
//! and `find_indexed_mark_fast`.

use limb_codec::lid;
use limb_prove::indexed_marks;
use limb_prove::peel;
use limb_prove::tree::{TreeProof, TreeProveOpts, TreeProver};
use std::time::Instant;

#[test]
fn prove_fast_peel_preserves_all_four_1b_bw_hits() {
    let mut prover = TreeProver::new();
    let peel_opts = TreeProveOpts {
        dev_rounds: 3,
        grammar_work: 16_384,
        deep: false,
        ..TreeProveOpts::default()
    };
    let mut tree = Vec::new();
    let t0 = Instant::now();
    for &id in &[437_598_585u64, 646_039_593, 668_762_777, 904_651_292] {
        lid::decode(id, 0, &mut tree).expect("decode bw lid");
        let dead = peel::dead_outer_lams(&tree);
        let hit_dead = dead > 0
            && matches!(
                prover.prove_fast_peel(&peel::peel_dead_lams(&tree, dead), &peel_opts),
                TreeProof::Divergent { .. }
            );
        let hit_sub = hit_dead
            || peel::find_required_closed_subterms(&tree, 2)
                .into_iter()
                .take(16)
                .any(|(pre, req, sub)| {
                    if req == "r" {
                        pre.len() == 2
                            && indexed_marks::find_indexed_mark_fast_nodes(&sub).is_some()
                    } else {
                        matches!(
                            prover.prove_fast_peel(&sub, &peel_opts),
                            TreeProof::Divergent { .. }
                        )
                    }
                });
        assert!(hit_sub, "prove_fast_peel lost BW coverage on LID {id}");
    }
    let ms = t0.elapsed().as_millis();
    assert!(
        ms < 1_000,
        "all 4 BW hits via prove_fast_peel took {ms} ms (>= 1000 ms)"
    );
}

#[test]
fn find_indexed_mark_fast_under_100ms_on_open_181875897_and_keeps_803674665_default() {
    let t0 = Instant::now();
    let _ = indexed_marks::find_indexed_mark_fast(181_875_897);
    let ms = t0.elapsed().as_millis();
    assert!(
        ms < 100,
        "find_indexed_mark_fast(181875897) took {ms} ms (>= 100 ms)"
    );

    let mut tree = Vec::new();
    lid::decode(181_875_897, 0, &mut tree).expect("decode 181875897");
    let t1 = Instant::now();
    let _ = indexed_marks::find_indexed_mark_fast_nodes(&tree);
    let ms_nodes = t1.elapsed().as_millis();
    assert!(
        ms_nodes < 100,
        "find_indexed_mark_fast_nodes(181875897) took {ms_nodes} ms (>= 100 ms)"
    );

    assert!(
        indexed_marks::find_indexed_mark(803_674_665).is_some(),
        "default find_indexed_mark lost coverage on 803674665"
    );
}

#[test]
fn prove_fast_peel_is_bounded_on_open_181875897_subterms() {
    let mut prover = TreeProver::new();
    let peel_opts = TreeProveOpts {
        dev_rounds: 3,
        grammar_work: 16_384,
        deep: false,
        ..TreeProveOpts::default()
    };
    let mut tree = Vec::new();
    lid::decode(181_875_897, 0, &mut tree).expect("decode 181875897");
    let t0 = Instant::now();
    for (pre, req, sub) in peel::find_required_closed_subterms(&tree, 2)
        .into_iter()
        .take(16)
    {
        if req == "r" {
            if pre.len() == 2 {
                let _ = indexed_marks::find_indexed_mark_fast_nodes(&sub);
            }
        } else {
            let _ = prover.prove_fast_peel(&sub, &peel_opts);
        }
    }
    let ms = t0.elapsed().as_millis();
    assert!(
        ms < 500,
        "prove_fast_peel over 181875897 subterms took {ms} ms (>= 500 ms)"
    );
}
