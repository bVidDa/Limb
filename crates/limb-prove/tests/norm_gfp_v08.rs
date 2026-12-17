use limb_codec::{lambda::parse_lam, lid, Rank, Status};
use limb_eval::dag::Graph;
use limb_eval::grammar::{classify, Budget, SizeRank};
use limb_eval::{Engine, Limits};
use limb_prove::demand_pos::{
    demand_eval_eager_nodes, demand_eval_nodes, prove_normal_demand, DemandStatus,
};
use limb_prove::indexed_marks::{find_indexed_mark, IndexedMarkKind};
use num_bigint::BigUint;
use rayon::prelude::*;
use std::time::Instant;

fn decode(n: u64) -> Vec<limb_codec::Node> {
    let mut tree = Vec::new();
    lid::decode(n, 0, &mut tree).expect("valid closed LID");
    tree
}

#[test]
fn eager_smart_demand_closes_all_five_200m_holdouts_under_20ms() {
    let holdouts = [
        112_357_401u64, // H H H
        124_353_873,    // M (M M) (42b)
        127_878_297,    // Q Q Q
        131_987_913,    // W W W
        180_631_869,    // F_5
    ];
    let trees: Vec<_> = holdouts.iter().map(|&n| decode(n)).collect();
    let t0 = Instant::now();
    for (&n, tree) in holdouts.iter().zip(&trees) {
        assert!(
            matches!(
                demand_eval_eager_nodes(tree, 64_000),
                DemandStatus::Normal(_)
            ),
            "EagerSmartDemand failed to prove normalizing LID {n}"
        );
    }
    let elapsed = t0.elapsed();
    assert!(
        elapsed.as_millis() < 20,
        "all 5 holdouts must finish in < 20ms, took {elapsed:?}"
    );
    for &n in &holdouts {
        assert!(
            prove_normal_demand(n, 64_000),
            "prove_normal_demand failed on LID {n}"
        );
    }
}

#[test]
fn eager_smart_demand_zero_false_positives_soundness() {
    // Classic non-normalizing combinators + M M M (124353825).
    for (name, src) in [
        ("Omega", r"(\x. x x) (\x. x x)"),
        ("Y", r"\f. (\x. f (x x)) (\x. f (x x))"),
        ("Theta", r"(\x y. y (x x y)) (\x y. y (x x y))"),
    ] {
        let tree = parse_lam(src).unwrap();
        assert!(
            !matches!(
                demand_eval_eager_nodes(&tree, 64_000),
                DemandStatus::Normal(_)
            ),
            "EagerSmartDemand falsely proved divergent {name}"
        );
    }
    assert!(
        !matches!(
            demand_eval_eager_nodes(&decode(124_353_825), 64_000),
            DemandStatus::Normal(_)
        ),
        "EagerSmartDemand falsely proved divergent M M M (124353825)"
    );

    // Exhaustive differential soundness check on [0, 500).
    let mut engine = Engine::default();
    let lim = Limits {
        context: 0,
        steps: 4_096,
        nodes: 8_192,
    };
    for n in 0..500u64 {
        let tree = decode(n);
        let eager_ok = matches!(
            demand_eval_eager_nodes(&tree, 32_000),
            DemandStatus::Normal(_)
        );
        if eager_ok {
            let (st, _) = engine.classify(n, lim).unwrap();
            assert_eq!(
                st,
                Status::Normal,
                "EagerSmartDemand false positive on LID {n} (engine status {st:?})"
            );
        }
    }

    // Window [124353700..124354000): cross-check every eager-normal against engine / CBN / divergence.
    for n in 124_353_700..124_354_000u64 {
        let tree = decode(n);
        if matches!(
            demand_eval_eager_nodes(&tree, 32_000),
            DemandStatus::Normal(_)
        ) {
            assert!(
                find_indexed_mark(n).is_none(),
                "contradiction: LID {n} proved normal by eager and divergent by indexed_marks"
            );
            let st = engine.classify(n, lim).map(|x| x.0);
            assert_ne!(
                st,
                Some(Status::Cycle),
                "EagerSmartDemand false positive on cyclic LID {n}"
            );
        }
    }

    // Ensure CBN Pass 1 still handles normalizing terms with divergent dead arguments.
    let k_omega = parse_lam(r"(\x y. x) (\z. z) ((\x. x x) (\x. x x))").unwrap();
    assert!(matches!(
        demand_eval_nodes(&k_omega, 16_000),
        DemandStatus::Normal(_)
    ));
}

#[test]
fn dag_handles_astronomical_node_overflow_and_erased_subterms() {
    // D^81 I where D = \x a. a x x has > 2^81 unfolded nodes in ~300 DAG terms.
    let huge =
        parse_lam(r"(\f x. f (f (f (f x)))) (\f x. f (f (f x))) (\x a. a x x) (\z. z)").unwrap();
    let mut graph = Graph::default();
    assert!(
        graph.run(&huge, 0, 20_000).is_none(),
        "exact Graph::run must return None when final node count overflows u64"
    );
    let nf = graph
        .run_proof(&huge, 0, 20_000)
        .expect("Graph::run_proof must normalize astronomical DAG without u64 overflow failure");
    assert_eq!(nf.nodes, u64::MAX);
    assert!(!nf.terms.is_empty());

    // Erased astronomical subterm: exact Graph::run must succeed because final root does not overflow.
    let erased = parse_lam(
        r"(\x y. x) (\z. z) ((\f x. f (f (f (f x)))) (\f x. f (f (f x))) (\x a. a x x) (\z. z))",
    )
    .unwrap();
    let nf_exact = graph
        .run(&erased, 0, 20_000)
        .expect("erased astronomical subterm must not fail exact Graph::run");
    assert_eq!(nf_exact.nodes, 1);
}

#[test]
fn neutral_wrap_closes_1300393132_and_guards_classify() {
    let mut engine = Engine::default();
    let (sym, _) = engine
        .symbolic(&Rank::Small(1_300_393_132), Budget::default())
        .expect("NeutralWrap must close 42b LID 1300393132");
    assert_eq!(sym.label(), "A(N(2^256))");
    let expected_bits = (BigUint::from(1u8) << 256usize) * 5u8 + 12u8;
    assert_eq!(sym.blc_bits(), Some(expected_bits.clone()));
    assert_eq!(sym.size_rank(), SizeRank::Exact(expected_bits));
    assert_eq!(sym.token(""), Some(0));
    assert_eq!(sym.token("0"), Some(1));
    assert_eq!(sym.token("00"), Some(2));
    assert_eq!(sym.token("01"), Some(0));
    assert_eq!(sym.token("010"), Some(0));
    assert_eq!(sym.variable_mod(0, 65521), Some(1));
    assert_eq!(sym.variable_mod(1, 65521), None);

    // Verify classify handles NeutralWrap cleanly without colliding distinct terms.
    let classes = classify(
        &[Rank::Small(1_300_393_132), Rank::Small(216_732_188)],
        0,
        Budget::default(),
        128,
        false,
    );
    assert_ne!(
        classes[0].as_ref().unwrap().representative,
        classes[1].as_ref().unwrap().representative
    );
}

#[test]
fn gfp_v08_closes_target_divergent_lids() {
    let targets = [
        111_414_777u64, // S (S S) S (41b)
        1_381_232_745,  // 42b
        9_044_146_377,  // 42b
        183_234_969,    // 200M
    ];
    targets.par_iter().for_each(|&n| {
        let cert = find_indexed_mark(n)
            .unwrap_or_else(|| panic!("find_indexed_mark failed on divergent target LID {n}"));
        assert!(
            matches!(
                cert.kind,
                IndexedMarkKind::Indexed { .. } | IndexedMarkKind::RateGuard(_)
            ),
            "unexpected cert kind for {n}"
        );
    });

    // Soundness: normalizing terms must never get an indexed-mark divergence certificate.
    [0u64, 1, 2, 112_357_401, 124_353_873, 1_300_393_132]
        .par_iter()
        .for_each(|&n| {
            assert!(
                find_indexed_mark(n).is_none(),
                "find_indexed_mark falsely certified normalizing LID {n}"
            );
        });
}
