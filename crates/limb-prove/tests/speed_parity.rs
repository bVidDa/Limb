//! Exhaustive parity & soundness tests for v0.5 Wave 3 prover speedups.

use limb_arith::{
    catalog, catalog_with_paths, project_into_buf, project_with_rules_into_buf, shortcut,
    shortcut_with_path,
};
use limb_codec::{edges, lid, Limits, Node, Rank, APP};
use limb_eval::batch::{self, ScanSeed};
use limb_eval::Engine;
use limb_prove::fast::{fast_catalog, read_term, Plan, Scratch};
use limb_prove::queue::{first_redex_path, Queue, QueueConfig};
use limb_prove::routes::{search_route, RouteArena, RouteMode};
use limb_prove::signs::{SignState, TriSigns};
use limb_prove::tables;

#[test]
fn shortcut_with_path_exhaustive_100k_and_extremes() {
    let mut tree = Vec::new();
    let mut out = Vec::new();
    let extras = [
        (1u64 << 20) - 1,
        (1u64 << 40) - 1,
        576 * 123_456 + 11,
        48 * 999_999 + 8,
        48 * 999_999 + 17,
        u64::MAX - 1,
        u64::MAX,
    ];
    for n in (0..100_000u64).chain(extras) {
        let got = shortcut_with_path(n);
        assert_eq!(got.map(|(y, _)| y), shortcut(n), "shortcut mismatch at {n}");
        if let Some((target, path)) = got {
            lid::decode(n, 0, &mut tree).unwrap();
            let pos = edges::first_redex(&tree).expect("shortcut implies redex");
            let expected_path = first_redex_path(&tree).unwrap();
            assert_eq!(path, expected_path, "shortcut path mismatch at {n}");
            let find_path = if path == "r" { "" } else { path };
            assert_eq!(
                edges::find(&tree, find_path),
                Some(pos),
                "edges::find at {n}"
            );
            edges::contract(&tree, 0, pos, &mut out).unwrap();
            assert_eq!(
                lid::encode(&out, 0),
                Some(Rank::Small(target)),
                "shortcut target mismatch at {n}"
            );
        }
    }
}

#[test]
fn catalog_with_paths_exhaustive_100k() {
    let cat = catalog();
    let cat_p = catalog_with_paths();
    assert_eq!(cat.len(), 2705);
    assert_eq!(cat_p.len(), 2705);
    for (r, &(rp, _)) in cat.iter().zip(cat_p.iter()) {
        assert_eq!(*r, rp);
    }

    let len = 100_000usize;
    let mut t1 = Vec::new();
    let mut t2 = Vec::new();
    let mut rules = Vec::new();
    project_into_buf(0, len, u64::MAX, &mut t1);
    project_with_rules_into_buf(0, len, u64::MAX, &mut t2, &mut rules);
    assert_eq!(t1, t2);

    let mut tree = Vec::new();
    let mut out = Vec::new();
    for n in 0..len {
        let y = t2[n];
        if y == u64::MAX {
            continue;
        }
        let rule_idx = rules[n] as usize;
        assert!(rule_idx < cat_p.len(), "bad rule idx at {n}");
        let path = cat_p[rule_idx].1;
        lid::decode(n as u64, 0, &mut tree).unwrap();
        let pos = edges::first_redex(&tree).expect("catalog rule implies redex");
        assert_eq!(
            first_redex_path(&tree).as_deref(),
            Some(path),
            "catalog path mismatch at {n}"
        );
        edges::contract(&tree, 0, pos, &mut out).unwrap();
        assert_eq!(
            lid::encode(&out, 0),
            Some(Rank::Small(y)),
            "catalog target mismatch at {n}"
        );
    }
}

#[test]
fn encode_bounded_parity() {
    let mut tree = Vec::new();
    for n in (0..20_000u64).chain([u64::MAX - 2, u64::MAX - 1, u64::MAX]) {
        lid::decode(n, 0, &mut tree).unwrap();
        assert_eq!(lid::encode_bounded(&tree, 0, 0), None);
        assert_eq!(lid::encode_bounded(&tree, 0, n), None);
        if n < u64::MAX {
            assert_eq!(lid::encode_bounded(&tree, 0, n + 1), Some(n));
            assert_eq!(lid::encode_bounded(&tree, 0, u64::MAX), Some(n));
        }
    }
    // 128 left-nested applications overflow u64 -> encode_bounded must return None without BigUint.
    let big: Vec<Node> = (0..128)
        .map(|i| Node::app(0, 256 - i))
        .chain((0..129).map(|_| Node::var(1, 0)))
        .collect();
    assert_eq!(lid::encode_bounded(&big, 0, u64::MAX), None);
    // Invalid jump pointer still rejected.
    assert_eq!(
        lid::encode_bounded(&[Node::app(0, 1), Node::var(1, 0), Node::var(1, 0)], 0, 100),
        None
    );
    let _ = APP;
}

#[test]
fn queue_scan_seed_and_negative_link_parity_100k() {
    let limits = Limits {
        context: 0,
        steps: 256,
        nodes: 4096,
    };
    let seed = ScanSeed::new(100_000, limits, true).unwrap();
    assert_eq!(seed.len(), 100_000);
    for (start, len) in [(0u64, 100_000usize), (20_000, 80_000), (50_000, 50_000)] {
        let plain = batch::scan(start, len, limits, true).unwrap();
        let seeded = batch::scan_with_seed(start, len, limits, true, &seed).unwrap();
        assert_eq!(plain, seeded, "seed scan mismatch at {start}..+{len}");
    }

    // Two-chunk streaming parity: [0, 20_000) builds TriSigns, [20_000, 100_000) exercises
    // scan-time negative-link short-circuit + fused Tier 1/2 + shortcut/bounded links.
    let q0 = Queue::with_default_plan(QueueConfig::default(), vec![]);
    let c0 = q0.process_range(0, 20_000).unwrap();
    assert_eq!(
        c0.normal_count as usize + c0.certificates.len() + c0.links.len() + c0.pending.len(),
        20_000
    );

    let mut tri = TriSigns::new();
    let negs0: Vec<u64> = c0.certificates.iter().map(|&(lid, _)| lid).collect();
    tri.extend_chunk(0, 20_000, &negs0, &c0.pending);

    let q1 = Queue::with_default_plan_tri(QueueConfig::default(), tri.clone());
    let c1 = q1.process_range(20_000, 100_000).unwrap();
    assert_eq!(
        c1.normal_count as usize + c1.certificates.len() + c1.links.len() + c1.pending.len(),
        80_000
    );
    assert!(c1.links.windows(2).all(|w| w[0].0 < w[1].0));
    assert!(c1.certificates.windows(2).all(|w| w[0].0 < w[1].0));

    // Compare against un-short-circuited scan + process_exceptions on [20_000, 100_000).
    let raw_scan = batch::scan(20_000, 80_000, limits, true).unwrap();
    let (raw_outcomes, _) = q1.process_exceptions(&raw_scan.exceptions);
    let mut raw_links = Vec::new();
    let mut raw_certs = Vec::new();
    let mut raw_pending = Vec::new();
    for ((n, _), out) in raw_scan.exceptions.into_iter().zip(raw_outcomes) {
        match out {
            limb_prove::Outcome::Link {
                target,
                path,
                negative,
            } => raw_links.push((n, target, path, negative)),
            limb_prove::Outcome::Certificate(p) => raw_certs.push((n, p)),
            limb_prove::Outcome::Pending => raw_pending.push(n),
            limb_prove::Outcome::Normal => {}
        }
    }
    assert_eq!(c1.normal_count, raw_scan.counts[0]);
    assert_eq!(c1.links, raw_links);
    assert_eq!(c1.certificates, raw_certs);
    assert_eq!(c1.pending, raw_pending);

    // Independently verify every emitted link structurally against edges::contract + TriSigns.
    let mut tree = Vec::new();
    let mut out = Vec::new();
    for &(lid, target, ref path, neg) in &c1.links {
        assert!(target < lid);
        assert_eq!(
            tri.state(target),
            Some(if neg {
                SignState::Negative
            } else {
                SignState::Positive
            })
        );
        lid::decode(lid, 0, &mut tree).unwrap();
        let find_path = if path == "r" { "" } else { path.as_str() };
        let pos = edges::find(&tree, find_path).unwrap();
        edges::contract(&tree, 0, pos, &mut out).unwrap();
        assert_eq!(lid::encode(&out, 0), Some(Rank::Small(target)));
    }
}

#[test]
fn fast_table_csr_route_arena_and_compact_one_parity() {
    let plan = Plan::catalog_default(3, 32);
    let mut scratch = Scratch::default();
    let mut raw = Vec::new();
    let mut ops = Vec::new();
    let mut env = Vec::new();
    for lid in [441u64, 1521, 3033, 735_273, 397_160_083] {
        let proof = scratch.find(lid, &plan, false).unwrap();
        if let limb_prove::ProofKind::Table(idx) = proof.kind {
            if proof.rounds == 0 {
                lid::decode(lid, 0, &mut raw).unwrap();
                ops.clear();
                read_term(&raw, 0, 0, &mut ops).unwrap();
                env.clear();
                let mut fuel = 10_000;
                assert!(fast_catalog()[idx].has(&ops, &mut env, 1, &mut fuel));
            }
        }
    }

    // RouteArena::clear reuse parity against fresh search_route.
    let mut arena = RouteArena::default();
    let cat = tables::catalog();
    for lid in [441u64, 7_349_841, 397_160_083, 400_134_825] {
        arena.clear();
        let root = arena.load_lid(lid).unwrap();
        let reused = arena.find(lid, root, RouteMode::HeadLinear, 64, 1024, cat);
        let fresh = search_route(lid, RouteMode::HeadLinear, 64, 1024, cat);
        assert_eq!(reused, fresh, "RouteArena reuse mismatch at {lid}");
    }

    // Engine::first_compact_one parity against grammar::first_compact.
    let lids = [21_185u64, 951_705, 50_118_297, 441];
    let ranks: Vec<Rank> = lids.iter().copied().map(Rank::Small).collect();
    let quotas = [16_384, 65_536, 320_000];
    let batch_res = limb_eval::grammar::first_compact(&ranks, quotas.to_vec(), 65_536, false);
    let mut eng = Engine::default();
    for (rank, expected) in ranks.iter().zip(batch_res) {
        assert_eq!(eng.first_compact_one(rank, &quotas, 65_536), expected);
    }
}
