//! Unit and integration tests for `OpenForest` (`OMIT`) and multi-step beta-meet bridges.

use super::bridges::{find_bridges, verify_bridges, walk_bfs, walk_smallest, Bridge, BridgeConfig};
use super::builder::DEFAULT_LIMITS;
use super::format::{parse_links, ClassesError};
use super::omit::{cross_against_resolved, ComponentStatus, OpenForest, OMIT};
use limb_codec::{Limits, Rank, Status};
use limb_eval::{batch, grammar, Engine};
use limb_prove::{meet::follow, prove_divergence};
use std::collections::{HashMap, HashSet};

fn verify_link_line(line: &str) {
    let p: Vec<_> = line.split(' ').collect();
    assert_eq!(p.len(), 4, "expected 4 fields in '{line}'");
    let (a, b): (u64, u64) = (p[0].parse().expect("left"), p[1].parse().expect("right"));
    let mut e = Engine::default();
    assert_eq!(
        follow(&mut e, a, p[2]).expect("left follow"),
        follow(&mut e, b, p[3]).expect("right follow"),
        "endpoints must meet: '{line}'"
    );
}

fn bit(data: &[u8], n: u32) -> bool {
    (data[n as usize / 8] >> (n % 8)) & 1 != 0
}

fn clear_bit(data: &mut [u8], n: u32) {
    data[n as usize / 8] &= !(1u8 << (n % 8));
}

fn full_known(limit: u32) -> Vec<u8> {
    let bytes = limit.div_ceil(8) as usize;
    let mut known = vec![0xFFu8; bytes];
    if !limit.is_multiple_of(8) {
        known[bytes - 1] = (1u8 << (limit % 8)) - 1;
    }
    known
}

fn census_signs(limit: u32) -> Vec<u8> {
    let scan = batch::scan(0, limit as usize, DEFAULT_LIMITS, true).expect("scan");
    let mut signs = vec![0u8; limit.div_ceil(8) as usize];
    let mut engine = Engine::default();
    let deep = Limits {
        context: 0,
        steps: 8192,
        nodes: 65_536,
    };
    for (lid64, status) in scan.exceptions {
        let lid = lid64 as u32;
        if status == Status::Cycle {
            signs[lid as usize / 8] |= 1 << (lid % 8);
            continue;
        }
        if let Some(row) = engine.normalize(&Rank::Small(lid64), deep) {
            if row.status == Status::Normal {
                continue;
            }
            if row.status == Status::Cycle {
                signs[lid as usize / 8] |= 1 << (lid % 8);
                continue;
            }
        }
        if prove_divergence(lid64, 64, 16, 4096).is_some() {
            signs[lid as usize / 8] |= 1 << (lid % 8);
        } else {
            assert!(engine
                .normalize_compact(&Rank::Small(lid64), 0, grammar::Budget::default())
                .is_some());
        }
    }
    signs
}

#[test]
fn contract_e_and_error_validation() {
    let limit = 10u32;
    let (mut signos, mut known) = (vec![0u8; 2], full_known(limit));
    signos[0] |= 1 << 3;
    clear_bit(&mut known, 3);
    assert!(OpenForest::new(limit, &signos, &known, None).is_err());
    assert!(cross_against_resolved(limit, &[3], &signos, &known).is_err());
    assert!(OpenForest::new(limit, &[0, 0], &[0xFF, 0xFF], None).is_err());
    assert!(OpenForest::new(limit, &[0, 0], &[0xFF], None).is_err());
    assert!(matches!(
        OpenForest::from_open_lids(limit, &[0, 0], &[limit], None),
        Err(ClassesError::OutOfBounds { lid: 10, limit: 10 })
    ));
    assert!(OpenForest::new(limit, &[1 << 1, 0], &full_known(limit), None).is_err());
}

#[test]
fn open_forest_and_cross_resolve_simulated_open_lids_25k() {
    let limit = 25_000u32;
    let true_signs = census_signs(limit);
    let base = OpenForest::build(limit, &true_signs, &full_known(limit), None).expect("base");
    assert_eq!(base.open_components, 0);
    assert!(base.negative_components > 0 && base.resolved_open.is_empty());

    let open_negs: Vec<u32> = (0..limit)
        .filter(|&n| bit(&true_signs, n) && (base.components[n as usize] & !OMIT) != n)
        .take(24)
        .collect();
    assert!(open_negs.len() >= 10);

    // 1 -> 0 (1-step), 3/13 -> 1 -> 0 (multi-hop), 21_185 -> 0; 2 & 4 stay open (irreducible).
    let (open_pos, open_irred) = ([1u32, 3, 13, 21_185], [2u32, 4]);
    let (mut signos, mut known, mut all_open) = (true_signs.clone(), full_known(limit), Vec::new());
    for &lid in open_pos.iter().chain(&open_irred).chain(&open_negs) {
        clear_bit(&mut signos, lid);
        clear_bit(&mut known, lid);
        all_open.push(lid);
    }

    let forest = OpenForest::new(limit, &signos, &known, None).expect("open forest 25k");
    let out = forest.output();
    assert_eq!(
        *out,
        OpenForest::from_open_lids(limit, &signos, &all_open, None)
            .expect("from_open_lids")
            .into_output()
    );
    assert!(!parse_links(limit, &out.links).expect("links").is_empty());
    out.links.lines().for_each(verify_link_line);

    let mut resolved = HashMap::new();
    for (lid, is_neg, line) in &out.resolved_open {
        verify_link_line(line);
        assert_eq!(*is_neg, bit(&true_signs, *lid));
        assert!(resolved.insert(*lid, *is_neg).is_none());
    }
    for &lid in &open_pos {
        assert_eq!(resolved.get(&lid), Some(&false));
        assert!(matches!(
            forest.status(lid),
            Ok(ComponentStatus::Positive(_))
        ));
        assert_eq!(out.components[lid as usize] & OMIT, 0);
    }
    for &lid in &open_negs {
        assert_eq!(resolved.get(&lid), Some(&true));
        assert_eq!(forest.status(lid).expect("s"), ComponentStatus::Negative);
        assert_ne!(out.components[lid as usize] & OMIT, 0);
    }
    for &lid in &open_irred {
        assert!(!resolved.contains_key(&lid));
        assert_eq!(forest.status(lid).expect("s"), ComponentStatus::Open);
        assert_ne!(out.components[lid as usize] & OMIT, 0);
    }
    assert_eq!(out.open_components, open_irred.len());
    for (i, &w) in out.components.iter().enumerate() {
        if w & OMIT != 0 {
            let r = (w & !OMIT) as usize;
            assert!(r <= i && out.components[r] == w);
        }
    }

    let crossed = cross_against_resolved(limit, &all_open, &signos, &known).expect("cross");
    let crossed_lids: HashSet<u32> = crossed.iter().map(|&(n, _, _, _)| n).collect();
    assert!(crossed_lids.contains(&1) && !crossed_lids.contains(&2) && !crossed_lids.contains(&4));
    for (open_lid, res_lid, is_neg, line) in &crossed {
        verify_link_line(line);
        assert!(bit(&known, *res_lid));
        assert_eq!(*is_neg, bit(&true_signs, *open_lid));
        assert_eq!(*is_neg, bit(&true_signs, *res_lid));
    }
}

#[test]
fn walk_bfs_and_walk_smallest_soundness_and_bounds() {
    let mut engine = Engine::default();
    let mut count = 0usize;
    walk_bfs(&mut engine, 6273, 1, 512, |_, _| {
        count += 1;
        false
    });
    walk_smallest(&mut engine, 6273, 1, 768, 1024, |_, _| {
        count += 1;
        false
    });
    assert_eq!(count, 0);

    for lid in [6273u32, 11_022, 441, 5293] {
        let (mut bfs, mut min) = (Vec::new(), Vec::new());
        walk_bfs(&mut engine, lid, 24, 512, |r, p| {
            bfs.push((r.clone(), p.to_owned()));
            false
        });
        walk_smallest(&mut engine, lid, 24, 768, 128, |r, p| {
            min.push((r.clone(), p.to_owned()));
            false
        });
        assert!(bfs.len() < 24 && min.len() < 24);
        for (rank, route) in bfs.iter().chain(&min) {
            assert_eq!(
                follow(&mut engine, u64::from(lid), route),
                Some(rank.clone())
            );
        }
    }
}

#[test]
fn direct_multistep_6273_348461_11022_bfs_smallest_and_extra_anchors() {
    let mut engine = Engine::default();
    assert!(engine
        .successors(&Rank::Small(6273), 0)
        .expect("s6273")
        .iter()
        .any(|(_, r)| r == &Rank::Small(348_461)));
    assert!(engine
        .successors(&Rank::Small(348_461), 0)
        .expect("s348461")
        .iter()
        .any(|(_, r)| r == &Rank::Small(11_022)));

    let limit = 25_000u32;
    for cfg in [
        BridgeConfig {
            extra_anchor_cap: 0,
            ..BridgeConfig::default()
        },
        BridgeConfig {
            extra_anchor_cap: 0,
            ..BridgeConfig::smallest_default()
        },
    ] {
        let bridges = find_bridges(limit, &[6273], &[11_022], &cfg).expect("6273");
        verify_bridges(&bridges).expect("verify 6273");
        assert!(bridges
            .iter()
            .any(|b| b.left == 6273 && b.right == 11_022 && b.path_right == "-"));
    }

    // Reverse: resolved anchor 6273 reaches pending 11022 via multi-step `extra` anchor map.
    let rev_cfg = BridgeConfig {
        cap: 8,
        extra_anchor_cap: 32,
        ..BridgeConfig::default()
    };
    let rev = find_bridges(limit, &[11_022], &[6273], &rev_cfg).expect("rev bridge");
    verify_bridges(&rev).expect("verify rev");
    assert!(rev
        .iter()
        .any(|b| b.left == 11_022 && b.right == 6273 && b.path_left == "-"));
}

#[test]
fn find_bridges_negative_components_441_5293_and_open_forest_closure() {
    let limit = 25_000u32;
    let true_signs = census_signs(limit);
    let mut resolved_negs: Vec<u32> = (0..limit).filter(|&n| bit(&true_signs, n)).collect();
    assert!(resolved_negs.contains(&441) && resolved_negs.contains(&5293));

    let base = OpenForest::build(limit, &true_signs, &full_known(limit), None).expect("base");
    let (r441, r5293) = (base.components[441] & !OMIT, base.components[5293] & !OMIT);
    let mut pending = vec![6273u32];
    for &n in &resolved_negs {
        let r = base.components[n as usize] & !OMIT;
        if (r == r441 && n != 441) || (r == r5293 && n != 5293) {
            pending.push(n);
            if pending.len() >= 12 {
                break;
            }
        }
    }
    let pset: HashSet<u32> = pending.iter().copied().collect();
    resolved_negs.retain(|n| !pset.contains(n));
    resolved_negs.push(11_022);

    let bfs_cfg = BridgeConfig {
        cap: 128,
        ..BridgeConfig::default()
    };
    let bfs = find_bridges(limit, &pending, &resolved_negs, &bfs_cfg).expect("BFS");
    verify_bridges(&bfs).expect("verify BFS");
    assert!(!bfs.is_empty() && bfs.iter().any(|b| b.left == 6273));
    let seq_cfg = BridgeConfig {
        parallel: false,
        ..bfs_cfg
    };
    assert_eq!(
        bfs,
        find_bridges(limit, &pending, &resolved_negs, &seq_cfg).expect("seq")
    );

    let min_cfg = BridgeConfig {
        cap: 128,
        ..BridgeConfig::smallest_default()
    };
    let min = find_bridges(limit, &pending, &resolved_negs, &min_cfg).expect("smallest");
    verify_bridges(&min).expect("verify smallest");
    assert!(!min.is_empty() && min.iter().any(|b| b.left == 6273));

    let link_doc: String = bfs
        .iter()
        .map(|b| format!("{}\n", b.format_line()))
        .collect();
    assert_eq!(
        parse_links(limit, &link_doc).expect("parse").len(),
        bfs.len()
    );
    let (mut signos, mut known) = (true_signs.clone(), full_known(limit));
    for &p in &pending {
        clear_bit(&mut signos, p);
        clear_bit(&mut known, p);
    }
    let closed = OpenForest::build(limit, &signos, &known, Some(&link_doc)).expect("extra_links");
    let resolved_ids: HashSet<u32> = closed.resolved_open.iter().map(|&(n, _, _)| n).collect();
    for b in &bfs {
        assert!(resolved_ids.contains(&b.left));
    }

    assert!(verify_bridges(&[Bridge {
        left: 0,
        right: 2,
        path_left: "-".into(),
        path_right: "-".into(),
    }])
    .is_err());
    assert!(verify_bridges(&[Bridge {
        left: 0,
        right: 0,
        path_left: "bad!".into(),
        path_right: "-".into(),
    }])
    .is_err());
}
