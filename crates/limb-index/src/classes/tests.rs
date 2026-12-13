//! Comprehensive unit and end-to-end integration tests for `NL-classes-1`.

use super::audit::{audit_bytes, audit_links, audit_positives, resolve_late_independent};
use super::builder::{build, resolve_late_lids, BuildConfig, LateInput, DEFAULT_LIMITS};
use super::forest::{pack_path, unpack_path};
use super::format::{
    format_late, parse_late, parse_links, prefix_rank, preorder_rank, ClassesError, Fact,
    FormsEncoder, InverseTable, LateKey, Manifest, COMPACT_SENTINEL, FORMAT_ID, NEG,
};
#[cfg(not(target_arch = "wasm32"))]
use super::fs::{audit_dir, build_to_dir, open_dir};
use super::reader::ClassIndex;
use limb_codec::{Limits, Rank, Status};
use limb_eval::{batch, grammar, Engine};
use limb_prove::prove_divergence;
use num_bigint::BigUint;
use std::collections::BTreeMap;

fn words_to_bytes(words: &[u32]) -> Vec<u8> {
    words.iter().flat_map(|x| x.to_le_bytes()).collect()
}

#[test]
fn inverse_table_invariants() {
    for bad in [
        &[][..],
        &[1, 5],
        &[2, 4, 8, 3, 5],
        &[2, 3, 8, 3, 9],
        &[2, 3, 8, 5, 8],
        &[2, 3, 5, 5, 8],
        &[1, 2, 2],
        &[1, 2, 1],
        &[1, 7, 8],
        &[1, 2, NEG | 1, 8, 0, 1],
        &[1, 2, NEG, 8, 0],
        &[1, 2, NEG, 8, 2, 0],
        &[1, 2, NEG, 12, 0, 1, 0],
        &[0, 0],
    ] {
        assert!(
            InverseTable::parse(7, &words_to_bytes(bad)).is_err(),
            "{bad:?}"
        );
    }
    let mut valid = words_to_bytes(&[2, 2, NEG, 4, NEG | 12, 8, 0, 1, 9, 0, 0]);
    valid.push(1);
    let inv = InverseTable::parse(7, &valid).expect("valid formas.bin");
    assert_eq!(inv.root(&Rank::Small(1 << 32)), Some(2));
    assert_eq!(inv.root(&Rank::Big(BigUint::from(1u8) << 64)), Some(4));
    assert_eq!(inv.root(&Rank::Small(2)), None);
    assert_eq!(inv.root(&Rank::Small(6)), Some(6));
    assert_eq!(inv.exceptional_count(), 2);
}

#[test]
fn late_catalog_parse_and_format() {
    for bad in [
        "7 0", "2 -3", "2 4\n2 5", "4 0\n1 0", "2 -", "2 x", "2 +1", "2 -+1",
    ] {
        assert!(parse_late(7, bad).is_err(), "{bad:?}");
    }
    let text = "1 0\n2 -2\n3 10000000000000000\n";
    let keys = parse_late(7, text).expect("valid tardios");
    assert_eq!(keys.get(&1), Some(&LateKey::Explicit(Rank::Small(0))));
    assert_eq!(keys.get(&2), Some(&LateKey::Compact(2)));
    assert_eq!(
        keys.get(&3),
        Some(&LateKey::Explicit(Rank::Big(BigUint::from(1u8) << 64)))
    );
    assert_eq!(format_late(&keys), text);
}

#[test]
fn manifest_json_roundtrip_and_rejection() {
    let hex = "0123456789abcdef".repeat(4);
    let m = Manifest {
        format: FORMAT_ID.to_owned(),
        limit: 100,
        positive_classes: 70,
        negative_components: 5,
        links: 12,
        index_sha256: hex.clone(),
        outputs_sha256: hex.clone(),
        links_sha256: hex.clone(),
        signs_sha256: hex,
    };
    let json = m.to_json();
    assert_eq!(Manifest::from_json(&json).expect("roundtrip"), m);
    assert!(Manifest::from_json(&format!("{json} extra")).is_err());
    assert!(Manifest::from_json(&json.replace("NL-classes-1", "NL-classes-2")).is_err());
    assert!(Manifest::from_json(&json.replace("\"limit\": 100,", "\"limit\": 0,")).is_err());
    assert!(Manifest::from_json(&json.replace("\"links\": 12,", "")).is_err());
}

#[test]
fn packed_paths_handle_short_boundary_and_long_fallback() {
    let mut long = Vec::new();
    let p_root = pack_path("", &mut long).expect("root");
    assert_eq!(unpack_path(p_root, &long).expect("unpack root"), "r");
    assert!(long.is_empty());

    for s in ["0", "1", "010110", &"01".repeat(31)] {
        assert!(s.len() <= 62);
        let packed = pack_path(s, &mut long).expect("pack short");
        assert_eq!(unpack_path(packed, &long).expect("unpack short"), s);
    }
    assert!(long.is_empty());

    let deep63 = "0".repeat(31) + &"1".repeat(32);
    let deep128 = "10".repeat(64);
    let p63 = pack_path(&deep63, &mut long).expect("pack 63");
    let p128 = pack_path(&deep128, &mut long).expect("pack 128");
    assert_eq!(long.len(), 2);
    assert_eq!(unpack_path(p63, &long).expect("unpack 63"), deep63);
    assert_eq!(unpack_path(p128, &long).expect("unpack 128"), deep128);
    assert!(pack_path("02", &mut long).is_err());
}

#[test]
fn prefix_rank_and_preorder_rank_agree() {
    let mut engine = Engine::default();
    let budget = grammar::Budget::default();
    for i in 0..1000u64 {
        let n = Rank::Small(i);
        let Some(r) = engine
            .normalize(&n, DEFAULT_LIMITS)
            .and_then(|row| row.rank)
        else {
            continue;
        };
        let f = engine.normalize_compact(&n, 0, budget).expect("compact");
        let tape = f.prefix(100_000, 1_000_000).expect("prefix");
        assert_eq!(prefix_rank(&tape), Some(r.clone()), "prefix_rank LID {i}");
        assert_eq!(preorder_rank(&tape), Some(r), "preorder_rank LID {i}");
    }
}

#[test]
fn independently_reduced_small_prefix_and_corruptions() {
    let signs = vec![0u8];
    let forms = words_to_bytes(&[1, 5, 6]);
    let good = words_to_bytes(&[0, 0, 2, 0, 4, 5, 5]);
    let late = BTreeMap::new();

    let ok = audit_positives(7, &signs, &forms, &late, &good[..]).expect("valid prefix");
    assert_eq!(
        (ok.positives, ok.roots, ok.exceptional_roots, ok.late),
        (7, 4, 1, 0)
    );

    assert!(audit_positives(7, &signs, &forms, &late, &good[..27]).is_err());
    let mut extra = good.clone();
    extra.push(0);
    assert!(audit_positives(7, &signs, &forms, &late, &extra[..]).is_err());

    for (i, value) in [(0, 1), (1, 1), (2, 0), (3, 1), (5, 6), (6, 6), (6, NEG | 5)] {
        let mut corrupted = good.clone();
        corrupted[4 * i..4 * i + 4].copy_from_slice(&value.to_le_bytes());
        assert!(audit_positives(7, &signs, &forms, &late, &corrupted[..]).is_err());
    }

    let mut bad_late = BTreeMap::new();
    bad_late.insert(0, LateKey::Compact(0));
    assert!(audit_positives(7, &signs, &forms, &bad_late, &good[..]).is_err());
    assert!(audit_positives(7, &[4u8], &forms, &late, &good[..]).is_err());

    for bad_forms in [
        vec![0u32],
        vec![1, 5, COMPACT_SENTINEL],
        vec![2, 1, 7, 5, 6],
        vec![1, 5, 7],
    ] {
        let fbytes = words_to_bytes(&bad_forms);
        assert!(audit_positives(7, &signs, &fbytes, &late, &good[..]).is_err());
    }
}

#[test]
fn forms_encoder_and_table_roundtrip_all_variants() {
    let mut enc = FormsEncoder::new(100);
    enc.push_rank(1, &Rank::Small(1))
        .expect("self-normal skipped");
    enc.push_rank(2, &Rank::Small(50)).expect("inline inside");
    enc.push_rank(3, &Rank::Small(200)).expect("inline outside");
    enc.push_rank(4, &Rank::Small(u64::from(NEG) + 77))
        .expect("small >= NEG");
    let big: BigUint = (BigUint::from(1u8) << 96usize) + 12345u32;
    enc.push_rank(5, &Rank::Big(big.clone())).expect("big");
    enc.push_compact(6).expect("compact");
    let bytes = enc.finish().expect("finish");

    let inv = InverseTable::parse(100, &bytes).expect("inverse valid");
    assert_eq!(inv.root(&Rank::Small(1)), Some(1));
    assert_eq!(inv.root(&Rank::Small(50)), Some(2));
    assert_eq!(inv.root(&Rank::Small(200)), Some(3));
    assert_eq!(inv.root(&Rank::Small(u64::from(NEG) + 77)), Some(4));
    assert_eq!(inv.root(&Rank::Big(big.clone())), Some(5));
    assert!(inv.is_compact(6));
    assert_eq!(inv.exceptional_count(), 5);

    let table = super::format::FormsTable::parse(100, bytes).expect("table");
    assert_eq!(table.normal_lid(1).unwrap(), Some(Rank::Small(1)));
    assert_eq!(table.normal_lid(2).unwrap(), Some(Rank::Small(50)));
    assert_eq!(table.normal_lid(3).unwrap(), Some(Rank::Small(200)));
    assert_eq!(
        table.normal_lid(4).unwrap(),
        Some(Rank::Small(u64::from(NEG) + 77))
    );
    assert_eq!(table.normal_lid(5).unwrap(), Some(Rank::Big(big)));
    assert_eq!(table.normal_lid(6).unwrap(), None);
}

/// Classify all `[0, limit)` exceptions into verified divergent bitmask (`signos.bin`)
/// and strictly ascending raw late-positive LIDs.
fn census_signs_and_late(limit: u32) -> (Vec<u8>, Vec<u32>) {
    let scan = batch::scan(0, limit as usize, DEFAULT_LIMITS, true).expect("scan");
    let mut signs = vec![0u8; limit.div_ceil(8) as usize];
    let mut late = Vec::new();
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
                late.push(lid);
                continue;
            }
            if row.status == Status::Cycle {
                signs[lid as usize / 8] |= 1 << (lid % 8);
                continue;
            }
        }
        if prove_divergence(lid64, 64, 16, 4096).is_some() {
            signs[lid as usize / 8] |= 1 << (lid % 8);
        } else if engine
            .normalize_compact(&Rank::Small(lid64), 0, grammar::Budget::default())
            .is_some()
        {
            late.push(lid);
        } else {
            panic!("unclassified exception LID {lid} in test range [0, {limit})");
        }
    }
    (signs, late)
}

#[test]
fn build_audit_and_tamper_end_to_end_25k() {
    let limit = 25_000u32;
    let (signs, raw_late) = census_signs_and_late(limit);
    assert_ne!(
        signs[441 / 8] & (1 << (441 % 8)),
        0,
        "441 (Omega) must be negative"
    );

    // 1. Build from raw late LIDs (uses prefix_rank) and audit with independent preorder_rank.
    let cfg = BuildConfig::new(limit, &signs, LateInput::Raw(&raw_late));
    let out = build(&cfg).expect("build 25k");
    assert!(
        out.manifest.links > 0,
        "expected negative links in [0, 25_000)"
    );
    assert!(out.manifest.negative_components > 0);
    assert!(out.manifest.positive_classes > 0);

    let ind_late = resolve_late_independent(limit, &raw_late, grammar::Budget::default(), true)
        .expect("independent late resolution");
    let builder_late = parse_late(limit, &out.tardios).expect("parse builder tardios");
    assert_eq!(ind_late, builder_late);

    let report = audit_bytes(
        &out.manifest,
        &out.clases,
        &out.formas,
        &out.enlaces,
        &signs,
        &ind_late,
    )
    .expect("full independent audit must pass with 0 discrepancies");
    assert_eq!(report.positives.roots, out.manifest.positive_classes);
    assert_eq!(
        report.links.neg_components,
        out.manifest.negative_components
    );
    assert_eq!(report.links.links, out.manifest.links);
    assert_eq!(report.positives.late, raw_late.len());

    // 2. Verify ClassIndex queries on known terms.
    let idx = ClassIndex::from_parts(out.manifest.clone(), out.clases.clone(), out.formas.clone())
        .expect("ClassIndex::from_parts");
    assert_eq!(idx.limit(), limit);
    assert_eq!(
        idx.get(0).unwrap(),
        Fact {
            representative: 0,
            has_normal_form: true
        }
    );
    assert_eq!(
        idx.get(1).unwrap(),
        Fact {
            representative: 0,
            has_normal_form: true
        }
    );
    assert_eq!(
        idx.get(21_185).unwrap(),
        Fact {
            representative: 0,
            has_normal_form: true
        }
    );
    assert_eq!(idx.normal_lid(21_185).unwrap(), Some(Rank::Small(0)));
    assert_eq!(idx.equivalent(0, 21_185).unwrap(), Some(true));
    assert!(!idx.get(441).unwrap().has_normal_form);
    assert_eq!(idx.normal_lid(441).unwrap(), None);
    assert_eq!(idx.equivalent(0, 441).unwrap(), Some(false));
    assert_eq!(idx.words(0, 4).unwrap(), vec![0, 0, 2, 0]);
    assert!(matches!(
        idx.get(limit),
        Err(ClassesError::OutOfBounds { .. })
    ));

    // 3. Verify tamper rejection on every artifact.
    let mut bad_clases = out.clases.clone();
    bad_clases[0] ^= 1;
    assert!(
        ClassIndex::from_parts(out.manifest.clone(), bad_clases.clone(), out.formas.clone())
            .is_err()
    );
    assert!(audit_bytes(
        &out.manifest,
        &bad_clases,
        &out.formas,
        &out.enlaces,
        &signs,
        &ind_late
    )
    .is_err());

    let mut bad_formas = out.formas.clone();
    bad_formas[0] ^= 1;
    assert!(
        ClassIndex::from_parts(out.manifest.clone(), out.clases.clone(), bad_formas.clone())
            .is_err()
    );
    assert!(audit_bytes(
        &out.manifest,
        &out.clases,
        &bad_formas,
        &out.enlaces,
        &signs,
        &ind_late
    )
    .is_err());

    let bad_links = format!("{}441 441 - -\n", out.enlaces);
    assert!(audit_links(limit, &signs, &bad_links, &out.clases[..]).is_err());
    assert!(parse_links(limit, "441 441 - -").is_err()); // missing trailing '\n'

    // 4. Verify raw vs resolved rebuild is byte-for-byte identical.
    let cfg_resolved = BuildConfig::new(limit, &signs, LateInput::Resolved(&out.tardios));
    let out2 = build(&cfg_resolved).expect("rebuild from resolved tardios");
    assert_eq!(out2.clases, out.clases);
    assert_eq!(out2.formas, out.formas);
    assert_eq!(out2.enlaces, out.enlaces);
    assert_eq!(out2.manifest, out.manifest);
    assert_eq!(
        resolve_late_lids(
            limit,
            &raw_late,
            DEFAULT_LIMITS,
            grammar::Budget::default(),
            false
        )
        .expect("seq late")
        .1,
        out.tardios
    );
}

#[test]
fn real_late_positives_resolve_identically_across_prefix_and_preorder() {
    // 951_705 and 1_351_113 are real 256/4096 late positives; 50_118_297 has a compact normal form.
    let late = [951_705u32, 1_351_113, 50_118_297];
    let limit = 60_000_000u32;
    let budget = grammar::Budget::default();
    let (builder_map, tardios_txt) =
        resolve_late_lids(limit, &late, DEFAULT_LIMITS, budget, true).expect("builder late");
    let auditor_map = resolve_late_independent(limit, &late, budget, true).expect("auditor late");
    assert_eq!(builder_map, auditor_map);
    assert_eq!(
        parse_late(limit, &tardios_txt).expect("roundtrip"),
        builder_map
    );
    assert!(matches!(
        builder_map.get(&951_705),
        Some(LateKey::Explicit(_))
    ));
    assert_eq!(
        builder_map.get(&1_351_113),
        Some(&LateKey::Compact(1_351_113))
    );
    assert_eq!(
        builder_map.get(&50_118_297),
        Some(&LateKey::Compact(50_118_297))
    );
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn fs_atomic_build_audit_and_open_dir() {
    let limit = 2_048u32;
    let (signs, raw_late) = census_signs_and_late(limit);
    let cfg = BuildConfig::new(limit, &signs, LateInput::Raw(&raw_late));

    let base = std::env::temp_dir().join(format!("limb-classes-fs-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&base);
    let dest = base.join("nl-classes-2k");

    let manifest = build_to_dir(&dest, &cfg, true).expect("build_to_dir with self_audit");
    assert_eq!(manifest.limit, limit);
    // Refuses to overwrite existing destination.
    assert!(build_to_dir(&dest, &cfg, false).is_err());

    let report = audit_dir(&dest, None).expect("audit_dir");
    assert_eq!(report.positives.roots, manifest.positive_classes);
    assert_eq!(report.links.neg_components, manifest.negative_components);

    let idx = open_dir(&dest).expect("open_dir");
    assert_eq!(idx.limit(), limit);
    assert!(!idx.get(441).unwrap().has_normal_form);

    // Corrupt a single byte in clases.bin on disk and verify both open_dir and audit_dir reject it.
    let mut bytes = std::fs::read(dest.join("clases.bin")).expect("read clases.bin");
    bytes[441 * 4] ^= 0x01;
    std::fs::write(dest.join("clases.bin"), &bytes).expect("tamper clases.bin");
    assert!(open_dir(&dest).is_err());
    assert!(audit_dir(&dest, None).is_err());

    std::fs::remove_dir_all(&base).expect("cleanup temp dir");
}
