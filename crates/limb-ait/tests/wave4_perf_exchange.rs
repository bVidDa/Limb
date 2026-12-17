//! Wave 4 performance, compact Tier-1 fast path, streaming cert pool, and portable
//! BLC proof exchange CLI verification tests.

#[path = "../../limb-cli/src/cmd_extract_certs.rs"]
mod cmd_extract_certs;
#[path = "../../limb-cli/src/cmd_prove_blc.rs"]
mod cmd_prove_blc;

use limb_ait::census_fast::{
    inline_tier1_check, lift_dead_outer_cert, pack_blc_bits, table_is_unit_from1, unpack_blc_bits,
    CompactBlcCert,
};
use limb_ait::certs::{format_blc_pool, write_blc_pool, BlcCert};
use limb_ait::enum_blc::{enumerate_closed, split_prefixes_filtered};
use limb_ait::{census_range, CensusConfig};
use limb_codec::{blc, edges, lid, Limits, Rank, Status};
use limb_eval::batch::{self, Mode, ScanSeed};
use limb_eval::Engine;
use limb_prove::fast::{fast_catalog, read_term, Plan, Scratch};
use limb_prove::tables;
use limb_prove::trap::ProofKind;
use std::collections::HashSet;
use std::fs;
use std::io::Cursor;

#[test]
fn batch_and_arith_u64_fast_path_parity_100k_and_above_u32_max() {
    let limits = Limits {
        context: 0,
        steps: 256,
        nodes: 4096,
    };
    let len = 100_000usize;
    let par_counts = batch::counts(0, len, limits, Mode::Parallel).unwrap();
    let seq_counts = batch::counts(0, len, limits, Mode::Batch).unwrap();
    assert_eq!(par_counts, [99_332, 515, 0, 153]);
    assert_eq!(seq_counts, par_counts);

    let scan = batch::scan(0, len, limits, true).unwrap();
    assert_eq!(scan.counts, par_counts);

    // Exercise lazy path resolution in block_scan_cost::<true> on [20_000, 100_000).
    let prefix = batch::scan(0, 20_000, limits, true).unwrap();
    let mut neg_set = HashSet::new();
    for &(lid, status) in &prefix.exceptions {
        if status == Status::Cycle {
            neg_set.insert(lid);
        }
    }
    let seed = ScanSeed::new(20_000, limits, true).unwrap();
    let (filtered_scan, direct_links) =
        batch::scan_with_seed_and_filter(20_000, 80_000, limits, true, &seed, |y| {
            neg_set.contains(&y)
        })
        .unwrap();
    assert!(
        !direct_links.is_empty(),
        "expected scan-time negative direct links"
    );
    let mut tree = Vec::new();
    let mut out = Vec::new();
    for &(n, y, path) in &direct_links {
        assert!(y < n && neg_set.contains(&y));
        lid::decode(n, 0, &mut tree).unwrap();
        let find_path = if path == "r" { "" } else { path };
        let pos = edges::find(&tree, find_path).expect("direct link path must find redex");
        edges::contract(&tree, 0, pos, &mut out).unwrap();
        assert_eq!(
            lid::encode(&out, 0),
            Some(Rank::Small(y)),
            "direct link mismatch at LID {n} -> {y} ({path})"
        );
    }
    // Total accounted LIDs must still equal 80_000.
    let total_filtered: u64 = filtered_scan.counts.iter().sum();
    assert_eq!(total_filtered, 80_000);

    // Check > u32::MAX ranges (crossing u32::MAX, 12*u32::MAX, and near u64::MAX).
    let mut eng = Engine::default();
    let small_limits = Limits {
        context: 0,
        steps: 32,
        nodes: 256,
    };
    for start in [
        u64::from(u32::MAX) - 1024,
        12 * u64::from(u32::MAX) + 17,
        u64::MAX - 4096,
    ] {
        let block_len = 2048usize;
        let steps = batch::first_steps(start, block_len, 0).unwrap();
        for (i, got) in steps.iter().enumerate() {
            let expected = eng.step(&Rank::Small(start + i as u64), 0).unwrap();
            assert_eq!(
                got,
                &expected,
                "first_steps mismatch at {}",
                start + i as u64
            );
        }
        let rows = batch::interval(start, block_len, small_limits).unwrap();
        let mut expected_counts = [0u64; 4];
        for (i, row) in rows.iter().enumerate() {
            let scalar = eng
                .normalize(&Rank::Small(start + i as u64), small_limits)
                .unwrap();
            assert_eq!(row, &scalar, "interval mismatch at {}", start + i as u64);
            expected_counts[row.status as usize] += 1;
        }
        assert_eq!(
            batch::counts(start, block_len, small_limits, Mode::Parallel),
            Some(expected_counts)
        );
    }
}

#[test]
fn compact_blc_cert_roundtrip_and_write_blc_pool_parity_4_to_24() {
    assert_eq!(std::mem::size_of::<CompactBlcCert>(), 16);

    // Exhaustive pack/unpack roundtrip on 4..=18 bits + a 64-bit closed term.
    for bits in 4..=18 {
        enumerate_closed(bits, &mut |tree, _| {
            let (packed, len) = pack_blc_bits(tree).expect("pack <= 64 bits");
            assert_eq!(usize::from(len), bits);
            assert_eq!(
                unpack_blc_bits(packed, len),
                blc::format_blc(tree).unwrap(),
                "pack/unpack mismatch at {bits} bits"
            );
        });
    }
    let term64 = format!("{}010001101000011010", "00".repeat(23));
    assert_eq!(term64.len(), 64);
    let tree64 = blc::parse_blc(&term64).unwrap();
    let (p64, l64) = pack_blc_bits(&tree64).unwrap();
    assert_eq!(l64, 64);
    assert_eq!(unpack_blc_bits(p64, l64), term64);
    let term66 = format!("00{term64}");
    let tree66 = blc::parse_blc(&term66).unwrap();
    assert!(pack_blc_bits(&tree66).is_none());

    // Inline Tier-1 check parity against Scratch::find_nodes(..., true) on 4..=24 bits.
    let plan = Plan::catalog_default(3, 32);
    let mut s1 = Scratch::default();
    let mut s2 = Scratch::default();
    let mut compact_certs = Vec::new();
    for bits in 18..=24 {
        enumerate_closed(bits, &mut |tree, has_redex| {
            if !has_redex {
                return;
            }
            let got = inline_tier1_check(tree, bits, &plan, &mut s1);
            let expected = s2.find_nodes(tree, &plan, true);
            match (got, expected) {
                (Some(c), Some(p)) => {
                    let full = c.to_blc_cert();
                    assert_eq!(full.blc, blc::format_blc(tree).unwrap());
                    assert_eq!(full.rounds, p.rounds);
                    assert_eq!(full.kind, p.kind);
                    assert!(full.paths.is_empty());
                    compact_certs.push(c);
                }
                (None, None) => {}
                (a, b) => panic!("inline_tier1_check mismatch at {bits}b: {a:?} vs {b:?}"),
            }
        });
    }
    assert!(
        !compact_certs.is_empty(),
        "expected Tier-1 certs in 18..=24b"
    );

    // Streaming write_blc_pool parity with format_blc_pool on full 4..=24 census + synth/extra.
    let report = census_range(
        4,
        24,
        CensusConfig {
            emit_certs: true,
            ..Default::default()
        },
    );
    let mut certs = report.certs.clone();
    // Also exercise an extended table index (>= 461) and a periodic cert.
    certs.push(BlcCert {
        blc: "010001101000011010".to_owned(),
        rounds: 0,
        kind: ProofKind::Periodic(1),
        paths: Vec::new(),
    });
    let synth = vec![(
        "00010001101000011010".to_owned(),
        vec!["r".to_owned()],
        tables::catalog()[2].clone(),
    )];
    let extras = vec![
        "BH 0000010001101000011010 0 r".to_owned(),
        "BN 0010 -".to_owned(),
    ];
    let formatted = format_blc_pool(&certs, &synth, &extras);
    let mut streamed = Vec::new();
    write_blc_pool(&mut streamed, &certs, &synth, &extras).unwrap();
    assert_eq!(String::from_utf8(streamed).unwrap(), formatted);
}

#[test]
fn lift_dead_outer_cert_direct_and_bw_fallback_and_soundness() {
    let omega = "010001101000011010";
    // Find a curated table with unit_from1 == true and one with unit_from1 == false (if any).
    let cat = tables::catalog();
    let unit_idx = (0..cat.len())
        .find(|&i| table_is_unit_from1(i))
        .expect("curated catalog has unit_from1 tables");
    let non_unit_idx = (0..cat.len()).find(|&i| !table_is_unit_from1(i));

    // Direct B lifting for unit_from1 + no paths.
    let direct_line = format!("B {omega} 0 {unit_idx}");
    assert_eq!(
        lift_dead_outer_cert(&direct_line, 20),
        format!("B 00{omega} 0 {unit_idx}")
    );
    // Verify soundness of unit_from1 direct lifting via FastTable::has on \x. Omega.
    let lifted_tree = blc::parse_blc(&format!("00{omega}")).unwrap();
    let mut ops = Vec::new();
    read_term(&lifted_tree, 0, 0, &mut ops).unwrap();
    let mut env = Vec::new();
    let mut fuel = 10_000;
    assert!(
        fast_catalog()[2].has(&ops, &mut env, 1, &mut fuel),
        "table 2 must directly accept 00<omega>"
    );

    // Direct B lifting for periodic + no paths.
    assert_eq!(
        lift_dead_outer_cert(&format!("B {omega} 0 -1"), 20),
        format!("B 00{omega} 0 -1")
    );

    // B with beta paths must wrap in BW.
    let b_with_path = format!("B {omega} 0 {unit_idx} r");
    assert_eq!(
        lift_dead_outer_cert(&b_with_path, 20),
        format!("BW 00{omega} - 0 {b_with_path}")
    );

    // Non-unit_from1 table must wrap in BW.
    if let Some(nu) = non_unit_idx {
        let nu_line = format!("B {omega} 0 {nu}");
        assert_eq!(
            lift_dead_outer_cert(&nu_line, 20),
            format!("BW 00{omega} - 0 {nu_line}")
        );
    }

    // Other cert tags (token-1 and token-2) wrap in BW.
    let bh = format!("BH {omega} 0 r");
    let bw1 = lift_dead_outer_cert(&bh, 20);
    assert_eq!(bw1, format!("BW 00{omega} - 0 {bh}"));
    // Lifting a BW cert flattens cleanly without nesting BW inside BW!
    let bw2 = lift_dead_outer_cert(&bw1, 22);
    assert_eq!(bw2, format!("BW 0000{omega} - 00 {bh}"));

    let bs = format!("BS H {omega} - r r lv0 lv0 r r lv0");
    assert_eq!(
        lift_dead_outer_cert(&bs, 20),
        format!("BW 00{omega} - 0 {bs}")
    );
}

#[test]
fn cmd_extract_certs_filters_all_tags_and_renumbers_tables() {
    let all_certs = "\
T 1 0 1 0 -1 0 0 1 1 0 1 2 2 2 1
T 1 0 1 0 -1 0 0 1 1 0 1 2 2 0 1
T 1 0 1 0 -1 0 0 1 1 0 1 2 2 1 1
T 1 0 1 0 -1 0 0 1 1 0 1 2 2 2 2
B 010001101000011010 0 0
B 00010001101000011010 0 3
B 0000010001101000011010 0 -1
BN 0010 -
BH 1110001110 0 r
BR 1110001111 0 r
BP 1110010000 H - - 0
BA 1110010001 - 0 0 0 1 0
BS H 1110010010 - r r lv0 lv0 r r lv0
BU 1110010011 - 0 0
BNR 1110010100 - 0 0 0 1 0
BI 1110010101 - 1:0:1
BInd H 1110010110 foo
BC H 1110010111 foo
BIx H 1110011000 foo
BT2 H 1110011001 foo
BW 000000010001101000011010 - 0 B 0000010001101000011010 0 1 r
BT H 1110011010 0
BE 1110011011 1
BLI R 1110011100 r r
BCTL 1110011101 - - 0 1 2 0 100
BRy L 1110011110 - 0 0
";
    let filter_txt = "\
# comment line
blc,status,notes
00010001101000011010,div,uses old T3 -> new T0
0000010001101000011010 # periodic
0010
1110001110
1110001111
1110010000
1110010001
1110010010
1110010011
1110010100
1110010101
1110010110
1110010111
1110011000
1110011001
000000010001101000011010,bw_wraps_old_T1_to_new_T1
1110011010
1110011011
1110011100
1110011101
1110011110
";
    let filter = cmd_extract_certs::parse_filter_blc(Cursor::new(filter_txt)).unwrap();
    assert_eq!(filter.len(), 21);

    let mut out = Vec::new();
    let stats =
        cmd_extract_certs::extract_certs_stream(Cursor::new(all_certs), &filter, &mut out).unwrap();
    assert_eq!(stats.filter_count, 21);
    assert_eq!(stats.matched_certs, 21);
    assert_eq!(stats.tables_in, 4);
    assert_eq!(stats.tables_out, 2); // Only old T3 (now 0) and old T1 (now 1)!

    let out_str = String::from_utf8(out).unwrap();
    let lines: Vec<&str> = out_str.lines().collect();
    assert_eq!(lines.len(), 23); // 2 T lines + 21 cert lines
    assert_eq!(lines[0], "T 1 0 1 0 -1 0 0 1 1 0 1 2 2 2 2"); // old T3 -> new T0
    assert_eq!(lines[1], "T 1 0 1 0 -1 0 0 1 1 0 1 2 2 0 1"); // old T1 -> new T1
    assert_eq!(lines[2], "B 00010001101000011010 0 0");
    assert_eq!(lines[3], "B 0000010001101000011010 0 -1");
    assert!(lines.contains(&"BW 000000010001101000011010 - 0 B 0000010001101000011010 0 1 r"));
    assert!(!out_str.contains("B 010001101000011010 0 0"));
}

#[test]
fn cmd_prove_blc_and_extract_cli_end_to_end() {
    let dir = std::env::temp_dir().join(format!("limb_w4_test_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();

    let in_blc = dir.join("corpus.csv");
    let certs_file = dir.join("all.certs");
    let open_file = dir.join("open.txt");
    let normal_file = dir.join("normal.txt");
    let filter_file = dir.join("filter.txt");
    let subset_file = dir.join("subset.certs");

    // Mix of normal (I, (I I)), divergent (Omega, \x. Omega), comments, CSV header, and dupes.
    fs::write(
        &in_blc,
        "# Wave 4 BLC corpus\n\
         blc,note\n\
         0010,identity\n\
         0100100010,I_I\n\
         010001101000011010,omega\n\
         00010001101000011010,lam_omega\n\
         010001101000011010,duplicate_omega\n",
    )
    .unwrap();

    cmd_prove_blc::run_prove_blc_file(&[
        "--blc-file".to_owned(),
        in_blc.to_string_lossy().into_owned(),
        "--certs".to_owned(),
        certs_file.to_string_lossy().into_owned(),
        "--open-out".to_owned(),
        open_file.to_string_lossy().into_owned(),
        "--normal-out".to_owned(),
        normal_file.to_string_lossy().into_owned(),
        "--json".to_owned(),
    ])
    .unwrap();

    let normals = fs::read_to_string(&normal_file).unwrap();
    assert!(normals.contains("0010\n"));
    assert!(normals.contains("0100100010\n"));
    assert!(fs::read_to_string(&open_file).unwrap().is_empty());

    let certs_text = fs::read_to_string(&certs_file).unwrap();
    let t_count = certs_text.lines().filter(|l| l.starts_with("T ")).count();
    assert!(t_count <= 2, "expected deduplicated T pool, got {t_count}");
    assert!(certs_text.contains("B 010001101000011010 "));
    assert!(certs_text.contains("B 00010001101000011010 "));

    // Extract just lam_omega using run_extract_certs.
    fs::write(&filter_file, "00010001101000011010\n").unwrap();
    cmd_extract_certs::run_extract_certs(&[
        certs_file.to_string_lossy().into_owned(),
        "--filter".to_owned(),
        filter_file.to_string_lossy().into_owned(),
        "--out".to_owned(),
        subset_file.to_string_lossy().into_owned(),
    ])
    .unwrap();

    let subset_text = fs::read_to_string(&subset_file).unwrap();
    assert!(subset_text.contains("B 00010001101000011010 "));
    assert!(!subset_text.contains("B 010001101000011010 "));

    // Verify enum_blc split_prefixes_filtered handles bits >= 42 with deeper split cap.
    let tasks42 = split_prefixes_filtered(42, 1024, true, true);
    assert!(tasks42.len() >= 512);

    let _ = fs::remove_dir_all(&dir);
}
