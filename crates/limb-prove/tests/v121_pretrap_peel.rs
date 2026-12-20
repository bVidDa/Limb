//! Wave-1 v1.2.1 integration tests for `PreTrap v2` (`BPT`, `m <= 9`, `erasing`, `S_{m-1}`, PO)
//! and `PeelGfp-256` (`BIx I`, `[u64; 4]`, `MAX_K = 2..=5`, flattened `c0` states, hybrid).

use limb_codec::{blc, lid};
use limb_prove::indexed_marks::find_indexed_mark_nodes;
use limb_prove::pretrap::{find_pretrap_deep_nodes, verify_pretrap_nodes};
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

/// All 8 newly closed v1.2.1 `PreTrap v2` (`BPT`) targets across `[0, 1B)` and `BLC 46`.
const V121_BPT_LIDS: &[u64] = &[
    425_051_745,
    523_303_209,
    787_128_633,
    967_634_217,
    1_119_184_377,
    1_150_972_497,
    1_315_647_801,
    36_877_304_169,
];

/// All 3 newly closed v1.2.1 `PeelGfp-256` (`BIx I`) targets across `[0, 1B)` and `BLC 46`.
const V121_BIX_LIDS: &[u64] = &[832_541_769, 902_712_393, 1_700_714_457];

/// Canonical BLC normalizer canaries (`I`, `c2 c2`, `(K I) Ω`).
const CANARY_BLCS: &[(&str, &str)] = &[
    ("I", "0010"),
    ("c2_c2", "0100000111001110100000011100111010"),
    ("K_I_Omega", "010100001100010010001101000011010"),
];

/// Frontier normalizer canary LIDs (`3703063497`, `3703063689`, `523469097`, `558284841`).
const CANARY_LIDS: &[u64] = &[3_703_063_497, 3_703_063_689, 523_469_097, 558_284_841];

fn find_limb_verify() -> Option<PathBuf> {
    let ws = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()?
        .parent()?
        .to_path_buf();
    let local = ws.join("target").join("lean").join("limb_verify.exe");
    if local.exists() {
        return Some(local);
    }
    let fallback = PathBuf::from(
        r"C:\Users\bvidd\Documents\Claude\Source\WorldEnd\Limb\target\lean\limb_verify.exe",
    );
    fallback.exists().then_some(fallback)
}

#[test]
fn proves_all_11_v121_bpt_and_bix_targets_and_verifies_live_in_lean() {
    let t0 = Instant::now();
    let mut cert_lines = Vec::with_capacity(V121_BPT_LIDS.len() + V121_BIX_LIDS.len());

    // 1. All 8 PreTrap v2 (BPT) hits.
    for &id in V121_BPT_LIDS {
        let ts = Instant::now();
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).unwrap_or_else(|| panic!("decode BPT LID {id}"));
        let bits = blc::format_blc(&nodes).unwrap_or_else(|| panic!("format BLC for {id}"));
        let cert = find_pretrap_deep_nodes(&nodes)
            .unwrap_or_else(|| panic!("PreTrap v2 missed target LID {id} ({bits})"));
        assert!(
            verify_pretrap_nodes(&nodes, &cert),
            "PreTrap v2 cert failed independent u16 verification for LID {id}"
        );
        let line = cert.format_blc(&bits);
        assert!(line.starts_with(&format!("BPT {bits} 0 - ")));
        println!(
            "BPT HIT LID {id:<11} m={} edges={:?} ({} ms)",
            cert.m,
            cert.edges,
            ts.elapsed().as_millis()
        );
        cert_lines.push(line);
    }

    // 2. All 3 PeelGfp-256 (BIx I) hits.
    for &id in V121_BIX_LIDS {
        let ts = Instant::now();
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).unwrap_or_else(|| panic!("decode BIx LID {id}"));
        let bits = blc::format_blc(&nodes).unwrap_or_else(|| panic!("format BLC for {id}"));
        let cert = find_indexed_mark_nodes(&nodes)
            .unwrap_or_else(|| panic!("PeelGfp-256 missed target LID {id} ({bits})"));
        let line = cert.format_blc(&bits);
        assert!(
            line.starts_with(&format!("BIx I {bits} ")),
            "expected BIx I cert for LID {id}, got: {line}"
        );
        println!(
            "BIx HIT LID {id:<11} pre={:?} len={} ({} ms)",
            cert.pre,
            line.len(),
            ts.elapsed().as_millis()
        );
        cert_lines.push(line);
    }

    assert_eq!(cert_lines.len(), 11);
    println!(
        "All 11 v1.2.1 W1 targets proved in {} ms",
        t0.elapsed().as_millis()
    );

    // 3. Live Lean 4.37.0 verification via limb_verify.exe blc.
    let verifier = find_limb_verify().expect("limb_verify.exe not found for live Lean check");
    let cert_path =
        std::env::temp_dir().join(format!("limb_v121_w1_certs_{}.txt", std::process::id()));
    std::fs::write(&cert_path, cert_lines.join("\n") + "\n").expect("write temp certs");
    let out = Command::new(&verifier)
        .arg("blc")
        .arg(&cert_path)
        .output()
        .expect("spawn limb_verify.exe");
    let _ = std::fs::remove_file(&cert_path);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "limb_verify.exe blc rejected certs!\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(
        stdout.contains("11 non-normalizing BLC terms"),
        "unexpected limb_verify output: {stdout}"
    );
    println!("LIVE LEAN VERIFY: {}", stdout.trim());
}

#[test]
fn rejects_all_seven_normalizer_canaries_zero_false_positives() {
    let t0 = Instant::now();
    for &(name, bits) in CANARY_BLCS {
        let nodes = blc::parse_blc(bits).unwrap_or_else(|| panic!("parse canary {name}"));
        assert!(
            find_pretrap_deep_nodes(&nodes).is_none(),
            "FALSE POSITIVE: PreTrap v2 certified normalizing canary {name}"
        );
        assert!(
            find_indexed_mark_nodes(&nodes).is_none(),
            "FALSE POSITIVE: PeelGfp-256 certified normalizing canary {name}"
        );
    }
    for &id in CANARY_LIDS {
        let mut nodes = Vec::new();
        lid::decode(id, 0, &mut nodes).unwrap_or_else(|| panic!("decode canary LID {id}"));
        assert!(
            find_pretrap_deep_nodes(&nodes).is_none(),
            "FALSE POSITIVE: PreTrap v2 certified normalizing canary LID {id}"
        );
        assert!(
            find_indexed_mark_nodes(&nodes).is_none(),
            "FALSE POSITIVE: PeelGfp-256 certified normalizing canary LID {id}"
        );
    }
    println!(
        "7/7 normalizer canaries cleanly rejected (0 false positives) in {} ms",
        t0.elapsed().as_millis()
    );
}
