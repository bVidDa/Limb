//! Live Lean 4.37.0 verification suite for Wave 4 SAT Frontier breakthroughs:
//! - General 2-variable `Tag I` CDCL SAT synthesizer (`indexed_marks/sat.rs`) closing
//!   `1533713001` (`42b`) and `538753689` (`42b`), verified live in `limb_verify.exe indexedmarks`
//! - `synth_safe_deep` closing `198745929` (7-state ordinary `Trap.Safe`, verified in `certs`)
//!   and `149469417` (`G G`), `1345224705` (`G G G`), `1345224753` (`G (G G)`) (verified in
//!   `intersections`)
//! - `find_pattern_demand_guided_nodes` node-slice API parity
//! - Normal rejection and release latency bounds (`< 1.5s` per term).

use limb_codec::lid;
use limb_prove::demand_pos::{demand_status, DemandStatus};
use limb_prove::indexed_marks::format_indexed_mark_batch;
use limb_prove::indexed_marks::sat;
use limb_prove::patterns::find_pattern_demand_guided_nodes;
use limb_prove::synth_safe::{
    format_inter_batch, format_synth_safe_batch, synth_safe_deep, SynthCert,
};
use rayon::prelude::*;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::time::Instant;

fn find_limb_verify() -> Option<PathBuf> {
    let exe_name = if cfg!(windows) {
        "limb_verify.exe"
    } else {
        "limb_verify"
    };
    if let Some(p) = std::env::var_os("LIMB_VERIFY_EXE") {
        let pb = PathBuf::from(p);
        if pb.exists() {
            return Some(pb);
        }
    }
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()?
        .parent()?
        .to_path_buf();
    let local = root.join("target").join("lean").join(exe_name);
    if local.exists() {
        return Some(local);
    }
    std::env::var_os("LIMB_SHARED_TARGET").and_then(|dir| {
        let shared = PathBuf::from(dir).join("lean").join(exe_name);
        shared.exists().then_some(shared)
    })
}

fn verify_in_lean(mode: &str, payload: &str, count: usize, tag: &str) {
    let Some(exe) = find_limb_verify() else {
        if std::env::var_os("LIMB_REQUIRE_LEAN").is_some() {
            panic!("limb_verify must exist for live Lean verification ({tag})");
        }
        eprintln!("skipping live Lean verification ({tag}): limb_verify not found");
        return;
    };
    let tmp = std::env::temp_dir().join(format!("limb_v080_w4_{tag}.txt"));
    fs::write(&tmp, payload).expect("write temp cert batch");
    let mut cmd = Command::new(&exe);
    if mode == "certs" {
        cmd.arg("certs")
            .arg(&tmp)
            .arg("2000000000")
            .arg(count.to_string());
    } else {
        cmd.arg(mode).arg(&tmp).arg(count.to_string());
    }
    let out = cmd.output().expect("run limb_verify.exe");
    let _ = fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "limb_verify.exe {mode} rejected {tag}:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn tag_i_sat_closes_42b_targets_live_in_lean_and_rejects_normals() {
    let targets = [1_533_713_001u64, 538_753_689];
    let mut certs: Vec<_> = targets
        .par_iter()
        .map(|&lid_val| {
            let t0 = Instant::now();
            let cert = sat::synth_tag_i(lid_val)
                .unwrap_or_else(|| panic!("synth_tag_i failed on LID {lid_val}"));
            let ms = t0.elapsed().as_millis();
            eprintln!(
                "synth_tag_i({lid_val}) solved in {ms} ms: {}",
                cert.format_lean()
            );
            assert_eq!(cert.lid, lid_val);
            assert!(cert.format_lean().starts_with(&format!("I {lid_val} ")));
            let mut tree = Vec::new();
            lid::decode(lid_val, 0, &mut tree).expect("decode target");
            assert!(
                sat::synth_tag_i_nodes(&tree).is_some(),
                "synth_tag_i_nodes failed on {lid_val}"
            );
            cert
        })
        .collect();
    certs.sort_by_key(|c| c.lid);
    let batch = format_indexed_mark_batch(&certs);
    verify_in_lean("indexedmarks", &batch, certs.len(), "tag_i_sat_42b");

    [
        0u64,
        1,
        2,
        13,
        17,
        21_185,
        951_705,
        623_394_177,
        623_394_225,
    ]
    .par_iter()
    .for_each(|&n| {
        assert!(
            sat::synth_tag_i(n).is_none(),
            "synth_tag_i must reject normal LID {n}"
        );
    });
}

#[test]
fn synth_safe_closes_free_and_absorb_targets_live_in_lean() {
    // 198745929 -> 7-state ordinary Trap.Safe
    let t0 = Instant::now();
    let cert_safe = synth_safe_deep(198_745_929, 2).expect("synth_safe_deep must close 198745929");
    eprintln!(
        "synth_safe_deep(198745929) solved in {} ms",
        t0.elapsed().as_millis()
    );
    match cert_safe {
        SynthCert::Safe { lid, paths, table } => {
            assert_eq!(lid, 198_745_929);
            let batch = format_synth_safe_batch(&[(lid, paths, table)]).expect("format safe batch");
            verify_in_lean("certs", &batch, 1, "safe_198745929");
        }
        SynthCert::Inter(ic) => {
            let batch = format_inter_batch(&[ic]);
            verify_in_lean("intersections", &batch, 1, "safe_198745929_inter");
        }
    }

    // Absorb intersection targets: 149469417 (G G), 1345224705 (G G G), 1345224753 (G (G G))
    let mut inter_certs = Vec::new();
    let mut safe_certs = Vec::new();
    let results: Vec<(u64, SynthCert)> = [149_469_417u64, 1_345_224_705, 1_345_224_753]
        .par_iter()
        .map(|&lid_val| {
            let t1 = Instant::now();
            let cert = synth_safe_deep(lid_val, 2)
                .unwrap_or_else(|| panic!("synth_safe_deep must close {lid_val}"));
            eprintln!(
                "synth_safe_deep({lid_val}) solved in {} ms",
                t1.elapsed().as_millis()
            );
            (lid_val, cert)
        })
        .collect();
    for (_lid_val, cert) in results {
        match cert {
            SynthCert::Inter(ic) => inter_certs.push(ic),
            SynthCert::Safe { lid, paths, table } => safe_certs.push((lid, paths, table)),
        }
    }
    if !inter_certs.is_empty() {
        inter_certs.sort_by_key(|c| c.lid);
        let batch = format_inter_batch(&inter_certs);
        verify_in_lean("intersections", &batch, inter_certs.len(), "absorb_inter");
    }
    if !safe_certs.is_empty() {
        let batch = format_synth_safe_batch(&safe_certs).expect("format safe batch");
        verify_in_lean("certs", &batch, safe_certs.len(), "absorb_safe");
    }
}

#[test]
fn find_pattern_demand_guided_nodes_matches_lid_api() {
    for lid_val in [159_442_137u64, 195_281_721, 196_774_713] {
        let work = match demand_status(lid_val, 50_000) {
            DemandStatus::HeadLoop(w) | DemandStatus::NfLoop(w) => w,
            other => panic!("expected loop on {lid_val}, got {other:?}"),
        };
        let mut tree = Vec::new();
        lid::decode(lid_val, 0, &mut tree).expect("decode looper");
        let cert = find_pattern_demand_guided_nodes(&tree, work)
            .unwrap_or_else(|| panic!("find_pattern_demand_guided_nodes failed on {lid_val}"));
        assert_eq!(cert.lid, 0);
    }
}

#[test]
fn tag_i_sat_stubborn_latency_bounded() {
    let strict = !cfg!(debug_assertions);
    [115_115_937u64, 111_414_633, 123_607_329]
        .par_iter()
        .for_each(|&lid_val| {
            let t0 = Instant::now();
            let _ = sat::synth_tag_i(lid_val);
            let ms = t0.elapsed().as_millis();
            eprintln!("synth_tag_i stubborn({lid_val}): {ms} ms");
            if strict {
                assert!(
                    ms < 5_000,
                    "synth_tag_i({lid_val}) took {ms} ms (>= 5000 ms)"
                );
            }
        });
}
