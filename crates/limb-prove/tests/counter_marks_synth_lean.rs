//! Live Lean 4.36.0 verification suite for Wave 4 Zero-TCB prover breakthroughs:
//! - CDCL SAT `Tag P` synthesizer (`counter_marks_synth`) closing `41b #7` (`275369577`),
//!   `41b #6` (`169647081`), `127049517`, and `120790017` + rejecting normals
//! - Demand-guided `Patterns.lean` (`demand_status` + `find_pattern_demand_guided`) closing
//!   `159442137`, `195281721`, `196774713`
//! - `TraceProfile::Variable`-targeted `prove_normal_demand(3M)` closing `129433497`
//! - Release latency smoke test proving `< 500 ms` on stubborn unsolved terms (and `< 300 ms`
//!   for `synth_counter_mark_fast_nodes`).

use limb_codec::lid;
use limb_prove::counter_ir::{extract_counter_ir_lid, ExtractOpts, TraceProfile};
use limb_prove::counter_marks::format_counter_mark_batch;
use limb_prove::counter_marks_synth::{
    synth_counter_mark, synth_counter_mark_fast_nodes, synth_counter_mark_nodes,
};
use limb_prove::demand_pos::{demand_status, prove_normal_demand, DemandStatus};
use limb_prove::patterns::{find_pattern_demand_guided, format_pattern_batch};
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
        eprintln!("skipping live Lean verification ({tag}): limb_verify.exe not found");
        return;
    };
    let tmp = std::env::temp_dir().join(format!("limb_w4_{tag}.txt"));
    fs::write(&tmp, payload).expect("write temp cert batch");
    let out = Command::new(&exe)
        .arg(mode)
        .arg(&tmp)
        .arg(count.to_string())
        .output()
        .expect("run limb_verify.exe");
    let _ = fs::remove_file(&tmp);
    assert!(
        out.status.success(),
        "limb_verify.exe {mode} rejected {tag}:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn counter_marks_synth_closes_golden_four_live_in_lean_and_rejects_normals() {
    let golden = [275_369_577u64, 169_647_081, 127_049_517, 120_790_017];
    let mut certs = Vec::with_capacity(golden.len());
    for lid_val in golden {
        let cert = synth_counter_mark(lid_val)
            .unwrap_or_else(|| panic!("synth_counter_mark failed on golden LID {lid_val}"));
        assert_eq!(cert.lid, lid_val);
        assert!(cert.format_lean().starts_with(&format!("P {lid_val} ")));
        // Also verify node-slice entry point succeeds on decoded preorder tree.
        let mut tree = Vec::new();
        lid::decode(lid_val, 0, &mut tree).expect("decode golden");
        assert!(
            synth_counter_mark_nodes(&tree).is_some(),
            "synth_counter_mark_nodes failed on {lid_val}"
        );
        certs.push(cert);
    }
    let batch = format_counter_mark_batch(&certs);
    verify_in_lean("countermarks", &batch, certs.len(), "golden4_cm");

    for n in [
        0u64,
        1,
        2,
        13,
        17,
        21_185,
        951_705,
        623_394_177,
        623_394_225,
    ] {
        assert!(
            synth_counter_mark(n).is_none(),
            "counter_marks_synth must reject normal LID {n}"
        );
    }
}

#[test]
fn demand_guided_patterns_closes_three_loopers_live_in_lean() {
    let loopers = [159_442_137u64, 195_281_721, 196_774_713];
    let mut certs = Vec::with_capacity(loopers.len());
    for lid_val in loopers {
        let status = demand_status(lid_val, 50_000);
        let work = match status {
            DemandStatus::HeadLoop(w) | DemandStatus::NfLoop(w) => w,
            other => panic!("expected HeadLoop/NfLoop for {lid_val}, got {other:?}"),
        };
        let cert = find_pattern_demand_guided(lid_val, work)
            .unwrap_or_else(|| panic!("find_pattern_demand_guided failed on {lid_val}"));
        assert_eq!(cert.lid, lid_val);
        certs.push(cert);
    }
    let batch = format_pattern_batch(&certs);
    verify_in_lean("patterns", &batch, certs.len(), "demand_guided_pat3");
}

#[test]
fn variable_profile_demand_3m_closes_129433497() {
    let ir = extract_counter_ir_lid(
        129_433_497,
        &ExtractOpts {
            max_events: 1_024,
            ..ExtractOpts::default()
        },
    )
    .expect("extract_counter_ir_lid 129433497");
    assert_eq!(ir.profile, TraceProfile::Variable);
    assert!(
        prove_normal_demand(129_433_497, 3_000_000),
        "prove_normal_demand(129433497, 3_000_000) must prove normal form"
    );
}

#[test]
fn counter_marks_synth_stubborn_latency_under_500ms() {
    // Only assert strict wall-clock thresholds under optimized (release) builds.
    let strict = !cfg!(debug_assertions);
    for lid_val in [115_115_937u64, 111_414_633, 123_607_329, 28_228_617] {
        let t0 = Instant::now();
        let _ = synth_counter_mark(lid_val);
        let ms = t0.elapsed().as_millis();
        if strict {
            assert!(
                ms < 500,
                "synth_counter_mark({lid_val}) took {ms} ms (>= 500 ms)"
            );
        }
        let mut tree = Vec::new();
        lid::decode(lid_val, 0, &mut tree).expect("decode stubborn");
        let t1 = Instant::now();
        let _ = synth_counter_mark_fast_nodes(&tree);
        let fast_ms = t1.elapsed().as_millis();
        if strict {
            assert!(
                fast_ms < 300,
                "synth_counter_mark_fast_nodes({lid_val}) took {fast_ms} ms (>= 300 ms)"
            );
        }
    }
}
