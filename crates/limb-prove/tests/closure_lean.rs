//! End-to-end automated closure cascade + live Lean 4.36.0 kernel verification across
//! `Verify.lean` (extended tables), `Routes.lean`, `Theory/Rates.lean`, `Theory/Patterns.lean`,
//! and `Theory/Schemes.lean` (including multi-phase cycles).

use limb_codec::Rank;
use limb_eval::grammar::first_compact;
use limb_prove::cert::{format_route_batch, DivergenceCert};
use limb_prove::extended_tables::{extended_plan, extended_tables, format_lean_certs};
use limb_prove::fast::Scratch;
use limb_prove::patterns::{find_pattern, format_pattern_batch, PatternCert};
use limb_prove::rates::{find_rate, format_rate_batch, RateCert};
use limb_prove::routes::{search_route, RouteCert, RouteMode, RouteOutcome};
use limb_prove::schemes::{
    find_scheme_multiphase, format_scheme_batch, SchemeCert, SchemeMode, SchemePhase,
};
use limb_prove::tables;
use rayon::prelude::*;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn ensure_olean(root: &Path, olean_dir: &Path, module: &str, rel_src: &str) -> bool {
    let olean = olean_dir.join(format!("{module}.olean"));
    if olean.exists() {
        return true;
    }
    if let Some(parent) = olean.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let Ok(status) = Command::new("lean")
        .current_dir(root)
        .env("LEAN_PATH", olean_dir)
        .args(["-R", "lean", "-o"])
        .arg(&olean)
        .arg(root.join(rel_src))
        .status()
    else {
        return false;
    };
    status.success()
}

fn run_lean_audit_raw(args: &[&str], stdin_data: &str) -> Option<Output> {
    let root = workspace_root();
    let olean_dir = root.join("target").join("lean");
    if !olean_dir.join("Audit.olean").exists() {
        return None;
    }
    let mut child = Command::new("lean")
        .env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(root.join("lean").join("Audit.lean"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .ok()?;
    child
        .stdin
        .take()
        .expect("piped stdin")
        .write_all(stdin_data.as_bytes())
        .expect("write stdin");
    Some(child.wait_with_output().expect("wait lean"))
}

fn run_lean_module_audit(
    import_mod: &str,
    fn_call: &str,
    olean_rel: &str,
    src_rel: &str,
    payload: &str,
) -> Option<Output> {
    let root = workspace_root();
    let olean_dir = root.join("target").join("lean");
    if !olean_dir.join("Verify.olean").exists() {
        return None;
    }
    if !ensure_olean(&root, &olean_dir, olean_rel, src_rel) {
        return None;
    }
    let tmp_dir = std::env::temp_dir().join("limb_closure_lean");
    fs::create_dir_all(&tmp_dir).ok()?;
    let data_file = tmp_dir.join(format!("{import_mod}_data.txt"));
    let runner_file = tmp_dir.join(format!("{import_mod}_run.lean"));
    fs::write(&data_file, payload).ok()?;
    let escaped = data_file.to_string_lossy().replace('\\', "/");
    let script = format!(
        "import {import_mod}\ndef main : IO Unit := do {fn_call} (← Limb.Verify.openStream \"{escaped}\")\n"
    );
    fs::write(&runner_file, script).ok()?;
    let out = Command::new("lean")
        .env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(&runner_file)
        .output()
        .ok()?;
    let _ = fs::remove_file(&data_file);
    let _ = fs::remove_file(&runner_file);
    Some(out)
}

fn load_open_sample_200() -> (Vec<u64>, bool) {
    let candidate = std::env::var_os("LIMB_SHARED_TARGET")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("..")
                .join("..")
                .join("target")
        })
        .join("censo_1b")
        .join("open_final.txt");
    if let Ok(text) = fs::read_to_string(&candidate) {
        let all: Vec<u64> = text
            .lines()
            .filter_map(|l| l.trim().parse::<u64>().ok())
            .collect();
        if all.len() >= 200 {
            let sample = (0..200).map(|i| all[i * all.len() / 200]).collect();
            return (sample, true);
        }
    }
    // Fallback golden open cases covering rates, patterns, extended tables, and routes.
    (
        vec![
            5_877_801,
            17_448_489,
            18_770_409,
            31_374_377,
            50_289_129,
            52_900_161,
            100_809_177,
            102_812_409,
            134_304_273,
            13_927_852_403,
        ],
        false,
    )
}

#[test]
fn multiphase_scheme_format_and_lean_verification() {
    let two_phase = SchemeCert {
        mode: SchemeMode::H,
        lid: 13_927_852_403,
        prefix: vec![],
        required: "r".into(),
        spine: "r".into(),
        pattern: "aallaav1v1av0v0llaav1v1av0v0v0".into(),
        initial: "lv0".into(),
        steps: vec!["r0".into()],
        ret: "r".into(),
        next: "v0".into(),
        rest: vec![SchemePhase {
            pattern: "alaallaav1v1av0v0llaav1v1av0v0av0v0v0".into(),
            steps: vec!["r".into()],
            ret: "r".into(),
            next: "av0v0".into(),
        }],
    };
    let line = two_phase.format_lean();
    assert_eq!(
        line,
        "H 13927852403 - r r aallaav1v1av0v0llaav1v1av0v0v0 lv0 r0 r v0 alaallaav1v1av0v0llaav1v1av0v0av0v0v0 r r av0v0"
    );
    if let Some(out) = run_lean_audit_raw(&["schemes", "-", "1"], &format!("{line}\n")) {
        assert!(
            out.status.success(),
            "Lean Schemes.lean rejected 2-phase cert: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
}

#[test]
fn closure_cascade_200_open_cases_and_lean_audit() {
    let (lids, is_full_sample) = load_open_sample_200();
    let curated = tables::catalog();

    // Stage 1: HeadLinear(1500, 10000) + LightLinear(256, 2048)
    let s1: Vec<(u64, Option<RouteOutcome>)> = lids
        .par_iter()
        .map(|&lid| {
            let out = search_route(lid, RouteMode::HeadLinear, 1500, 10_000, curated)
                .or_else(|| search_route(lid, RouteMode::LightLinear, 256, 2048, curated));
            (lid, out)
        })
        .collect();
    let (mut routes_s1, mut certs_s1, mut rem): (Vec<RouteCert>, Vec<DivergenceCert>, Vec<u64>) =
        (Vec::new(), Vec::new(), Vec::new());
    for (lid, out) in s1 {
        match out {
            Some(RouteOutcome::Route(rc)) => routes_s1.push(rc),
            Some(RouteOutcome::Table(dc)) => certs_s1.push(dc),
            None => rem.push(lid),
        }
    }

    // Stage 2: Rates + Patterns
    let rate_res: Vec<(u64, Option<RateCert>)> = rem
        .par_iter()
        .map(|&lid| (lid, find_rate(lid, 8)))
        .collect();
    let (mut rates, mut after_rates) = (Vec::new(), Vec::new());
    for (lid, hit) in rate_res {
        match hit {
            Some(c) => rates.push(c),
            None => after_rates.push(lid),
        }
    }
    let pat_res: Vec<(u64, Option<PatternCert>)> = after_rates
        .par_iter()
        .map(|&lid| (lid, find_pattern(lid, true)))
        .collect();
    let (mut patterns, mut rem) = (Vec::new(), Vec::new());
    for (lid, hit) in pat_res {
        match hit {
            Some(c) => patterns.push(c),
            None => rem.push(lid),
        }
    }

    // Stage 3: Tier-3 Extended Tables + BestFirst(ext) + FullStrategies
    let plan = extended_plan(4, 320);
    let ext_res: Vec<(u64, Option<DivergenceCert>)> = rem
        .par_iter()
        .map_init(Scratch::default, |sc, &lid| {
            (lid, sc.find(lid, &plan, false).map(|p| p.into_cert(lid)))
        })
        .collect();
    let (mut certs_ext, mut after_ext) = (Vec::new(), Vec::new());
    for (lid, hit) in ext_res {
        match hit {
            Some(c) => certs_ext.push(c),
            None => after_ext.push(lid),
        }
    }
    let ext_slice = &extended_tables()[..320];
    let bf_res: Vec<(u64, Option<RouteOutcome>)> = after_ext
        .par_iter()
        .map(|&lid| {
            let out = search_route(lid, RouteMode::BestFirst, 96, 2048, ext_slice)
                .or_else(|| search_route(lid, RouteMode::FullStrategies, 128, 2048, ext_slice));
            (lid, out)
        })
        .collect();
    let (mut routes_ext, mut rem) = (Vec::new(), Vec::new());
    for (lid, out) in bf_res {
        match out {
            Some(RouteOutcome::Table(dc)) => certs_ext.push(dc),
            Some(RouteOutcome::Route(rc)) => routes_ext.push(rc),
            None => rem.push(lid),
        }
    }

    // Stage 4: Multi-phase Schemes + Deep Compact
    let sc_res: Vec<(u64, Option<SchemeCert>)> = rem
        .par_iter()
        .map(|&lid| (lid, find_scheme_multiphase(lid, 96, 2048)))
        .collect();
    let (mut schemes_ext, mut rem) = (Vec::new(), Vec::new());
    for (lid, hit) in sc_res {
        match hit {
            Some(c) => schemes_ext.push(c),
            None => rem.push(lid),
        }
    }
    let mut late_pos = Vec::new();
    if !rem.is_empty() {
        let ranks: Vec<Rank> = rem.iter().copied().map(Rank::Small).collect();
        let compact = first_compact(&ranks, vec![1_000_000, 4_000_000], 65_536, true);
        let mut still = Vec::new();
        for (lid, hit) in rem.into_iter().zip(compact) {
            if hit.is_some() {
                late_pos.push(lid);
            } else {
                still.push(lid);
            }
        }
        rem = still;
    }

    let closed = lids.len() - rem.len();
    let pct = 100.0 * closed as f64 / lids.len() as f64;
    eprintln!(
        "Closure sample: {closed}/{} ({pct:.1}%) | routes_s1={} certs_s1={} rates={} patterns={} certs_ext={} routes_ext={} schemes={} late_pos={} open={}",
        lids.len(),
        routes_s1.len(),
        certs_s1.len(),
        rates.len(),
        patterns.len(),
        certs_ext.len(),
        routes_ext.len(),
        schemes_ext.len(),
        late_pos.len(),
        rem.len()
    );
    if is_full_sample {
        assert!(
            pct >= 80.0,
            "expected >= 80% automated closure on 200-case stratified open sample, got {pct:.1}%"
        );
    } else {
        assert_eq!(rem.len(), 0, "all fallback golden open cases must close");
    }

    // Live Lean 4.36.0 audit of EVERY certificate category!
    let mut all_routes = routes_s1;
    all_routes.extend(routes_ext);
    if !all_routes.is_empty() {
        let payload = format_route_batch(&all_routes).expect("unique route LIDs");
        let cnt = all_routes.len().to_string();
        if let Some(out) = run_lean_audit_raw(&["routes", "-", "100000000000", &cnt], &payload) {
            assert!(
                out.status.success(),
                "Routes.lean rejected batch:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    if !certs_s1.is_empty() {
        let payload = format_lean_certs(&certs_s1, curated).expect("valid s1 certs");
        let cnt = certs_s1.len().to_string();
        if let Some(out) = run_lean_audit_raw(&["certs", "-", "100000000000", &cnt], &payload) {
            assert!(
                out.status.success(),
                "Verify.lean rejected certs_s1:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    if !certs_ext.is_empty() {
        let payload = format_lean_certs(&certs_ext, extended_tables()).expect("valid ext certs");
        let cnt = certs_ext.len().to_string();
        if let Some(out) = run_lean_audit_raw(&["certs", "-", "100000000000", &cnt], &payload) {
            assert!(
                out.status.success(),
                "Verify.lean rejected extended certs:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    if !rates.is_empty() {
        rates.sort_by_key(|c| c.lid);
        let payload = format_rate_batch(&rates);
        let call = format!("(fun s => Limb.Theory.Rates.audit s {})", rates.len());
        if let Some(out) = run_lean_module_audit(
            "Theory.Rates",
            &call,
            "Theory/Rates",
            "lean/Theory/Rates.lean",
            &payload,
        ) {
            assert!(
                out.status.success(),
                "Rates.lean rejected batch:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    if !patterns.is_empty() {
        patterns.sort_by_key(|c| c.lid);
        let payload = format_pattern_batch(&patterns);
        let call = format!("(fun s => Limb.Theory.Patterns.audit s {})", patterns.len());
        if let Some(out) = run_lean_module_audit(
            "Theory.Patterns",
            &call,
            "Theory/Patterns",
            "lean/Theory/Patterns.lean",
            &payload,
        ) {
            assert!(
                out.status.success(),
                "Patterns.lean rejected batch:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    if !schemes_ext.is_empty() {
        schemes_ext.sort_by_key(|c| c.lid);
        let payload = format_scheme_batch(&schemes_ext);
        let cnt = schemes_ext.len().to_string();
        if let Some(out) = run_lean_audit_raw(&["schemes", "-", &cnt], &payload) {
            assert!(
                out.status.success(),
                "Schemes.lean rejected batch:\n{}\n{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
        }
    }

    // Soundness rejection checks in Lean for Patterns.lean and Rates.lean.
    if let Some(out) = run_lean_module_audit(
        "Theory.Rates",
        "(fun s => Limb.Theory.Rates.audit s 1)",
        "Theory/Rates",
        "lean/Theory/Rates.lean",
        "A 21185 r 0 0 0 1 0\n",
    ) {
        assert!(
            !out.status.success(),
            "Rates.lean must reject normalizing 21185"
        );
    }
    if let Some(out) = run_lean_module_audit(
        "Theory.Patterns",
        "(fun s => Limb.Theory.Patterns.audit s 1)",
        "Theory/Patterns",
        "lean/Theory/Patterns.lean",
        "21185 H - - 0\n",
    ) {
        assert!(
            !out.status.success(),
            "Patterns.lean must reject normalizing 21185"
        );
    }
}
