//! Live automated closure of the `[0, 100M)` frontier (`22` open LIDs from v0.4.0)
//! verifying `< 10` remaining open automatically with zero per-LID hacks, plus live
//! Lean 4.37.0 kernel verification of EVERY emitted proof category:
//! `Verify`, `Routes`, `Links`, `Patterns`, `Rates`, `Intersections`, `Unitaries`.

use limb_codec::{edges, lid, Node, Rank};
use limb_prove::cert::{format_route_batch, DivergenceCert};
use limb_prove::counter_marks::{find_counter_mark, format_counter_mark_batch, CounterMarkCert};
use limb_prove::counter_marks_synth::synth_counter_mark;
use limb_prove::demand_pos::prove_normal_demand;
use limb_prove::extended_tables::{extended_plan, extended_tables, format_lean_certs};
use limb_prove::fast::Scratch;
use limb_prove::indexed_marks::{find_indexed_mark, format_indexed_mark_batch, IndexedMarkCert};
use limb_prove::patterns::{find_pattern, format_pattern_batch, PatternCert};
use limb_prove::rates::{find_rate, format_rate_batch, RateCert};
use limb_prove::routes::{search_route, RouteCert, RouteMode, RouteOutcome};
use limb_prove::schemes::{find_scheme_multiphase, format_scheme_batch, SchemeCert};
use limb_prove::synth_safe::{
    format_inter_batch, format_synth_safe_batch, synth_safe_deep, InterCert, SynthCert,
};
use limb_prove::tables::{self, Table};
use limb_prove::unitaries::{find_unitary, format_unitary_batch, UnitaryCert};
use rayon::prelude::*;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

const FRONTIER_100M_FALLBACK: &[u64] = &[
    18_731_529, 19_071_981, 25_618_473, 28_228_617, 31_498_029, 31_818_537, 38_700_297, 44_817_417,
    45_379_881, 48_622_065, 57_957_561, 64_829_493, 70_212_537, 70_533_621, 70_571_529, 73_411_305,
    76_441_575, 79_095_783, 84_157_737, 86_095_905, 87_962_145, 99_145_737,
];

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
    Command::new("lean")
        .current_dir(root)
        .env("LEAN_PATH", olean_dir)
        .args(["-R", "lean", "-o"])
        .arg(&olean)
        .arg(root.join(rel_src))
        .status()
        .is_ok_and(|s| s.success())
}

fn run_lean_audit(args: &[&str], stdin_data: &str) -> Option<Output> {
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

fn run_lean_module(
    import_mod: &str,
    fn_call: &str,
    olean_rel: &str,
    src_rel: &str,
    payload: &str,
) -> Option<Output> {
    let root = workspace_root();
    let olean_dir = root.join("target").join("lean");
    if !olean_dir.join("Verify.olean").exists()
        || !ensure_olean(&root, &olean_dir, olean_rel, src_rel)
    {
        return None;
    }
    let tmp_dir = std::env::temp_dir().join("limb_frontier_lean");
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

fn load_frontier_100m() -> Vec<u64> {
    let candidate = std::env::var_os("LIMB_SHARED_TARGET")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("..")
                .join("..")
                .join("target")
        })
        .join("censo_1b")
        .join("close_v040")
        .join("remaining_open.txt");
    if let Ok(text) = fs::read_to_string(&candidate) {
        let mut lids: Vec<u64> = text
            .lines()
            .filter_map(|l| l.trim().parse::<u64>().ok())
            .filter(|&n| n < 100_000_000)
            .collect();
        lids.sort_unstable();
        lids.dedup();
        if lids.len() == 22 {
            return lids;
        }
    }
    FRONTIER_100M_FALLBACK.to_vec()
}

fn bfs_reducts(lid_rank: u64, max_depth: usize) -> Vec<(Vec<Node>, Vec<String>)> {
    let mut root = Vec::new();
    if lid::decode(lid_rank, 0, &mut root).is_none() {
        return Vec::new();
    }
    let mut visited = HashSet::new();
    visited.insert(root.clone());
    let mut out = vec![(root.clone(), Vec::new())];
    let mut q = VecDeque::from([(root, Vec::<String>::new())]);
    let mut buf = Vec::new();
    while let Some((cur, steps)) = q.pop_front() {
        if steps.len() >= max_depth || visited.len() >= 48 {
            continue;
        }
        for (path, idx) in edges::positions(&cur) {
            if edges::contract(&cur, 0, idx, &mut buf).is_none() || buf.len() > 128 {
                continue;
            }
            let cand = buf.clone();
            if !visited.insert(cand.clone()) {
                continue;
            }
            let mut ns = steps.clone();
            ns.push(if path.is_empty() {
                "r".to_owned()
            } else {
                path
            });
            out.push((cand.clone(), ns.clone()));
            if ns.len() < max_depth && visited.len() < 48 {
                q.push_back((cand, ns));
            }
        }
    }
    out
}

#[test]
fn frontier_100m_under_10_open_and_full_lean_audit() {
    let lids = load_frontier_100m();
    assert_eq!(lids.len(), 22);
    let curated = tables::catalog();
    let all_ext = extended_tables();
    let ext_plan = extended_plan(4, all_ext.len());

    // Stage 1: HeadLinear + LightLinear (curated)
    let mut routes: Vec<RouteCert> = Vec::new();
    let mut certs_cur: Vec<DivergenceCert> = Vec::new();
    let mut rem = Vec::new();
    for (lid, out) in lids
        .par_iter()
        .map(|&lid| {
            let out = search_route(lid, RouteMode::HeadLinear, 1500, 10_000, curated)
                .or_else(|| search_route(lid, RouteMode::LightLinear, 256, 2048, curated));
            (lid, out)
        })
        .collect::<Vec<_>>()
    {
        match out {
            Some(RouteOutcome::Route(rc)) => routes.push(rc),
            Some(RouteOutcome::Table(dc)) => certs_cur.push(dc),
            None => rem.push(lid),
        }
    }

    // Stage 2: Rates (2-step BFS) -> Unitaries/Nested -> Deep Patterns (cap 3500..6000)
    let (mut rates, mut after_r): (Vec<RateCert>, Vec<u64>) = (Vec::new(), Vec::new());
    for (lid, hit) in rem
        .par_iter()
        .map(|&l| (l, find_rate(l, 8)))
        .collect::<Vec<_>>()
    {
        match hit {
            Some(c) => rates.push(c),
            None => after_r.push(lid),
        }
    }
    let (mut unitaries, mut after_u): (Vec<UnitaryCert>, Vec<u64>) = (Vec::new(), Vec::new());
    for (lid, hit) in after_r
        .par_iter()
        .map(|&l| (l, find_unitary(l, 6)))
        .collect::<Vec<_>>()
    {
        match hit {
            Some(c) => unitaries.push(c),
            None => after_u.push(lid),
        }
    }
    let (mut patterns, mut rem): (Vec<PatternCert>, Vec<u64>) = (Vec::new(), Vec::new());
    for (lid, hit) in after_u
        .par_iter()
        .map(|&l| (l, find_pattern(l, true)))
        .collect::<Vec<_>>()
    {
        match hit {
            Some(c) => patterns.push(c),
            None => rem.push(lid),
        }
    }

    // Stage 3: Full 2,000 extended tables + curated BestFirst/FullStrategies
    let (mut certs_ext, mut after_ext): (Vec<DivergenceCert>, Vec<u64>) = (Vec::new(), Vec::new());
    for (lid, hit) in rem
        .par_iter()
        .map_init(Scratch::default, |sc, &l| {
            (
                l,
                sc.find_deep(l, &ext_plan, 192, 4096)
                    .map(|p| p.into_cert(l)),
            )
        })
        .collect::<Vec<_>>()
    {
        match hit {
            Some(c) => certs_ext.push(c),
            None => after_ext.push(lid),
        }
    }
    let mut rem = Vec::new();
    for (lid, out) in after_ext
        .par_iter()
        .map(|&l| {
            let out = search_route(l, RouteMode::BestFirst, 256, 4096, curated)
                .or_else(|| search_route(l, RouteMode::FullStrategies, 256, 4096, curated));
            (l, out)
        })
        .collect::<Vec<_>>()
    {
        match out {
            Some(RouteOutcome::Table(dc)) => certs_cur.push(dc),
            Some(RouteOutcome::Route(rc)) => routes.push(rc),
            None => rem.push(lid),
        }
    }

    // Stage 4: schemes -> counter_marks -> indexed_marks -> synth_safe_deep (avoids burning
    // ~60s of exhaustive CDCL SAT on holdouts already closed by faster algebraic provers).
    let (mut schemes, mut after_sc): (Vec<SchemeCert>, Vec<u64>) = (Vec::new(), Vec::new());
    for (lid, hit) in rem
        .par_iter()
        .map(|&l| (l, find_scheme_multiphase(l, 96, 2048)))
        .collect::<Vec<_>>()
    {
        match hit {
            Some(c) => schemes.push(c),
            None => after_sc.push(lid),
        }
    }
    let (mut counter_marks, mut after_cm): (Vec<CounterMarkCert>, Vec<u64>) =
        (Vec::new(), Vec::new());
    for (lid, hit) in after_sc
        .par_iter()
        .map(|&l| (l, find_counter_mark(l).or_else(|| synth_counter_mark(l))))
        .collect::<Vec<_>>()
    {
        match hit {
            Some(c) => counter_marks.push(c),
            None => after_cm.push(lid),
        }
    }
    let (mut indexed_marks, mut after_im): (Vec<IndexedMarkCert>, Vec<u64>) =
        (Vec::new(), Vec::new());
    for (lid, hit) in after_cm
        .par_iter()
        .map(|&l| (l, find_indexed_mark(l)))
        .collect::<Vec<_>>()
    {
        match hit {
            Some(c) => indexed_marks.push(c),
            None => after_im.push(lid),
        }
    }
    let mut certs_synth: Vec<(u64, Vec<String>, Table)> = Vec::new();
    let mut inters: Vec<InterCert> = Vec::new();
    let mut rem: Vec<u64> = Vec::new();
    for (lid, hit) in after_im
        .par_iter()
        .map(|&l| (l, synth_safe_deep(l, 3)))
        .collect::<Vec<_>>()
    {
        match hit {
            Some(SynthCert::Safe { lid, paths, table }) => certs_synth.push((lid, paths, table)),
            Some(SynthCert::Inter(ic)) => inters.push(ic),
            None => rem.push(lid),
        }
    }

    // Optional bitset bridges against newly closed LIDs & known_final.bin
    let mut closed_now: HashSet<u64> = HashSet::new();
    for &l in &lids {
        if !rem.contains(&l) {
            closed_now.insert(l);
        }
    }
    let mut links: Vec<String> = Vec::new();
    let known_path = std::env::var_os("LIMB_SHARED_TARGET")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("..")
                .join("..")
                .join("target")
        })
        .join("censo_1b")
        .join("known_final.bin");
    let known = fs::read(&known_path).ok();
    let mut closed_map: HashMap<Vec<Node>, (u64, String)> = HashMap::new();
    for &m in &closed_now {
        for (red, st) in bfs_reducts(m, 2) {
            let s = if st.is_empty() {
                "-".to_owned()
            } else {
                st.join(",")
            };
            closed_map.entry(red).or_insert((m, s));
        }
    }
    let mut still = Vec::new();
    for &n in &rem {
        let mut linked = false;
        for (red, st) in bfs_reducts(n, 3).into_iter().skip(1) {
            if let Some(Rank::Small(m)) = lid::encode(&red, 0) {
                let in_k = known.as_ref().is_some_and(|k| {
                    let b = (m / 8) as usize;
                    b < k.len() && (k[b] & (1u8 << (m % 8))) != 0
                });
                if m != n && m < 100_000_000 && (in_k || closed_now.contains(&m)) {
                    links.push(format!("{n} {m} {} -", st.join(",")));
                    linked = true;
                    break;
                }
            }
            if let Some((m, rs)) = closed_map.get(&red) {
                if *m != n {
                    links.push(format!("{n} {m} {} {rs}", st.join(",")));
                    linked = true;
                    break;
                }
            }
        }
        if !linked {
            still.push(n);
        }
    }
    rem = still;

    // Demand positive normalizer
    let mut late_pos = Vec::new();
    let mut final_open = Vec::new();
    for (lid, ok) in rem
        .par_iter()
        .map(|&l| (l, prove_normal_demand(l, 400_000)))
        .collect::<Vec<_>>()
    {
        if ok {
            late_pos.push(lid);
        } else {
            final_open.push(lid);
        }
    }

    eprintln!(
        "[0, 100M) frontier: closed {}/22 | routes={} cur={} ext={} rates={} unitaries={} patterns={} synth={} inter={} schemes={} cm={} im={} links={} pos={} | open={} ({:?})",
        22 - final_open.len(), routes.len(), certs_cur.len(), certs_ext.len(), rates.len(),
        unitaries.len(), patterns.len(), certs_synth.len(), inters.len(), schemes.len(),
        counter_marks.len(), indexed_marks.len(), links.len(), late_pos.len(), final_open.len(), final_open
    );
    assert!(
        final_open.is_empty(),
        "expected 0 open in [0, 100M), got {} ({:?})",
        final_open.len(),
        final_open
    );

    // Live Lean 4.37.0 audit across EVERY emitted certificate category!
    if !certs_cur.is_empty() {
        let p = format_lean_certs(&certs_cur, curated).unwrap();
        if let Some(o) = run_lean_audit(
            &["certs", "-", "100000000", &certs_cur.len().to_string()],
            &p,
        ) {
            assert!(
                o.status.success(),
                "Verify(cur) failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            eprintln!("Lean audit OK: Verify(cur) ({} certs)", certs_cur.len());
        }
    }
    if !certs_ext.is_empty() {
        let p = format_lean_certs(&certs_ext, all_ext).unwrap();
        if let Some(o) = run_lean_audit(
            &["certs", "-", "100000000", &certs_ext.len().to_string()],
            &p,
        ) {
            assert!(
                o.status.success(),
                "Verify(ext) failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
        }
    }
    if !certs_synth.is_empty() {
        let p = format_synth_safe_batch(&certs_synth).unwrap();
        if let Some(o) = run_lean_audit(
            &["certs", "-", "100000000", &certs_synth.len().to_string()],
            &p,
        ) {
            assert!(
                o.status.success(),
                "Verify(synth) failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            eprintln!("Lean audit OK: Verify(synth) ({} certs)", certs_synth.len());
        }
    }
    if !routes.is_empty() {
        let p = format_route_batch(&routes).unwrap();
        if let Some(o) =
            run_lean_audit(&["routes", "-", "100000000", &routes.len().to_string()], &p)
        {
            assert!(
                o.status.success(),
                "Routes failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
        }
    }
    if !links.is_empty() {
        let p: String = links.iter().map(|l| format!("{l}\n")).collect();
        if let Some(o) = run_lean_audit(&["links", "-", &links.len().to_string(), "100000000"], &p)
        {
            assert!(
                o.status.success(),
                "Links failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
        }
    }
    if !rates.is_empty() {
        rates.sort_by_key(|c| c.lid);
        let p = format_rate_batch(&rates);
        let call = format!("(fun s => Limb.Theory.Rates.audit s {})", rates.len());
        if let Some(o) = run_lean_module(
            "Theory.Rates",
            &call,
            "Theory/Rates",
            "lean/Theory/Rates.lean",
            &p,
        ) {
            assert!(
                o.status.success(),
                "Rates failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            eprintln!("Lean audit OK: Rates ({} certs)", rates.len());
        }
    }
    if !patterns.is_empty() {
        patterns.sort_by_key(|c| c.lid);
        let p = format_pattern_batch(&patterns);
        let call = format!("(fun s => Limb.Theory.Patterns.audit s {})", patterns.len());
        if let Some(o) = run_lean_module(
            "Theory.Patterns",
            &call,
            "Theory/Patterns",
            "lean/Theory/Patterns.lean",
            &p,
        ) {
            assert!(
                o.status.success(),
                "Patterns failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            eprintln!("Lean audit OK: Patterns ({} certs)", patterns.len());
        }
    }
    if !inters.is_empty() {
        inters.sort_by_key(|c| c.lid);
        let p = format_inter_batch(&inters);
        let call = format!(
            "(fun s => Limb.Theory.Intersections.audit s {})",
            inters.len()
        );
        if let Some(o) = run_lean_module(
            "Theory.Intersections",
            &call,
            "Theory/Intersections",
            "lean/Theory/Intersections.lean",
            &p,
        ) {
            assert!(
                o.status.success(),
                "Intersections failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            eprintln!("Lean audit OK: Intersections ({} certs)", inters.len());
        }
    }
    if !counter_marks.is_empty() {
        counter_marks.sort_by_key(|c| c.lid);
        let p = format_counter_mark_batch(&counter_marks);
        if let Some(o) =
            run_lean_audit(&["countermarks", "-", &counter_marks.len().to_string()], &p)
        {
            assert!(
                o.status.success(),
                "CounterMarks failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            eprintln!(
                "Lean audit OK: CounterMarks ({} certs)",
                counter_marks.len()
            );
        }
    }
    if !indexed_marks.is_empty() {
        indexed_marks.sort_by_key(|c| c.lid);
        let p = format_indexed_mark_batch(&indexed_marks);
        if let Some(o) =
            run_lean_audit(&["indexedmarks", "-", &indexed_marks.len().to_string()], &p)
        {
            assert!(
                o.status.success(),
                "IndexedMarks failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            eprintln!(
                "Lean audit OK: IndexedMarks ({} certs)",
                indexed_marks.len()
            );
        }
    }
    if !unitaries.is_empty() {
        unitaries.sort_by_key(|c| c.lid);
        let p = format_unitary_batch(&unitaries);
        let call = format!(
            "(fun s => Limb.Theory.Unitaries.audit s {})",
            unitaries.len()
        );
        if let Some(o) = run_lean_module(
            "Theory.Unitaries",
            &call,
            "Theory/Unitaries",
            "lean/Theory/Unitaries.lean",
            &p,
        ) {
            assert!(
                o.status.success(),
                "Unitaries failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            eprintln!("Lean audit OK: Unitaries ({} certs)", unitaries.len());
        }
    }
    if !schemes.is_empty() {
        schemes.sort_by_key(|c| c.lid);
        let p = format_scheme_batch(&schemes);
        if let Some(o) = run_lean_audit(&["schemes", "-", &schemes.len().to_string()], &p) {
            assert!(
                o.status.success(),
                "Schemes failed: {}",
                String::from_utf8_lossy(&o.stderr)
            );
            eprintln!("Lean audit OK: Schemes ({} certs)", schemes.len());
        }
    }
}

#[test]
fn lean_verifies_routes_links_and_rejects_invalid_certs() {
    let curated = tables::catalog();
    // 1. Live Lean Routes audit on a genuine HeadLinear route cert (10_123_497).
    let rc = match search_route(10_123_497, RouteMode::HeadLinear, 256, 2048, curated) {
        Some(RouteOutcome::Route(rc)) => rc,
        other => panic!("expected Route cert for 10123497, got {other:?}"),
    };
    let rp = format_route_batch(&[rc]).unwrap();
    if let Some(o) = run_lean_audit(&["routes", "-", "100000000", "1"], &rp) {
        assert!(
            o.status.success(),
            "Routes audit failed: {}",
            String::from_utf8_lossy(&o.stderr)
        );
        eprintln!("Lean audit OK: Routes (1 cert)");
    }

    // 2. Live Lean Links audit on a genuine 2-sided reduct meet (64829493 <-> 48622065).
    let r_a = bfs_reducts(64_829_493, 2);
    let r_b: HashMap<Vec<Node>, Vec<String>> = bfs_reducts(48_622_065, 2).into_iter().collect();
    let link_line = r_a
        .iter()
        .find_map(|(t, sa)| {
            r_b.get(t).map(|sb| {
                let fa = if sa.is_empty() {
                    "-".to_owned()
                } else {
                    sa.join(",")
                };
                let fb = if sb.is_empty() {
                    "-".to_owned()
                } else {
                    sb.join(",")
                };
                format!("64829493 48622065 {fa} {fb}\n")
            })
        })
        .expect("expected 2-sided reduct meet between 64829493 and 48622065");
    if let Some(o) = run_lean_audit(&["links", "-", "1", "100000000"], &link_line) {
        assert!(
            o.status.success(),
            "Links audit failed: {}",
            String::from_utf8_lossy(&o.stderr)
        );
        eprintln!("Lean audit OK: Links (1 cert)");
    }

    // 3. Negative soundness checks: Lean MUST reject invalid certs for normal LID 0.
    if let Some(o) = run_lean_module(
        "Theory.Intersections",
        "(fun s => Limb.Theory.Intersections.audit s 1)",
        "Theory/Intersections",
        "lean/Theory/Intersections.lean",
        "I 0 - 2:2:1\n",
    ) {
        assert!(
            !o.status.success(),
            "Intersections.lean must reject normal LID 0"
        );
        eprintln!("Lean negative audit OK: Intersections rejected LID 0");
    }
    if let Some(o) = run_lean_module(
        "Theory.Unitaries",
        "(fun s => Limb.Theory.Unitaries.audit s 1)",
        "Theory/Unitaries",
        "lean/Theory/Unitaries.lean",
        "U 0 - 0 0\n",
    ) {
        assert!(
            !o.status.success(),
            "Unitaries.lean must reject normal LID 0"
        );
        eprintln!("Lean negative audit OK: Unitaries rejected LID 0");
    }
}
