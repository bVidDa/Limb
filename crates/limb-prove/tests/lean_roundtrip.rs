//! End-to-end Rust -> Lean 4.36.0 certificate roundtrip verification.
//!
//! Generates real certificates across `[0, 100_000)` and landmark LIDs using `Queue`,
//! `Groups`, `rigid_destination`, `prove_normal`, and `search_route`, then streams them
//! over stdin (`"-"`) to `lean/Audit.lean` (`certs`, default, `links`, `links --destinations`,
//! and `routes`) when Lean 4.36.0 and compiled `.olean` artifacts are available.

use limb_codec::Rank;
use limb_prove::cert::{
    format_destination, format_link, format_one_way_link, format_route_batch, prove_normal,
    CertBatch,
};
use limb_prove::meet::Groups;
use limb_prove::queue::{pack_signs, Queue, QueueConfig};
use limb_prove::rigid::rigid_destination;
use limb_prove::routes::{search_route, RouteKind, RouteMode, RouteOutcome};
use std::collections::HashSet;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("workspace root")
        .to_path_buf()
}

fn run_lean_audit(args: &[&str], stdin_data: &str) -> Option<String> {
    let root = workspace_root();
    let olean_dir = root.join("target").join("lean");
    if !olean_dir.join("Audit.olean").exists() {
        return None;
    }
    let audit_lean = root.join("lean").join("Audit.lean");
    let mut cmd = Command::new("lean");
    cmd.env("LEAN_PATH", &olean_dir)
        .arg("--run")
        .arg(&audit_lean)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = match cmd.spawn() {
        Ok(c) => c,
        Err(_) => return None,
    };
    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        stdin
            .write_all(stdin_data.as_bytes())
            .expect("write stdin to lean");
    }
    let output = child.wait_with_output().expect("wait lean");
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    assert!(
        output.status.success(),
        "Lean Audit {:?} failed:\nstdout:\n{stdout}\nstderr:\n{stderr}",
        args
    );
    Some(stdout)
}

#[test]
fn lean_roundtrip_verify_links_and_routes() {
    // 1. Run Queue on [0, 50_000) to build verified certificates + signs bitmask.
    let q0 = Queue::with_default_plan(QueueConfig::default(), vec![]);
    let first = q0.process_range(0, 50_000).expect("queue [0, 50_000)");
    assert_eq!(
        first.normal_count as usize
            + first.certificates.len()
            + first.links.len()
            + first.pending.len(),
        50_000
    );

    // Resolve any pending LIDs in [0, 50_000) via route search so signs bitmask is exact.
    let mut divergent_first: Vec<u64> = first.certificates.iter().map(|&(lid, _)| lid).collect();
    let mut route_certs = Vec::new();
    for &lid in &first.pending {
        let outcome = search_route(lid, RouteMode::FullStrategies, 256, 1024, &[])
            .or_else(|| search_route(lid, RouteMode::BestFirst, 256, 512, &[]))
            .unwrap_or_else(|| panic!("expected route proof for pending LID {lid}"));
        match outcome {
            RouteOutcome::Route(c) => {
                divergent_first.push(lid);
                route_certs.push(c);
            }
            RouteOutcome::Table(_) => divergent_first.push(lid),
        }
    }
    let signs = pack_signs(50_000, &divergent_first);
    assert_eq!(signs.len(), 50_000 / 8);

    // 2. Run Queue on [50_000, 100_000) using the signs bitmask to generate 1-step links + certs!
    let q1 = Queue::with_default_plan(QueueConfig::default(), signs);
    let second = q1
        .process_range(50_000, 100_000)
        .expect("queue [50_000, 100_000)");
    assert_eq!(
        second.normal_count as usize
            + second.certificates.len()
            + second.links.len()
            + second.pending.len(),
        50_000
    );
    assert!(
        !second.links.is_empty(),
        "expected 1-step links from [50_000, 100_000) into [0, 50_000)"
    );

    // 3. Verify.lean roundtrip (`T`/`C`/`N` batch covering ALL Queue certs in [0, 100_000) + sample normals).
    let mut batch = CertBatch::default();
    for lid in [0u64, 1, 2, 13, 17, 21185, 50_000, 99_999] {
        if let Some(nc) = prove_normal(lid, 128, 1024) {
            batch.normals.push(nc);
        }
    }
    for &(lid, proof) in first.certificates.iter().chain(second.certificates.iter()) {
        batch.divergences.push(proof.into_cert(lid));
    }
    let cert_text = batch.format_lean().expect("format Verify.lean batch");
    let expected_total = batch.total().to_string();
    if let Some(out) = run_lean_audit(&["certs", "-", "100000", &expected_total], &cert_text) {
        assert!(out.contains("Lean 4.36.0 verified:"));
    }
    // Also verify default (backward-compatible) invocation without "certs" subcommand.
    let small_batch_text = "N 0 0\nN 21185 0 r\n";
    if let Some(out) = run_lean_audit(&["-", "100000", "2"], small_batch_text) {
        assert!(out.contains("Lean 4.36.0 verified: 0 non-normalizing + 2 normalizing"));
    }

    // 4. Links.lean roundtrip (queue 1-step links + Groups meets).
    let mut links_text = String::new();
    let mut link_count = 0usize;
    for &(src, dst, ref path, _) in &second.links {
        links_text.push_str(&format_one_way_link(src, dst, path));
        links_text.push('\n');
        link_count += 1;
    }
    let mut groups = Groups::new(&[1, 2, 17, 441, 21185]).expect("valid sorted ids");
    groups.discover().expect("discover meets");
    for link in &groups.links {
        links_text.push_str(&format_link(link));
        links_text.push('\n');
        link_count += 1;
    }
    let link_total = link_count.to_string();
    if let Some(out) = run_lean_audit(&["links", "-", &link_total, "100000"], &links_text) {
        assert!(out.contains("Lean 4.36.0 verified:"));
    }

    // 5. Links.lean --destinations roundtrip (rigid Ω destinations).
    let mut dest_text = String::new();
    let mut dest_count = 0usize;
    let mut distinct_dests: HashSet<Rank> = HashSet::new();
    for lid in [441u64, 5293, 21185, 880_599] {
        if let Some(d) = rigid_destination(&Rank::Small(lid), 6, 64) {
            dest_text.push_str(&format_destination(lid, &d.rank, &d.route));
            dest_text.push('\n');
            dest_count += 1;
            distinct_dests.insert(d.rank);
        }
    }
    assert!(dest_count >= 3);
    let dest_total = dest_count.to_string();
    let distinct_str = distinct_dests.len().to_string();
    if let Some(out) = run_lean_audit(
        &[
            "links",
            "-",
            &dest_total,
            "1000000",
            "--destinations",
            &distinct_str,
        ],
        &dest_text,
    ) {
        assert!(out.contains("distinct rigid destinations"));
    }

    // 6. Routes.lean roundtrip (`H` + `R` including `p`/`q` selection and 135-binder runs).
    let mut seen_lids: HashSet<u64> = route_certs.iter().map(|c| c.lid).collect();
    for (lid, mode, cap) in [
        (441u64, RouteMode::BestFirst, 64usize),
        (883, RouteMode::HeadLinear, 64),
        (1521, RouteMode::HeadLinear, 128),
        (7_349_841, RouteMode::HeadLinear, 256),
        (397_160_083, RouteMode::HeadLinear, 1024),
        (400_134_825, RouteMode::HeadLinear, 1024),
    ] {
        if seen_lids.insert(lid) {
            let RouteOutcome::Route(cert) =
                search_route(lid, mode, 128, cap, &[]).expect("expected route cert")
            else {
                panic!("expected Route outcome for {lid}");
            };
            route_certs.push(cert);
        }
    }
    // Find a real divergent LID in [0, 50_000) that triggers `p<bits> q<zeros>` selection in HeadLinear.
    for &(lid, _) in &first.certificates {
        if seen_lids.contains(&lid) {
            continue;
        }
        if let Some(RouteOutcome::Route(cert)) =
            search_route(lid, RouteMode::HeadLinear, 64, 256, &[])
        {
            if !cert.select_path.is_empty() || cert.left_depth > 0 {
                seen_lids.insert(lid);
                route_certs.push(cert);
                break;
            }
        }
    }
    assert!(route_certs.iter().any(|c| c.kind == RouteKind::Head));
    assert!(route_certs.iter().any(|c| c.kind == RouteKind::Recurrence));

    // Verify BestFirst table-certificate emission too (5293 -> 1 step -> Omega -> table 0).
    let bf_table = search_route(
        5293,
        RouteMode::BestFirst,
        32,
        64,
        &limb_prove::tables::catalog()[..4],
    )
    .expect("BestFirst table witness for 5293");
    if let RouteOutcome::Table(cert) = bf_table {
        let mut single = CertBatch::default();
        single.divergences.push(cert);
        let text = single.format_lean().expect("format BestFirst table cert");
        if let Some(out) = run_lean_audit(&["certs", "-", "10000", "1"], &text) {
            assert!(out.contains("1 non-normalizing"));
        }
    }

    let routes_text = format_route_batch(&route_certs).expect("unique sorted routes");
    assert!(
        routes_text.contains(" p") && routes_text.contains(" q"),
        "expected at least one p/q selection route in:\n{routes_text}"
    );
    let routes_total = route_certs.len().to_string();
    if let Some(out) = run_lean_audit(&["routes", "-", "500000000", &routes_total], &routes_text) {
        assert!(out.contains("Lean 4.36.0 verified:"));
    }
}
