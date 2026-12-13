//! `limb prove` subcommand — single-LID proving and parallel multi-stage census certification.

use limb_codec::Limits;
use limb_eval::{grammar::Budget, Engine};
use limb_prove::cert::{
    format_one_way_link, format_route_batch, prove_normal, CertBatch, DivergenceCert, NormalCert,
};
use limb_prove::queue::{pack_signs, Queue, QueueConfig};
use limb_prove::routes::{search_route, RouteCert, RouteMode, RouteOutcome};
use limb_prove::tables;
use limb_prove::trap::{prove_divergence, ProofKind};
use rayon::prelude::*;
use std::fs;
use std::path::Path;
use std::time::Instant;

enum PendingResolution {
    Divergent(DivergenceCert),
    Route(RouteCert),
    Normal(NormalCert),
    CompactNormal,
    Unproved,
}

fn ensure_parent(path: &str) -> Result<(), String> {
    if let Some(parent) = Path::new(path).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| format!("mkdir failed: {e}"))?;
        }
    }
    Ok(())
}

fn resolve_pending(
    lid: u64,
    rounds: usize,
    max_nodes: usize,
    want_routes: bool,
) -> PendingResolution {
    let cat = tables::catalog();
    if let Some(div) = prove_divergence(lid, rounds, 8, max_nodes) {
        return PendingResolution::Divergent(div);
    }
    if want_routes {
        for (mode, limit, cap) in [
            (RouteMode::HeadLinear, 48, 1024),
            (RouteMode::LightLinear, 48, 1024),
            (RouteMode::BestFirst, 32, 512),
        ] {
            if let Some(out) = search_route(lid, mode, limit, cap, cat) {
                return match out {
                    RouteOutcome::Route(rc) => PendingResolution::Route(rc),
                    RouteOutcome::Table(dc) => PendingResolution::Divergent(dc),
                };
            }
        }
    }
    if let Some(norm) = prove_normal(lid, 4096, max_nodes) {
        return PendingResolution::Normal(norm);
    }
    let mut engine = Engine::default();
    if engine
        .normalize_compact(&limb_codec::Rank::Small(lid), 0, Budget::default())
        .is_some()
    {
        return PendingResolution::CompactNormal;
    }
    PendingResolution::Unproved
}

pub fn cmd_prove(args: &[String]) -> Result<(), String> {
    let mut single: Option<u64> = None;
    let mut census_limit: Option<u64> = None;
    let mut out_path: Option<&str> = None;
    let mut links_path: Option<&str> = None;
    let mut routes_path: Option<&str> = None;
    let mut signs_path: Option<&str> = None;
    let mut late_path: Option<&str> = None;
    let mut rounds = 3usize;
    let mut width = 32usize;
    let mut max_nodes = 16_384usize;
    let mut chunk_size = 1usize << 20;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--lid" => {
                i += 1;
                single = Some(
                    args.get(i)
                        .ok_or("missing --lid")?
                        .parse()
                        .map_err(|_| "invalid --lid")?,
                );
            }
            "--census" => {
                i += 1;
                census_limit = Some(
                    args.get(i)
                        .ok_or("missing --census")?
                        .parse()
                        .map_err(|_| "invalid --census")?,
                );
            }
            "--out" => {
                i += 1;
                out_path = Some(args.get(i).ok_or("missing --out")?);
            }
            "--links" => {
                i += 1;
                links_path = Some(args.get(i).ok_or("missing --links")?);
            }
            "--routes" => {
                i += 1;
                routes_path = Some(args.get(i).ok_or("missing --routes")?);
            }
            "--signs" => {
                i += 1;
                signs_path = Some(args.get(i).ok_or("missing --signs")?);
            }
            "--late" => {
                i += 1;
                late_path = Some(args.get(i).ok_or("missing --late")?);
            }
            "--rounds" => {
                i += 1;
                rounds = args
                    .get(i)
                    .ok_or("missing --rounds")?
                    .parse()
                    .map_err(|_| "invalid --rounds")?;
            }
            "--width" => {
                i += 1;
                width = args
                    .get(i)
                    .ok_or("missing --width")?
                    .parse()
                    .map_err(|_| "invalid --width")?;
            }
            "--nodes" => {
                i += 1;
                max_nodes = args
                    .get(i)
                    .ok_or("missing --nodes")?
                    .parse()
                    .map_err(|_| "invalid --nodes")?;
            }
            "--chunk" => {
                i += 1;
                chunk_size = args
                    .get(i)
                    .ok_or("missing --chunk")?
                    .parse()
                    .map_err(|_| "invalid --chunk")?;
                if chunk_size == 0 || !chunk_size.is_multiple_of(8) {
                    return Err("--chunk must be a positive multiple of 8".to_owned());
                }
            }
            other => return Err(format!("unknown prove flag: {other}")),
        }
        i += 1;
    }

    if let Some(lid) = single {
        return prove_single(lid, rounds, max_nodes);
    }

    let limit =
        census_limit.ok_or("prove requires --lid <u64> or --census <limit> --out <file>")?;
    let out = out_path.ok_or("--census requires --out <file>")?;
    let t0 = Instant::now();

    let cfg = QueueConfig {
        limits: Limits {
            context: 0,
            steps: 256,
            nodes: 4096,
        },
        rounds,
        width,
        priority: true,
        recovery_steps: 256,
        chunk_size,
    };

    let mut cert_batch = CertBatch::default();
    let mut link_lines = String::new();
    let mut link_count = 0usize;
    let mut routes: Vec<RouteCert> = Vec::new();
    let mut negatives: Vec<u64> = Vec::new();
    let mut late_positives: Vec<u64> = Vec::new();
    let mut signs_prefix: Vec<u8> = Vec::new();
    let mut prefix_sealed = true;
    let mut unproved = 0usize;
    let use_links = links_path.is_some();
    let want_routes = routes_path.is_some();

    let mut start = 0u64;
    while start < limit {
        let end = limit.min(start.saturating_add(chunk_size as u64));
        let queue_signs = if use_links {
            signs_prefix.clone()
        } else {
            Vec::new()
        };
        let queue = Queue::with_default_plan(cfg, queue_signs);
        let chunk = queue
            .process_range(start, end)
            .ok_or("queue scan overflow")?;

        let mut chunk_negs: Vec<u64> = Vec::new();
        for (lid, proof) in chunk.certificates {
            cert_batch.divergences.push(proof.into_cert(lid));
            chunk_negs.push(lid);
        }
        for (lid, target, path, neg) in chunk.links {
            link_lines.push_str(&format_one_way_link(lid, target, &path));
            link_lines.push('\n');
            link_count += 1;
            if neg {
                chunk_negs.push(lid);
            } else {
                late_positives.push(lid);
            }
        }

        let resolved: Vec<(u64, PendingResolution)> = chunk
            .pending
            .par_iter()
            .map(|&lid| (lid, resolve_pending(lid, rounds, max_nodes, want_routes)))
            .collect();

        let mut chunk_unproved = 0usize;
        for (lid, res) in resolved {
            match res {
                PendingResolution::Divergent(div) => {
                    cert_batch.divergences.push(div);
                    chunk_negs.push(lid);
                }
                PendingResolution::Route(rc) => {
                    routes.push(rc);
                    chunk_negs.push(lid);
                }
                PendingResolution::Normal(norm) => {
                    cert_batch.normals.push(norm);
                    late_positives.push(lid);
                }
                PendingResolution::CompactNormal => {
                    late_positives.push(lid);
                }
                PendingResolution::Unproved => {
                    chunk_unproved += 1;
                    unproved += 1;
                }
            }
        }

        chunk_negs.sort_unstable();
        negatives.extend_from_slice(&chunk_negs);

        // Extend the sound prefix bitmask only when the entire completed chunk is closed.
        if use_links && prefix_sealed && chunk_unproved == 0 && end.is_multiple_of(8) {
            let new_bytes = (end / 8) as usize;
            signs_prefix.resize(new_bytes, 0);
            for &lid in &chunk_negs {
                signs_prefix[(lid / 8) as usize] |= 1u8 << (lid % 8);
            }
        } else if chunk_unproved > 0 {
            prefix_sealed = false;
        }
        start = end;
    }

    let text = cert_batch
        .format_lean()
        .ok_or("failed to format Lean certificates")?;
    ensure_parent(out)?;
    fs::write(out, &text).map_err(|e| format!("write certs failed: {e}"))?;

    if let Some(lp) = links_path {
        ensure_parent(lp)?;
        fs::write(lp, &link_lines).map_err(|e| format!("write links failed: {e}"))?;
    }
    if let Some(rp) = routes_path {
        ensure_parent(rp)?;
        let route_text = format_route_batch(&routes).ok_or("failed to format route batch")?;
        fs::write(rp, &route_text).map_err(|e| format!("write routes failed: {e}"))?;
    }
    if let Some(sp) = signs_path {
        ensure_parent(sp)?;
        let bits = pack_signs(limit, &negatives);
        fs::write(sp, &bits).map_err(|e| format!("write signs failed: {e}"))?;
    }
    if let Some(late_out) = late_path {
        ensure_parent(late_out)?;
        late_positives.sort_unstable();
        late_positives.dedup();
        let mut buf = String::new();
        for lid in &late_positives {
            buf.push_str(&format!("{lid}\n"));
        }
        fs::write(late_out, &buf).map_err(|e| format!("write late positives failed: {e}"))?;
    }

    println!(
        "proved={} certs={} (div={} norm={}) links={} routes={} late_pos={} unproved={} time={:.3}s out={out}",
        cert_batch.total() + link_count + routes.len(),
        cert_batch.total(),
        cert_batch.divergences.len(),
        cert_batch.normals.len(),
        link_count,
        routes.len(),
        late_positives.len(),
        unproved,
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn prove_single(lid: u64, rounds: usize, max_nodes: usize) -> Result<(), String> {
    if let Some(div) = prove_divergence(lid, rounds, 8, max_nodes) {
        let kind = match div.kind {
            ProofKind::Table(idx) => format!("table:{idx}"),
            ProofKind::Periodic(p) => format!("periodic:{p}"),
        };
        println!(
            "status=Divergent lid={lid} rounds={} proof={kind} paths={:?}",
            div.rounds, div.paths
        );
        let mut batch = CertBatch::default();
        batch.divergences.push(div);
        if let Some(cert) = batch.format_lean() {
            print!("{cert}");
        }
    } else if let Some(out) = search_route(lid, RouteMode::HeadLinear, 48, 1024, tables::catalog())
    {
        match out {
            RouteOutcome::Route(rc) => {
                println!("status=DivergentRoute lid={lid} kind={:?}", rc.kind);
                println!("{}", limb_prove::cert::format_route_cert(&rc));
            }
            RouteOutcome::Table(div) => {
                println!("status=Divergent lid={lid} rounds={}", div.rounds);
                let mut batch = CertBatch::default();
                batch.divergences.push(div);
                if let Some(cert) = batch.format_lean() {
                    print!("{cert}");
                }
            }
        }
    } else if let Some(norm) = prove_normal(lid, 4096, max_nodes) {
        println!(
            "status=Normal lid={lid} target={:?} steps={}",
            norm.target,
            norm.paths.len()
        );
        let mut batch = CertBatch::default();
        batch.normals.push(norm);
        if let Some(cert) = batch.format_lean() {
            print!("{cert}");
        }
    } else {
        println!("status=Unknown lid={lid}");
    }
    Ok(())
}
