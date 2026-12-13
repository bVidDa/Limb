//! `limb close` (and `limb prove --close-open`) — 4-stage automated closure cascade
//! for open census cases, emitting independently Lean-verifiable certificates at every stage.

use limb_codec::Rank;
use limb_eval::grammar::first_compact;
use limb_index::classes::bridges::{find_bridges, verify_bridges, BridgeConfig};
use limb_prove::cert::{format_route_batch, DivergenceCert};
use limb_prove::extended_tables::{extended_plan, extended_tables, format_lean_certs};
use limb_prove::fast::Scratch;
use limb_prove::patterns::{find_pattern, format_pattern_batch, PatternCert};
use limb_prove::rates::{find_rate, format_rate_batch, RateCert};
use limb_prove::routes::{search_route, RouteCert, RouteMode, RouteOutcome};
use limb_prove::schemes::{find_scheme_multiphase, format_scheme_batch, SchemeCert};
use limb_prove::tables;
use rayon::prelude::*;
use std::fs;
use std::path::Path;
use std::time::Instant;

const COMPACT_QUOTAS: [usize; 2] = [1_000_000, 4_000_000];
const COMPACT_BITS: u64 = 65_536;

struct CloseOpts<'a> {
    input_path: &'a str,
    out_dir: &'a str,
    signs_path: Option<&'a str>,
    known_path: Option<&'a str>,
    limit: Option<u32>,
    deep_patterns: bool,
}

#[derive(Default)]
struct StageCounts {
    input: usize,
    routes_s1: usize,
    certs_s1: usize,
    rates: usize,
    patterns: usize,
    certs_ext: usize,
    routes_ext: usize,
    schemes_ext: usize,
    bridges_ext: usize,
    late_pos_ext: usize,
    remaining: usize,
}

fn parse_args(args: &[String]) -> Result<CloseOpts<'_>, String> {
    let mut input_path: Option<&str> = None;
    let mut out_dir: Option<&str> = None;
    let mut signs_path: Option<&str> = None;
    let mut known_path: Option<&str> = None;
    let mut limit: Option<u32> = None;
    let mut deep_patterns = true;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out-dir" | "--out" | "--dir" => {
                i += 1;
                out_dir = Some(args.get(i).ok_or("missing --out-dir")?.as_str());
            }
            "--signs" => {
                i += 1;
                signs_path = Some(args.get(i).ok_or("missing --signs")?.as_str());
            }
            "--known" => {
                i += 1;
                known_path = Some(args.get(i).ok_or("missing --known")?.as_str());
            }
            "--limit" => {
                i += 1;
                limit = Some(
                    args.get(i)
                        .ok_or("missing --limit")?
                        .parse()
                        .map_err(|_| "invalid --limit")?,
                );
            }
            "--fast" => deep_patterns = false,
            "--deep" => deep_patterns = true,
            flag if flag.starts_with('-') => return Err(format!("unknown close flag: {flag}")),
            pos => {
                if input_path.is_some() {
                    return Err(format!("unexpected positional argument: {pos}"));
                }
                input_path = Some(pos);
            }
        }
        i += 1;
    }

    Ok(CloseOpts {
        input_path: input_path.ok_or("close requires <open.txt>")?,
        out_dir: out_dir.ok_or("close requires --out-dir <dir>")?,
        signs_path,
        known_path,
        limit,
        deep_patterns,
    })
}

fn parse_lids(path: &str) -> Result<Vec<u64>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read '{path}' failed: {e}"))?;
    let mut lids = Vec::new();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() {
            continue;
        }
        let tok = s.split_whitespace().next().ok_or("empty line")?;
        lids.push(
            tok.parse::<u64>()
                .map_err(|_| format!("invalid lid: {tok}"))?,
        );
    }
    lids.sort_unstable();
    lids.dedup();
    Ok(lids)
}

fn write_text(dir: &Path, name: &str, body: &str) -> Result<(), String> {
    let path = dir.join(name);
    fs::write(&path, body).map_err(|e| format!("write '{}' failed: {e}", path.display()))
}

fn format_lids(lids: &[u64]) -> String {
    let mut out = String::with_capacity(lids.len() * 11);
    for &n in lids {
        out.push_str(&n.to_string());
        out.push('\n');
    }
    out
}

/// Run Stage 1: `HeadLinear(1500, 10000)` + `LightLinear(256, 2048)`.
fn stage1_routes(lids: &[u64]) -> (Vec<RouteCert>, Vec<DivergenceCert>, Vec<u64>) {
    let curated = tables::catalog();
    let results: Vec<(u64, Option<RouteOutcome>)> = lids
        .par_iter()
        .map(|&lid| {
            let out = search_route(lid, RouteMode::HeadLinear, 1500, 10_000, curated)
                .or_else(|| search_route(lid, RouteMode::LightLinear, 256, 2048, curated));
            (lid, out)
        })
        .collect();
    let (mut routes, mut certs, mut rem) = (Vec::new(), Vec::new(), Vec::new());
    for (lid, out) in results {
        match out {
            Some(RouteOutcome::Route(rc)) => routes.push(rc),
            Some(RouteOutcome::Table(dc)) => certs.push(dc),
            None => rem.push(lid),
        }
    }
    routes.sort_by_key(|c| c.lid);
    certs.sort_by_key(|c| c.lid);
    (routes, certs, rem)
}

/// Run Stage 2: affine rate-wrapper marking (`rates`) + DAG pattern recurrences (`patterns`).
fn stage2_rates_patterns(
    lids: &[u64],
    deep_patterns: bool,
) -> (Vec<RateCert>, Vec<PatternCert>, Vec<u64>) {
    let rate_res: Vec<(u64, Option<RateCert>)> = lids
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
    rates.sort_by_key(|c| c.lid);

    let pat_res: Vec<(u64, Option<PatternCert>)> = after_rates
        .par_iter()
        .map(|&lid| (lid, find_pattern(lid, deep_patterns)))
        .collect();
    let (mut patterns, mut rem) = (Vec::new(), Vec::new());
    for (lid, hit) in pat_res {
        match hit {
            Some(c) => patterns.push(c),
            None => rem.push(lid),
        }
    }
    patterns.sort_by_key(|c| c.lid);
    (rates, patterns, rem)
}

/// Run Stage 3: Tier-3 extended tables (`Scratch::find_deep`) + `BestFirst` with extended tables
/// + `FullStrategies`.
fn stage3_extended(lids: &[u64]) -> (Vec<DivergenceCert>, Vec<RouteCert>, Vec<u64>) {
    let plan = extended_plan(4, 320);
    let ext_hits: Vec<(u64, Option<DivergenceCert>)> = lids
        .par_iter()
        .map_init(Scratch::default, |scratch, &lid| {
            let hit = scratch
                .find_deep(lid, &plan, 192, 4096)
                .map(|p| p.into_cert(lid));
            (lid, hit)
        })
        .collect();
    let (mut certs, mut after_ext) = (Vec::new(), Vec::new());
    for (lid, hit) in ext_hits {
        match hit {
            Some(c) => certs.push(c),
            None => after_ext.push(lid),
        }
    }

    let ext_slice = &extended_tables()[..320.min(extended_tables().len())];
    let bf_hits: Vec<(u64, Option<RouteOutcome>)> = after_ext
        .par_iter()
        .map(|&lid| {
            let out = search_route(lid, RouteMode::BestFirst, 96, 2048, ext_slice)
                .or_else(|| search_route(lid, RouteMode::FullStrategies, 128, 2048, ext_slice));
            (lid, out)
        })
        .collect();
    let (mut routes, mut rem) = (Vec::new(), Vec::new());
    for (lid, out) in bf_hits {
        match out {
            Some(RouteOutcome::Table(dc)) => certs.push(dc),
            Some(RouteOutcome::Route(rc)) => routes.push(rc),
            None => rem.push(lid),
        }
    }
    certs.sort_by_key(|c| c.lid);
    routes.sort_by_key(|c| c.lid);
    (certs, routes, rem)
}

struct Stage4Out {
    schemes: Vec<SchemeCert>,
    bridges_text: String,
    late_pos: Vec<u64>,
    remaining: Vec<u64>,
}

/// Run Stage 4: multi-phase schemes, optional bridge links, and deep compact normalization.
fn stage4_schemes_bridges_compact(lids: &[u64], opts: &CloseOpts<'_>) -> Result<Stage4Out, String> {
    let sc_hits: Vec<(u64, Option<SchemeCert>)> = lids
        .par_iter()
        .map(|&lid| (lid, find_scheme_multiphase(lid, 96, 2048)))
        .collect();
    let (mut schemes, mut rem) = (Vec::new(), Vec::new());
    for (lid, hit) in sc_hits {
        match hit {
            Some(c) => schemes.push(c),
            None => rem.push(lid),
        }
    }
    schemes.sort_by_key(|c| c.lid);

    let mut bridges_text = String::new();
    if let (Some(signs_p), Some(known_p), Some(limit)) =
        (opts.signs_path, opts.known_path, opts.limit)
    {
        if !rem.is_empty() {
            let signs = fs::read(signs_p).map_err(|e| format!("read signs failed: {e}"))?;
            let known = fs::read(known_p).map_err(|e| format!("read known failed: {e}"))?;
            let mut resolved = Vec::new();
            for n in 0..limit {
                let (byte, mask) = ((n / 8) as usize, 1u8 << (n % 8));
                if byte < known.len()
                    && byte < signs.len()
                    && (known[byte] & mask) != 0
                    && (signs[byte] & mask) != 0
                {
                    resolved.push(n);
                }
            }
            let pending_u32: Vec<u32> = rem
                .iter()
                .filter_map(|&n| u32::try_from(n).ok().filter(|&x| x < limit))
                .collect();
            let bridges = find_bridges(limit, &pending_u32, &resolved, &BridgeConfig::default())
                .map_err(|e| format!("find_bridges failed: {e}"))?;
            verify_bridges(&bridges).map_err(|e| format!("verify_bridges failed: {e}"))?;
            let mut bridged = std::collections::HashSet::with_capacity(bridges.len());
            for b in &bridges {
                bridges_text.push_str(&b.format_line());
                bridges_text.push('\n');
                bridged.insert(u64::from(b.left));
                bridged.insert(u64::from(b.right));
            }
            rem.retain(|n| !bridged.contains(n));
        }
    }

    let mut late_pos = Vec::new();
    if !rem.is_empty() {
        let ranks: Vec<Rank> = rem.iter().copied().map(Rank::Small).collect();
        let compact = first_compact(&ranks, COMPACT_QUOTAS.to_vec(), COMPACT_BITS, true);
        let mut still_open = Vec::new();
        for (lid, hit) in rem.into_iter().zip(compact) {
            if hit.is_some() {
                late_pos.push(lid);
            } else {
                still_open.push(lid);
            }
        }
        rem = still_open;
    }
    late_pos.sort_unstable();
    Ok(Stage4Out {
        schemes,
        bridges_text,
        late_pos,
        remaining: rem,
    })
}

fn format_summary(c: &StageCounts, elapsed: f64) -> String {
    let closed = c.input.saturating_sub(c.remaining);
    let pct = if c.input == 0 {
        100.0
    } else {
        100.0 * closed as f64 / c.input as f64
    };
    format!(
        "{{\n  \"input\": {},\n  \"closed\": {closed},\n  \"remaining\": {},\n  \"closure_pct\": {pct:.2},\n  \"elapsed_secs\": {elapsed:.3},\n  \"stages\": {{\n    \"routes_s1\": {},\n    \"certs_s1\": {},\n    \"rates\": {},\n    \"patterns\": {},\n    \"certs_ext\": {},\n    \"routes_ext\": {},\n    \"schemes_ext\": {},\n    \"bridges_ext\": {},\n    \"late_pos_ext\": {}\n  }}\n}}\n",
        c.input, c.remaining, c.routes_s1, c.certs_s1, c.rates, c.patterns,
        c.certs_ext, c.routes_ext, c.schemes_ext, c.bridges_ext, c.late_pos_ext
    )
}

pub fn cmd_close(args: &[String]) -> Result<(), String> {
    let opts = parse_args(args)?;
    let t0 = Instant::now();
    let lids = parse_lids(opts.input_path)?;
    let out_dir = Path::new(opts.out_dir);
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {e}"))?;

    let mut counts = StageCounts {
        input: lids.len(),
        ..Default::default()
    };

    let (routes_s1, certs_s1, rem) = stage1_routes(&lids);
    counts.routes_s1 = routes_s1.len();
    counts.certs_s1 = certs_s1.len();
    write_text(
        out_dir,
        "routes_s1.txt",
        &format_route_batch(&routes_s1).ok_or("duplicate LID in routes_s1")?,
    )?;
    write_text(
        out_dir,
        "certs_s1.txt",
        &format_lean_certs(&certs_s1, tables::catalog()).ok_or("duplicate LID in certs_s1")?,
    )?;

    let (rates, patterns, rem) = stage2_rates_patterns(&rem, opts.deep_patterns);
    counts.rates = rates.len();
    counts.patterns = patterns.len();
    write_text(out_dir, "rates.txt", &format_rate_batch(&rates))?;
    write_text(out_dir, "patterns.txt", &format_pattern_batch(&patterns))?;

    let (certs_ext, routes_ext, rem) = stage3_extended(&rem);
    counts.certs_ext = certs_ext.len();
    counts.routes_ext = routes_ext.len();
    write_text(
        out_dir,
        "certs_ext.txt",
        &format_lean_certs(&certs_ext, extended_tables()).ok_or("duplicate LID in certs_ext")?,
    )?;
    write_text(
        out_dir,
        "routes_ext.txt",
        &format_route_batch(&routes_ext).ok_or("duplicate LID in routes_ext")?,
    )?;

    let s4 = stage4_schemes_bridges_compact(&rem, &opts)?;
    counts.schemes_ext = s4.schemes.len();
    counts.bridges_ext = s4.bridges_text.lines().count();
    counts.late_pos_ext = s4.late_pos.len();
    counts.remaining = s4.remaining.len();

    write_text(
        out_dir,
        "schemes_ext.txt",
        &format_scheme_batch(&s4.schemes),
    )?;
    if !s4.bridges_text.is_empty() {
        write_text(out_dir, "bridges_ext.txt", &s4.bridges_text)?;
    }
    write_text(out_dir, "late_pos_ext.txt", &format_lids(&s4.late_pos))?;
    write_text(out_dir, "remaining_open.txt", &format_lids(&s4.remaining))?;

    let elapsed = t0.elapsed().as_secs_f64();
    let summary = format_summary(&counts, elapsed);
    write_text(out_dir, "summary.json", &summary)?;

    let closed = counts.input.saturating_sub(counts.remaining);
    let pct = if counts.input == 0 {
        100.0
    } else {
        100.0 * closed as f64 / counts.input as f64
    };
    println!(
        "CLOSED {closed}/{} ({pct:.2}%) routes_s1={} certs_s1={} rates={} patterns={} certs_ext={} routes_ext={} schemes={} bridges={} late_pos={} remaining={} time={elapsed:.2}s out={}",
        counts.input, counts.routes_s1, counts.certs_s1, counts.rates, counts.patterns,
        counts.certs_ext, counts.routes_ext, counts.schemes_ext, counts.bridges_ext,
        counts.late_pos_ext, counts.remaining, opts.out_dir
    );
    Ok(())
}
