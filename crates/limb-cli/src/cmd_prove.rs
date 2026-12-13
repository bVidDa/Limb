//! `limb prove` subcommand — single-LID proving and streaming resumable census certification.

use limb_codec::{Limits, Rank};
use limb_eval::grammar::first_compact;
use limb_index::classes::sha256::Sha256;
use limb_prove::cert::{
    format_one_way_link, format_route_cert, prove_normal, CertBatch, DivergenceCert, NormalCert,
};
use limb_prove::memory::DivergenceMemory;
use limb_prove::queue::{Queue, QueueConfig};
use limb_prove::routes::{find_fast_chain, search_route, RouteCert, RouteMode, RouteOutcome};
use limb_prove::schemes::{find_scheme, format_scheme_batch};
use limb_prove::signs::TriSigns;
use limb_prove::tables;
use limb_prove::trap::{prove_divergence, prove_rigid_divergence, ProofKind};
use rayon::prelude::*;
use std::fs::{self, File, OpenOptions};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::time::Instant;

const COMPACT_QUOTAS: [usize; 3] = [16_384, 65_536, 320_000];
const COMPACT_BITS: u64 = 65_536;
const BUF_CAP: usize = 1 << 20;

enum CertRow {
    Div(DivergenceCert),
    Norm(NormalCert),
}

impl CertRow {
    fn lid(&self) -> u64 {
        match self {
            Self::Div(c) => c.lid,
            Self::Norm(c) => c.lid,
        }
    }
}

#[derive(Default, Clone, Copy)]
struct CensusStats {
    divergences: u64,
    normals: u64,
    links: u64,
    routes: u64,
    late_pos: u64,
    open: u64,
}

#[derive(Default)]
struct ProveOpts<'a> {
    single: Option<u64>,
    census_limit: Option<u64>,
    dir_path: Option<&'a str>,
    out_path: Option<&'a str>,
    schemes_in: Option<&'a str>,
    memory_in: Option<&'a str>,
    routes_deep_in: Option<&'a str>,
    links_path: Option<&'a str>,
    routes_path: Option<&'a str>,
    signs_path: Option<&'a str>,
    late_path: Option<&'a str>,
    resume: bool,
    deep: bool,
    cert_normals: bool,
    rounds: usize,
    width: usize,
    max_nodes: usize,
    chunk_size: usize,
}

fn open_writer(path: &Path, append: bool) -> Result<BufWriter<File>, String> {
    if let Some(p) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(p).map_err(|e| format!("mkdir failed: {e}"))?;
    }
    let f = if append {
        OpenOptions::new().append(true).open(path)
    } else {
        File::create(path)
    }
    .map_err(|e| format!("open '{}' failed: {e}", path.display()))?;
    Ok(BufWriter::with_capacity(BUF_CAP, f))
}

fn write_atomic(path: &Path, data: &[u8]) -> Result<(), String> {
    if let Some(p) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(p).map_err(|e| format!("mkdir failed: {e}"))?;
    }
    let ext = path.extension().and_then(|s| s.to_str()).unwrap_or("part");
    let tmp = path.with_extension(format!("{ext}.tmp"));
    (|| -> io::Result<()> {
        let mut w = BufWriter::with_capacity(BUF_CAP, File::create(&tmp)?);
        w.write_all(data)?;
        w.flush()
    })()
    .map_err(|e| format!("write '{}' failed: {e}", tmp.display()))?;
    fs::rename(&tmp, path).map_err(|e| format!("rename '{}' failed: {e}", path.display()))
}

fn sha256_file(path: &Path) -> Result<String, String> {
    let f = File::open(path).map_err(|e| format!("open '{}' failed: {e}", path.display()))?;
    let (mut r, mut h, mut buf) = (
        BufReader::with_capacity(BUF_CAP, f),
        Sha256::new(),
        [0u8; 65_536],
    );
    loop {
        let n = r
            .read(&mut buf)
            .map_err(|e| format!("read '{}' failed: {e}", path.display()))?;
        if n == 0 {
            return Ok(h.finalize_hex());
        }
        h.update(&buf[..n]);
    }
}

fn write_cert_row(w: &mut BufWriter<File>, row: &CertRow) -> io::Result<()> {
    let paths = match row {
        CertRow::Norm(c) => {
            match c.target {
                Some(d) => write!(w, "N {} {d}", c.lid)?,
                None => write!(w, "N {} -1", c.lid)?,
            }
            &c.paths
        }
        CertRow::Div(c) => {
            match c.kind {
                ProofKind::Table(idx) => write!(w, "C {} {} {idx}", c.lid, c.rounds)?,
                ProofKind::Periodic(p) => write!(w, "C {} {} -{p}", c.lid, c.rounds)?,
            }
            &c.paths
        }
    };
    for p in paths {
        write!(w, " {p}")?;
    }
    writeln!(w)
}

fn write_ids(
    w: &mut Option<BufWriter<File>>,
    ids: &mut Vec<u64>,
    tag: &str,
) -> Result<u64, String> {
    ids.sort_unstable();
    ids.dedup();
    if let Some(out) = w {
        for &lid in ids.iter() {
            writeln!(out, "{lid}").map_err(|e| format!("write {tag} failed: {e}"))?;
        }
    }
    Ok(ids.len() as u64)
}

fn write_checkpoint(
    dir: &Path,
    limit: u64,
    end: u64,
    s: CensusStats,
    tri: &TriSigns,
    final_hash: bool,
) -> Result<(), String> {
    write_atomic(&dir.join("signos.bin"), tri.negative_bytes())?;
    write_atomic(&dir.join("known.bin"), tri.known_bytes())?;
    let mut out = format!(
        "{{\n  \"format\": \"limb-census-1\",\n  \"limit\": {limit},\n  \"completed_end\": {end},\n  \"certs\": {},\n  \"divergences\": {},\n  \"normals\": {},\n  \"links\": {},\n  \"routes\": {},\n  \"late_pos\": {},\n  \"open\": {}",
        s.divergences + s.normals, s.divergences, s.normals, s.links, s.routes, s.late_pos, s.open,
    );
    if final_hash {
        let names = "certs.txt links.txt routes.txt late_pos.txt open.txt signos.bin known.bin";
        let rows: Vec<String> = names
            .split_whitespace()
            .map(|n| Ok(format!("    \"{n}\": \"{}\"", sha256_file(&dir.join(n))?)))
            .collect::<Result<_, String>>()?;
        out.push_str(",\n  \"sha256\": {\n");
        out.push_str(&rows.join(",\n"));
        out.push_str("\n  }\n}\n");
    } else {
        out.push_str("\n}\n");
    }
    write_atomic(&dir.join("census.json"), out.as_bytes())
}

fn json_u64(text: &str, key: &str) -> Result<u64, String> {
    let pat = format!("\"{key}\"");
    let pos = text.find(&pat).ok_or_else(|| format!("missing '{key}'"))?;
    let rest = text[pos + pat.len()..]
        .trim_start()
        .strip_prefix(':')
        .ok_or_else(|| format!("malformed '{key}'"))?
        .trim_start();
    rest.chars()
        .take_while(char::is_ascii_digit)
        .collect::<String>()
        .parse()
        .map_err(|_| format!("invalid '{key}' in census.json"))
}

fn load_checkpoint(dir: &Path, limit: u64) -> Result<(u64, CensusStats, TriSigns), String> {
    let text = fs::read_to_string(dir.join("census.json"))
        .map_err(|e| format!("read census.json failed: {e}"))?;
    if !text.contains("\"limb-census-1\"") {
        return Err("unsupported census.json format".to_owned());
    }
    let end = json_u64(&text, "completed_end")?;
    if end > limit {
        return Err(format!(
            "cannot resume: completed_end ({end}) > limit ({limit})"
        ));
    }
    let stats = CensusStats {
        divergences: json_u64(&text, "divergences")?,
        normals: json_u64(&text, "normals")?,
        links: json_u64(&text, "links")?,
        routes: json_u64(&text, "routes")?,
        late_pos: json_u64(&text, "late_pos")?,
        open: json_u64(&text, "open")?,
    };
    let signos = fs::read(dir.join("signos.bin")).map_err(|e| format!("read signos.bin: {e}"))?;
    let known = fs::read(dir.join("known.bin")).map_err(|e| format!("read known.bin: {e}"))?;
    let tri = TriSigns::from_parts(end, known, signos).map_err(|e| format!("bitmasks: {e}"))?;
    Ok((end, stats, tri))
}

fn resolve_head(
    lid: u64,
    max_nodes: usize,
    want_routes: bool,
) -> Option<Result<CertRow, RouteCert>> {
    if let Some(div) = prove_rigid_divergence(lid, 6, max_nodes) {
        return Some(Ok(CertRow::Div(div)));
    }
    if want_routes {
        let steps: &[(RouteMode, usize, usize)] = &[
            (RouteMode::HeadLinear, 48, 1024),
            (RouteMode::LightLinear, 48, 1024),
        ];
        if let Some(out) = find_fast_chain(lid, steps, &[]) {
            return Some(match out {
                RouteOutcome::Route(rc) => Err(rc),
                RouteOutcome::Table(dc) => Ok(CertRow::Div(dc)),
            });
        }
    }
    None
}

fn resolve_tail(lid: u64, want_routes: bool, deep: bool) -> Option<Result<CertRow, RouteCert>> {
    if want_routes {
        let cat = tables::catalog();
        let steps: &[(RouteMode, usize, usize)] = if deep {
            &[
                (RouteMode::BestFirst, 32, 512),
                (RouteMode::FullStrategies, 48, 1024),
            ]
        } else {
            &[(RouteMode::BestFirst, 32, 512)]
        };
        if let Some(out) = find_fast_chain(lid, steps, cat) {
            return Some(match out {
                RouteOutcome::Route(rc) => Err(rc),
                RouteOutcome::Table(dc) => Ok(CertRow::Div(dc)),
            });
        }
    }
    None
}

fn next_str<'a>(args: &'a [String], i: &mut usize, flag: &str) -> Result<&'a str, String> {
    *i += 1;
    args.get(*i)
        .map(String::as_str)
        .ok_or_else(|| format!("missing {flag}"))
}

fn next_num<T: FromStr>(args: &[String], i: &mut usize, flag: &str) -> Result<T, String> {
    next_str(args, i, flag)?
        .parse()
        .map_err(|_| format!("invalid {flag}"))
}

fn parse_args(args: &[String]) -> Result<ProveOpts<'_>, String> {
    let mut o = ProveOpts {
        rounds: 3,
        width: 32,
        max_nodes: 16_384,
        chunk_size: 1usize << 20,
        ..Default::default()
    };
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--lid" => o.single = Some(next_num(args, &mut i, "--lid")?),
            "--census" => o.census_limit = Some(next_num(args, &mut i, "--census")?),
            "--dir" => o.dir_path = Some(next_str(args, &mut i, "--dir")?),
            "--out" => o.out_path = Some(next_str(args, &mut i, "--out")?),
            "--schemes" => o.schemes_in = Some(next_str(args, &mut i, "--schemes")?),
            "--memory" => o.memory_in = Some(next_str(args, &mut i, "--memory")?),
            "--routes-deep" => o.routes_deep_in = Some(next_str(args, &mut i, "--routes-deep")?),
            "--links" => o.links_path = Some(next_str(args, &mut i, "--links")?),
            "--routes" => o.routes_path = Some(next_str(args, &mut i, "--routes")?),
            "--signs" => o.signs_path = Some(next_str(args, &mut i, "--signs")?),
            "--late" => o.late_path = Some(next_str(args, &mut i, "--late")?),
            "--resume" => o.resume = true,
            "--deep" => o.deep = true,
            "--cert-normals" => o.cert_normals = true,
            "--rounds" => o.rounds = next_num(args, &mut i, "--rounds")?,
            "--width" => o.width = next_num(args, &mut i, "--width")?,
            "--nodes" => o.max_nodes = next_num(args, &mut i, "--nodes")?,
            "--chunk" => {
                o.chunk_size = next_num(args, &mut i, "--chunk")?;
                if o.chunk_size == 0 || !o.chunk_size.is_multiple_of(8) {
                    return Err("--chunk must be a positive multiple of 8".to_owned());
                }
            }
            other => return Err(format!("unknown prove flag: {other}")),
        }
        i += 1;
    }
    Ok(o)
}

fn flush_all(
    certs: &mut BufWriter<File>,
    opts: &mut [&mut Option<BufWriter<File>>],
) -> Result<(), String> {
    certs.flush().map_err(|e| format!("flush failed: {e}"))?;
    for opt in opts.iter_mut() {
        if let Some(w) = opt.as_mut() {
            w.flush().map_err(|e| format!("flush failed: {e}"))?;
        }
    }
    Ok(())
}

pub fn cmd_prove(args: &[String]) -> Result<(), String> {
    let opts = parse_args(args)?;
    if let Some(lid) = opts.single {
        return prove_single(lid, opts.rounds, opts.max_nodes);
    }
    if let Some(path) = opts.schemes_in {
        let out = opts.out_path.ok_or("--schemes requires --out <file>")?;
        return prove_schemes_batch(path, out);
    }
    if let Some(path) = opts.memory_in {
        let out = opts.out_path.ok_or("--memory requires --out <file>")?;
        return prove_memory_batch(path, out, opts.deep);
    }
    if let Some(path) = opts.routes_deep_in {
        let out = opts.out_path.ok_or("--routes-deep requires --out <file>")?;
        return prove_routes_deep_batch(path, out);
    }
    let limit = opts
        .census_limit
        .ok_or("prove requires --lid or --census")?;
    if opts.dir_path.is_some() && opts.out_path.is_some() {
        return Err("specify either --dir <out_dir> or --out <file>, not both".to_owned());
    }
    if opts.resume && opts.dir_path.is_none() {
        return Err("--resume requires --dir <out_dir>".to_owned());
    }
    let dir_buf = opts.dir_path.map(PathBuf::from);
    if dir_buf.is_none() && opts.out_path.is_none() {
        return Err("--census requires --dir <out_dir> or --out <file>".to_owned());
    }
    let t0 = Instant::now();

    let (mut start, mut stats, mut tri_signs) = match dir_buf.as_deref() {
        Some(dir) => {
            fs::create_dir_all(dir).map_err(|e| format!("mkdir failed: {e}"))?;
            if opts.resume {
                load_checkpoint(dir, limit)?
            } else {
                (0, CensusStats::default(), TriSigns::new())
            }
        }
        None => (0, CensusStats::default(), TriSigns::new()),
    };

    let append = opts.resume && start > 0;
    let opt_w = |p: Option<&str>| p.map(|x| open_writer(Path::new(x), append)).transpose();
    let (mut certs_w, mut links_w, mut routes_w, mut late_w, mut open_w, signs_p) =
        match dir_buf.as_deref() {
            Some(d) => (
                open_writer(&d.join("certs.txt"), append)?,
                Some(open_writer(&d.join("links.txt"), append)?),
                Some(open_writer(&d.join("routes.txt"), append)?),
                Some(open_writer(&d.join("late_pos.txt"), append)?),
                Some(open_writer(&d.join("open.txt"), append)?),
                None,
            ),
            None => (
                open_writer(Path::new(opts.out_path.ok_or("missing --out")?), append)?,
                opt_w(opts.links_path)?,
                opt_w(opts.routes_path)?,
                opt_w(opts.late_path)?,
                None,
                opts.signs_path.map(PathBuf::from),
            ),
        };
    let (use_links, want_routes) = (links_w.is_some(), routes_w.is_some());
    if !append {
        for tab in tables::catalog() {
            writeln!(certs_w, "{}", tables::format_lean_table(tab))
                .map_err(|e| format!("write header failed: {e}"))?;
        }
    }

    let cfg = QueueConfig {
        limits: Limits {
            context: 0,
            steps: 256,
            nodes: 4096,
        },
        rounds: opts.rounds,
        width: opts.width,
        priority: true,
        recovery_steps: 256,
        chunk_size: opts.chunk_size,
    };

    let q_signs = if use_links {
        std::mem::take(&mut tri_signs)
    } else {
        TriSigns::new()
    };
    let mut queue = Queue::with_default_plan_tri(cfg, q_signs);

    let mut chunks_done = 0usize;
    while start < limit {
        let end = limit.min(start.saturating_add(opts.chunk_size as u64));
        let chunk = queue
            .process_range(start, end)
            .ok_or("queue scan overflow")?;

        let mut chunk_certs = Vec::with_capacity(chunk.certificates.len());
        let mut chunk_negs = Vec::with_capacity(chunk.certificates.len());
        let (mut chunk_routes, mut chunk_late, mut chunk_open) =
            (Vec::new(), Vec::new(), Vec::new());

        for (lid, proof) in chunk.certificates {
            chunk_certs.push(CertRow::Div(proof.into_cert(lid)));
            chunk_negs.push(lid);
        }
        if let Some(lw) = &mut links_w {
            for (lid, target, path, neg) in chunk.links {
                writeln!(lw, "{}", format_one_way_link(lid, target, &path))
                    .map_err(|e| format!("write links failed: {e}"))?;
                stats.links += 1;
                if neg {
                    chunk_negs.push(lid);
                } else {
                    chunk_late.push(lid);
                }
            }
        }

        // Stage 1: rigid Ω + HeadLinear BEFORE first_compact.
        let mut after_head = Vec::new();
        for (lid, res) in chunk
            .pending
            .par_iter()
            .map(|&lid| (lid, resolve_head(lid, opts.max_nodes, want_routes)))
            .collect::<Vec<_>>()
        {
            match res {
                Some(Ok(row)) => {
                    chunk_negs.push(lid);
                    chunk_certs.push(row);
                }
                Some(Err(rc)) => {
                    chunk_routes.push(rc);
                    chunk_negs.push(lid);
                }
                None => after_head.push(lid),
            }
        }

        // Stage 2: cheap 16k first_compact probe catches ~95% of late positives BEFORE BestFirst
        // without burning 320k work on divergent BestFirst terms.
        if !after_head.is_empty() {
            let ranks: Vec<Rank> = after_head.iter().copied().map(Rank::Small).collect();
            let fast_compact = first_compact(&ranks, vec![COMPACT_QUOTAS[0]], COMPACT_BITS, true);
            let mut rem = Vec::new();
            let mut late_hits = Vec::new();
            for (lid, hit) in after_head.into_iter().zip(fast_compact) {
                if hit.is_some() {
                    if opts.cert_normals {
                        late_hits.push(lid);
                    } else {
                        chunk_late.push(lid);
                    }
                } else {
                    rem.push(lid);
                }
            }
            // Stage 3: BestFirst [-> FullStrategies] sharing a single RouteArena.
            let mut after_tail = Vec::new();
            if !rem.is_empty() {
                for (lid, res) in rem
                    .par_iter()
                    .map(|&lid| (lid, resolve_tail(lid, want_routes, opts.deep)))
                    .collect::<Vec<_>>()
                {
                    match res {
                        Some(Ok(row)) => {
                            chunk_negs.push(lid);
                            chunk_certs.push(row);
                        }
                        Some(Err(rc)) => {
                            chunk_routes.push(rc);
                            chunk_negs.push(lid);
                        }
                        None => after_tail.push(lid),
                    }
                }
            }
            // Stage 4: Deep [65k, 320k] first_compact ONLY on the tiny unresolved residual.
            if !after_tail.is_empty() {
                let ranks: Vec<Rank> = after_tail.iter().copied().map(Rank::Small).collect();
                let deep_compact =
                    first_compact(&ranks, COMPACT_QUOTAS[1..].to_vec(), COMPACT_BITS, true);
                for (lid, hit) in after_tail.into_iter().zip(deep_compact) {
                    if hit.is_some() {
                        if opts.cert_normals {
                            late_hits.push(lid);
                        } else {
                            chunk_late.push(lid);
                        }
                    } else {
                        chunk_open.push(lid);
                    }
                }
            }
            if opts.cert_normals && !late_hits.is_empty() {
                for (lid, nc) in late_hits
                    .par_iter()
                    .map(|&lid| (lid, prove_normal(lid, 4096, opts.max_nodes)))
                    .collect::<Vec<_>>()
                {
                    if let Some(norm) = nc {
                        chunk_certs.push(CertRow::Norm(norm));
                    }
                    chunk_late.push(lid);
                }
            }
        }

        chunk_certs.sort_by_key(CertRow::lid);
        if chunk_certs.windows(2).any(|w| w[0].lid() == w[1].lid()) {
            return Err("duplicate LID in chunk certificates".to_owned());
        }
        for row in &chunk_certs {
            write_cert_row(&mut certs_w, row).map_err(|e| format!("write cert failed: {e}"))?;
            match row {
                CertRow::Div(_) => stats.divergences += 1,
                CertRow::Norm(_) => stats.normals += 1,
            }
        }

        chunk_routes.sort_by_key(|c| c.lid);
        if chunk_routes.windows(2).any(|w| w[0].lid == w[1].lid) {
            return Err("duplicate LID in chunk routes".to_owned());
        }
        if let Some(rw) = &mut routes_w {
            for rc in &chunk_routes {
                writeln!(rw, "{}", format_route_cert(rc))
                    .map_err(|e| format!("write routes failed: {e}"))?;
                stats.routes += 1;
            }
        }

        stats.late_pos += write_ids(&mut late_w, &mut chunk_late, "late_pos")?;
        stats.open += write_ids(&mut open_w, &mut chunk_open, "open")?;
        let active_signs = if use_links {
            &mut queue.signs
        } else {
            &mut tri_signs
        };
        active_signs.extend_chunk(start, end, &chunk_negs, &chunk_open);
        flush_all(
            &mut certs_w,
            &mut [&mut links_w, &mut routes_w, &mut late_w, &mut open_w],
        )?;
        start = end;
        chunks_done += 1;
        if chunks_done.is_multiple_of(32) {
            if let Some(dir) = dir_buf.as_deref() {
                write_checkpoint(dir, limit, start, stats, active_signs, false)?;
            }
            eprintln!(
                "[progress] {start}/{limit} ({:.1}%) certs={} links={} routes={} open={} elapsed={:.1}s",
                (start as f64 / limit as f64) * 100.0,
                stats.divergences + stats.normals,
                stats.links,
                stats.routes,
                stats.open,
                t0.elapsed().as_secs_f64()
            );
        }
    }

    if use_links {
        tri_signs = queue.signs;
    }

    flush_all(
        &mut certs_w,
        &mut [&mut links_w, &mut routes_w, &mut late_w, &mut open_w],
    )?;
    drop((certs_w, links_w, routes_w, late_w, open_w));
    if let Some(dir) = dir_buf.as_deref() {
        write_checkpoint(dir, limit, start, stats, &tri_signs, true)?;
    } else if let Some(sp) = signs_p.as_deref() {
        write_atomic(sp, tri_signs.negative_bytes())?;
    }

    let certs = stats.divergences + stats.normals;
    let out_label = opts.dir_path.or(opts.out_path).unwrap_or("");
    println!(
        "proved={} certs={certs} (div={} norm={}) links={} routes={} late_pos={} unproved={} time={:.3}s out={out_label}",
        certs + stats.links + stats.routes,
        stats.divergences, stats.normals, stats.links, stats.routes, stats.late_pos, stats.open,
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn emit_cert(row: CertRow) {
    let mut b = CertBatch::default();
    match row {
        CertRow::Div(d) => b.divergences.push(d),
        CertRow::Norm(n) => b.normals.push(n),
    }
    if let Some(cert) = b.format_lean() {
        print!("{cert}");
    }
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
        emit_cert(CertRow::Div(div));
    } else if let Some(out) = search_route(lid, RouteMode::HeadLinear, 48, 1024, tables::catalog())
    {
        match out {
            RouteOutcome::Route(rc) => {
                println!(
                    "status=DivergentRoute lid={lid} kind={:?}\n{}",
                    rc.kind,
                    format_route_cert(&rc)
                );
            }
            RouteOutcome::Table(div) => {
                println!("status=Divergent lid={lid} rounds={}", div.rounds);
                emit_cert(CertRow::Div(div));
            }
        }
    } else if let Some(sc) = find_scheme(lid, 64, 1024) {
        println!(
            "status=DivergentScheme lid={lid} mode={:?}\n{}",
            sc.mode,
            sc.format_lean()
        );
    } else if let Some(norm) = prove_normal(lid, 4096, max_nodes) {
        println!(
            "status=Normal lid={lid} target={:?} steps={}",
            norm.target,
            norm.paths.len()
        );
        emit_cert(CertRow::Norm(norm));
    } else {
        println!("status=Unknown lid={lid}");
    }
    Ok(())
}

fn parse_u64_lids(path: &str) -> Result<Vec<u64>, String> {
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
    Ok(lids)
}

fn prove_schemes_batch(in_path: &str, out_path: &str) -> Result<(), String> {
    let t0 = Instant::now();
    let lids = parse_u64_lids(in_path)?;
    let found: Vec<_> = lids
        .par_iter()
        .filter_map(|&lid| find_scheme(lid, 64, 1024))
        .collect();
    let text = format_scheme_batch(&found);
    write_atomic(Path::new(out_path), text.as_bytes())?;
    println!(
        "schemes_proved={}/{} time={:.3}s out={out_path}",
        found.len(),
        lids.len(),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn prove_memory_batch(in_path: &str, out_path: &str, use_schemes: bool) -> Result<(), String> {
    let t0 = Instant::now();
    let lids = parse_u64_lids(in_path)?;
    let mut mem = DivergenceMemory::default();
    for &lid in &lids {
        let _ = mem.propose(lid, 64, 1024, use_schemes);
    }
    let text = mem.format_lean();
    write_atomic(Path::new(out_path), text.as_bytes())?;
    println!(
        "memory_proved={}/{} time={:.3}s out={out_path}",
        mem.entries().len(),
        lids.len(),
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn prove_routes_deep_batch(in_path: &str, out_path: &str) -> Result<(), String> {
    let t0 = Instant::now();
    let mut lids = parse_u64_lids(in_path)?;
    lids.sort_unstable();
    lids.dedup();
    let cat = tables::catalog();
    let steps = [
        (RouteMode::FullStrategies, 64, 2048),
        (RouteMode::BestFirst, 96, 2048),
    ];
    let outcomes: Vec<RouteOutcome> = lids
        .par_iter()
        .filter_map(|&lid| find_fast_chain(lid, &steps, cat))
        .collect();
    let mut routes: Vec<RouteCert> = Vec::new();
    let mut cert_batch = CertBatch::default();
    for out in outcomes {
        match out {
            RouteOutcome::Route(rc) => routes.push(rc),
            RouteOutcome::Table(dc) => cert_batch.divergences.push(dc),
        }
    }
    routes.sort_by_key(|r| r.lid);
    let mut text = String::new();
    for rc in &routes {
        text.push_str(&format_route_cert(rc));
        text.push('\n');
    }
    write_atomic(Path::new(out_path), text.as_bytes())?;
    let table_count = cert_batch.divergences.len();
    if table_count > 0 {
        let cert_text = cert_batch
            .format_lean()
            .ok_or("duplicate LID in routes-deep table certificates")?;
        let certs_out = Path::new(out_path).with_extension("certs.txt");
        write_atomic(&certs_out, cert_text.as_bytes())?;
        println!(
            "routes_deep_proved={} (routes={} table_certs={})/{} time={:.3}s out={out_path} certs={}",
            routes.len() + table_count,
            routes.len(),
            table_count,
            lids.len(),
            t0.elapsed().as_secs_f64(),
            certs_out.display()
        );
    } else {
        println!(
            "routes_deep_proved={}/{} time={:.3}s out={out_path}",
            routes.len(),
            lids.len(),
            t0.elapsed().as_secs_f64()
        );
    }
    Ok(())
}
