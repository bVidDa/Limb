//! `limb` — Unified CLI for bijective lambda-calculus evaluation, BLC interop,
//! census scanning, Lean 4 certificate synthesis, inverse indexing, and benchmarking.

mod bench;

use limb_codec::{blc, lid, Limits, Rank, Status};
use limb_eval::{batch, grammar::Budget, Engine};
use limb_index::{best_expansion, synthesis, InverseIndex};
use limb_prove::cert::{prove_normal, CertBatch};
use limb_prove::trap::{prove_divergence, ProofKind};
use num_bigint::BigUint;
use std::env;
use std::fs;
use std::process;
use std::time::Instant;

fn usage() -> &'static str {
    "limb v0.1.0 — Exact bijective lambda-calculus engine\n\
     \n\
     USAGE:\n\
       limb eval   (--blc <bits> | --lid <rank>) [--mode auto|dag|compact|symbolic] [--steps N] [--nodes N] [--work N] [--context D]\n\
       limb codec  (--to-lid <bits> | --to-blc <rank>) [--context D]\n\
       limb census <start> <len> [--steps N] [--nodes N] [--scan]\n\
       limb prove  (--lid <u64> | --census <limit> --out <file>) [--rounds K] [--nodes N]\n\
       limb index  (inverse <start> <count> <target> | extract <rank> | synth <stop> <target>...)\n\
       limb bench  (--corpus <path> [trials] | --census [len] | --index)\n"
}

fn parse_rank(s: &str) -> Result<Rank, String> {
    if let Ok(n) = s.parse::<u64>() {
        return Ok(Rank::Small(n));
    }
    let big = BigUint::parse_bytes(s.as_bytes(), 10).ok_or_else(|| format!("invalid rank: {s}"))?;
    Ok(Rank::from(big))
}

fn format_rank(r: &Rank) -> String {
    match r {
        Rank::Small(n) => n.to_string(),
        Rank::Big(n) => n.to_string(),
    }
}

fn cmd_eval(args: &[String]) -> Result<(), String> {
    let mut blc_in: Option<&str> = None;
    let mut lid_in: Option<Rank> = None;
    let mut mode = "auto";
    let mut steps = 4096u64;
    let mut nodes = 100_000u64;
    let mut work = 320_000usize;
    let mut context = 0u64;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--blc" => {
                i += 1;
                blc_in = Some(args.get(i).ok_or("--blc requires a bitstring")?);
            }
            "--lid" => {
                i += 1;
                lid_in = Some(parse_rank(args.get(i).ok_or("--lid requires a rank")?)?);
            }
            "--mode" => {
                i += 1;
                mode = args.get(i).ok_or("--mode requires a value")?;
            }
            "--steps" => {
                i += 1;
                steps = args
                    .get(i)
                    .ok_or("--steps requires u64")?
                    .parse()
                    .map_err(|_| "invalid --steps")?;
            }
            "--nodes" => {
                i += 1;
                nodes = args
                    .get(i)
                    .ok_or("--nodes requires u64")?
                    .parse()
                    .map_err(|_| "invalid --nodes")?;
            }
            "--work" => {
                i += 1;
                work = args
                    .get(i)
                    .ok_or("--work requires usize")?
                    .parse()
                    .map_err(|_| "invalid --work")?;
            }
            "--context" => {
                i += 1;
                context = args
                    .get(i)
                    .ok_or("--context requires u64")?
                    .parse()
                    .map_err(|_| "invalid --context")?;
            }
            other => return Err(format!("unknown eval flag: {other}")),
        }
        i += 1;
    }

    let mut engine = Engine::default();
    let limits = Limits {
        context,
        steps,
        nodes,
    };

    if let Some(bits) = blc_in {
        if mode != "auto" {
            let tree = blc::parse_blc(bits).ok_or("invalid BLC input")?;
            let rank = lid::encode(&tree, context).ok_or("LID encode overflow")?;
            return eval_rank(&mut engine, &rank, mode, limits, work);
        }
        let (status, k, nf) = engine
            .normalize_blc(bits, limits)
            .ok_or("invalid BLC or depth overflow")?;
        println!("status={status:?} steps={k}");
        if status == Status::Normal {
            println!("blc={nf}");
        }
        return Ok(());
    }

    let rank = lid_in.ok_or("eval requires --blc or --lid")?;
    eval_rank(&mut engine, &rank, mode, limits, work)
}

fn eval_rank(
    engine: &mut Engine,
    rank: &Rank,
    mode: &str,
    limits: Limits,
    work: usize,
) -> Result<(), String> {
    match mode {
        "auto" => {
            let row = engine
                .normalize(rank, limits)
                .ok_or("evaluation depth overflow")?;
            println!("status={:?} steps={}", row.status, row.steps);
            if let Some(nf) = row.rank {
                println!("lid={}", format_rank(&nf));
            }
        }
        "dag" => {
            let form = engine
                .normalize_dag(rank, limits.context, work)
                .ok_or("DAG budget exhausted or reentry")?;
            println!(
                "method=dag steps={} nodes={} terms={} work={} hits={}",
                form.steps,
                form.nodes,
                form.terms.len(),
                form.work,
                form.hits
            );
        }
        "compact" => {
            let form = engine
                .normalize_compact(rank, limits.context, Budget { work, bits: 65_536 })
                .ok_or("compact grammar budget exhausted")?;
            println!(
                "method={} rules={} nodes_bits={} height={} steps={}",
                form.method,
                form.rules().len(),
                form.nodes.bits(),
                form.height,
                form.steps
                    .map_or_else(|| "none".to_owned(), |s| s.to_string()),
            );
        }
        "symbolic" => {
            let (sym, cost) = engine
                .symbolic(rank, Budget { work, bits: 65_536 })
                .ok_or("no symbolic form recognized")?;
            println!("symbol={} work={cost}", sym.label());
        }
        other => return Err(format!("unknown mode: {other}")),
    }
    Ok(())
}

fn cmd_codec(args: &[String]) -> Result<(), String> {
    let mut context = 0u64;
    let mut i = 0;
    let mut mode: Option<(&str, &str)> = None;
    while i < args.len() {
        match args[i].as_str() {
            "--to-lid" | "--to-blc" => {
                let flag = args[i].as_str();
                i += 1;
                let val = args.get(i).ok_or("missing codec value")?;
                mode = Some((flag, val));
            }
            "--context" => {
                i += 1;
                context = args
                    .get(i)
                    .ok_or("missing --context")?
                    .parse()
                    .map_err(|_| "invalid --context")?;
            }
            other => return Err(format!("unknown codec flag: {other}")),
        }
        i += 1;
    }
    match mode {
        Some(("--to-lid", bits)) => {
            let tree = blc::parse_blc(bits).ok_or("invalid BLC bitstring")?;
            let rank = lid::encode(&tree, context).ok_or("LID encode overflow")?;
            println!("{}", format_rank(&rank));
        }
        Some(("--to-blc", raw)) => {
            let rank = parse_rank(raw)?;
            let mut tree = Vec::new();
            rank.decode(context, &mut tree)
                .ok_or("LID decode overflow")?;
            let bits = blc::format_blc(&tree).ok_or("BLC format error")?;
            println!("{bits}");
        }
        _ => return Err("codec requires --to-lid <bits> or --to-blc <rank>".to_owned()),
    }
    Ok(())
}

fn cmd_census(args: &[String]) -> Result<(), String> {
    let start: u64 = args
        .first()
        .ok_or("census requires <start> <len>")?
        .parse()
        .map_err(|_| "invalid start")?;
    let len: usize = args
        .get(1)
        .ok_or("census requires <start> <len>")?
        .parse()
        .map_err(|_| "invalid len")?;
    let mut steps = 256u64;
    let mut nodes = 4096u64;
    let mut do_scan = false;
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--steps" => {
                i += 1;
                steps = args
                    .get(i)
                    .ok_or("missing --steps")?
                    .parse()
                    .map_err(|_| "invalid --steps")?;
            }
            "--nodes" => {
                i += 1;
                nodes = args
                    .get(i)
                    .ok_or("missing --nodes")?
                    .parse()
                    .map_err(|_| "invalid --nodes")?;
            }
            "--scan" => do_scan = true,
            other => return Err(format!("unknown census flag: {other}")),
        }
        i += 1;
    }
    let limits = Limits {
        context: 0,
        steps,
        nodes,
    };
    let t0 = Instant::now();
    if do_scan {
        let res = batch::scan(start, len, limits, true).ok_or("scan range overflow")?;
        let secs = t0.elapsed().as_secs_f64();
        println!(
            "counts={:?} exceptions={} time={secs:.3}s ({:.2} M LID/s)",
            res.counts,
            res.exceptions.len(),
            len as f64 / secs / 1e6
        );
    } else {
        let c =
            batch::counts(start, len, limits, batch::Mode::Parallel).ok_or("census overflow")?;
        let secs = t0.elapsed().as_secs_f64();
        println!(
            "normal={} steps={} nodes={} cycle={} time={secs:.3}s ({:.2} M LID/s)",
            c[0],
            c[1],
            c[2],
            c[3],
            len as f64 / secs / 1e6
        );
    }
    Ok(())
}

fn cmd_prove(args: &[String]) -> Result<(), String> {
    let mut single: Option<u64> = None;
    let mut census_limit: Option<usize> = None;
    let mut out_path: Option<&str> = None;
    let mut rounds = 4usize;
    let mut max_nodes = 16_384usize;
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
            "--rounds" => {
                i += 1;
                rounds = args
                    .get(i)
                    .ok_or("missing --rounds")?
                    .parse()
                    .map_err(|_| "invalid --rounds")?;
            }
            "--nodes" => {
                i += 1;
                max_nodes = args
                    .get(i)
                    .ok_or("missing --nodes")?
                    .parse()
                    .map_err(|_| "invalid --nodes")?;
            }
            other => return Err(format!("unknown prove flag: {other}")),
        }
        i += 1;
    }

    if let Some(lid) = single {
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
        return Ok(());
    }

    let limit =
        census_limit.ok_or("prove requires --lid <u64> or --census <limit> --out <file>")?;
    let out = out_path.ok_or("--census requires --out <file>")?;
    let t0 = Instant::now();
    let scan = batch::scan(
        0,
        limit,
        Limits {
            context: 0,
            steps: 256,
            nodes: 4096,
        },
        true,
    )
    .ok_or("scan failed")?;
    let mut cert_batch = CertBatch::default();
    let mut unproved = 0usize;
    for (lid, _) in &scan.exceptions {
        if let Some(div) = prove_divergence(*lid, rounds, 8, max_nodes) {
            cert_batch.divergences.push(div);
        } else if let Some(norm) = prove_normal(*lid, 4096, max_nodes) {
            cert_batch.normals.push(norm);
        } else {
            unproved += 1;
        }
    }
    let text = cert_batch
        .format_lean()
        .ok_or("failed to format Lean certificates")?;
    if let Some(parent) = std::path::Path::new(out).parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| format!("mkdir failed: {e}"))?;
        }
    }
    fs::write(out, &text).map_err(|e| format!("write failed: {e}"))?;
    println!(
        "proved={} divergence={} normal={} unproved={} time={:.3}s out={out}",
        cert_batch.total(),
        cert_batch.divergences.len(),
        cert_batch.normals.len(),
        unproved,
        t0.elapsed().as_secs_f64()
    );
    Ok(())
}

fn cmd_index(args: &[String]) -> Result<(), String> {
    match args.first().map(String::as_str) {
        Some("inverse") => {
            let start: u64 = args
                .get(1)
                .ok_or("inverse requires <start> <count> <target>")?
                .parse()
                .map_err(|_| "invalid start")?;
            let count: usize = args
                .get(2)
                .ok_or("inverse requires <start> <count> <target>")?
                .parse()
                .map_err(|_| "invalid count")?;
            let target = parse_rank(args.get(3).ok_or("inverse requires <target>")?)?;
            let idx = InverseIndex::new(start, count).map_err(str::to_owned)?;
            println!(
                "edges={} distinct={} multiplicity={} minimum={:?}",
                idx.edges(),
                idx.distinct(),
                idx.multiplicity(&target),
                idx.minimum(&target)
            );
        }
        Some("extract") => {
            let target = parse_rank(args.get(1).ok_or("extract requires <rank>")?)?;
            let res = best_expansion(&target, 1_000_000).map_err(|e| format!("{e:?}"))?;
            println!("minimum_predecessor={res:?}");
        }
        Some("synth") => {
            let stop: u64 = args
                .get(1)
                .ok_or("synth requires <stop> <target>...")?
                .parse()
                .map_err(|_| "invalid stop")?;
            let targets: Vec<Rank> = args[2..]
                .iter()
                .map(|s| parse_rank(s))
                .collect::<Result<_, _>>()?;
            let (found, unknown) =
                synthesis::search(&targets, stop, 64, 256).ok_or("synthesis failed")?;
            println!("witnesses={found:?} first_unknown={unknown:?}");
        }
        _ => return Err("index requires subcommand: inverse | extract | synth".to_owned()),
    }
    Ok(())
}

fn cmd_bench(args: &[String]) -> Result<(), String> {
    match args.first().map(String::as_str) {
        Some("--corpus") => {
            let path = args.get(1).ok_or("--corpus requires <path>")?;
            let trials: usize = args
                .get(2)
                .map(|s| s.parse().map_err(|_| "invalid trials"))
                .transpose()?
                .unwrap_or(7);
            bench::bench_corpus(path, trials)
        }
        Some("--census") => {
            let len: usize = args
                .get(1)
                .map(|s| s.parse().map_err(|_| "invalid len"))
                .transpose()?
                .unwrap_or(10_000_000);
            bench::bench_census(len)
        }
        Some("--index") => bench::bench_index(),
        _ => Err("bench requires --corpus <path> [trials] | --census [len] | --index".to_owned()),
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("eval") => cmd_eval(&args[1..]),
        Some("codec") => cmd_codec(&args[1..]),
        Some("census") => cmd_census(&args[1..]),
        Some("prove") => cmd_prove(&args[1..]),
        Some("index") => cmd_index(&args[1..]),
        Some("bench") => cmd_bench(&args[1..]),
        Some("-h" | "--help" | "help") | None => {
            print!("{}", usage());
            Ok(())
        }
        Some(other) => Err(format!("unknown command '{other}'\n\n{}", usage())),
    }
}

fn main() {
    if let Err(err) = run() {
        eprintln!("error: {err}");
        process::exit(1);
    }
}
