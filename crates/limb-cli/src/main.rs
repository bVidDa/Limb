//! `limb` — Unified CLI for bijective lambda-calculus evaluation, BLC interop,
//! census scanning, Lean 4 certificate synthesis, inverse indexing, and benchmarking.

mod bench;
mod cmd_ait;
mod cmd_classes;
mod cmd_close;
mod cmd_close_v11;
mod cmd_close_v12;
mod cmd_close_v121;
mod cmd_extract_certs;
mod cmd_extract_ir;
mod cmd_golf;
mod cmd_prove;
mod cmd_prove_blc;
mod cmd_prove_tree;
mod cmd_rpc;
mod json;

use limb_codec::{blc, lambda, Limits, Node, Rank, Status};
use limb_eval::{batch, grammar::Budget, Engine};
use limb_index::{best_expansion, synthesis, InverseIndex};
use num_bigint::BigUint;
use std::env;
use std::process;
use std::time::Instant;

fn usage() -> &'static str {
    concat!(
        "limb v",
        env!("CARGO_PKG_VERSION"),
        " — Exact bijective lambda-calculus engine\n\
     \n\
     USAGE:\n\
       limb eval    (--lam <expr|@file> | --blc <bits|@file> | --lid <rank>) [--prelude] [--mode auto|dag|compact|symbolic] [--steps N] [--nodes N] [--work N] [--context D] [--json]\n\
       limb codec   (--from-lam <expr|@file> | --to-lid <bits> | --to-blc <rank> | --to-lam <rank> | --to-db <rank>) [--prelude] [--to-lid|--to-blc|--to-lam|--to-db|--diagram [unicode|ascii]] [--context D] [--json]\n\
       limb golf    (--lam <expr|@file> | --blc <bits> | --lid <rank>) [--prelude] [--metric blc|lid|nodes] [--cert <file>] [--au] [--synth-stop N] [--json]\n\
       limb census  <start> <len> [--steps N] [--nodes N] [--scan]\n\
       limb prove   (--lam <expr|@file> | --blc <bits|@file> [--prelude] [--cert <file>] [--steps N] [--nodes N] [--work N] [--deep] [--json] | --blc-file <path> [--deep] [--certs <out>] [--open-out <out>] [--normal-out <out>] [--json] | --lid <u64> | --census <limit> (--dir <dir> [--resume] | --out <certs>) [--deep] [--cert-normals] [--links <f>] [--routes <f>] [--signs <bin>] [--late <f>] | --schemes <lids> --out <f> | --memory <lids> --out <f> | --close-open <open.txt> --out-dir <dir>)\n\
       limb close   <open.txt> --out-dir <dir> [--signs <bin> --known <bin> --limit <N>] [--fast]\n\
       limb extract-ir (--lid <u64> | --lam <expr|@file> | --blc <bits|@file> | --batch <open.txt>) [--events N] [--mode strong|whnf] [--out <file.json>]\n\
       limb ait     (census <min> <max> [--certs <f>] [--json] | extract-certs <all.certs> --filter <blc.txt> --out <subset.certs> [--json] | bb <min> <max> [--json] | omega [--max-bits N] [--json] | solomonoff <max_bits> [--top K] [--json])\n\
       limb classes (build ... | audit <dir> | query <dir> ... | forest --limit N --signs <bin> --known <bin> --out <dir> | bridges --limit N --pending <f> --signs <bin> --known <bin> --out <f>)\n\
       limb index   (inverse <start> <count> <target> | extract <rank> | synth <stop> <target>...)\n\
       limb rpc     (persistent NDJSON server over stdin/stdout, protocol limb-rpc-1)\n\
       limb bench   (--corpus <path> [trials] | --census [len] | --index)\n"
    )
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
    let mut lam_in: Option<&str> = None;
    let mut blc_in: Option<&str> = None;
    let mut lid_in: Option<Rank> = None;
    let mut use_prelude = false;
    let mut as_json = false;
    let mut mode = "auto";
    let mut steps = 4096u64;
    let mut nodes = 100_000u64;
    let mut work = 320_000usize;
    let mut context = 0u64;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--lam" => {
                i += 1;
                lam_in = Some(args.get(i).ok_or("--lam requires <expr|@file>")?);
            }
            "--blc" => {
                i += 1;
                blc_in = Some(args.get(i).ok_or("--blc requires <bits|@file>")?);
            }
            "--lid" => {
                i += 1;
                lid_in = Some(parse_rank(args.get(i).ok_or("--lid requires a rank")?)?);
            }
            "--prelude" => use_prelude = true,
            "--json" => as_json = true,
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

    if let Some(spec) = lam_in {
        let tree = cmd_golf::parse_lam_spec_prelude(spec, use_prelude)?;
        if as_json {
            let mut nf = Vec::new();
            let mut j = json::JsonBuf::new();
            cmd_rpc::write_eval_tree_json(
                &mut engine,
                &tree,
                mode,
                limits,
                work,
                None,
                &mut nf,
                &mut j,
            )?;
            println!("{}", j.into_string());
            return Ok(());
        }
        return eval_tree(&mut engine, &tree, mode, limits, work, true);
    }

    if let Some(spec) = blc_in {
        let tree = cmd_golf::parse_blc_spec(spec)?;
        if as_json {
            let mut nf = Vec::new();
            let mut j = json::JsonBuf::new();
            cmd_rpc::write_eval_tree_json(
                &mut engine,
                &tree,
                mode,
                limits,
                work,
                None,
                &mut nf,
                &mut j,
            )?;
            println!("{}", j.into_string());
            return Ok(());
        }
        return eval_tree(&mut engine, &tree, mode, limits, work, false);
    }

    let rank = lid_in.ok_or("eval requires --lam, --blc, or --lid")?;
    if as_json {
        let mut tree = Vec::new();
        rank.decode(context, &mut tree)
            .ok_or("LID decode overflow")?;
        let mut nf = Vec::new();
        let mut j = json::JsonBuf::new();
        cmd_rpc::write_eval_tree_json(
            &mut engine,
            &tree,
            mode,
            limits,
            work,
            None,
            &mut nf,
            &mut j,
        )?;
        println!("{}", j.into_string());
        return Ok(());
    }
    eval_rank(&mut engine, &rank, mode, limits, work)
}

fn eval_tree(
    engine: &mut Engine,
    tree: &[Node],
    mode: &str,
    limits: Limits,
    work: usize,
    show_lam: bool,
) -> Result<(), String> {
    match mode {
        "auto" => {
            let mut nf = Vec::new();
            let (status, k) = engine
                .normalize_tree(tree, limits, &mut nf)
                .ok_or("evaluation depth overflow")?;
            println!("status={status:?} steps={k}");
            if status == Status::Normal {
                if show_lam {
                    println!("lam={}", lambda::format_lam(&nf));
                }
                if let Some(bits) = blc::format_blc(&nf) {
                    println!("blc={bits}");
                }
            }
        }
        "dag" => {
            let form = engine
                .normalize_dag_tree(tree, limits.context, work)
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
                .normalize_compact_tree(tree, limits.context, Budget { work, bits: 65_536 })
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
                .symbolic_tree(tree, Budget { work, bits: 65_536 })
                .ok_or("no symbolic form recognized")?;
            println!("symbol={} work={cost}", sym.label());
        }
        other => return Err(format!("unknown mode: {other}")),
    }
    Ok(())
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
    cmd_golf::cmd_codec(args)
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
        Some("ait") => cmd_ait::cmd_ait(&args[1..]),
        Some("bench") => cmd_bench(&args[1..]),
        Some("census") => cmd_census(&args[1..]),
        Some("classes") => cmd_classes::cmd_classes(&args[1..]),
        Some("close") => cmd_close::cmd_close(&args[1..]),
        Some("codec") => cmd_codec(&args[1..]),
        Some("eval") => cmd_eval(&args[1..]),
        Some("extract-ir") => cmd_extract_ir::cmd_extract_ir(&args[1..]),
        Some("golf") => cmd_golf::cmd_golf(&args[1..]),
        Some("index") => cmd_index(&args[1..]),
        Some("prove") if args.get(1).map(String::as_str) == Some("--close-open") => {
            cmd_close::cmd_close(&args[2..])
        }
        Some("prove") if args[1..].iter().any(|a| a == "--blc-file") => {
            cmd_prove_blc::run_prove_blc_file(&args[1..])
        }
        Some("prove") if args[1..].iter().any(|a| a == "--lam" || a == "--blc") => {
            cmd_prove_tree::cmd_prove_tree(&args[1..])
        }
        Some("prove") => cmd_prove::cmd_prove(&args[1..]),
        Some("rpc") => cmd_rpc::cmd_rpc(&args[1..]),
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
