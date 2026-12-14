//! CLI handlers for `limb golf` and extended `limb codec` (`--from-lam`, `--to-lam`, `--to-db`, `--diagram`).

use limb_codec::boxchar::{self, Charset, DiagramStyle};
use limb_codec::lambda::{self, ast_nodes, blc_bit_len};
use limb_codec::{blc, lid, Node, Rank};
use limb_index::golf::{golf_tree, GolfConfig, Metric};
use num_bigint::BigUint;
use std::fs;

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

fn load_inline_or_file(spec: &str) -> Result<String, String> {
    if let Some(path) = spec.strip_prefix('@') {
        fs::read_to_string(path).map_err(|e| format!("failed to read '{path}': {e}"))
    } else {
        Ok(spec.to_owned())
    }
}

pub(crate) fn parse_blc_spec(spec: &str) -> Result<Vec<Node>, String> {
    let raw = load_inline_or_file(spec)?;
    let bits: String = raw.chars().filter(|c| !c.is_whitespace()).collect();
    blc::parse_blc(&bits).ok_or_else(|| "invalid BLC bitstring".to_owned())
}

pub(crate) fn parse_lam_spec(spec: &str) -> Result<Vec<Node>, String> {
    let src = load_inline_or_file(spec)?;
    lambda::parse_lam(&src).map_err(|e| format!("lambda parse error: {e}"))
}

fn decode_rank_or_blc(val: &str, context: u64) -> Result<Vec<Node>, String> {
    let is_blc =
        val.len() >= 4 && val.starts_with('0') && val.bytes().all(|b| b == b'0' || b == b'1');
    if is_blc {
        if let Some(tree) = blc::parse_blc(val) {
            return Ok(tree);
        }
    }
    let rank = parse_rank(val)?;
    let mut tree = Vec::new();
    rank.decode(context, &mut tree)
        .ok_or_else(|| "LID decode overflow".to_owned())?;
    Ok(tree)
}

#[derive(Clone, Copy)]
enum CodecOut {
    Lid,
    Blc,
    Lam,
    Db,
    Diagram(Charset),
}

pub fn cmd_codec(args: &[String]) -> Result<(), String> {
    let mut context = 0u64;
    let mut style = DiagramStyle::Standard;
    let mut input_tree: Option<Vec<Node>> = None;
    let mut out_mode: Option<CodecOut> = None;
    let mut legacy_arg: Option<(&str, &str)> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--from-lam" | "--lam" => {
                i += 1;
                let spec = args.get(i).ok_or("--from-lam requires <expr|@file>")?;
                input_tree = Some(parse_lam_spec(spec)?);
            }
            "--from-blc" | "--blc" => {
                i += 1;
                let spec = args.get(i).ok_or("--from-blc requires <bits|@file>")?;
                input_tree = Some(parse_blc_spec(spec)?);
            }
            "--from-lid" | "--lid" => {
                i += 1;
                let raw = args.get(i).ok_or("--from-lid requires <rank>")?;
                let rank = parse_rank(raw)?;
                let mut tree = Vec::new();
                rank.decode(context, &mut tree)
                    .ok_or("LID decode overflow")?;
                input_tree = Some(tree);
            }
            "--to-lid" | "--to-blc" | "--to-lam" | "--to-db" => {
                let flag = args[i].as_str();
                out_mode = Some(match flag {
                    "--to-lid" => CodecOut::Lid,
                    "--to-blc" => CodecOut::Blc,
                    "--to-lam" => CodecOut::Lam,
                    "--to-db" => CodecOut::Db,
                    _ => unreachable!(),
                });
                if let Some(next) = args.get(i + 1) {
                    if !next.starts_with("--") {
                        i += 1;
                        legacy_arg = Some((flag, next.as_str()));
                    }
                }
            }
            "--diagram" => {
                let mut cs = Charset::Unicode;
                if let Some(next) = args.get(i + 1) {
                    match next.as_str() {
                        "unicode" => {
                            cs = Charset::Unicode;
                            i += 1;
                        }
                        "ascii" => {
                            cs = Charset::Ascii;
                            i += 1;
                        }
                        _ => {}
                    }
                }
                out_mode = Some(CodecOut::Diagram(cs));
            }
            "--style" => {
                i += 1;
                style = match args.get(i).map(String::as_str) {
                    Some("standard") => DiagramStyle::Standard,
                    Some("alt") => DiagramStyle::Alt,
                    _ => return Err("--style requires standard|alt".to_owned()),
                };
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

    let tree = if let Some(t) = input_tree {
        t
    } else if let Some((flag, val)) = legacy_arg {
        match flag {
            "--to-lid" => parse_blc_spec(val)?,
            "--to-blc" => {
                let rank = parse_rank(val)?;
                let mut t = Vec::new();
                rank.decode(context, &mut t).ok_or("LID decode overflow")?;
                t
            }
            "--to-lam" | "--to-db" => decode_rank_or_blc(val, context)?,
            _ => unreachable!(),
        }
    } else {
        return Err(
            "codec requires --from-lam <expr|@file> | --to-lid <bits> | --to-blc <rank> | --to-lam <rank> | --to-db <rank>"
                .to_owned(),
        );
    };

    match out_mode.unwrap_or(CodecOut::Blc) {
        CodecOut::Lid => {
            let rank = lid::encode(&tree, context).ok_or("LID encode overflow")?;
            println!("{}", format_rank(&rank));
        }
        CodecOut::Blc => {
            let bits = blc::format_blc(&tree).ok_or("BLC format error")?;
            println!("{bits}");
        }
        CodecOut::Lam => println!("{}", lambda::format_lam(&tree)),
        CodecOut::Db => println!("{}", lambda::format_db(&tree)),
        CodecOut::Diagram(cs) => {
            let art = boxchar::render(&tree, style, cs)
                .ok_or("diagram canvas exceeds limit or invalid tree")?;
            println!("{art}");
        }
    }
    Ok(())
}

pub fn cmd_golf(args: &[String]) -> Result<(), String> {
    let mut tree: Option<Vec<Node>> = None;
    let mut cert_path: Option<String> = None;
    let mut config = GolfConfig::default();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--lam" => {
                i += 1;
                let spec = args.get(i).ok_or("--lam requires <expr|@file>")?;
                tree = Some(parse_lam_spec(spec)?);
            }
            "--blc" => {
                i += 1;
                let spec = args.get(i).ok_or("--blc requires <bits|@file>")?;
                tree = Some(parse_blc_spec(spec)?);
            }
            "--lid" => {
                i += 1;
                let raw = args.get(i).ok_or("--lid requires <rank>")?;
                let rank = parse_rank(raw)?;
                let mut t = Vec::new();
                rank.decode(0, &mut t).ok_or("LID decode overflow")?;
                tree = Some(t);
            }
            "--metric" => {
                i += 1;
                config.metric = match args.get(i).map(String::as_str) {
                    Some("blc") => Metric::Blc,
                    Some("lid") => Metric::Lid,
                    Some("nodes") => Metric::Nodes,
                    _ => return Err("--metric requires blc|lid|nodes".to_owned()),
                };
            }
            "--cert" => {
                i += 1;
                cert_path = Some(args.get(i).ok_or("--cert requires <file>")?.clone());
            }
            "--au" => config.enable_au = true,
            "--synth-stop" => {
                i += 1;
                config.synth_stop = args
                    .get(i)
                    .ok_or("--synth-stop requires u64")?
                    .parse()
                    .map_err(|_| "invalid --synth-stop")?;
            }
            other => return Err(format!("unknown golf flag: {other}")),
        }
        i += 1;
    }

    let input_tree =
        tree.ok_or("golf requires --lam <expr|@file> | --blc <bits> | --lid <rank>")?;
    let res = golf_tree(&input_tree, &config).ok_or("golf encoding/evaluation overflow")?;
    let saved = if res.metric_before >= res.metric_after {
        &res.metric_before - &res.metric_after
    } else {
        BigUint::from(0u8)
    };
    let best_blc = blc::format_blc(&res.best_tree).unwrap_or_default();
    let best_lam = lambda::format_lam(&res.best_tree);

    println!(
        "metric={} before={} after={} saved={} strategy={}",
        res.metric.as_str(),
        res.metric_before,
        res.metric_after,
        saved,
        res.strategy
    );
    println!(
        "input_lid={} best_lid={}",
        format_rank(&res.input_rank),
        format_rank(&res.best_rank)
    );
    println!(
        "blc_bits={}->{} ast_nodes={}->{}",
        blc_bit_len(&input_tree),
        res.blc_after,
        ast_nodes(&input_tree),
        res.nodes_after
    );
    println!("lam={best_lam}");
    println!("blc={best_blc}");
    if let Some(ref link) = res.link {
        println!("cert={link}");
        if let Some(path) = cert_path {
            fs::write(&path, format!("{link}\n"))
                .map_err(|e| format!("failed to write cert '{path}': {e}"))?;
        }
    } else if cert_path.is_some() {
        println!("cert=none (no strictly better pure-beta term found)");
    }
    Ok(())
}
