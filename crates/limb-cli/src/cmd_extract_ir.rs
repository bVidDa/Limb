//! CLI handler for `limb extract-ir` — empirical piecewise-linear counter-IR extraction.

use crate::cmd_golf::{parse_blc_spec, parse_lam_spec};
use limb_codec::Node;
use limb_prove::counter_ir::{
    extract_counter_ir_lid, extract_counter_ir_nodes, CounterIr, ExtractOpts, ModelKind, TraceMode,
};
use rayon::prelude::*;
use std::fmt::Write as _;
use std::fs;
use std::time::Instant;

enum InputSpec {
    Lid(u64),
    Lam(String),
    Blc(String),
    Batch(String),
}

fn parse_lids(path: &str) -> Result<Vec<u64>, String> {
    let raw = fs::read_to_string(path).map_err(|e| format!("failed to read '{path}': {e}"))?;
    let mut lids = Vec::new();
    for (idx, line) in raw.lines().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let tok = trimmed
            .split_whitespace()
            .next()
            .ok_or_else(|| format!("empty token at line {}", idx + 1))?;
        let val = tok
            .parse::<u64>()
            .map_err(|_| format!("invalid LID '{tok}' at line {}", idx + 1))?;
        lids.push(val);
    }
    Ok(lids)
}

fn format_batch_json(
    opts: &ExtractOpts,
    items: &[CounterIr],
    counts: [usize; 6],
    found: usize,
    elapsed_ms: u128,
) -> String {
    let mut s = String::with_capacity(items.len() * 256 + 256);
    let _ = write!(
        s,
        "{{\"schema\":\"limb-counter-ir-batch-1\",\"proof_status\":\"empirical_fit\",\"trace_mode\":\"{}\",\"max_events\":{},\"total\":{},\"found\":{},\"elapsed_ms\":{},\"model_counts\":{{\"linear\":{},\"quadratic\":{},\"cubic\":{},\"double\":{},\"fibonacci\":{},\"coupled_affine\":{}}},\"items\":[",
        opts.mode.as_str(),
        opts.max_events,
        items.len(),
        found,
        elapsed_ms,
        counts[0],
        counts[1],
        counts[2],
        counts[3],
        counts[4],
        counts[5]
    );
    for (i, ir) in items.iter().enumerate() {
        if i != 0 {
            s.push(',');
        }
        s.push_str(&ir.to_json());
    }
    s.push_str("]}");
    s
}

fn model_slot(kind: ModelKind) -> usize {
    match kind {
        ModelKind::Linear => 0,
        ModelKind::Quadratic => 1,
        ModelKind::Cubic => 2,
        ModelKind::Double => 3,
        ModelKind::Fibonacci => 4,
        ModelKind::CoupledAffine => 5,
    }
}

fn write_or_print(
    out_path: Option<&str>,
    content: &str,
    summary: Option<&str>,
) -> Result<(), String> {
    if let Some(path) = out_path {
        fs::write(path, format!("{content}\n"))
            .map_err(|e| format!("failed to write '{path}': {e}"))?;
        if let Some(msg) = summary {
            println!("{msg}");
        }
    } else {
        if let Some(msg) = summary {
            eprintln!("{msg}");
        }
        println!("{content}");
    }
    Ok(())
}

pub fn cmd_extract_ir(args: &[String]) -> Result<(), String> {
    let mut input: Option<InputSpec> = None;
    let mut opts = ExtractOpts::default();
    let mut out_path: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--lid" => {
                i += 1;
                let raw = args.get(i).ok_or("--lid requires <u64>")?;
                let val = raw
                    .parse::<u64>()
                    .map_err(|_| format!("invalid --lid: {raw}"))?;
                input = Some(InputSpec::Lid(val));
            }
            "--lam" => {
                i += 1;
                let spec = args.get(i).ok_or("--lam requires <expr|@file>")?;
                input = Some(InputSpec::Lam(spec.clone()));
            }
            "--blc" => {
                i += 1;
                let spec = args.get(i).ok_or("--blc requires <bits|@file>")?;
                input = Some(InputSpec::Blc(spec.clone()));
            }
            "--batch" => {
                i += 1;
                let path = args.get(i).ok_or("--batch requires <open.txt>")?;
                input = Some(InputSpec::Batch(path.clone()));
            }
            "--events" => {
                i += 1;
                let raw = args.get(i).ok_or("--events requires <usize>")?;
                opts.max_events = raw
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --events: {raw}"))?;
            }
            "--mode" => {
                i += 1;
                opts.mode = match args.get(i).map(String::as_str) {
                    Some("strong") => TraceMode::Strong,
                    Some("whnf") => TraceMode::Whnf,
                    _ => return Err("--mode requires strong|whnf".to_owned()),
                };
            }
            "--out" => {
                i += 1;
                out_path = Some(args.get(i).ok_or("--out requires <file.json>")?.clone());
            }
            other => return Err(format!("unknown extract-ir flag: {other}")),
        }
        i += 1;
    }

    let spec = input.ok_or(
        "extract-ir requires --lid <u64> | --lam <expr|@file> | --blc <bits|@file> | --batch <open.txt>",
    )?;

    match spec {
        InputSpec::Lid(val) => {
            opts.source = format!("lid:{val}");
            let ir = extract_counter_ir_lid(val, &opts).ok_or("LID decode overflow")?;
            let json = ir.to_json();
            let summary = out_path.as_ref().map(|_| {
                format!(
                    "source={} found={} model={} phases={} verified={} mismatches={}",
                    ir.source,
                    ir.found,
                    ir.model_kind.map_or("none", ModelKind::as_str),
                    ir.phases,
                    ir.verified_visits,
                    ir.mismatches
                )
            });
            write_or_print(out_path.as_deref(), &json, summary.as_deref())
        }
        InputSpec::Lam(lam) => {
            let tree: Vec<Node> = parse_lam_spec(&lam)?;
            opts.source = format!("lam:{lam}");
            let ir = extract_counter_ir_nodes(&tree, &opts);
            let json = ir.to_json();
            let summary = out_path.as_ref().map(|_| {
                format!(
                    "source={} found={} model={} phases={} verified={} mismatches={}",
                    ir.source,
                    ir.found,
                    ir.model_kind.map_or("none", ModelKind::as_str),
                    ir.phases,
                    ir.verified_visits,
                    ir.mismatches
                )
            });
            write_or_print(out_path.as_deref(), &json, summary.as_deref())
        }
        InputSpec::Blc(blc) => {
            let tree: Vec<Node> = parse_blc_spec(&blc)?;
            opts.source = format!("blc:{blc}");
            let ir = extract_counter_ir_nodes(&tree, &opts);
            let json = ir.to_json();
            let summary = out_path.as_ref().map(|_| {
                format!(
                    "source={} found={} model={} phases={} verified={} mismatches={}",
                    ir.source,
                    ir.found,
                    ir.model_kind.map_or("none", ModelKind::as_str),
                    ir.phases,
                    ir.verified_visits,
                    ir.mismatches
                )
            });
            write_or_print(out_path.as_deref(), &json, summary.as_deref())
        }
        InputSpec::Batch(path) => {
            let lids = parse_lids(&path)?;
            let t0 = Instant::now();
            let items: Vec<CounterIr> = lids
                .par_iter()
                .map(|&lid_val| {
                    let mut local = opts.clone();
                    local.source = format!("lid:{lid_val}");
                    extract_counter_ir_lid(lid_val, &local)
                        .unwrap_or_else(|| extract_counter_ir_nodes(&[], &local))
                })
                .collect();
            let elapsed_ms = t0.elapsed().as_millis();
            let mut counts = [0usize; 6];
            let mut found = 0usize;
            for ir in &items {
                if ir.found {
                    found += 1;
                    if let Some(kind) = ir.model_kind {
                        counts[model_slot(kind)] += 1;
                    }
                }
            }
            let summary = format!(
                "total={} found={} linear={} quadratic={} cubic={} double={} fibonacci={} coupled_affine={} elapsed_ms={}",
                items.len(),
                found,
                counts[0],
                counts[1],
                counts[2],
                counts[3],
                counts[4],
                counts[5],
                elapsed_ms
            );
            let json = format_batch_json(&opts, &items, counts, found, elapsed_ms);
            write_or_print(out_path.as_deref(), &json, Some(&summary))
        }
    }
}
