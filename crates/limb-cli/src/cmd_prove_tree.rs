//! `limb prove --lam | --blc` — arbitrary-term normalization and Lean `BlcVerify.lean` prover.

use crate::cmd_golf::{parse_blc_spec, parse_lam_spec_prelude};
use crate::cmd_rpc::write_tree_proof_json;
use crate::json::JsonBuf;
use limb_codec::{blc, lambda};
use limb_prove::tree::{prove_tree, TreeProof, TreeProveOpts};
use std::fs;
use std::time::Instant;

pub fn cmd_prove_tree(args: &[String]) -> Result<(), String> {
    let mut lam_spec: Option<&str> = None;
    let mut blc_spec: Option<&str> = None;
    let mut use_prelude = false;
    let mut as_json = false;
    let mut cert_path: Option<String> = None;
    let mut opts = TreeProveOpts::default();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--lam" => {
                i += 1;
                lam_spec = Some(args.get(i).ok_or("--lam requires <expr|@file>")?);
            }
            "--blc" => {
                i += 1;
                blc_spec = Some(args.get(i).ok_or("--blc requires <bits|@file>")?);
            }
            "--prelude" => use_prelude = true,
            "--json" => as_json = true,
            "--cert" => {
                i += 1;
                cert_path = Some(args.get(i).ok_or("--cert requires <file>")?.clone());
            }
            "--steps" => {
                i += 1;
                opts.max_steps = args
                    .get(i)
                    .ok_or("--steps requires u64")?
                    .parse()
                    .map_err(|_| "invalid --steps")?;
            }
            "--nodes" => {
                i += 1;
                opts.max_nodes = args
                    .get(i)
                    .ok_or("--nodes requires u64")?
                    .parse()
                    .map_err(|_| "invalid --nodes")?;
            }
            "--work" => {
                i += 1;
                opts.grammar_work = args
                    .get(i)
                    .ok_or("--work requires usize")?
                    .parse()
                    .map_err(|_| "invalid --work")?;
            }
            "--deep" => opts.deep = true,
            other => return Err(format!("unknown prove flag: {other}")),
        }
        i += 1;
    }

    let input = if let Some(spec) = lam_spec {
        parse_lam_spec_prelude(spec, use_prelude)?
    } else if let Some(spec) = blc_spec {
        parse_blc_spec(spec)?
    } else {
        return Err("prove requires --lam <expr|@file> or --blc <bits|@file>".to_owned());
    };
    report_tree(&input, &opts, cert_path, as_json, None)
}

pub(crate) fn report_tree(
    input: &[limb_codec::Node],
    opts: &TreeProveOpts,
    cert_path: Option<String>,
    as_json: bool,
    lid: Option<u64>,
) -> Result<(), String> {
    let blc_bits = blc::format_blc(input);
    let t0 = Instant::now();
    let proof = prove_tree(input, opts);
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    if let (Some(ref path), Some(bits)) = (&cert_path, blc_bits.as_deref()) {
        let cert_opt = match &proof {
            TreeProof::Normal { cert, .. } => cert.as_ref(),
            TreeProof::Divergent { cert } => Some(cert),
            _ => None,
        };
        if let Some(c) = cert_opt {
            let payload = c.format_blc(bits);
            fs::write(path, format!("{payload}\n"))
                .map_err(|e| format!("failed to write cert '{path}': {e}"))?;
        }
    }

    if as_json {
        let mut j = JsonBuf::new();
        write_tree_proof_json(blc_bits.as_deref().unwrap_or(""), &proof, &mut j);
        println!("{}", j.into_string());
        return Ok(());
    }

    let id = lid.map(|n| format!(" lid={n}")).unwrap_or_default();
    match proof {
        TreeProof::Normal {
            steps,
            nf_tree,
            cert,
        } => {
            println!("status=Normal{id} steps={steps} time={elapsed_ms:.2}ms");
            println!("lam={}", lambda::format_lam(&nf_tree));
            if let Some(nf_blc) = blc::format_blc(&nf_tree) {
                println!("blc={nf_blc}");
            }
            if let Some(path) = cert_path {
                match (cert, blc_bits.as_deref()) {
                    (Some(c), Some(_)) => {
                        println!("cert={path} kind={}", c.kind_name());
                    }
                    _ => println!("cert=none (normal witness unavailable within cert budget)"),
                }
            }
        }
        TreeProof::NormalSymbolic { symbol, work } => {
            println!(
                "status=NormalSymbolic{id} symbol={} work={work} time={elapsed_ms:.2}ms",
                symbol.label()
            );
        }
        TreeProof::NormalCompact {
            method,
            rules,
            nodes,
            binders,
            height,
            steps,
            work,
        } => {
            println!(
                "status=NormalCompact{id} method={method} rules={rules} nodes_bits={} binders_bits={} height={} steps={} work={work} time={elapsed_ms:.2}ms",
                nodes.bits(),
                binders.bits(),
                height,
                steps.map_or_else(|| "none".to_owned(), |s| s.to_string()),
            );
        }
        TreeProof::Divergent { cert } => {
            println!(
                "status=Divergent{id} kind={} time={elapsed_ms:.2}ms",
                cert.kind_name()
            );
            if let Some(bits) = blc_bits.as_deref() {
                if let Some(path) = cert_path {
                    println!("cert={path}");
                } else {
                    println!("{}", cert.format_blc(bits));
                }
            }
        }
        TreeProof::Unknown => {
            println!("status=Unknown{id} time={elapsed_ms:.2}ms");
        }
    }
    Ok(())
}
