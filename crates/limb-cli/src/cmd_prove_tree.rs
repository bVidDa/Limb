//! `limb prove --lam | --blc` — arbitrary-term normalization and Lean `BlcVerify.lean` prover.

use crate::cmd_golf::{parse_blc_spec, parse_lam_spec};
use limb_codec::{blc, lambda, Node};
use limb_prove::tree::{prove_tree, TreeProof, TreeProveOpts};
use std::fs;
use std::time::Instant;

pub fn cmd_prove_tree(args: &[String]) -> Result<(), String> {
    let mut tree: Option<Vec<Node>> = None;
    let mut cert_path: Option<String> = None;
    let mut opts = TreeProveOpts::default();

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

    let input = tree.ok_or("prove requires --lam <expr|@file> or --blc <bits|@file>")?;
    let blc_bits = blc::format_blc(&input);
    let t0 = Instant::now();
    let proof = prove_tree(&input, &opts);
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;

    match proof {
        TreeProof::Normal {
            steps,
            nf_tree,
            cert,
        } => {
            println!("status=Normal steps={steps} time={elapsed_ms:.2}ms");
            println!("lam={}", lambda::format_lam(&nf_tree));
            if let Some(nf_blc) = blc::format_blc(&nf_tree) {
                println!("blc={nf_blc}");
            }
            if let Some(path) = cert_path {
                match (cert, blc_bits.as_deref()) {
                    (Some(c), Some(bits)) => {
                        let payload = c.format_blc(bits);
                        fs::write(&path, format!("{payload}\n"))
                            .map_err(|e| format!("failed to write cert '{path}': {e}"))?;
                        println!("cert={path} kind={}", c.kind_name());
                    }
                    _ => println!("cert=none (normal witness unavailable within cert budget)"),
                }
            }
        }
        TreeProof::NormalSymbolic { symbol, work } => {
            println!(
                "status=NormalSymbolic symbol={} work={work} time={elapsed_ms:.2}ms",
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
                "status=NormalCompact method={method} rules={rules} nodes_bits={} binders_bits={} height={} steps={} work={work} time={elapsed_ms:.2}ms",
                nodes.bits(),
                binders.bits(),
                height,
                steps.map_or_else(|| "none".to_owned(), |s| s.to_string()),
            );
        }
        TreeProof::Divergent { cert } => {
            println!(
                "status=Divergent kind={} time={elapsed_ms:.2}ms",
                cert.kind_name()
            );
            if let Some(bits) = blc_bits.as_deref() {
                let payload = cert.format_blc(bits);
                if let Some(path) = cert_path {
                    fs::write(&path, format!("{payload}\n"))
                        .map_err(|e| format!("failed to write cert '{path}': {e}"))?;
                    println!("cert={path}");
                } else {
                    println!("{payload}");
                }
            }
        }
        TreeProof::Unknown => {
            println!("status=Unknown time={elapsed_ms:.2}ms");
        }
    }
    Ok(())
}
