//! `limb prove --blc-file <path>` — Parallel batch BLC prover and unified `BlcVerify.lean`
//! certificate pool emitter.
//!
//! Reads closed BLC bitstrings from a plain text or CSV file (tolerating `#`/`//` comments,
//! blank lines, optional CSV header row, and extra columns), proves each term in parallel via
//! Rayon `TreeProver::new()`, and writes a single deduplicated `T`-table certificate pool
//! using `limb_ait::certs::write_blc_pool`.

use limb_ait::certs::{write_blc_pool, BlcCert};
use limb_codec::{blc, Node};
use limb_prove::app_rep_peel;
use limb_prove::bohm_loop;
use limb_prove::counter_loop;
use limb_prove::ctl;
use limb_prove::dag_norm;
use limb_prove::demand_norm;
use limb_prove::endo_classes;
use limb_prove::exponent_stack;
use limb_prove::k_algebra;
use limb_prove::k_conveyor;
use limb_prove::krivine_pds;
use limb_prove::krivine_steps;
use limb_prove::non_erasing_peel;
use limb_prove::peel;
use limb_prove::pretrap;
use limb_prove::system_f;
use limb_prove::tables::{self, Table};
use limb_prove::trap::ProofKind;
use limb_prove::tree::{TableCatalog, TreeCert, TreeProof, TreeProveOpts, TreeProver};
use limb_prove::typed;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use std::collections::HashSet;
use std::fs::{self, File};
use std::io::{BufRead, BufReader, BufWriter, Write};
use std::time::Instant;

fn is_blc_bits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b == b'0' || b == b'1')
}

/// Extract deduplicated BLC bitstrings from a reader (tolerating comments, blank lines,
/// CSV header lines, and extra comma/tab/space-separated columns).
pub fn parse_blc_file_lines<R: BufRead>(reader: R) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut seen = HashSet::new();
    let mut saw_nonempty = false;
    for (idx, line_res) in reader.lines().enumerate() {
        let line = line_res.map_err(|e| format!("read error at line {}: {e}", idx + 1))?;
        let no_comment = line.split('#').next().unwrap_or("");
        let trimmed = no_comment.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") {
            continue;
        }
        let first = trimmed
            .split([',', '\t', ' '])
            .next()
            .unwrap_or("")
            .trim()
            .trim_matches('"');
        if first.is_empty() {
            continue;
        }
        if !is_blc_bits(first) {
            if !saw_nonempty {
                // Tolerate a single CSV/TSV header row (e.g. `blc,status,...` or `bits`).
                saw_nonempty = true;
                continue;
            }
            return Err(format!(
                "invalid BLC bitstring at line {}: '{first}'",
                idx + 1
            ));
        }
        saw_nonempty = true;
        if seen.insert(first.to_owned()) {
            out.push(first.to_owned());
        }
    }
    Ok(out)
}

fn certify_normal(
    tree: &[Node],
    bits: &str,
    hint: Option<&str>,
    dev_rounds: usize,
    deep: bool,
) -> Option<String> {
    match hint {
        Some("exponent_stack") => {
            if let Some(es) = exponent_stack::prove_exponent_stack_nodes(tree) {
                return Some(es.to_wire());
            }
        }
        Some("endo_classes" | "iterate_classes") => {
            if let Some(ec) = endo_classes::prove_endo_nodes(tree) {
                return Some(ec.cert.wire);
            }
        }
        Some("simple_type") => {
            if let Some(st) = typed::prove_simple_type_nodes(tree, dev_rounds.max(4)) {
                return Some(st.format_blc(bits));
            }
        }
        _ => {}
    }
    if let Some(ec) = endo_classes::prove_endo_nodes(tree) {
        return Some(ec.cert.wire);
    }
    if deep {
        if let Some(ec) = endo_classes::prove_endo_wide_nodes(tree) {
            return Some(ec.cert.wire);
        }
    }
    if let Some(es) = exponent_stack::prove_exponent_stack_nodes(tree) {
        return Some(es.to_wire());
    }
    if let Some(st) = typed::prove_simple_type_nodes(tree, dev_rounds.max(4)) {
        return Some(st.format_blc(bits));
    }
    if let Some(dn) = demand_norm::prove_demand_norm_nodes(tree, true) {
        return Some(dn.format_blc(bits));
    }
    if let Some(sf) = system_f::prove_system_f_nodes(tree) {
        return Some(sf.format_blc(bits));
    }
    if let Some(ka) = k_algebra::prove_k_algebra_nodes(tree) {
        return Some(ka.format_blc(bits));
    }
    dag_norm::prove_dag_norm_nodes(tree).map(|dn| dn.format_blc(bits))
}

fn try_bw_rc3_div(tree: &[Node], deep: bool) -> Option<TreeCert> {
    let max_pre = if deep { 2 } else { 1 };
    for (pre_paths, req_path, sub) in peel::find_required_closed_subterms(tree, max_pre)
        .into_iter()
        .take(8)
    {
        if pre_paths.is_empty() && req_path == "r" {
            continue;
        }
        let inner = counter_loop::find_counter_loop_nodes(&sub)
            .map(TreeCert::CounterLoop)
            .or_else(|| pretrap::find_pretrap_nodes(&sub, false).map(TreeCert::PreTrap))
            .or_else(|| bohm_loop::find_bohm_loop_nodes(&sub).map(TreeCert::BohmLoop));
        if let Some(cert) = inner {
            let sub_blc = blc::format_blc(&sub)?;
            if let Some(wrapped) = TreeCert::try_req_wrap(pre_paths, req_path, sub_blc, cert) {
                return Some(wrapped);
            }
        }
    }
    None
}

enum BlcOutcome {
    Normal(Option<String>),
    Divergent(Box<TreeCert>),
    Open,
}

fn prove_one_blc(
    prover: &mut TreeProver,
    tree: &[Node],
    bits: &str,
    opts: &TreeProveOpts,
    need_certs: bool,
) -> BlcOutcome {
    match prover.prove(tree, opts) {
        TreeProof::Normal { cert, .. } => {
            let line = if need_certs {
                cert.map(|c| c.format_blc(bits))
                    .or_else(|| certify_normal(tree, bits, None, opts.dev_rounds, opts.deep))
            } else {
                None
            };
            BlcOutcome::Normal(line)
        }
        TreeProof::NormalCompact { method, .. } => {
            let line = if need_certs {
                certify_normal(tree, bits, Some(method), opts.dev_rounds, opts.deep)
            } else {
                None
            };
            BlcOutcome::Normal(line)
        }
        TreeProof::NormalSymbolic { .. } => {
            let line = if need_certs {
                certify_normal(tree, bits, None, opts.dev_rounds, opts.deep)
            } else {
                None
            };
            BlcOutcome::Normal(line)
        }
        TreeProof::Divergent { cert } => BlcOutcome::Divergent(Box::new(cert)),
        TreeProof::Unknown => {
            if opts.deep {
                if let Some(ka) = k_algebra::prove_k_algebra_nodes(tree) {
                    return BlcOutcome::Normal(need_certs.then(|| ka.format_blc(bits)));
                }
                if let Some(c) = app_rep_peel::find_app_rep_peel_nodes(tree) {
                    return BlcOutcome::Divergent(Box::new(TreeCert::AppRepPeel(c)));
                }
                if let Some(c) = krivine_pds::find_krivine_pds_nodes(tree) {
                    return BlcOutcome::Divergent(Box::new(TreeCert::KrivinePds(c)));
                }
                if let Some(c) = non_erasing_peel::find_non_erasing_peel_nodes(tree) {
                    return BlcOutcome::Divergent(Box::new(TreeCert::NonErasingPeel(c)));
                }
                if let Some(c) = k_conveyor::find_k_conveyor_nodes(tree) {
                    return BlcOutcome::Divergent(Box::new(TreeCert::KConveyor(c)));
                }
            }
            if let Some(c) = counter_loop::find_counter_loop_nodes(tree) {
                return BlcOutcome::Divergent(Box::new(TreeCert::CounterLoop(c)));
            }
            if !opts.deep {
                if let Some(c) = bohm_loop::find_bohm_loop_nodes(tree) {
                    return BlcOutcome::Divergent(Box::new(TreeCert::BohmLoop(c)));
                }
            }
            if let Some(c) = pretrap::find_pretrap_nodes(tree, opts.deep) {
                return BlcOutcome::Divergent(Box::new(TreeCert::PreTrap(c)));
            }
            if let Some(wrapped) = try_bw_rc3_div(tree, opts.deep) {
                return BlcOutcome::Divergent(Box::new(wrapped));
            }
            if opts.deep {
                // `BKS` misses can cost seconds, so it runs after the cheap engines.
                if let Some(c) = krivine_steps::find_krivine_steps_nodes(tree) {
                    return BlcOutcome::Divergent(Box::new(TreeCert::KrivineSteps(c)));
                }
                if let Some(c) = ctl::find_ctl_extended_nodes(tree) {
                    return BlcOutcome::Divergent(Box::new(TreeCert::Ctl(c)));
                }
                if let Some(ec) = endo_classes::prove_endo_wide_nodes(tree) {
                    return BlcOutcome::Normal(need_certs.then_some(ec.cert.wire));
                }
            }
            if let Some(dn) = demand_norm::prove_demand_norm_nodes(tree, opts.deep) {
                return BlcOutcome::Normal(need_certs.then(|| dn.format_blc(bits)));
            }
            if let Some(sf) = system_f::prove_system_f_nodes(tree) {
                return BlcOutcome::Normal(need_certs.then(|| sf.format_blc(bits)));
            }
            BlcOutcome::Open
        }
    }
}

fn write_lines(path: &str, lines: &[String]) -> Result<(), String> {
    let file = File::create(path).map_err(|e| format!("failed to create '{path}': {e}"))?;
    let mut w = BufWriter::new(file);
    for line in lines {
        w.write_all(line.as_bytes())
            .and_then(|()| w.write_all(b"\n"))
            .map_err(|e| format!("failed to write '{path}': {e}"))?;
    }
    w.flush()
        .map_err(|e| format!("failed to flush '{path}': {e}"))
}

/// Execute `limb prove --blc-file <path> [--deep] [--certs <out>] [--open-out <out>] [--normal-out <out>] [--json]`.
pub fn run_prove_blc_file(args: &[String]) -> Result<(), String> {
    let mut blc_file: Option<String> = None;
    let mut certs_out: Option<String> = None;
    let mut open_out: Option<String> = None;
    let mut normal_out: Option<String> = None;
    let mut as_json = false;
    let mut opts = TreeProveOpts::default();

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--blc-file" => {
                i += 1;
                blc_file = Some(args.get(i).ok_or("--blc-file requires <path>")?.clone());
            }
            "--deep" => opts.deep = true,
            "--certs" => {
                i += 1;
                certs_out = Some(args.get(i).ok_or("--certs requires <out>")?.clone());
            }
            "--open-out" => {
                i += 1;
                open_out = Some(args.get(i).ok_or("--open-out requires <out>")?.clone());
            }
            "--normal-out" => {
                i += 1;
                normal_out = Some(args.get(i).ok_or("--normal-out requires <out>")?.clone());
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
            "--json" => as_json = true,
            other if !other.starts_with('-') && blc_file.is_none() => {
                blc_file = Some(other.to_owned());
            }
            other => return Err(format!("unknown prove --blc-file flag: {other}")),
        }
        i += 1;
    }

    let in_path = blc_file.ok_or("prove --blc-file requires <path>")?;
    let file = File::open(&in_path).map_err(|e| format!("failed to open '{in_path}': {e}"))?;
    let bitstrings = parse_blc_file_lines(BufReader::new(file))?;

    let mut trees: Vec<Vec<Node>> = Vec::with_capacity(bitstrings.len());
    for bits in &bitstrings {
        let tree =
            blc::parse_blc(bits).ok_or_else(|| format!("malformed closed BLC term: '{bits}'"))?;
        trees.push(tree);
    }

    let need_certs = certs_out.is_some();
    let t0 = Instant::now();
    #[cfg(not(target_arch = "wasm32"))]
    let outcomes: Vec<BlcOutcome> = trees
        .par_iter()
        .zip(bitstrings.par_iter())
        .map_init(TreeProver::new, |prover, (tree, bits)| {
            prove_one_blc(prover, tree, bits, &opts, need_certs)
        })
        .collect();
    #[cfg(target_arch = "wasm32")]
    let outcomes: Vec<BlcOutcome> = {
        let mut prover = TreeProver::new();
        trees
            .iter()
            .zip(bitstrings.iter())
            .map(|(tree, bits)| prove_one_blc(&mut prover, tree, bits, &opts, need_certs))
            .collect()
    };
    let elapsed_ms = t0.elapsed().as_millis();

    let curated_len = tables::catalog().len();
    let mut blc_certs: Vec<BlcCert> = Vec::new();
    let mut synth_certs: Vec<(String, Vec<String>, Table)> = Vec::new();
    let mut extra_certs: Vec<String> = Vec::new();
    let mut normal_blc: Vec<String> = Vec::new();
    let mut open_blc: Vec<String> = Vec::new();
    let mut divergent_count = 0usize;

    for (bits, outcome) in bitstrings.into_iter().zip(outcomes) {
        match outcome {
            BlcOutcome::Normal(line) => {
                if let Some(c) = line {
                    extra_certs.push(c);
                }
                normal_blc.push(bits);
            }
            BlcOutcome::Divergent(cert) => {
                divergent_count += 1;
                if need_certs {
                    match *cert {
                        TreeCert::TableOrPeriodic {
                            catalog,
                            rounds,
                            mut kind,
                            paths,
                        } => {
                            if let (TableCatalog::Extended, ProofKind::Table(idx)) =
                                (catalog, &mut kind)
                            {
                                *idx += curated_len;
                            }
                            blc_certs.push(BlcCert {
                                blc: bits,
                                rounds,
                                kind,
                                paths,
                            });
                        }
                        TreeCert::SynthTable { table, paths } => {
                            synth_certs.push((bits, paths, table));
                        }
                        other => {
                            extra_certs.push(other.format_blc(&bits));
                        }
                    }
                }
            }
            BlcOutcome::Open => {
                open_blc.push(bits);
            }
        }
    }

    let cert_count = blc_certs.len() + synth_certs.len() + extra_certs.len();
    if let Some(ref path) = certs_out {
        if let Some(parent) = std::path::Path::new(path).parent() {
            if !parent.as_os_str().is_empty() {
                let _ = fs::create_dir_all(parent);
            }
        }
        let f = File::create(path).map_err(|e| format!("failed to create '{path}': {e}"))?;
        let mut w = BufWriter::new(f);
        write_blc_pool(&mut w, &blc_certs, &synth_certs, &extra_certs)
            .map_err(|e| format!("failed to write certs to '{path}': {e}"))?;
        w.flush()
            .map_err(|e| format!("failed to flush certs to '{path}': {e}"))?;
    }
    if let Some(ref path) = open_out {
        write_lines(path, &open_blc)?;
    }
    if let Some(ref path) = normal_out {
        write_lines(path, &normal_blc)?;
    }

    let total = normal_blc.len() + divergent_count + open_blc.len();
    if as_json {
        println!(
            "{{\"total\":{total},\"normal\":{},\"divergent\":{divergent_count},\"open\":{},\"certs\":{cert_count},\"elapsed_ms\":{elapsed_ms}}}",
            normal_blc.len(),
            open_blc.len(),
        );
    } else {
        println!(
            "total={total} normal={} divergent={divergent_count} open={} certs={cert_count} elapsed={elapsed_ms}ms",
            normal_blc.len(),
            open_blc.len(),
        );
    }
    Ok(())
}
