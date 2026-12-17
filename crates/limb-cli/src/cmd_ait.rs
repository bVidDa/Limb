//! `limb ait` — Native Binary Lambda Calculus (BLC) exhaustive census, Busy Beaver `BBλ`,
//! certified Chaitin's Omega `Ω_λ`, and Solomonoff / Kolmogorov / Levin AIT subcommands.

use crate::cmd_rpc::{
    write_ait_bb_json, write_ait_census_json, write_ait_omega_json, write_ait_solomonoff_json,
};
use crate::json::JsonBuf;
use limb_ait::certs::write_blc_pool;
use limb_ait::{
    bb_range, census_range, certify_omega, format_q128_binary, format_q128_decimal,
    solomonoff_distribution, CensusConfig, MAX_BLC_BITS,
};
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::time::Instant;

fn ait_usage() -> &'static str {
    "USAGE:\n  \
       limb ait census <min_bits> <max_bits> [--certs <file>] [--open-out <file>] [--steps N] [--nodes N] [--json]\n  \
       limb ait extract-certs <all.certs> --filter <blc.txt> --out <subset.certs> [--json]\n  \
       limb ait bb <min_bits> <max_bits> [--json]\n  \
       limb ait omega [--max-bits N] [--json]\n  \
       limb ait solomonoff <max_bits> [--top K] [--json]\n"
}

fn parse_usize(s: &str, name: &str) -> Result<usize, String> {
    s.parse::<usize>()
        .map_err(|_| format!("invalid {name}: {s}"))
}

fn parse_u64(s: &str, name: &str) -> Result<u64, String> {
    s.parse::<u64>().map_err(|_| format!("invalid {name}: {s}"))
}

pub fn cmd_ait(args: &[String]) -> Result<(), String> {
    match args.first().map(String::as_str) {
        Some("census") => cmd_ait_census(&args[1..]),
        Some("extract-certs") => crate::cmd_extract_certs::run_extract_certs(&args[1..]),
        Some("bb") => cmd_ait_bb(&args[1..]),
        Some("omega") => cmd_ait_omega(&args[1..]),
        Some("solomonoff") => cmd_ait_solomonoff(&args[1..]),
        Some("-h" | "--help" | "help") | None => {
            print!("{}", ait_usage());
            Ok(())
        }
        Some(other) => Err(format!("unknown ait subcommand '{other}'\n{}", ait_usage())),
    }
}

fn cmd_ait_census(args: &[String]) -> Result<(), String> {
    let min_bits = parse_usize(
        args.first()
            .ok_or("ait census requires <min_bits> <max_bits>")?,
        "min_bits",
    )?;
    let max_bits = parse_usize(
        args.get(1)
            .ok_or("ait census requires <min_bits> <max_bits>")?,
        "max_bits",
    )?;
    if min_bits > max_bits || max_bits > MAX_BLC_BITS {
        return Err(format!(
            "bit range {min_bits}..={max_bits} must satisfy min <= max <= {MAX_BLC_BITS}"
        ));
    }

    let mut cfg = CensusConfig::default();
    let mut certs_path: Option<&str> = None;
    let mut open_out_path: Option<&str> = None;
    let mut as_json = false;
    let mut i = 2;
    while i < args.len() {
        match args[i].as_str() {
            "--certs" => {
                i += 1;
                certs_path = Some(args.get(i).ok_or("--certs requires a file path")?);
                cfg.emit_certs = true;
            }
            "--open-out" => {
                i += 1;
                open_out_path = Some(args.get(i).ok_or("--open-out requires a file path")?);
            }
            "--steps" => {
                i += 1;
                cfg.steps = parse_u64(args.get(i).ok_or("--steps requires u64")?, "steps")?;
            }
            "--nodes" => {
                i += 1;
                cfg.nodes = parse_u64(args.get(i).ok_or("--nodes requires u64")?, "nodes")?;
            }
            "--json" => as_json = true,
            other => return Err(format!("unknown ait census flag: {other}")),
        }
        i += 1;
    }

    let t0 = Instant::now();
    let report = census_range(min_bits, max_bits, cfg);
    let elapsed_ms = t0.elapsed().as_millis();

    if let Some(path) = certs_path {
        let f = File::create(path).map_err(|e| format!("failed to create certs {path}: {e}"))?;
        let mut w = BufWriter::new(f);
        write_blc_pool(
            &mut w,
            &report.certs,
            &report.synth_certs,
            &report.extra_certs,
        )
        .map_err(|e| format!("failed to write certs to {path}: {e}"))?;
        w.flush()
            .map_err(|e| format!("failed to flush certs to {path}: {e}"))?;
    }
    if let Some(path) = open_out_path {
        let mut text = String::new();
        for b in &report.open_blc {
            text.push_str(b);
            text.push('\n');
        }
        fs::write(path, text).map_err(|e| format!("failed to write open BLC to {path}: {e}"))?;
    }
    if as_json {
        let mut j = JsonBuf::new();
        write_ait_census_json(
            min_bits,
            max_bits,
            &report,
            cfg.emit_certs && certs_path.is_none(),
            certs_path,
            &mut j,
        );
        println!("{}", j.into_string());
        return Ok(());
    }

    println!(
        "{:>4} {:>12} {:>12} {:>10} {:>8} {:>16} {:>14}",
        "bits", "closed", "normal", "divergent", "open", "max_nf_bits", "beta_steps"
    );
    for r in &report.rows {
        let max_nf = r.max_nf_rank.format_short();
        println!(
            "{:>4} {:>12} {:>12} {:>10} {:>8} {:>16} {:>14}",
            r.bits, r.closed, r.normal, r.divergent, r.open, max_nf, r.beta_steps
        );
    }
    println!(
        "total closed={} normal={} divergent={} open={} beta_steps={} elapsed={}ms",
        report.total_closed(),
        report.total_normal(),
        report.total_divergent(),
        report.total_open(),
        report.total_beta_steps(),
        elapsed_ms
    );

    if let Some(path) = certs_path {
        println!(
            "wrote {} BlcVerify.lean certs to {path}",
            report.total_certs()
        );
    }
    if let Some(path) = open_out_path {
        println!("wrote {} open BLC terms to {path}", report.open_blc.len());
    }
    Ok(())
}

fn cmd_ait_bb(args: &[String]) -> Result<(), String> {
    let min_bits = parse_usize(
        args.first()
            .ok_or("ait bb requires <min_bits> <max_bits>")?,
        "min_bits",
    )?;
    let max_bits = parse_usize(
        args.get(1).ok_or("ait bb requires <min_bits> <max_bits>")?,
        "max_bits",
    )?;
    if min_bits > max_bits || max_bits > MAX_BLC_BITS {
        return Err(format!(
            "bit range {min_bits}..={max_bits} must satisfy min <= max <= {MAX_BLC_BITS}"
        ));
    }

    let mut as_json = false;
    for arg in &args[2..] {
        match arg.as_str() {
            "--json" => as_json = true,
            other => return Err(format!("unknown ait bb flag: {other}")),
        }
    }

    let t0 = Instant::now();
    let entries = bb_range(min_bits, max_bits, CensusConfig::default());
    let elapsed_ms = t0.elapsed().as_millis();

    if as_json {
        let mut j = JsonBuf::new();
        write_ait_bb_json(&entries, &mut j);
        println!("{}", j.into_string());
        return Ok(());
    }

    println!(
        "{:>4} {:>12} {:>18} {:>18}  witness",
        "bits", "closed", "BB_lambda(n)", "cum_max"
    );
    for e in &entries {
        let sym = e
            .symbol
            .as_deref()
            .map(|s| format!(" [{s}]"))
            .unwrap_or_default();
        let bb = e.bb_rank.format_short();
        let cum = e.cumulative_rank.format_short();
        println!(
            "{:>4} {:>12} {:>18} {:>18}  {}{}",
            e.bits, e.closed, bb, cum, e.witness_blc, sym
        );
    }
    println!("elapsed={}ms", elapsed_ms);
    Ok(())
}

fn cmd_ait_omega(args: &[String]) -> Result<(), String> {
    let mut max_bits = 32usize;
    let mut as_json = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--max-bits" => {
                i += 1;
                max_bits =
                    parse_usize(args.get(i).ok_or("--max-bits requires usize")?, "max-bits")?;
            }
            "--json" => as_json = true,
            other => return Err(format!("unknown ait omega flag: {other}")),
        }
        i += 1;
    }
    if !(4..=MAX_BLC_BITS).contains(&max_bits) {
        return Err(format!("--max-bits must be in 4..={MAX_BLC_BITS}"));
    }

    let t0 = Instant::now();
    let cert = certify_omega(max_bits, CensusConfig::default());
    let elapsed_ms = t0.elapsed().as_millis();

    if as_json {
        let mut j = JsonBuf::new();
        write_ait_omega_json(&cert, &mut j);
        println!("{}", j.into_string());
        return Ok(());
    }

    println!("Chaitin's Omega (BLC, exact Q0.128 fixed-point, max_bits={max_bits})");
    println!(
        "  K_closed_lo      = {} ({})",
        format_q128_decimal(cert.k_closed_lo, 20),
        format_q128_binary(cert.k_closed_lo, 24)
    );
    println!(
        "  K_closed_hi      = {} ({})",
        limb_ait::omega::format_q128_decimal_upper(cert.k_closed_hi, 20),
        limb_ait::omega::format_q128_binary_upper(cert.k_closed_hi, 24)
    );
    println!(
        "  census_normal    = {}",
        format_q128_decimal(cert.census_normal_q128, 20)
    );
    println!(
        "  census_divergent = {} (open={})",
        format_q128_decimal(cert.census_divergent_q128, 20),
        cert.census_open
    );
    println!(
        "  structural_tail  = {}",
        format_q128_decimal(cert.structural_tail_lo_q128, 20)
    );
    println!(
        "  omega_lower      = {} ({})",
        cert.lower_decimal(20),
        cert.lower_binary(24)
    );
    println!(
        "  omega_upper      = {} ({})",
        cert.upper_decimal(20),
        cert.upper_binary(24)
    );
    println!(
        "  certified_prefix = {} ({} leading binary digits)",
        cert.certified_binary, cert.certified_digits
    );
    println!("  elapsed          = {}ms", elapsed_ms);
    Ok(())
}

fn cmd_ait_solomonoff(args: &[String]) -> Result<(), String> {
    let max_bits = parse_usize(
        args.first().ok_or("ait solomonoff requires <max_bits>")?,
        "max_bits",
    )?;
    use limb_ait::solomonoff::MAX_SOLOMONOFF_BITS;
    if !(4..=MAX_SOLOMONOFF_BITS).contains(&max_bits) {
        return Err(format!(
            "max_bits must be in 4..={MAX_SOLOMONOFF_BITS} for solomonoff"
        ));
    }

    let mut top_k = 20usize;
    let mut as_json = false;
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--top" => {
                i += 1;
                top_k = parse_usize(args.get(i).ok_or("--top requires usize")?, "top")?;
            }
            "--json" => as_json = true,
            other => return Err(format!("unknown ait solomonoff flag: {other}")),
        }
        i += 1;
    }

    let t0 = Instant::now();
    let report = solomonoff_distribution(max_bits, top_k, CensusConfig::default());
    let elapsed_ms = t0.elapsed().as_millis();

    if as_json {
        let mut j = JsonBuf::new();
        write_ait_solomonoff_json(&report, &mut j);
        println!("{}", j.into_string());
        return Ok(());
    }

    println!(
        "Solomonoff distribution (4..={max_bits} bits): programs={} normal={} distinct={} compressed={} total_mass={} elapsed={}ms",
        report.total_programs,
        report.total_normal,
        report.total_distinct,
        report.compressed_count,
        format_q128_decimal(report.total_mass_q128, 15),
        elapsed_ms
    );
    println!(
        "{:>4} {:>5} {:>4} {:>4} {:>10} {:>18} {:>18}  nf_blc (min_prog)",
        "rank", "|nf|", "K", "Kt", "count", "m(x)", "S_lo(x)"
    );
    for (idx, e) in report.entries.iter().enumerate() {
        println!(
            "{:>4} {:>5} {:>4} {:>4} {:>10} {:>18} {:>18}  {} ({})",
            idx + 1,
            e.nf_bits,
            e.k_bits,
            e.min_levin_kt,
            e.count,
            format_q128_decimal(e.prior_q128, 15),
            format_q128_decimal(e.speed_prior_lo_q128, 15),
            e.nf_blc,
            e.min_program_blc
        );
    }
    Ok(())
}
