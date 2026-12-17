//! `limb ait` — Native Binary Lambda Calculus (BLC) exhaustive census, Busy Beaver `BBλ`,
//! certified Chaitin's Omega `Ω_λ`, and Solomonoff / Kolmogorov / Levin AIT subcommands.

use crate::cmd_rpc::{
    write_ait_bb_json, write_ait_census_json, write_ait_omega_json, write_ait_solomonoff_json,
};
use crate::json::{parse as parse_json, JsonBuf, JsonValue};
use limb_ait::certs::write_blc_pool;
use limb_ait::{
    bb_range, census_range, certify_omega, certify_omega_from_census, count_table_u128,
    format_q128_binary, format_q128_decimal, solomonoff_distribution, CensusConfig, CensusReport,
    CensusRow, SizeRank, MAX_BLC_BITS,
};
use num_bigint::BigUint;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::time::Instant;

fn ait_usage() -> &'static str {
    "USAGE:\n  \
       limb ait census <min_bits> <max_bits> [--certs <file>] [--open-out <file>] [--steps N] [--nodes N] [--json]\n  \
       limb ait extract-certs <all.certs> --filter <blc.txt> --out <subset.certs> [--json]\n  \
       limb ait bb <min_bits> <max_bits> [--json]\n  \
       limb ait omega [--max-bits N] [--census-json <file>] [--json]\n  \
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

fn parse_census_report_json(
    text: &str,
    max_bits_override: Option<usize>,
) -> Result<CensusReport, String> {
    let text = text.strip_prefix('\u{feff}').unwrap_or(text);
    let root = parse_json(text).map_err(|e| format!("invalid census JSON: {e}"))?;
    let Some(JsonValue::Arr(items)) = root.get("rows") else {
        return Err("census JSON missing array field 'rows'".to_owned());
    };
    if items.is_empty() {
        return Err("census JSON 'rows' array is empty".to_owned());
    }
    let mut rows = Vec::with_capacity(items.len());
    for (idx, item) in items.iter().enumerate() {
        let req_u64 = |key: &str| -> Result<u64, String> {
            item.get(key)
                .ok_or_else(|| format!("census JSON row {idx} missing '{key}'"))?
                .as_u64()
                .map_err(|e| format!("census JSON row {idx}.{key}: {e}"))
        };
        let bits = item
            .get("bits")
            .ok_or_else(|| format!("census JSON row {idx} missing 'bits'"))?
            .as_usize()
            .map_err(|e| format!("census JSON row {idx}.bits: {e}"))?;
        let closed = req_u64("closed")?;
        let normal = req_u64("normal")?;
        let divergent = req_u64("divergent")?;
        let open = req_u64("open")?;
        let sum = normal
            .checked_add(divergent)
            .and_then(|s| s.checked_add(open))
            .ok_or_else(|| format!("census JSON row bits={bits}: count overflow"))?;
        if sum != closed {
            return Err(format!(
                "census JSON row bits={bits}: normal({normal}) + divergent({divergent}) + open({open}) != closed({closed})"
            ));
        }
        rows.push(CensusRow {
            bits,
            closed,
            normal,
            normal_bypass: 0,
            normal_phase_b: 0,
            divergent,
            divergent_table: 0,
            divergent_periodic: 0,
            divergent_route: 0,
            open,
            beta_steps: 0,
            max_nf_bits: BigUint::ZERO,
            max_nf_bits_lb: 0,
            max_nf_rank: SizeRank::Exact(BigUint::ZERO),
            max_nf_witness: String::new(),
            max_nf_symbol: None,
        });
    }
    rows.sort_by_key(|r| r.bits);
    if rows[0].bits != 4 {
        return Err(format!(
            "census JSON rows must start at bits=4, got bits={}",
            rows[0].bits
        ));
    }
    for w in rows.windows(2) {
        if w[1].bits != w[0].bits + 1 {
            return Err(format!(
                "census JSON rows must be contiguous from 4, gap between {} and {}",
                w[0].bits, w[1].bits
            ));
        }
    }
    let available_max = rows.last().map_or(0, |r| r.bits);
    let target_max = match max_bits_override {
        Some(mb) => {
            if !(4..=MAX_BLC_BITS).contains(&mb) {
                return Err(format!("--max-bits must be in 4..={MAX_BLC_BITS}"));
            }
            if mb > available_max {
                return Err(format!(
                    "--max-bits {mb} exceeds census JSON max bits {available_max}"
                ));
            }
            rows.retain(|r| r.bits <= mb);
            mb
        }
        None => {
            if !(4..=MAX_BLC_BITS).contains(&available_max) {
                return Err(format!(
                    "census JSON max bits {available_max} must be in 4..={MAX_BLC_BITS}"
                ));
            }
            available_max
        }
    };
    let expected = count_table_u128(target_max);
    for r in &rows {
        let exp = expected[r.bits][0];
        if u128::from(r.closed) != exp {
            return Err(format!(
                "census JSON row bits={}: closed={} != A114852({})={exp}",
                r.bits, r.closed, r.bits
            ));
        }
    }
    Ok(CensusReport {
        rows,
        ..CensusReport::default()
    })
}

fn cmd_ait_omega(args: &[String]) -> Result<(), String> {
    let mut max_bits: Option<usize> = None;
    let mut census_json_path: Option<&str> = None;
    let mut as_json = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--max-bits" => {
                i += 1;
                max_bits = Some(parse_usize(
                    args.get(i).ok_or("--max-bits requires usize")?,
                    "max-bits",
                )?);
            }
            "--census-json" => {
                i += 1;
                census_json_path = Some(args.get(i).ok_or("--census-json requires a file path")?);
            }
            "--json" => as_json = true,
            other => return Err(format!("unknown ait omega flag: {other}")),
        }
        i += 1;
    }

    let t0 = Instant::now();
    let (resolved_max_bits, cert) = if let Some(path) = census_json_path {
        let text = fs::read_to_string(path)
            .map_err(|e| format!("failed to read census JSON '{path}': {e}"))?;
        let report = parse_census_report_json(&text, max_bits)?;
        let mb = report.rows.last().map_or(0, |r| r.bits);
        (mb, certify_omega_from_census(&report))
    } else {
        let mb = max_bits.unwrap_or(32);
        if !(4..=MAX_BLC_BITS).contains(&mb) {
            return Err(format!("--max-bits must be in 4..={MAX_BLC_BITS}"));
        }
        (mb, certify_omega(mb, CensusConfig::default()))
    };
    let elapsed_ms = t0.elapsed().as_millis();

    if as_json {
        let mut j = JsonBuf::new();
        write_ait_omega_json(&cert, &mut j);
        println!("{}", j.into_string());
        return Ok(());
    }

    println!("Chaitin's Omega (BLC, exact Q0.128 fixed-point, max_bits={resolved_max_bits})");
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn omega_from_census_json_matches_live_certify_omega() {
        let report = census_range(4, 12, CensusConfig::default());
        let mut j = JsonBuf::new();
        write_ait_census_json(4, 12, &report, false, None, &mut j);
        let json_str = j.into_string();

        let parsed_full = parse_census_report_json(&json_str, None).expect("parse full 4..=12");
        let omega_json = certify_omega_from_census(&parsed_full);
        let omega_live = certify_omega(12, CensusConfig::default());
        assert_eq!(omega_json.max_bits, omega_live.max_bits);
        assert_eq!(omega_json.lower_q128, omega_live.lower_q128);
        assert_eq!(omega_json.upper_q128, omega_live.upper_q128);
        assert_eq!(omega_json.census_normal_q128, omega_live.census_normal_q128);
        assert_eq!(
            omega_json.census_divergent_q128,
            omega_live.census_divergent_q128
        );
        assert_eq!(omega_json.census_open, omega_live.census_open);
        assert_eq!(omega_json.certified_binary, omega_live.certified_binary);
        assert_eq!(omega_json.certified_digits, omega_live.certified_digits);

        let parsed_10 = parse_census_report_json(&json_str, Some(10)).expect("parse truncated 10");
        let omega_10_json = certify_omega_from_census(&parsed_10);
        let omega_10_live = certify_omega(10, CensusConfig::default());
        assert_eq!(omega_10_json.lower_q128, omega_10_live.lower_q128);
        assert_eq!(omega_10_json.upper_q128, omega_10_live.upper_q128);

        // UTF-8 BOM tolerance (common on Windows PowerShell `Set-Content -Encoding UTF8`).
        let bom_json = format!("\u{feff}{json_str}");
        let parsed_bom = parse_census_report_json(&bom_json, Some(12)).expect("parse BOM JSON");
        assert_eq!(
            certify_omega_from_census(&parsed_bom).lower_q128,
            omega_live.lower_q128
        );
    }

    #[test]
    fn omega_census_json_rejects_malformed_inputs() {
        let bad_sum = r#"{"rows":[{"bits":4,"closed":1,"normal":1,"divergent":1,"open":0}]}"#;
        assert!(parse_census_report_json(bad_sum, None).is_err());

        let bad_a114852 = r#"{"rows":[{"bits":4,"closed":2,"normal":2,"divergent":0,"open":0}]}"#;
        assert!(parse_census_report_json(bad_a114852, None).is_err());

        let gap = r#"{"rows":[{"bits":4,"closed":1,"normal":1,"divergent":0,"open":0},{"bits":6,"closed":0,"normal":0,"divergent":0,"open":0}]}"#;
        assert!(parse_census_report_json(gap, None).is_err());
    }
}
