//! `limb ait extract-certs <all.certs> --filter <blc.txt> --out <subset.certs>`
//!
//! Streams a `BlcVerify.lean` certificate file, filters all lines matching the target BLC
//! bitstrings across every BLC certificate tag (`B`, `BN`, `BH`, `BR`, `BP`, `BA`, `BS`, `BU`,
//! `BNR`, `BI`, `BInd`, `BC`, `BIx`, `BT2`, `BW`, `BT`, `BE`, `BLI`, `BCTL`, `BRy`), and emits
//! a minimal self-contained subset file retaining ONLY referenced `T` table definitions
//! renumbered contiguously `0..K-1`.

use std::collections::{HashMap, HashSet};
use std::fs::{self, File};
use std::io::{BufRead, BufReader, BufWriter, Write};

/// Summary statistics returned by [`extract_certs_stream`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ExtractStats {
    pub filter_count: usize,
    pub matched_certs: usize,
    pub tables_in: usize,
    pub tables_out: usize,
}

fn is_blc_bits(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b == b'0' || b == b'1')
}

/// Parse target BLC bitstrings from a filter file (tolerating comments, blank lines,
/// CSV header row, and extra columns).
pub fn parse_filter_blc<R: BufRead>(reader: R) -> Result<HashSet<String>, String> {
    let mut set = HashSet::new();
    let mut saw_nonempty = false;
    for (idx, line_res) in reader.lines().enumerate() {
        let line = line_res.map_err(|e| format!("filter read error at line {}: {e}", idx + 1))?;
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
                saw_nonempty = true;
                continue;
            }
            return Err(format!(
                "invalid BLC bitstring in filter at line {}: '{first}'",
                idx + 1
            ));
        }
        saw_nonempty = true;
        set.insert(first.to_owned());
    }
    Ok(set)
}

/// Extract the subject BLC bitstring from any recognized `BlcVerify.lean` certificate line.
pub fn extract_cert_blc<'a>(tokens: &[&'a str]) -> Option<&'a str> {
    let tag = *tokens.first()?;
    match tag {
        "B" | "BN" | "BH" | "BR" | "BP" | "BA" | "BU" | "BNR" | "BI" | "BW" | "BCTL" => {
            tokens.get(1).copied().filter(|s| is_blc_bits(s))
        }
        "BS" | "BInd" | "BC" | "BIx" | "BT2" | "BT" | "BLI" | "BRy" => {
            tokens.get(2).copied().filter(|s| is_blc_bits(s))
        }
        "BE" => tokens
            .get(1)
            .copied()
            .filter(|s| is_blc_bits(s))
            .or_else(|| tokens.get(2).copied().filter(|s| is_blc_bits(s))),
        _ => None,
    }
}

/// Locate the token index of a `T`-table reference inside `B <bits> <rounds> <idx>`
/// (including when wrapped inside one or more `BW <bits> <pre> <req> ...` prefixes).
fn find_table_ref_token(tokens: &[&str]) -> Option<(usize, usize)> {
    let mut offset = 0usize;
    while offset < tokens.len() {
        match tokens[offset] {
            "B" => {
                let spec_pos = offset + 3;
                let spec = *tokens.get(spec_pos)?;
                if spec.starts_with('-') {
                    return None;
                }
                let idx = spec.parse::<usize>().ok()?;
                return Some((spec_pos, idx));
            }
            "BW" => {
                offset += 4;
            }
            _ => return None,
        }
    }
    None
}

/// Stream `certs_in`, filter lines whose BLC bitstring is in `filter`, remap any referenced
/// `T` table indices contiguously to `0..K-1`, and write the minimal subset to `out`.
pub fn extract_certs_stream<R: BufRead, W: Write>(
    certs_in: R,
    filter: &HashSet<String>,
    out: &mut W,
) -> Result<ExtractStats, String> {
    let mut all_tables: Vec<String> = Vec::new();
    let mut table_remap: HashMap<usize, usize> = HashMap::new();
    let mut kept_tables: Vec<String> = Vec::new();
    let mut kept_certs: Vec<String> = Vec::new();
    let mut seen_blc: HashSet<String> = HashSet::new();

    for (line_no, line_res) in certs_in.lines().enumerate() {
        let line =
            line_res.map_err(|e| format!("cert stream read error at line {}: {e}", line_no + 1))?;
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with("T ") {
            all_tables.push(trimmed.to_owned());
            continue;
        }
        let tokens: Vec<&str> = trimmed.split_whitespace().collect();
        let Some(blc) = extract_cert_blc(&tokens) else {
            continue;
        };
        if !filter.contains(blc) || !seen_blc.insert(blc.to_owned()) {
            continue;
        }
        if let Some((spec_pos, old_idx)) = find_table_ref_token(&tokens) {
            if old_idx >= all_tables.len() {
                return Err(format!(
                    "line {} references out-of-range table index {old_idx} (only {} tables loaded)",
                    line_no + 1,
                    all_tables.len()
                ));
            }
            let new_idx = match table_remap.get(&old_idx) {
                Some(&mapped) => mapped,
                None => {
                    let mapped = kept_tables.len();
                    table_remap.insert(old_idx, mapped);
                    kept_tables.push(all_tables[old_idx].clone());
                    mapped
                }
            };
            let new_idx_str = new_idx.to_string();
            let mut rebuilt = String::with_capacity(trimmed.len());
            for (pos, tok) in tokens.iter().enumerate() {
                if pos > 0 {
                    rebuilt.push(' ');
                }
                if pos == spec_pos {
                    rebuilt.push_str(&new_idx_str);
                } else {
                    rebuilt.push_str(tok);
                }
            }
            kept_certs.push(rebuilt);
        } else {
            kept_certs.push(trimmed.to_owned());
        }
    }

    for tbl in &kept_tables {
        out.write_all(tbl.as_bytes())
            .and_then(|()| out.write_all(b"\n"))
            .map_err(|e| format!("failed to write table line: {e}"))?;
    }
    for cert in &kept_certs {
        out.write_all(cert.as_bytes())
            .and_then(|()| out.write_all(b"\n"))
            .map_err(|e| format!("failed to write cert line: {e}"))?;
    }
    out.flush()
        .map_err(|e| format!("failed to flush subset certs: {e}"))?;

    Ok(ExtractStats {
        filter_count: filter.len(),
        matched_certs: kept_certs.len(),
        tables_in: all_tables.len(),
        tables_out: kept_tables.len(),
    })
}

/// Execute `limb ait extract-certs <all.certs> --filter <blc.txt> --out <subset.certs> [--json]`.
pub fn run_extract_certs(args: &[String]) -> Result<(), String> {
    let mut certs_path: Option<String> = None;
    let mut filter_path: Option<String> = None;
    let mut out_path: Option<String> = None;
    let mut as_json = false;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--filter" => {
                i += 1;
                filter_path = Some(args.get(i).ok_or("--filter requires <blc.txt>")?.clone());
            }
            "--out" => {
                i += 1;
                out_path = Some(args.get(i).ok_or("--out requires <subset.certs>")?.clone());
            }
            "--json" => as_json = true,
            other if !other.starts_with('-') && certs_path.is_none() => {
                certs_path = Some(other.to_owned());
            }
            other => return Err(format!("unknown extract-certs flag: {other}")),
        }
        i += 1;
    }

    let in_certs = certs_path.ok_or("extract-certs requires <all.certs>")?;
    let in_filter = filter_path.ok_or("extract-certs requires --filter <blc.txt>")?;
    let out_file = out_path.ok_or("extract-certs requires --out <subset.certs>")?;

    let filter_f =
        File::open(&in_filter).map_err(|e| format!("failed to open filter '{in_filter}': {e}"))?;
    let filter = parse_filter_blc(BufReader::new(filter_f))?;

    let certs_f =
        File::open(&in_certs).map_err(|e| format!("failed to open certs '{in_certs}': {e}"))?;
    if let Some(parent) = std::path::Path::new(&out_file).parent() {
        if !parent.as_os_str().is_empty() {
            let _ = fs::create_dir_all(parent);
        }
    }
    let out_f =
        File::create(&out_file).map_err(|e| format!("failed to create '{out_file}': {e}"))?;
    let mut writer = BufWriter::new(out_f);
    let stats = extract_certs_stream(BufReader::new(certs_f), &filter, &mut writer)?;

    if as_json {
        println!(
            "{{\"filter\":{},\"matched\":{},\"tables_in\":{},\"tables_out\":{}}}",
            stats.filter_count, stats.matched_certs, stats.tables_in, stats.tables_out
        );
    } else {
        println!(
            "extracted {}/{} certs ({} -> {} tables) to {out_file}",
            stats.matched_certs, stats.filter_count, stats.tables_in, stats.tables_out
        );
    }
    Ok(())
}
