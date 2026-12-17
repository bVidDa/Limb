//! `BlcVerify.lean` divergence certificate types, direct `&[Node]` prover helper,
//! and unified deduplicated `T`-table pool formatting.

use limb_codec::{blc, Node};
use limb_prove::extended_tables::extended_tables;
use limb_prove::fast::{Plan, Scratch};
use limb_prove::tables::{self, format_lean_table, Table};
use limb_prove::trap::ProofKind;
use limb_prove::unitaries::{UnitaryCert, UnitaryKind};
use std::collections::BTreeMap;
use std::io::{self, Write};

const ORIG_TABLE_CACHE_LEN: usize = 2461;

/// Divergence certificate directly verifiable by `lean/BlcVerify.lean`:
/// `B <bitstring> <k> <idx|-p> [r<path> ...]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlcCert {
    pub blc: String,
    pub rounds: usize,
    pub kind: ProofKind,
    pub paths: Vec<String>,
}

/// Format a slice of [`BlcCert`]s with their referenced `T` table lines for `lean/BlcVerify.lean`.
/// Supports both curated (`0..461`) and extended (`461..`) table indices seamlessly.
pub fn format_blc_certs(certs: &[BlcCert]) -> String {
    format_blc_pool(certs, &[], &[])
}

/// Stream all certificates (`BlcCert`, synthesized safe tables, and extra cert lines)
/// with a single unified deduplicated `T` table pool (`0..M`) directly into `out`.
pub fn write_blc_pool<W: Write>(
    out: &mut W,
    certs: &[BlcCert],
    synth_certs: &[(String, Vec<String>, Table)],
    extra_certs: &[String],
) -> io::Result<()> {
    let curated = tables::catalog();
    let ext = extended_tables();
    let mut orig_cache: [Option<usize>; ORIG_TABLE_CACHE_LEN] = [None; ORIG_TABLE_CACHE_LEN];
    let mut pool_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut pool_lines: Vec<String> = Vec::new();
    let mut intern_table_line = |line: String| -> usize {
        if let Some(&idx) = pool_map.get(&line) {
            idx
        } else {
            let idx = pool_lines.len();
            pool_map.insert(line.clone(), idx);
            pool_lines.push(line);
            idx
        }
    };
    let mut intern_table = |tbl: &Table| -> usize { intern_table_line(format_lean_table(tbl)) };

    struct BEntry<'a> {
        blc: &'a str,
        rounds: usize,
        tbl_idx: Option<usize>,
        period: usize,
        paths: &'a [String],
    }
    let mut b_entries: Vec<BEntry<'_>> = Vec::with_capacity(certs.len() + synth_certs.len());
    for c in certs {
        match c.kind {
            ProofKind::Table(orig) => {
                let idx = if let Some(cached) = orig_cache.get(orig).copied().flatten() {
                    cached
                } else {
                    let tbl = if orig < curated.len() {
                        &curated[orig]
                    } else {
                        &ext[orig - curated.len()]
                    };
                    let idx = intern_table(tbl);
                    if let Some(slot) = orig_cache.get_mut(orig) {
                        *slot = Some(idx);
                    }
                    idx
                };
                b_entries.push(BEntry {
                    blc: &c.blc,
                    rounds: c.rounds,
                    tbl_idx: Some(idx),
                    period: 0,
                    paths: &c.paths,
                });
            }
            ProofKind::Periodic(p) => {
                b_entries.push(BEntry {
                    blc: &c.blc,
                    rounds: c.rounds,
                    tbl_idx: None,
                    period: p,
                    paths: &c.paths,
                });
            }
        }
    }
    for (blc_str, paths, tbl) in synth_certs {
        let idx = intern_table(tbl);
        b_entries.push(BEntry {
            blc: blc_str,
            rounds: 0,
            tbl_idx: Some(idx),
            period: 0,
            paths,
        });
    }
    b_entries.sort_by(|a, b| a.blc.len().cmp(&b.blc.len()).then_with(|| a.blc.cmp(b.blc)));
    b_entries.dedup_by(|a, b| a.blc == b.blc);

    let mut normalized_extra: Vec<String> = Vec::with_capacity(extra_certs.len());
    for raw in extra_certs {
        if let Some((t_line, cert_line)) = raw.split_once('\n') {
            if t_line.starts_with("T ") {
                let idx = intern_table_line(t_line.to_owned());
                let mut toks: Vec<&str> = cert_line.split_whitespace().collect();
                let mut offset = 0usize;
                while offset < toks.len() && toks[offset] == "BW" {
                    offset += 4;
                }
                if toks.get(offset) == Some(&"B") && offset + 3 < toks.len() {
                    let idx_s = idx.to_string();
                    toks[offset + 3] = &idx_s;
                    normalized_extra.push(toks.join(" "));
                    continue;
                }
            }
        }
        normalized_extra.push(raw.clone());
    }
    normalized_extra.sort_unstable();
    normalized_extra.dedup();

    for line in &pool_lines {
        out.write_all(line.as_bytes())?;
        out.write_all(b"\n")?;
    }
    for e in &b_entries {
        if let Some(idx) = e.tbl_idx {
            write!(out, "B {} {} {}", e.blc, e.rounds, idx)?;
        } else {
            write!(out, "B {} {} -{}", e.blc, e.rounds, e.period)?;
        }
        for p in e.paths {
            out.write_all(b" ")?;
            out.write_all(p.as_bytes())?;
        }
        out.write_all(b"\n")?;
    }
    for line in &normalized_extra {
        out.write_all(line.as_bytes())?;
        out.write_all(b"\n")?;
    }
    Ok(())
}

/// Format all certificates (`BlcCert`, synthesized safe tables, and extra cert lines)
/// with a single unified deduplicated `T` table pool (`0..M`).
pub fn format_blc_pool(
    certs: &[BlcCert],
    synth_certs: &[(String, Vec<String>, Table)],
    extra_certs: &[String],
) -> String {
    let mut buf = Vec::new();
    write_blc_pool(&mut buf, certs, synth_certs, extra_certs)
        .expect("writing to Vec<u8> cannot fail");
    String::from_utf8(buf).expect("BLC certificate pool output is valid UTF-8")
}

pub(crate) fn format_unitary_blc(blc_str: &str, uc: &UnitaryCert) -> String {
    let pre = if uc.pre.is_empty() {
        "-".to_owned()
    } else {
        uc.pre.join(",")
    };
    match uc.kind {
        UnitaryKind::Unitary => format!("BU {blc_str} {pre} {} {}", uc.lams, uc.extra),
        UnitaryKind::NestedRate { p, a, b } => {
            format!("BNR {blc_str} {pre} {} {} {p} {a} {b}", uc.lams, uc.extra)
        }
    }
}

/// Prove divergence for a single closed preorder `Node` slice (supporting both `<= 43`-bit
/// and `>= 44`-bit terms) and optionally return a `BlcVerify.lean`-compatible [`BlcCert`].
pub fn prove_blc_divergence(
    tree: &[Node],
    dev_rounds: usize,
    table_width: usize,
) -> Option<BlcCert> {
    let plan = Plan::catalog_default(dev_rounds, table_width);
    let mut scratch = Scratch::default();
    let proof = scratch.find_nodes(tree, &plan, false)?;
    Some(BlcCert {
        blc: blc::format_blc(tree)?,
        rounds: proof.rounds,
        kind: proof.kind,
        paths: Vec::new(),
    })
}
