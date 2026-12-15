//! `BlcVerify.lean` divergence certificate types, direct `&[Node]` prover helper,
//! and unified deduplicated `T`-table pool formatting.

use limb_codec::{blc, Node};
use limb_prove::extended_tables::extended_tables;
use limb_prove::fast::{Plan, Scratch};
use limb_prove::tables::{self, format_lean_table, Table};
use limb_prove::trap::ProofKind;
use limb_prove::unitaries::{UnitaryCert, UnitaryKind};
use std::collections::BTreeMap;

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

/// Format all certificates (`BlcCert`, synthesized safe tables, and extra cert lines)
/// with a single unified deduplicated `T` table pool (`0..M`).
pub(crate) fn format_blc_pool(
    certs: &[BlcCert],
    synth_certs: &[(String, Vec<String>, Table)],
    extra_certs: &[String],
) -> String {
    let curated = tables::catalog();
    let ext = extended_tables();
    let mut pool_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut pool_lines: Vec<String> = Vec::new();
    let mut intern_table = |tbl: &Table| -> usize {
        let line = format_lean_table(tbl);
        if let Some(&idx) = pool_map.get(&line) {
            idx
        } else {
            let idx = pool_lines.len();
            pool_map.insert(line.clone(), idx);
            pool_lines.push(line);
            idx
        }
    };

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
                let tbl = if orig < curated.len() {
                    &curated[orig]
                } else {
                    &ext[orig - curated.len()]
                };
                let idx = intern_table(tbl);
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

    let mut out = String::new();
    for line in &pool_lines {
        out.push_str(line);
        out.push('\n');
    }
    for e in &b_entries {
        out.push_str("B ");
        out.push_str(e.blc);
        out.push(' ');
        out.push_str(&e.rounds.to_string());
        out.push(' ');
        if let Some(idx) = e.tbl_idx {
            out.push_str(&idx.to_string());
        } else {
            out.push('-');
            out.push_str(&e.period.to_string());
        }
        for p in e.paths {
            out.push(' ');
            out.push_str(p);
        }
        out.push('\n');
    }
    if !extra_certs.is_empty() {
        let mut extra = extra_certs.to_vec();
        extra.sort();
        extra.dedup();
        for line in extra {
            out.push_str(&line);
            out.push('\n');
        }
    }
    out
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
