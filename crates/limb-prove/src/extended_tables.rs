//! Tier-3 extended safe marking table pack (`Trap.Safe`) beyond the curated 461 tables.
//!
//! Each line of `extended_tables.txt` specifies extra `(fun_mark, arg_mark, out_mark)` triples
//! (`-1` = none) expanded via [`tables::expand_table`] on top of the universal safe base rows.
//! Tables are deduplicated against `curated_tables.txt` (indices `0..461` remain immutable)
//! and ordered by empirical hit coverage on open 1B-census cases.

use crate::cert::DivergenceCert;
use crate::fast::{FastTable, Plan};
use crate::tables::{self, format_lean_table, Table};
use crate::trap::ProofKind;
use std::collections::BTreeMap;
use std::sync::OnceLock;

/// Raw Tier-3 extended table specification embedded at compile time (2,000 safe tables).
pub const EXTENDED_TABLES: &str = include_str!("extended_tables.txt");

fn parse_extra_line(line: &str) -> Option<Vec<(u32, i32, u32)>> {
    let tokens: Vec<&str> = line.split_whitespace().collect();
    if tokens.is_empty() || !tokens.len().is_multiple_of(3) {
        return None;
    }
    let mut out = Vec::with_capacity(tokens.len() / 3);
    for chunk in tokens.as_chunks::<3>().0 {
        let f = chunk[0].parse().ok()?;
        let a = chunk[1].parse().ok()?;
        let b = chunk[2].parse().ok()?;
        out.push((f, a, b));
    }
    Some(out)
}

/// Parse newline-delimited extra-row table specifications into verified `Trap.Safe` [`Table`]s.
pub fn parse_table_spec(spec: &str) -> Vec<Table> {
    spec.lines()
        .filter(|l| !l.trim().is_empty())
        .map(|line| {
            let extra = parse_extra_line(line).expect("valid extended table row");
            tables::expand_table(&extra).expect("extended table must satisfy Trap.Safe")
        })
        .collect()
}

/// Cached expanded catalog of all 2,000 Tier-3 extended safe marking tables.
pub fn extended_tables() -> &'static [Table] {
    static TABLES: OnceLock<Vec<Table>> = OnceLock::new();
    TABLES.get_or_init(|| parse_table_spec(EXTENDED_TABLES))
}

/// Cached [`FastTable`] array mirroring [`extended_tables`] in exact hit-ranked order.
pub fn extended_fast_catalog() -> &'static [FastTable] {
    static CATALOG: OnceLock<Vec<FastTable>> = OnceLock::new();
    CATALOG.get_or_init(|| {
        extended_tables()
            .iter()
            .map(FastTable::from_table)
            .collect()
    })
}

/// Build a [`Plan`] over [`extended_fast_catalog`] preserving its hit-ranked table order.
pub fn extended_plan(rounds: usize, width: usize) -> Plan<'static> {
    Plan::from_history(extended_fast_catalog(), "", rounds, width)
}

/// Format a slice of [`DivergenceCert`]s against an explicit `catalog` into a self-contained
/// `T`/`C` certificate stream verifiable directly by `lean/Verify.lean`.
///
/// Only tables actually referenced by `certs` are emitted as `T` headers, remapped to `0..k`.
/// Certificates are sorted by strictly ascending LID; duplicate LIDs or out-of-range table
/// indices return `None`.
pub fn format_lean_certs(certs: &[DivergenceCert], catalog: &[Table]) -> Option<String> {
    let mut table_map: BTreeMap<usize, usize> = BTreeMap::new();
    let mut table_order: Vec<usize> = Vec::new();
    for cert in certs {
        if let ProofKind::Table(orig) = cert.kind {
            if orig >= catalog.len() {
                return None;
            }
            if let std::collections::btree_map::Entry::Vacant(e) = table_map.entry(orig) {
                let local = table_order.len();
                e.insert(local);
                table_order.push(orig);
            }
        }
    }

    let mut ordered: Vec<&DivergenceCert> = certs.iter().collect();
    ordered.sort_by_key(|c| c.lid);
    if ordered.windows(2).any(|w| w[0].lid == w[1].lid) {
        return None;
    }

    let mut out = String::new();
    for orig in table_order {
        out.push_str(&format_lean_table(&catalog[orig]));
        out.push('\n');
    }
    for c in ordered {
        out.push_str("C ");
        out.push_str(&c.lid.to_string());
        out.push(' ');
        out.push_str(&c.rounds.to_string());
        out.push(' ');
        match c.kind {
            ProofKind::Table(orig) => out.push_str(&table_map[&orig].to_string()),
            ProofKind::Periodic(p) => {
                out.push('-');
                out.push_str(&p.to_string());
            }
        }
        for p in &c.paths {
            out.push(' ');
            out.push_str(p);
        }
        out.push('\n');
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashSet;

    #[test]
    fn extended_tables_are_2000_unique_safe_and_disjoint_from_curated() {
        let curated = tables::catalog();
        assert_eq!(curated.len(), 461);
        let curated_keys: HashSet<Vec<tables::RuleRow>> = curated
            .iter()
            .map(|t| {
                let mut rows = t.rows.clone();
                rows.sort_unstable();
                rows.dedup();
                rows
            })
            .collect();

        let ext = extended_tables();
        assert_eq!(ext.len(), 2000);
        assert_eq!(extended_fast_catalog().len(), 2000);

        let mut seen = HashSet::with_capacity(ext.len());
        for (i, t) in ext.iter().enumerate() {
            assert!(tables::is_safe(&t.rows), "extended table {i} unsafe");
            let mut key = t.rows.clone();
            key.sort_unstable();
            key.dedup();
            assert!(
                !curated_keys.contains(&key),
                "extended table {i} duplicates curated catalog"
            );
            assert!(seen.insert(key), "extended table {i} is duplicated");
        }
    }
}
