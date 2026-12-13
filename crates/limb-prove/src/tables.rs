//! Curated safe marking rule tables (`Trap.Safe`) for non-termination certificates.
//!
//! Each line of `curated_tables.txt` specifies extra `(fun_mark, arg_mark, out_mark)` triples
//! (`-1` = none) added on top of the universal safe base rows `(1, 0, 1)`, `(0, -1, 0)`,
//! and `(0, 1, 1..=max)`.

use std::sync::OnceLock;

/// A single marking rule `(fun_mark, arg_mark, out_mark)`.
pub type RuleRow = (u32, Option<u32>, u32);

/// Expanded, verified safe marking table indexed by function mark and result mark.
#[derive(Clone, Debug)]
pub struct Table {
    pub rows: Vec<RuleRow>,
    pub max_mark: u32,
    pub by_fun: Vec<Vec<(Option<u32>, u32)>>,
    pub by_res: Vec<Vec<(u32, Option<u32>)>>,
}

/// Raw curated table specification embedded at compile time (134 safe tables).
pub const CURATED_TABLES: &str = include_str!("curated_tables.txt");

/// Verify the exact `Trap.Safe` soundness guard:
/// 1. `(1, Some(0), 1)` is present.
/// 2. Every rule `(0, a, b)` satisfies `b == 0 || a == Some(1)`.
pub fn is_safe(rows: &[RuleRow]) -> bool {
    rows.contains(&(1, Some(0), 1))
        && rows
            .iter()
            .all(|&(f, a, b)| f != 0 || b == 0 || a == Some(1))
}

/// Expand extra `(f, a, b)` triples (`a < 0` means `None`) into a full verified `Table`.
pub fn expand_table(extra: &[(u32, i32, u32)]) -> Option<Table> {
    let mut max_mark = 1u32;
    for &(f, a, b) in extra {
        if f == 0 || a < -1 {
            return None;
        }
        max_mark = max_mark.max(f).max(b);
        if a >= 0 {
            max_mark = max_mark.max(a as u32);
        }
    }
    let mut rows = Vec::with_capacity(2 + max_mark as usize + extra.len());
    rows.push((1, Some(0), 1));
    rows.push((0, None, 0));
    for b in 1..=max_mark {
        rows.push((0, Some(1), b));
    }
    for &(f, a, b) in extra {
        let arg = (a >= 0).then_some(a as u32);
        rows.push((f, arg, b));
    }
    if !is_safe(&rows) {
        return None;
    }
    let n = max_mark as usize + 1;
    let mut by_fun = vec![Vec::new(); n];
    let mut by_res = vec![Vec::new(); n];
    for &(f, a, b) in &rows {
        by_fun[f as usize].push((a, b));
        by_res[b as usize].push((f, a));
    }
    Some(Table {
        rows,
        max_mark,
        by_fun,
        by_res,
    })
}

fn parse_line(line: &str) -> Option<Vec<(u32, i32, u32)>> {
    let tokens: Vec<&str> = line.split_whitespace().collect();
    if !tokens.len().is_multiple_of(3) {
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

/// Format a table as a Lean `T f a b ...` certificate line.
pub fn format_lean_table(table: &Table) -> String {
    let mut out = String::from("T");
    for &(f, a, b) in &table.rows {
        out.push(' ');
        out.push_str(&f.to_string());
        out.push(' ');
        match a {
            None => out.push_str("-1"),
            Some(v) => out.push_str(&v.to_string()),
        }
        out.push(' ');
        out.push_str(&b.to_string());
    }
    out
}

/// Cached expanded catalog of all 134 curated safe marking tables.
pub fn catalog() -> &'static [Table] {
    static TABLES: OnceLock<Vec<Table>> = OnceLock::new();
    TABLES.get_or_init(|| {
        CURATED_TABLES
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|line| {
                let extra = parse_line(line).expect("valid curated table row");
                expand_table(&extra).expect("curated table must be safe")
            })
            .collect()
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn all_curated_tables_are_safe() {
        let tables = catalog();
        assert_eq!(tables.len(), 134);
        for t in tables {
            assert!(is_safe(&t.rows));
        }
        assert!(!is_safe(&[(0, Some(0), 1), (1, Some(0), 1)]));
        assert!(!is_safe(&[(0, None, 0)]));
    }
}
