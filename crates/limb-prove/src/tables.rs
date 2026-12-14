//! Curated safe marking rule tables (`Trap.Safe`) for non-termination certificates.
//!
//! Each line of `curated_tables.txt` specifies extra `(fun_mark, arg_mark, out_mark)` triples
//! (`-1` = none) added on top of the universal safe base rows `(1, 0, 1)`, `(0, -1, 0)`,
//! and `(0, 1, 1..=max)`.
//!
//! Contains all 461 verified `Trap.Safe` tables (preserving indices `0..134` identically),
//! plus a 1B-census frequency-ranked permutation [`DEFAULT_TABLE_ORDER`] for fast Tier 1 search.

use std::sync::OnceLock;

/// A single marking rule `(fun_mark, arg_mark, out_mark)`.
pub type RuleRow = (u32, Option<u32>, u32);

/// Expanded, verified safe marking table indexed by function mark and result mark.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Table {
    pub rows: Vec<RuleRow>,
    pub max_mark: u32,
    pub by_fun: Vec<Vec<(Option<u32>, u32)>>,
    pub by_res: Vec<Vec<(u32, Option<u32>)>>,
}

/// Raw curated table specification embedded at compile time (461 safe tables).
pub const CURATED_TABLES: &str = include_str!("curated_tables.txt");

/// Frequency-ranked table order derived from 5.82M verified 1B-census hits.
/// Table indices remain stable (`0..461`); only search priority changes.
pub const DEFAULT_TABLE_ORDER: &[usize] = &[
    2, 9, 49, 1, 4, 46, 288, 16, 13, 8, 60, 223, 76, 51, 43, 0, 11, 19, 139, 59, 36, 137, 28, 56,
    250, 3, 438, 24, 269, 124, 334, 33, 77, 15, 21, 277, 69, 149, 32, 62, 105, 7, 30, 93, 345, 99,
    301, 48, 6, 10, 120, 41, 180, 104, 141, 98, 230, 129, 374, 182, 5, 169, 443, 71, 235, 392, 44,
    35, 322, 198, 94, 205, 448, 155, 221, 300, 45, 252, 97, 73, 320, 86, 128, 178, 319, 233, 441,
    63, 171, 344, 196, 84, 52, 31, 167, 107, 134, 20, 12, 14, 192, 58, 117, 64, 343, 456, 164, 234,
    287, 159, 356, 331, 114, 54, 142, 75, 177, 303, 399, 340, 89, 37, 213, 161, 409, 173, 85, 183,
    138, 87, 122, 135, 148, 393, 248, 358, 112, 219, 125, 247, 222, 81, 284, 297, 126, 115, 79,
    267, 324, 197, 266, 113, 231, 146, 201, 298, 400, 367, 368, 455, 80, 281, 326, 453, 154, 429,
    436, 78, 116, 158, 195, 119, 426, 427, 211, 306, 199, 241, 272, 209, 258, 163, 271, 452, 305,
    181, 377, 239, 110, 353, 406, 292, 194, 152, 332, 101, 38, 396, 102, 273, 339, 133, 174, 243,
    61, 140, 145, 255, 371, 335, 162, 404, 415, 383, 202, 212, 185, 361, 431, 156, 203, 215, 430,
    311, 435, 118, 323, 437, 283, 407, 364, 395, 123, 168, 459, 347, 372, 328, 333, 244, 228, 373,
    208, 232, 103, 96, 175, 55, 176, 136, 132, 309, 346, 379, 375, 257, 131, 83, 265, 165, 22, 342,
    170, 224, 446, 312, 458, 378, 388, 206, 410, 227, 369, 422, 403, 229, 405, 236, 34, 365, 418,
    259, 290, 348, 204, 256, 417, 47, 200, 109, 384, 216, 285, 318, 423, 66, 450, 276, 313, 291,
    254, 172, 188, 207, 246, 220, 166, 226, 214, 289, 293, 381, 160, 325, 363, 275, 286, 274, 411,
    402, 91, 385, 151, 295, 57, 428, 401, 315, 357, 153, 189, 217, 382, 249, 261, 278, 370, 330,
    442, 127, 106, 280, 454, 362, 451, 130, 157, 245, 433, 350, 449, 251, 111, 397, 354, 376, 394,
    242, 17, 263, 317, 100, 338, 72, 50, 18, 279, 314, 390, 268, 440, 299, 424, 398, 210, 253, 387,
    218, 260, 389, 421, 416, 143, 264, 359, 420, 70, 304, 419, 432, 413, 434, 336, 187, 329, 360,
    412, 445, 23, 184, 425, 460, 25, 92, 391, 380, 270, 27, 150, 341, 386, 447, 74, 42, 302, 40,
    310, 108, 225, 349, 294, 26, 457, 179, 238, 65, 90, 307, 352, 355, 95, 121, 144, 147, 240, 237,
    67, 308, 316, 282, 190, 327, 366, 193, 262, 439, 29, 39, 53, 68, 82, 88, 186, 191, 296, 321,
    337, 351, 408, 414, 444,
];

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

/// Cached expanded catalog of all 461 curated safe marking tables.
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
        assert_eq!(tables.len(), 461);
        for t in tables {
            assert!(is_safe(&t.rows));
        }
        assert!(!is_safe(&[(0, Some(0), 1), (1, Some(0), 1)]));
        assert!(!is_safe(&[(0, None, 0)]));
    }

    #[test]
    fn default_table_order_is_complete_permutation() {
        assert_eq!(DEFAULT_TABLE_ORDER.len(), 461);
        let mut seen = vec![false; 461];
        for &idx in DEFAULT_TABLE_ORDER {
            assert!(idx < 461, "out-of-range table index {idx}");
            assert!(!seen[idx], "duplicate table index {idx}");
            seen[idx] = true;
        }
        assert!(seen.into_iter().all(|v| v));
    }
}
