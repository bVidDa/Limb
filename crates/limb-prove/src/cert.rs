//! Lean 4.37.0 certificate emission for both normal forms (`N`) and divergence (`C`).
//!
//! Emits the exact wire format verified by `lean/Verify.lean`.

use crate::meet::Link;
use crate::routes::RouteCert;
use crate::tables::{self, format_lean_table};
use crate::trap::ProofKind;
use limb_codec::{edges, lid, Node, Rank, APP};
use std::collections::BTreeMap;

/// Verified normalization witness (`N <lid> <dest|-1> [r<path> ...]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalCert {
    pub lid: u64,
    pub target: Option<u64>,
    pub paths: Vec<String>,
}

/// Verified non-termination witness (`C <lid> <rounds> <table_idx|-period> [r<path> ...]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DivergenceCert {
    pub lid: u64,
    pub rounds: usize,
    pub kind: ProofKind,
    pub paths: Vec<String>,
}

/// Convert a compressed preorder `Node` index `pos` into a Lean unitary path `r<0/1...>`,
/// where `'0'` enters each unary λ or application function child and `'1'` enters the argument.
pub fn unitary_path(tree: &[Node], pos: usize) -> Option<String> {
    let mut path = String::from("r");
    let mut i = 0;
    while i < pos {
        let n = *tree.get(i)?;
        if n.v != APP || n.right <= i {
            return None;
        }
        for _ in 0..n.k {
            path.push('0');
        }
        if pos < n.right {
            path.push('0');
            i += 1;
        } else {
            path.push('1');
            i = n.right;
        }
    }
    let target = *tree.get(pos)?;
    for _ in 0..target.k {
        path.push('0');
    }
    Some(path)
}

/// Construct a normal-form certificate by recording leftmost-outermost unitary β paths.
pub fn prove_normal(lid: u64, max_steps: usize, max_nodes: usize) -> Option<NormalCert> {
    let mut tree = Vec::new();
    let mut out = Vec::new();
    lid::decode(lid, 0, &mut tree)?;
    let mut paths = Vec::new();
    for _ in 0..max_steps {
        let Some(pos) = edges::first_redex(&tree) else {
            let target = match lid::encode(&tree, 0)? {
                Rank::Small(n) => Some(n),
                Rank::Big(_) => None,
            };
            return Some(NormalCert { lid, target, paths });
        };
        if tree.len() > max_nodes {
            return None;
        }
        paths.push(unitary_path(&tree, pos)?);
        edges::contract(&tree, 0, pos, &mut out)?;
        std::mem::swap(&mut tree, &mut out);
    }
    if edges::first_redex(&tree).is_some() || tree.len() > max_nodes {
        return None;
    }
    let target = match lid::encode(&tree, 0)? {
        Rank::Small(n) => Some(n),
        Rank::Big(_) => None,
    };
    Some(NormalCert { lid, target, paths })
}

/// Sorted certificate bundle serializable directly for `lean/Verify.lean`.
#[derive(Default, Debug)]
pub struct CertBatch {
    pub normals: Vec<NormalCert>,
    pub divergences: Vec<DivergenceCert>,
}

impl CertBatch {
    pub fn total(&self) -> usize {
        self.normals.len() + self.divergences.len()
    }

    /// Format into the exact `T` / `C` / `N` line protocol verified by `lean/Verify.lean`.
    /// Entries are emitted in strictly ascending LID order; duplicate LIDs are rejected (`None`).
    pub fn format_lean(&self) -> Option<String> {
        let catalog = tables::catalog();
        let mut table_map: BTreeMap<usize, usize> = BTreeMap::new();
        let mut table_order: Vec<usize> = Vec::new();
        for cert in &self.divergences {
            if let ProofKind::Table(orig) = cert.kind {
                if let std::collections::btree_map::Entry::Vacant(e) = table_map.entry(orig) {
                    let local = table_order.len();
                    e.insert(local);
                    table_order.push(orig);
                }
            }
        }

        enum Entry<'a> {
            N(&'a NormalCert),
            C(&'a DivergenceCert),
        }
        let mut rows: Vec<(u64, Entry<'_>)> =
            Vec::with_capacity(self.normals.len() + self.divergences.len());
        for c in &self.normals {
            rows.push((c.lid, Entry::N(c)));
        }
        for c in &self.divergences {
            rows.push((c.lid, Entry::C(c)));
        }
        rows.sort_by_key(|(lid, _)| *lid);
        if rows.windows(2).any(|w| w[0].0 == w[1].0) {
            return None;
        }

        let mut out = String::new();
        for orig in table_order {
            out.push_str(&format_lean_table(&catalog[orig]));
            out.push('\n');
        }
        for (_, entry) in rows {
            match entry {
                Entry::N(c) => {
                    out.push_str("N ");
                    out.push_str(&c.lid.to_string());
                    out.push(' ');
                    match c.target {
                        Some(d) => out.push_str(&d.to_string()),
                        None => out.push_str("-1"),
                    }
                    for p in &c.paths {
                        out.push(' ');
                        out.push_str(p);
                    }
                    out.push('\n');
                }
                Entry::C(c) => {
                    out.push_str("C ");
                    out.push_str(&c.lid.to_string());
                    out.push(' ');
                    out.push_str(&c.rounds.to_string());
                    out.push(' ');
                    match c.kind {
                        ProofKind::Table(orig) => {
                            out.push_str(&table_map[&orig].to_string());
                        }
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
            }
        }
        Some(out)
    }
}

/// Format a [`RouteCert`] into a canonical `lean/Routes.lean` line.
pub fn format_route_cert(cert: &RouteCert) -> String {
    cert.format_lean()
}

/// Format a slice of [`RouteCert`]s sorted in strictly ascending LID order for `lean/Routes.lean`.
/// Returns `None` if duplicate LIDs are present.
pub fn format_route_batch(certs: &[RouteCert]) -> Option<String> {
    let mut ordered: Vec<&RouteCert> = certs.iter().collect();
    ordered.sort_by_key(|c| c.lid);
    if ordered.windows(2).any(|w| w[0].lid == w[1].lid) {
        return None;
    }
    let mut out = String::new();
    for cert in ordered {
        out.push_str(&cert.format_lean());
        out.push('\n');
    }
    Some(out)
}

/// Format a compressed-binder confluence [`Link`] for `lean/Links.lean`:
/// `<left> <right> <path> <other>`.
pub fn format_link(link: &Link) -> String {
    format!("{} {} {} {}", link.left, link.right, link.path, link.other)
}

/// Format a 1-step queue link (`source -> target` along compressed-binder `path`) for `lean/Links.lean`:
/// `<source> <target> <path> -`.
pub fn format_one_way_link(source: u64, target: u64, path: &str) -> String {
    format!("{source} {target} {path} -")
}

/// Format a rigid destination arrival for `lean/Links.lean --destinations`:
/// `<source> <dest> <route>`.
pub fn format_destination(source: u64, dest: &Rank, route: &str) -> String {
    match dest {
        Rank::Small(n) => format!("{source} {n} {route}"),
        Rank::Big(n) => format!("{source} {n} {route}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trap::prove_divergence;

    #[test]
    fn emits_valid_mixed_batch() {
        let mut batch = CertBatch::default();
        for lid in [0, 1, 13, 21185] {
            batch.normals.push(prove_normal(lid, 64, 512).unwrap());
        }
        for lid in [441, 1521, 3033, 735_273] {
            batch
                .divergences
                .push(prove_divergence(lid, 4, 8, 8192).unwrap());
        }
        let text = batch.format_lean().unwrap();
        assert!(text.contains("N 0 0\n"));
        assert!(text.contains("N 21185 0 r\n"));
        assert!(text.contains("C 441 "));
        assert!(text.contains("C 735273 "));
    }
}
