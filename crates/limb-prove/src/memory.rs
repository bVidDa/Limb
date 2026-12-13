//! Closed-subtree WHNF and non-normalization divergence memory.
//!
//! Memoizes verified divergent closed terms at two strength levels:
//! - `head == true` (`NoWHNF` / `W` / `S` / root `H`): reusable along any left spine.
//! - `head == false` (`¬ HasNormalForm` / `F` / `R` / non-root `H`): reusable at any mandatory position.
//!
//! Each proposed entry references only strictly earlier entries so the resulting
//! batch can be audited in one streaming pass by `lean/Theory/Memory.lean`.

use crate::schemes::{contract, decode_term, find_scheme_from_term, SchemeMode, SchemeTerm};
use std::collections::{BTreeMap, HashMap};

/// One divergence memory row emitted for `Limb.Theory.Memory.audit`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemoryEntry {
    pub lid: u64,
    pub head: bool,
    pub line: String,
    pub source: Option<u64>,
}

/// Ordered divergence memoization table backed by exact closed De Bruijn terms.
#[derive(Clone, Debug, Default)]
pub struct DivergenceMemory {
    terms: HashMap<SchemeTerm, usize>,
    by_lid: BTreeMap<u64, usize>,
    entries: Vec<MemoryEntry>,
}

impl DivergenceMemory {
    /// Create an empty divergence memory.
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of recorded divergence entries.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the memory contains no entries.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Recorded entries in insertion order (required by `Limb.Theory.Memory.audit`).
    pub fn entries(&self) -> &[MemoryEntry] {
        &self.entries
    }

    /// Look up an already recorded entry by LID.
    pub fn get(&self, lid: u64) -> Option<&MemoryEntry> {
        let &idx = self.by_lid.get(&lid)?;
        self.entries.get(idx)
    }

    /// Propose a divergence entry for closed natural rank `lid`.
    ///
    /// 1. Reuses cached closed subterms (`F` under mandatory positions, or `W` along
    ///    the root left spine when the cached entry has `head == true`).
    /// 2. If `max_steps > 0`, tries literal head-loop detection (`S`).
    /// 3. If `use_schemes` is enabled, falls back to parametric scheme search (`H`/`R`).
    ///
    /// Returns `None` when the case remains open under the given budgets.
    pub fn propose(
        &mut self,
        lid: u64,
        max_steps: usize,
        max_nodes: usize,
        use_schemes: bool,
    ) -> Option<MemoryEntry> {
        let term = decode_term(lid)?;
        if !term.fits_budget(max_nodes) {
            return None;
        }
        if let Some(&idx) = self.by_lid.get(&lid) {
            return self.entries.get(idx).cloned();
        }
        let mut entry = self.lookup_cached(lid, &term, "r");
        if entry.is_none() && max_steps > 0 {
            entry = head_loop(lid, &term, max_steps, max_nodes);
            if entry.is_none() && use_schemes {
                if let Some(scheme) =
                    find_scheme_from_term(lid, term.clone(), max_steps, max_nodes, true)
                {
                    let head = scheme.mode == SchemeMode::H && scheme.required == "r";
                    entry = Some(MemoryEntry {
                        lid,
                        head,
                        line: scheme.format_lean(),
                        source: None,
                    });
                }
            }
        }
        if let Some(found) = entry {
            let idx = self.entries.len();
            self.entries.push(found.clone());
            self.by_lid.insert(lid, idx);
            self.terms.insert(term, idx);
            return Some(found);
        }
        None
    }

    /// Format the full memory in insertion order for `Limb.Theory.Memory.audit`:
    /// line 1 is `<count>\n`, followed by each entry's wire line.
    pub fn format_lean(&self) -> String {
        let mut out = format!("{}\n", self.entries.len());
        for entry in &self.entries {
            out.push_str(&entry.line);
            out.push('\n');
        }
        out
    }

    fn lookup_cached(&self, lid: u64, term: &SchemeTerm, pos: &str) -> Option<MemoryEntry> {
        if matches!(term, SchemeTerm::Var(_)) {
            return None;
        }
        if let Some(&idx) = self.terms.get(term) {
            let e = self.entries.get(idx)?;
            return Some(MemoryEntry {
                lid,
                head: false,
                line: format!("F {lid} {} {pos} r", e.lid),
                source: Some(e.lid),
            });
        }
        if let SchemeTerm::Lam(body) = term {
            let next_pos = format!("{pos}0");
            return self.lookup_cached(lid, body, &next_pos);
        }
        let mut args = Vec::new();
        let mut left = String::from("r");
        let mut cur = term;
        while let SchemeTerm::App(f, a) = cur {
            args.push(a.as_ref());
            cur = f;
            left.push('0');
            if let Some(&idx) = self.terms.get(cur) {
                let e = self.entries.get(idx)?;
                if e.head {
                    let strong = pos == "r";
                    let mode = if strong { "W" } else { "F" };
                    return Some(MemoryEntry {
                        lid,
                        head: strong,
                        line: format!("{mode} {lid} {} {pos} {left}", e.lid),
                        source: Some(e.lid),
                    });
                }
            }
        }
        if matches!(cur, SchemeTerm::Var(_)) {
            for (i, sub) in args.iter().enumerate() {
                let mut next_pos = String::with_capacity(pos.len() + i + 1);
                next_pos.push_str(pos);
                for _ in 0..i {
                    next_pos.push('0');
                }
                next_pos.push('1');
                if let Some(hit) = self.lookup_cached(lid, sub, &next_pos) {
                    return Some(hit);
                }
            }
        }
        None
    }
}

fn head_loop(
    lid: u64,
    term: &SchemeTerm,
    max_steps: usize,
    max_nodes: usize,
) -> Option<MemoryEntry> {
    let mut routes = Vec::new();
    let mut current = term.clone();
    for _ in 0..max_steps {
        let SchemeTerm::App(first_f, _) = &current else {
            break;
        };
        let mut redex_f = first_f.as_ref();
        let mut pos = String::from("r");
        while let SchemeTerm::App(f, _) = redex_f {
            redex_f = f;
            pos.push('0');
        }
        if matches!(redex_f, SchemeTerm::Var(_)) {
            break;
        }
        let next = contract(&current, &pos)?;
        routes.push(pos);
        current = next;
        if !current.fits_budget(max_nodes) {
            break;
        }
        let mut sub = &current;
        let mut left = String::from("r");
        while let SchemeTerm::App(f, _) = sub {
            if sub == term {
                return Some(MemoryEntry {
                    lid,
                    head: true,
                    line: format!("S {lid} {} {left}", routes.join(",")),
                    source: None,
                });
            }
            sub = f;
            left.push('0');
        }
    }
    None
}
