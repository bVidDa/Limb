//! Generalized nested-λ affine rate (`Familias501`, tag `N`) and unitary-rate infinite
//! marking table (`Unitarias501`, tag `U`) divergence prover matching `lean/Theory/Unitaries.lean`.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible. Every emitted [`UnitaryCert`] is
//! guaranteed verifiable by `Limb.Theory.Unitaries.checkLine`.

use crate::rates::{eval_sym_pub, nodes_to_term, sym_act_pub, sym_box_pub, CapPub, SymPub};
use crate::schemes::{contract, decode_term, SchemeTerm};
use limb_codec::Node;
use std::collections::{HashSet, VecDeque};
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

const MAX_TERM_NODES: usize = 512;
const MAX_BFS_STATES: usize = 48;
const MAX_REDEXES: usize = 20;

/// Kind of certificate verified by `lean/Theory/Unitaries.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitaryKind {
    /// Unitary-rate infinite table (`U <lid> <pre|-> <lams> <extra>`).
    Unitary,
    /// Generalized nested-λ affine rate (`N <lid> <pre|-> <lams> <extra> <p> <a> <b>`).
    NestedRate { p: usize, a: usize, b: usize },
}

/// Divergence certificate checkable by `Limb.Theory.Unitaries.checkLine`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitaryCert {
    pub lid: u64,
    pub pre: Vec<String>,
    pub lams: usize,
    pub extra: usize,
    pub kind: UnitaryKind,
}

impl UnitaryCert {
    /// Format as `U <lid> <pre|-> <lams> <extra>` or `N <lid> <pre|-> <lams> <extra> <p> <a> <b>`.
    pub fn format_lean(&self) -> String {
        let pre = if self.pre.is_empty() {
            "-".to_owned()
        } else {
            self.pre.join(",")
        };
        match self.kind {
            UnitaryKind::Unitary => format!("U {} {pre} {} {}", self.lid, self.lams, self.extra),
            UnitaryKind::NestedRate { p, a, b } => {
                format!(
                    "N {} {pre} {} {} {p} {a} {b}",
                    self.lid, self.lams, self.extra
                )
            }
        }
    }
}

/// Format a slice of [`UnitaryCert`]s into a newline-terminated batch for `lean/Theory/Unitaries.lean`.
pub fn format_unitary_batch(certs: &[UnitaryCert]) -> String {
    certs
        .iter()
        .map(|c| format!("{}\n", c.format_lean()))
        .collect()
}

// ---------- Part 1: Unitary-rate evaluator (`Unitarias501`) ----------

#[derive(Clone, Copy, PartialEq, Eq)]
enum LVal {
    Sym(usize),
    Fixed(usize, usize),
}

fn eval_u_layer(d: usize, env: &[Option<(usize, usize)>], t: &SchemeTerm) -> Option<LVal> {
    match t {
        Var(i) => {
            if *i == d {
                Some(LVal::Sym(1))
            } else if *i < d {
                None
            } else {
                env.get(i - d - 1)
                    .copied()
                    .flatten()
                    .map(|(r, l)| LVal::Fixed(r, l))
            }
        }
        Lam(b) => match eval_u_layer(d + 1, env, b)? {
            LVal::Sym(n) => Some(LVal::Sym(n + 1)),
            LVal::Fixed(0, 0) => Some(LVal::Fixed(0, 0)),
            LVal::Fixed(r, l) => Some(LVal::Fixed(r, l + 1)),
        },
        App(f, a) => match eval_u_layer(d, env, f)? {
            LVal::Sym(n) if n > 0 => Some(LVal::Sym(n - 1)),
            LVal::Fixed(r, l) if l > 0 => Some(LVal::Fixed(r, l - 1)),
            LVal::Fixed(0, 0) => Some(LVal::Fixed(0, 0)),
            LVal::Fixed(1, 0) => match eval_u_layer(d, env, a)? {
                LVal::Sym(n) if n > 0 => Some(LVal::Sym(n - 1)),
                LVal::Fixed(r, l) if l > 0 => Some(LVal::Fixed(r, l - 1)),
                LVal::Fixed(1, 0) | LVal::Fixed(0, 0) => Some(LVal::Fixed(0, 0)),
                _ => None,
            },
            _ => None,
        },
    }
}

fn eval_u(env: &[Option<(usize, usize)>], t: &SchemeTerm) -> Option<(usize, usize)> {
    match t {
        Var(i) => env.get(*i).copied().flatten(),
        App(f, a) => match eval_u(env, f)? {
            (r, l) if l > 0 => Some((r, l - 1)),
            (0, 0) => Some((0, 0)),
            (1, 0) => match eval_u(env, a)? {
                (r, l) if l > 0 => Some((r, l - 1)),
                (1, 0) | (0, 0) => Some((0, 0)),
                _ => None,
            },
            _ => None,
        },
        Lam(b) => {
            let mut next = Vec::with_capacity(env.len() + 1);
            next.push(None);
            next.extend_from_slice(env);
            if let Some((r, l)) = eval_u(&next, b) {
                return Some(if (r, l) == (0, 0) { (0, 0) } else { (r, l + 1) });
            }
            next[0] = Some((1, 0));
            if eval_u(&next, b) != Some((0, 0)) {
                return None;
            }
            next[0] = Some((0, 0));
            if eval_u(&next, b) != Some((0, 0)) {
                return None;
            }
            if eval_u_layer(0, env, b) == Some(LVal::Sym(0)) {
                Some((1, 0))
            } else {
                None
            }
        }
    }
}

// ---------- Part 2: Generalized nested-λ affine rate evaluator (`Familias501`) ----------

fn eval_above1(d: usize, t: &SchemeTerm) -> Option<SymPub> {
    match t {
        Var(i) if *i == d => Some(SymPub::Y(0, 0, 0, 0, 0, CapPub::Z(0))),
        Var(i) if *i == d + 1 => Some(SymPub::X(0)),
        Var(_) => None,
        Lam(b) => Some(sym_box_pub(eval_above1(d + 1, b)?)),
        App(f, a) => {
            let sf = eval_above1(d, f)?;
            if let Some(sa) = eval_above1(d, a) {
                sym_act_pub(sf, sa)
            } else {
                match sf {
                    SymPub::Cap(CapPub::Z(0)) => Some(SymPub::Cap(CapPub::Z(0))),
                    SymPub::X(c) if c > 0 => Some(SymPub::X(c - 1)),
                    SymPub::Y(0, 0, add, 0, 0, CapPub::Z(0)) => Some(if add > 0 {
                        SymPub::Y(0, 0, add - 1, 0, 0, CapPub::Z(0))
                    } else {
                        SymPub::Y(0, 1, 0, 0, 1, CapPub::Z(0))
                    }),
                    _ => None,
                }
            }
        }
    }
}

fn eval_zero(d: usize, t: &SchemeTerm) -> Option<bool> {
    match t {
        Var(i) if *i == d => Some(true),
        Var(i) if *i == d + 1 => Some(false),
        Var(_) => None,
        Lam(b) => match eval_zero(d + 1, b) {
            Some(true) => Some(true),
            _ => None,
        },
        App(f, a) => match eval_zero(d, f)? {
            true => Some(true),
            false => match eval_zero(d, a) {
                Some(true) => Some(true),
                _ => None,
            },
        },
    }
}

fn eval_nested(d: usize, t: &SchemeTerm) -> Option<SymPub> {
    match t {
        Var(i) if *i == d => Some(SymPub::Y(0, 0, 0, 0, 0, CapPub::Z(0))),
        Var(i) if *i == d + 1 => Some(SymPub::X(0)),
        Var(_) => None,
        App(f, a) => sym_act_pub(eval_nested(d, f)?, eval_nested(d, a)?),
        Lam(b) => {
            if let Some(sv) = eval_nested(d + 1, b) {
                return Some(sym_box_pub(sv));
            }
            if d == 0
                && eval_above1(1, b) == Some(SymPub::Y(0, 1, 0, 0, 1, CapPub::Z(0)))
                && eval_zero(1, b) == Some(true)
            {
                if let Some(SymPub::Y(a2, b2, 0, ta2, tb2, CapPub::Z(0))) = eval_sym_pub(0, b) {
                    if b2 > 0 && ta2 == a2 && tb2 == b2 {
                        return Some(SymPub::Y(0, 0, 0, 0, 1, CapPub::B(0, 0)));
                    }
                }
            }
            None
        }
    }
}

fn match_unitary_or_nested(t: &SchemeTerm) -> Option<(usize, usize, UnitaryKind)> {
    let (mut lams, mut cur) = (0usize, t);
    while let Lam(b) = cur {
        lams += 1;
        cur = b;
    }
    let (mut extra, mut head) = (0usize, cur);
    loop {
        if eval_u(&[], head) == Some((0, 0)) {
            return Some((lams, extra, UnitaryKind::Unitary));
        }
        if let App(f, g) = head {
            if f == g {
                if let Lam(body) = f.as_ref() {
                    let (mut p1, mut inner) = (0usize, body.as_ref());
                    while let App(v0, rest) = inner {
                        if !matches!(v0.as_ref(), Var(0)) {
                            break;
                        }
                        p1 += 1;
                        inner = rest;
                    }
                    if let (true, Lam(z)) = (p1 > 0, inner) {
                        if let Some(SymPub::Y(a, b, 0, ta, tb, CapPub::Z(0))) = eval_nested(0, z) {
                            if b > 0 && ta == a && tb == b {
                                return Some((
                                    lams,
                                    extra,
                                    UnitaryKind::NestedRate {
                                        p: p1 - 1,
                                        a,
                                        b: b - 1,
                                    },
                                ));
                            }
                        }
                    }
                }
            }
            extra += 1;
            head = f;
        } else {
            break;
        }
    }
    None
}

fn head_step(t: &SchemeTerm, path: &mut String) -> Option<SchemeTerm> {
    match t {
        Var(_) => None,
        Lam(b) => {
            path.push('0');
            Some(Lam(Arc::new(head_step(b, path)?)))
        }
        App(f, a) => match f.as_ref() {
            Lam(body) => Some(body.subst(a, 0)),
            _ => {
                path.push('0');
                Some(App(Arc::new(head_step(f, path)?), Arc::clone(a)))
            }
        },
    }
}

fn collect_paths(t: &SchemeTerm, path: &mut String, out: &mut Vec<String>, limit: usize) {
    if out.len() >= limit {
        return;
    }
    match t {
        Var(_) => {}
        Lam(b) => {
            path.push('0');
            collect_paths(b, path, out, limit);
            path.pop();
        }
        App(f, a) => {
            if matches!(f.as_ref(), Lam(_)) {
                out.push(path.clone());
            }
            path.push('0');
            collect_paths(f, path, out, limit);
            path.pop();
            path.push('1');
            collect_paths(a, path, out, limit);
            path.pop();
        }
    }
}

fn check_head_chain(
    lid: u64,
    start: &SchemeTerm,
    base_pre: &[String],
    rem: usize,
) -> Option<UnitaryCert> {
    let (mut cur, mut pre) = (start.clone(), base_pre.to_vec());
    for step in 0..=rem {
        if let Some((lams, extra, kind)) = match_unitary_or_nested(&cur) {
            return Some(UnitaryCert {
                lid,
                pre,
                lams,
                extra,
                kind,
            });
        }
        if step == rem || !cur.fits_budget(MAX_TERM_NODES) {
            break;
        }
        let mut p = String::from("r");
        cur = head_step(&cur, &mut p)?;
        pre.push(p);
    }
    None
}

fn find_unitary_term(lid: u64, root: SchemeTerm, max_pre: usize) -> Option<UnitaryCert> {
    if let Some(c) = check_head_chain(lid, &root, &[], max_pre) {
        return Some(c);
    }
    let bfs_depth = max_pre.min(2);
    if bfs_depth == 0 || !root.fits_budget(MAX_TERM_NODES) {
        return None;
    }
    let mut visited = HashSet::with_capacity(MAX_BFS_STATES);
    visited.insert(root.clone());
    let mut queue = VecDeque::from([(root, Vec::<String>::new())]);
    let (mut pbuf, mut paths) = (String::with_capacity(32), Vec::with_capacity(MAX_REDEXES));
    while let Some((cur, pre)) = queue.pop_front() {
        if pre.len() >= bfs_depth {
            continue;
        }
        paths.clear();
        pbuf.clear();
        pbuf.push('r');
        collect_paths(&cur, &mut pbuf, &mut paths, MAX_REDEXES);
        for p in &paths {
            let Some(next) = contract(&cur, p) else {
                continue;
            };
            if !next.fits_budget(MAX_TERM_NODES) || !visited.insert(next.clone()) {
                continue;
            }
            let mut npre = pre.clone();
            npre.push(p.clone());
            if let Some(c) = check_head_chain(lid, &next, &npre, max_pre.saturating_sub(npre.len()))
            {
                return Some(c);
            }
            if npre.len() < bfs_depth && visited.len() < MAX_BFS_STATES {
                queue.push_back((next, npre));
            }
        }
    }
    None
}

/// Search for a unitary-rate or nested-λ affine divergence certificate on `&[Node]` (`lid: 0`).
pub fn find_unitary_nodes(tree: &[Node], max_pre: usize) -> Option<UnitaryCert> {
    find_unitary_term(0, nodes_to_term(tree)?, max_pre)
}

/// Search for a unitary-rate or nested-λ affine divergence certificate for closed rank `lid`.
pub fn find_unitary(lid_rank: u64, max_pre: usize) -> Option<UnitaryCert> {
    find_unitary_term(lid_rank, decode_term(lid_rank)?, max_pre)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_unitaries_and_nested_rates_and_rejects_normals() {
        assert_eq!(
            find_unitary(31_818_537, 6).unwrap().format_lean(),
            "U 31818537 - 0 0"
        );
        for lid in [
            154_798_569u64,
            187_976_169,
            212_155_641,
            260_966_889,
            406_948_329,
            488_233_449,
            494_868_969,
        ] {
            let c = find_unitary(lid, 6).unwrap_or_else(|| panic!("must prove LID {lid}"));
            assert_eq!(c.kind, UnitaryKind::Unitary);
        }
        for n in [0u64, 1, 2, 13, 17, 21_185, 951_705] {
            assert!(
                find_unitary(n, 6).is_none(),
                "must not prove normal LID {n}"
            );
        }
    }
}
