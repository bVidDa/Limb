//! Affine rate-wrapper non-termination prover matching `lean/Theory/Rates.lean`.
//!
//! Searches for terms reducing (along head-spine beta steps, optionally under outer
//! lambdas and extra spine arguments) to `F F` where `F = λx. x^(p+1) (λy. z)` and
//! the exact abstract evaluator `eval_sym` proves `z` takes `a*r + b + 1` wrappers
//! for every positive outer rate `r + 1`. Every emitted [`RateCert`] is guaranteed
//! verifiable by `Limb.Theory.Rates.checkLine`.

use crate::schemes::{contract, decode_term, SchemeTerm};
use limb_codec::{Node, APP};
use std::collections::{HashSet, VecDeque};
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

const MAX_TERM_NODES: usize = 512;
const MAX_BINDER_RUN: u64 = 256;
const MAX_BFS_STATES: usize = 64;
const MAX_REDEXES_PER_TERM: usize = 24;

/// Affine-rate divergence certificate checkable by `lean/Theory/Rates.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RateCert {
    pub lid: u64,
    pub pre: Vec<String>,
    pub lams: usize,
    pub extra: usize,
    pub p: usize,
    pub a: usize,
    pub b: usize,
}

impl RateCert {
    /// Format as `A <lid> <pre|-> <lams> <extra> <p> <a> <b>`.
    pub fn format_lean(&self) -> String {
        let pre = if self.pre.is_empty() {
            "-".to_owned()
        } else {
            self.pre.join(",")
        };
        format!(
            "A {} {pre} {} {} {} {} {}",
            self.lid, self.lams, self.extra, self.p, self.a, self.b
        )
    }
}

/// Format a slice of [`RateCert`]s into a newline-terminated batch for `lean/Theory/Rates.lean`.
pub fn format_rate_batch(certs: &[RateCert]) -> String {
    certs
        .iter()
        .map(|c| format!("{}\n", c.format_lean()))
        .collect()
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum CapPub {
    Z(usize),
    B(usize, usize),
}

use CapPub as Cap;

impl Cap {
    fn r#box(self) -> Self {
        match self {
            Self::Z(c) => Self::Z(c + 1),
            Self::B(a, b) => Self::B(a, b + 1),
        }
    }
    fn sub1(self) -> Self {
        match self {
            Self::Z(c) => Self::Z(c.saturating_sub(1)),
            Self::B(0, 0) => Self::Z(0),
            Self::B(a, b) => Self::B(a, b.saturating_sub(1)),
        }
    }
    fn sub_r1(self) -> Self {
        match self {
            Self::Z(c) => Self::Z(c.saturating_sub(1)),
            Self::B(a, 0) if a <= 1 => Self::Z(0),
            Self::B(a, b) => Self::B(a.saturating_sub(1), b.saturating_sub(1)),
        }
    }
    fn merge(self, o: Self) -> Self {
        match (self, o) {
            (Self::Z(c1), Self::Z(c2)) => Self::Z(c1.max(c2)),
            (Self::Z(c1), Self::B(a2, b2)) => Self::B(a2, c1.max(b2)),
            (Self::B(a1, b1), Self::Z(c2)) => Self::B(a1, b1.max(c2)),
            (Self::B(a1, b1), Self::B(a2, b2)) => Self::B(a1.max(a2), b1.max(b2)),
        }
    }
    fn act_low(self, yb: Self) -> Self {
        match self {
            Self::Z(k) => Self::Z(k.saturating_sub(1)),
            Self::B(0, 0) => yb.sub1(),
            Self::B(0, bb) => Self::B(0, bb - 1).merge(yb.sub1()),
            Self::B(ba, bb) => Self::B(ba, bb).merge(yb.sub1()),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SymPub {
    Cap(Cap),
    X(usize),
    Y(usize, usize, usize, usize, usize, Cap),
}

use SymPub as Sym;

pub(crate) fn sym_box_pub(sv: Sym) -> Sym {
    match sv {
        Sym::Cap(c) => Sym::Cap(c.r#box()),
        Sym::X(c) => Sym::X(c + 1),
        Sym::Y(a, b, add, ta, tb, bl) => Sym::Y(a, b, add + 1, ta, tb, bl.r#box()),
    }
}

pub(crate) fn sym_act_pub(sx: Sym, sy: Sym) -> Option<Sym> {
    sym_act(sx, sy)
}

pub(crate) fn eval_sym_pub(d: usize, t: &SchemeTerm) -> Option<Sym> {
    eval_sym(d, t)
}

fn below_cap(sv: Sym, ka: usize, kb: usize) -> Cap {
    match sv {
        Sym::Cap(c) => c,
        Sym::X(c) => Cap::B(0, c),
        Sym::Y(_, _, _, ta, tb, bl) if ka <= ta && kb <= tb => bl,
        Sym::Y(a, b, add, _, _, bl) => {
            let bb = (if kb > 0 { kb - 1 + add } else { add }).saturating_sub(b);
            bl.merge(Cap::B(ka.saturating_sub(a), bb))
        }
    }
}

fn sym_act(sx: Sym, sy: Sym) -> Option<Sym> {
    match sx {
        Sym::Cap(Cap::Z(c)) => Some(Sym::Cap(Cap::Z(c.saturating_sub(1)))),
        Sym::Cap(c) => match sy {
            Sym::Cap(c2) => Some(Sym::Cap(c.act_low(c2))),
            Sym::X(k) => Some(Sym::Cap(c.act_low(Cap::B(0, k)))),
            Sym::Y(..) => None,
        },
        Sym::X(c) if c > 0 => Some(Sym::X(c - 1)),
        Sym::X(0) => match sy {
            Sym::Cap(c) => Some(Sym::Cap(c.sub_r1())),
            Sym::X(c) => Some(Sym::Cap(Cap::B(0, c).sub_r1())),
            Sym::Y(a, b, add, ta, tb, below) => {
                let (na, d) = (a + 1, (b + 1).min(add));
                let (nb, nadd, b_ok) = (b + 1 - d, add - d, below.sub_r1());
                let (nta, ntb) = (ta.max(na), tb.max(nb));
                let nbelow = if ta <= na && tb <= nb && nadd == 0 {
                    b_ok
                } else {
                    let bb = if ntb > 0 {
                        (ntb - 1 + nadd).saturating_sub(nb)
                    } else {
                        nadd.saturating_sub(nb).saturating_sub(1)
                    };
                    b_ok.merge(Cap::B(nta.saturating_sub(na), bb))
                };
                Some(Sym::Y(na, nb, nadd, nta, ntb, nbelow))
            }
        },
        Sym::Y(a, b, add, ta, tb, below) => {
            let d = (b + 1).min(add);
            let (nb, nadd, nta, ntb) = (b + 1 - d, add - d, ta.max(a), tb.max(b + 1 - d));
            let yb = below_cap(sy, nta, ntb);
            let c_low = below.act_low(yb);
            let nbelow = if nta <= ta && ntb <= tb {
                c_low
            } else if nadd == 0 && nta == a && ntb == nb && a <= ta && b <= tb + add {
                c_low.merge(yb.sub1())
            } else {
                c_low.merge(yb.sub1()).merge(below_cap(sx, nta, ntb))
            };
            Some(Sym::Y(a, nb, nadd, nta, ntb, nbelow))
        }
        Sym::X(_) => unreachable!(),
    }
}

fn eval_sym(d: usize, t: &SchemeTerm) -> Option<Sym> {
    match t {
        Var(i) if *i == d => Some(Sym::Y(0, 0, 0, 0, 0, Cap::Z(0))),
        Var(i) if *i == d + 1 => Some(Sym::X(0)),
        Var(_) => None,
        Lam(b) => Some(match eval_sym(d + 1, b)? {
            Sym::Cap(c) => Sym::Cap(c.r#box()),
            Sym::X(c) => Sym::X(c + 1),
            Sym::Y(a, b, add, ta, tb, bl) => Sym::Y(a, b, add + 1, ta, tb, bl.r#box()),
        }),
        App(f, a) => sym_act(eval_sym(d, f)?, eval_sym(d, a)?),
    }
}

fn match_self_rate(t: &SchemeTerm) -> Option<(usize, usize, usize, usize, usize)> {
    let (mut lams, mut cur) = (0usize, t);
    while let Lam(b) = cur {
        lams += 1;
        cur = b;
    }
    let (mut extra, mut head) = (0usize, cur);
    while let App(f, g) = head {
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
                    if let Some(Sym::Y(a, b, 0, ta, tb, Cap::Z(0))) = eval_sym(0, z) {
                        if b > 0 && ta == a && tb == b {
                            return Some((lams, extra, p1 - 1, a, b - 1));
                        }
                    }
                }
            }
        }
        extra += 1;
        head = f;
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

/// Decode a closed preorder `Node` slice into a [`SchemeTerm`], rejecting binder runs > 256.
pub(crate) fn nodes_to_term(tree: &[Node]) -> Option<SchemeTerm> {
    let mut frames: Vec<(u64, u64, Option<SchemeTerm>)> = Vec::new();
    let mut depth = 0u64;
    for (i, node) in tree.iter().enumerate() {
        if node.k > MAX_BINDER_RUN {
            return None;
        }
        depth = depth.checked_add(node.k)?;
        if node.v == APP {
            frames.push((depth, node.k, None));
            continue;
        }
        let idx = usize::try_from(depth.checked_sub(node.v)?.checked_sub(1)?).ok()?;
        let mut cur = Var(idx);
        let mut binders = node.k;
        loop {
            for _ in 0..binders {
                cur = Lam(Arc::new(cur));
            }
            match frames.last_mut() {
                None => return (i + 1 == tree.len()).then_some(cur),
                Some((d, k, slot)) => match slot.take() {
                    None => {
                        *slot = Some(cur);
                        depth = *d;
                        break;
                    }
                    Some(f) => {
                        binders = *k;
                        frames.pop();
                        cur = App(Arc::new(f), Arc::new(cur));
                    }
                },
            }
        }
    }
    None
}

fn collect_redex_paths(t: &SchemeTerm, path: &mut String, out: &mut Vec<String>, limit: usize) {
    if out.len() >= limit {
        return;
    }
    match t {
        Var(_) => {}
        Lam(b) => {
            path.push('0');
            collect_redex_paths(b, path, out, limit);
            path.pop();
        }
        App(f, a) => {
            if matches!(f.as_ref(), Lam(_)) {
                out.push(path.clone());
            }
            path.push('0');
            collect_redex_paths(f, path, out, limit);
            path.pop();
            path.push('1');
            collect_redex_paths(a, path, out, limit);
            path.pop();
        }
    }
}

fn check_head_chain(
    lid_rank: u64,
    start: &SchemeTerm,
    base_pre: &[String],
    rem_steps: usize,
) -> Option<RateCert> {
    let mut cur = start.clone();
    let mut pre = base_pre.to_vec();
    for step in 0..=rem_steps {
        if let Some((lams, extra, p, a, b)) = match_self_rate(&cur) {
            return Some(RateCert {
                lid: lid_rank,
                pre,
                lams,
                extra,
                p,
                a,
                b,
            });
        }
        if step == rem_steps || !cur.fits_budget(MAX_TERM_NODES) {
            break;
        }
        let mut path = String::from("r");
        cur = head_step(&cur, &mut path)?;
        pre.push(path);
    }
    None
}

fn find_rate_term(lid_rank: u64, root: SchemeTerm, max_steps: usize) -> Option<RateCert> {
    if let Some(cert) = check_head_chain(lid_rank, &root, &[], max_steps) {
        return Some(cert);
    }
    let bfs_depth = max_steps.min(2);
    if bfs_depth == 0 || !root.fits_budget(MAX_TERM_NODES) {
        return None;
    }
    let mut visited = HashSet::with_capacity(MAX_BFS_STATES);
    visited.insert(root.clone());
    let mut queue: VecDeque<(SchemeTerm, Vec<String>)> = VecDeque::new();
    queue.push_back((root, Vec::new()));
    let mut path_buf = String::with_capacity(32);
    let mut paths = Vec::with_capacity(MAX_REDEXES_PER_TERM);
    while let Some((cur, pre)) = queue.pop_front() {
        if pre.len() >= bfs_depth {
            continue;
        }
        paths.clear();
        path_buf.clear();
        path_buf.push('r');
        collect_redex_paths(&cur, &mut path_buf, &mut paths, MAX_REDEXES_PER_TERM);
        for p in &paths {
            let Some(next) = contract(&cur, p) else {
                continue;
            };
            if !next.fits_budget(MAX_TERM_NODES) || !visited.insert(next.clone()) {
                continue;
            }
            let mut next_pre = pre.clone();
            next_pre.push(p.clone());
            let rem = max_steps.saturating_sub(next_pre.len());
            if let Some(cert) = check_head_chain(lid_rank, &next, &next_pre, rem) {
                return Some(cert);
            }
            if next_pre.len() < bfs_depth && visited.len() < MAX_BFS_STATES {
                queue.push_back((next, next_pre));
            }
        }
    }
    None
}

/// Search for an affine-rate divergence certificate on a closed preorder `Node` slice (`lid: 0`).
pub fn find_rate_nodes(tree: &[Node], max_pre: usize) -> Option<RateCert> {
    find_rate_term(0, nodes_to_term(tree)?, max_pre)
}

/// Search for an affine-rate divergence certificate for closed natural rank `lid`.
pub fn find_rate(lid_rank: u64, max_steps: usize) -> Option<RateCert> {
    find_rate_term(lid_rank, decode_term(lid_rank)?, max_steps)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_golden_rates_and_rejects_normals() {
        for &(lid, exp) in &[
            (5_877_801u64, "A 5877801 r 0 0 0 3 1"),
            (17_448_489, "A 17448489 r 0 0 0 2 1"),
            (18_770_409, "A 18770409 r 0 0 0 1 0"),
            (31_374_377, "A 31374377 r 1 0 1 2 0"),
            (50_289_129, "A 50289129 r 0 0 0 1 0"),
            (52_900_161, "A 52900161 r 0 1 0 3 1"),
        ] {
            assert_eq!(find_rate(lid, 6).unwrap().format_lean(), exp);
        }
        // 2-step BFS argument contraction closes 70533621 automatically.
        let c = find_rate(70_533_621, 6).expect("BFS rate cert for 70533621");
        assert!(c.pre.iter().any(|p| p.contains('1')));
        let mut tree = Vec::new();
        limb_codec::lid::decode(70_533_621, 0, &mut tree).unwrap();
        let cn = find_rate_nodes(&tree, 6).expect("find_rate_nodes");
        assert_eq!(cn.lid, 0);
        assert_eq!(cn.pre, c.pre);
        for n in [0u64, 1, 2, 13, 17, 21_185, 951_705, 187_976_169] {
            assert!(find_rate(n, 6).is_none(), "must not prove LID {n}");
        }
    }
}
