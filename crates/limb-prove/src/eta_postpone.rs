//! Pure-β Barendregt η-Postponement divergence wrapper (`BEta`).
//!
//! Purely for divergence certification (`¬ HasNormalForm t`): never used inside `eval`,
//! `normalize`, or `golf`. Mirrors `lean/Theory/EtaPostpone.lean` 1:1 (`loStepN` + bottom-up
//! `etaPass`), where `ParEtas (loStepN pre_k t) u` implies `¬ HasNormalForm u → ¬ HasNormalForm t`.
//!
//! `wasm32`-clean, zero floats.

use limb_codec::{blc, Node, APP};

const MAX_TERM_NODES: usize = 2_048;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Term {
    Var(u32),
    Lam(Box<Term>),
    App(Box<Term>, Box<Term>),
}

impl Term {
    fn size(&self) -> usize {
        match self {
            Self::Var(_) => 1,
            Self::Lam(b) => 1 + b.size(),
            Self::App(f, a) => 1 + f.size() + a.size(),
        }
    }

    fn lift(&self, cut: u32) -> Self {
        match self {
            Self::Var(i) => Self::Var(if *i < cut { *i } else { i + 1 }),
            Self::Lam(b) => Self::Lam(Box::new(b.lift(cut + 1))),
            Self::App(f, a) => Self::App(Box::new(f.lift(cut)), Box::new(a.lift(cut))),
        }
    }

    fn subst(&self, k: u32, u: &Self) -> Self {
        match self {
            Self::Var(i) => {
                if *i < k {
                    Self::Var(*i)
                } else if *i == k {
                    u.clone()
                } else {
                    Self::Var(i - 1)
                }
            }
            Self::Lam(b) => Self::Lam(Box::new(b.subst(k + 1, &u.lift(0)))),
            Self::App(f, a) => Self::App(Box::new(f.subst(k, u)), Box::new(a.subst(k, u))),
        }
    }

    fn has_free_at(&self, k: u32) -> bool {
        match self {
            Self::Var(i) => *i == k,
            Self::Lam(b) => b.has_free_at(k + 1),
            Self::App(f, a) => f.has_free_at(k) || a.has_free_at(k),
        }
    }

    fn drop_var(&self, k: u32) -> Self {
        match self {
            Self::Var(i) => Self::Var(if *i < k { *i } else { i - 1 }),
            Self::Lam(b) => Self::Lam(Box::new(b.drop_var(k + 1))),
            Self::App(f, a) => Self::App(Box::new(f.drop_var(k)), Box::new(a.drop_var(k))),
        }
    }
}

fn nodes_to_term(nodes: &[Node], idx: usize, depth: u64) -> Option<Term> {
    let node = *nodes.get(idx)?;
    let d_in = depth.checked_add(node.k)?;
    let mut t = if node.v == APP {
        let f = nodes_to_term(nodes, idx + 1, d_in)?;
        let a = nodes_to_term(nodes, node.right, d_in)?;
        Term::App(Box::new(f), Box::new(a))
    } else {
        let db = d_in.checked_sub(node.v)?.checked_sub(1)?;
        Term::Var(u32::try_from(db).ok()?)
    };
    for _ in 0..node.k {
        t = Term::Lam(Box::new(t));
    }
    Some(t)
}

fn emit_term_nodes(mut t: &Term, depth: u64, out: &mut Vec<Node>) -> Option<()> {
    let mut k = 0u64;
    while let Term::Lam(b) = t {
        k = k.checked_add(1)?;
        t = b;
    }
    let d_in = depth.checked_add(k)?;
    match t {
        Term::Var(i) => {
            let level = d_in.checked_sub(u64::from(*i))?.checked_sub(1)?;
            out.push(Node::var(k, level));
        }
        Term::App(f, a) => {
            let pos = out.len();
            out.push(Node::app(k, 0));
            emit_term_nodes(f, d_in, out)?;
            out[pos].right = out.len();
            emit_term_nodes(a, d_in, out)?;
        }
        Term::Lam(_) => unreachable!(),
    }
    Some(())
}

fn term_to_nodes(t: &Term) -> Option<Vec<Node>> {
    let mut out = Vec::new();
    emit_term_nodes(t, 0, &mut out)?;
    Some(out)
}

/// Single leftmost-outermost pure-β step (exact mirror of `EtaPostpone.loStep`).
fn lo_step(t: &Term) -> Option<Term> {
    match t {
        Term::Var(_) => None,
        Term::Lam(b) => lo_step(b).map(|b2| Term::Lam(Box::new(b2))),
        Term::App(f, a) => {
            if let Term::Lam(b) = f.as_ref() {
                return Some(b.subst(0, a));
            }
            if let Some(f2) = lo_step(f) {
                Some(Term::App(Box::new(f2), a.clone()))
            } else {
                lo_step(a).map(|a2| Term::App(f.clone(), Box::new(a2)))
            }
        }
    }
}

/// Complete bottom-up pure-β η-contraction pass (exact mirror of `EtaPostpone.etaPass`).
/// Returns `(reduced, changed)` where `changed == true` iff at least one η-redex was contracted.
fn eta_pass(t: &Term) -> (Term, bool) {
    match t {
        Term::Var(i) => (Term::Var(*i), false),
        Term::App(f, a) => {
            let (f2, cf) = eta_pass(f);
            let (a2, ca) = eta_pass(a);
            (Term::App(Box::new(f2), Box::new(a2)), cf || ca)
        }
        Term::Lam(b) => {
            let (b2, cb) = eta_pass(b);
            if let Term::App(ref f, ref arg) = b2 {
                if matches!(arg.as_ref(), Term::Var(0)) && !f.has_free_at(0) {
                    return (f.drop_var(0), true);
                }
            }
            (Term::Lam(Box::new(b2)), cb)
        }
    }
}

/// Contract all η-redexes bottom-up in `nodes`, returning `Some(u)` ONLY when at least one
/// η-redex `λx. f x` (`x ∉ FV(f)`) was contracted.
pub fn eta_reduce_all(nodes: &[Node]) -> Option<Vec<Node>> {
    let t = nodes_to_term(nodes, 0, 0)?;
    let (red, changed) = eta_pass(&t);
    if !changed {
        return None;
    }
    term_to_nodes(&red)
}

/// Enumerate `(pre_k, reduced_nodes)` candidates for `pre_k = 0..=max_pre_k` leftmost-outermost
/// β-steps followed by complete bottom-up η-contraction (`eta_reduce_all`).
///
/// Only emits candidates where at least one η-redex was actually contracted.
pub fn eta_candidates(nodes: &[Node], max_pre_k: usize) -> Vec<(usize, Vec<Node>)> {
    let Some(mut cur) = nodes_to_term(nodes, 0, 0) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for pre_k in 0..=max_pre_k {
        let (red, changed) = eta_pass(&cur);
        if changed {
            if let Some(u_nodes) = term_to_nodes(&red) {
                out.push((pre_k, u_nodes));
            }
        }
        if pre_k == max_pre_k {
            break;
        }
        let Some(next) = lo_step(&cur) else {
            break;
        };
        if next.size() > MAX_TERM_NODES {
            break;
        }
        cur = next;
    }
    out
}

/// Pure-β `BEta` divergence wrapper certificate (`BEta <bits> <pre_k> <inner_div_cert>`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EtaCert {
    pub bits: String,
    pub pre_k: usize,
    pub inner_blc: String,
    pub inner_cert: String,
}

impl EtaCert {
    /// Format as a single-line `BEta` wire certificate for `lean/BlcVerifyExt.lean`.
    pub fn format_wire(&self) -> String {
        format!("BEta {} {} {}", self.bits, self.pre_k, self.inner_cert)
    }
}

/// Search `pre_k = 0..=max_pre_k` leftmost-outermost β-steps + `eta_reduce_all` and invoke
/// `prover_fn(&reduced_nodes, &inner_blc)` on each reduced candidate.
pub fn find_eta_div_nodes<F>(nodes: &[Node], max_pre_k: usize, mut prover_fn: F) -> Option<EtaCert>
where
    F: FnMut(&[Node], &str) -> Option<String>,
{
    let bits = blc::format_blc(nodes)?;
    for (pre_k, reduced) in eta_candidates(nodes, max_pre_k) {
        let Some(inner_blc) = blc::format_blc(&reduced) else {
            continue;
        };
        if let Some(inner_cert) = prover_fn(&reduced, &inner_blc) {
            return Some(EtaCert {
                bits,
                pre_k,
                inner_blc,
                inner_cert,
            });
        }
    }
    None
}

/// Convenience wrapper from a closed BLC bitstring.
pub fn find_eta_div_blc<F>(bits: &str, max_pre_k: usize, prover_fn: F) -> Option<EtaCert>
where
    F: FnMut(&[Node], &str) -> Option<String>,
{
    let nodes = blc::parse_blc(bits)?;
    find_eta_div_nodes(&nodes, max_pre_k, prover_fn)
}

/// Fast pure-β `BEta` wrapper delegating strictly-smaller η-reduced terms to fast atomic
/// divergence provers (`BA`/`BU`/`BNR`/`BWM`/`BBL`/`BCL`/`BPT`/`BIx`).
pub fn find_eta_div_default_nodes(nodes: &[Node], max_pre_k: usize) -> Option<EtaCert> {
    let orig_len = nodes.len();
    find_eta_div_nodes(nodes, max_pre_k, |sub, sub_blc| {
        if sub.len() >= orig_len {
            return None;
        }
        if let Some(c) = crate::rates::find_rate_nodes(sub, 6) {
            return Some(crate::tree_cert::TreeCert::Rate(c).format_blc(sub_blc));
        }
        if let Some(c) = crate::unitaries::find_unitary_nodes(sub, 4) {
            return Some(crate::tree_cert::TreeCert::Unitary(c).format_blc(sub_blc));
        }
        if let Some(c) = crate::word_machines::find_word_machine_nodes(sub) {
            return Some(c.format_blc(sub_blc));
        }
        if let Some(c) = crate::bohm_loop::find_bohm_loop_fast_nodes(sub) {
            return Some(c.format_blc(sub_blc));
        }
        if let Some(c) = crate::counter_loop::find_counter_loop_nodes(sub) {
            return Some(c.format_blc(sub_blc));
        }
        if let Some(c) = crate::pretrap::find_pretrap_nodes(sub, false) {
            return Some(c.format_blc(sub_blc));
        }
        if let Some(c) = crate::indexed_marks::find_indexed_mark_fast_nodes(sub) {
            return Some(c.format_blc(sub_blc));
        }
        None
    })
}
