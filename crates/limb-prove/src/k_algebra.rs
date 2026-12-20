//! General affine `K`-algebra normalizer synthesizer (wire tag `BKAlg`).
//!
//! Recognizes the 4-parameter pure-β combinator family `(mode, g, p, q, r)`:
//! - `G := λa. a^g (H a)`, `H a := λb. a^p (b (Psi b))`, `Psi b := λc. K^q (b (K^r c))`
//! - `root := (λa. a a) G` (`mode = 0`) or `G G` (`mode = 1`)
//!
//! Synthesizes a compact, topologically ordered `SymNode` DAG and certified reduction trace
//! matching `lean/Theory/KAlgebraNorm.lean` 1:1. Zero floats, `wasm32`-clean.

use limb_codec::{Node, APP};
use std::collections::HashMap;
use std::fmt::Write;

const MAX_NODES: usize = 16_384;
const MAX_STEPS: usize = 16_384;
const MAX_DEPTH: usize = 1_024;
const MAX_PARAM: usize = 8;
const CHUNK_SIZE: usize = 16;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Term {
    Var(u32),
    Lam(Box<Term>),
    App(Box<Term>, Box<Term>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SymNode {
    G,
    H(usize),
    Psi(usize),
    K(u64, usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StepRule {
    KRule,
    GApp(Vec<usize>),
    HAppK(Vec<usize>),
    HApp(usize, Vec<usize>),
    PsiApp(usize),
    KApp,
    PsiKApp,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertStep {
    pub f: usize,
    pub x: usize,
    pub r: usize,
    pub rule: StepRule,
}

/// Certified affine `K`-algebra normalizer witness matching `Theory.KAlgebraNorm`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KAlgebraCert {
    pub mode: usize,
    pub g: usize,
    pub p: usize,
    pub q: usize,
    pub r: usize,
    pub nodes: Vec<SymNode>,
    pub steps: Vec<CertStep>,
    pub root_step: usize,
    pub k_height: u64,
    pub pure_inner: usize,
}

impl KAlgebraCert {
    /// Formats this certificate as `BKAlg <bits> <payload>` matching `verifyBlcKAlgLine`.
    pub fn format_blc(&self, bits: &str) -> String {
        let mut out = String::new();
        let _ = write!(
            out,
            "BKAlg {bits} {} {} {} {} {} {} {} {}",
            self.mode,
            self.g,
            self.p,
            self.q,
            self.r,
            self.nodes.len(),
            self.steps.len(),
            self.root_step
        );
        for chunk in self.nodes.chunks(CHUNK_SIZE) {
            out.push(' ');
            for (i, nd) in chunk.iter().enumerate() {
                if i > 0 {
                    out.push(';');
                }
                match *nd {
                    SymNode::G => out.push('G'),
                    SymNode::H(a) => {
                        let _ = write!(out, "H{a}");
                    }
                    SymNode::Psi(b) => {
                        let _ = write!(out, "P{b}");
                    }
                    SymNode::K(n, x) => {
                        let _ = write!(out, "K{n}:{x}");
                    }
                }
            }
        }
        out.push_str(" |");
        for chunk in self.steps.chunks(CHUNK_SIZE) {
            out.push(' ');
            for (i, st) in chunk.iter().enumerate() {
                if i > 0 {
                    out.push(';');
                }
                match &st.rule {
                    StepRule::KRule => {
                        let _ = write!(out, "K{},{},{}", st.f, st.x, st.r);
                    }
                    StepRule::GApp(is) => {
                        let _ = write!(out, "G{},{},{}", st.f, st.x, st.r);
                        for j in is {
                            let _ = write!(out, ",{j}");
                        }
                    }
                    StepRule::HAppK(is) => {
                        let _ = write!(out, "A{},{},{}", st.f, st.x, st.r);
                        for j in is {
                            let _ = write!(out, ",{j}");
                        }
                    }
                    StepRule::HApp(i0, is) => {
                        let _ = write!(out, "H{},{},{},{i0}", st.f, st.x, st.r);
                        for j in is {
                            let _ = write!(out, ",{j}");
                        }
                    }
                    StepRule::PsiApp(i0) => {
                        let _ = write!(out, "P{},{},{},{i0}", st.f, st.x, st.r);
                    }
                    StepRule::KApp => {
                        let _ = write!(out, "D{},{},{}", st.f, st.x, st.r);
                    }
                    StepRule::PsiKApp => {
                        let _ = write!(out, "V{},{},{}", st.f, st.x, st.r);
                    }
                }
            }
        }
        out
    }

    /// Formats a Lean 4 `KAlgCert` expression verifying in pure kernel via `verifyKAlgCert`.
    pub fn format_lean_cert(&self) -> String {
        let mut node_exprs = Vec::with_capacity(self.nodes.len());
        let mut pures = Vec::with_capacity(self.nodes.len());
        let mut krules: Vec<Option<(i128, u64)>> = Vec::with_capacity(self.nodes.len());
        for (i, nd) in self.nodes.iter().enumerate() {
            match *nd {
                SymNode::G => {
                    node_exprs.push(".G".to_owned());
                    pures.push(true);
                    krules.push(Some((1, 1)));
                }
                SymNode::H(a) => {
                    node_exprs.push(format!("(.H {a})"));
                    if i == 0 {
                        pures.push(true);
                        krules.push(Some((1, 1)));
                    } else {
                        pures.push(pures[a]);
                        krules.push(krules[a].and_then(|(da, ma)| exp_h(self.p, da, ma)));
                    }
                }
                SymNode::Psi(b) => {
                    node_exprs.push(format!("(.Psi {b})"));
                    pures.push(pures[b]);
                    krules.push(krules[b].and_then(|(db, mb)| exp_psi(self.q, self.r, db, mb)));
                }
                SymNode::K(n, x) => {
                    node_exprs.push(format!("(.K {n} {x})"));
                    pures.push(false);
                    krules.push(None);
                }
            }
        }
        let pure_exprs: Vec<String> = pures
            .iter()
            .map(|&b| if b { "true" } else { "false" }.to_owned())
            .collect();
        let krule_exprs: Vec<String> = krules
            .iter()
            .map(|k| match k {
                None => "none".to_owned(),
                Some((d, m)) => {
                    if *d < 0 {
                        format!("(some (({d}), {m}))")
                    } else {
                        format!("(some ({d}, {m}))")
                    }
                }
            })
            .collect();
        let step_exprs: Vec<String> = self
            .steps
            .iter()
            .map(|st| {
                let rule_s = match &st.rule {
                    StepRule::KRule => ".kRule".to_owned(),
                    StepRule::GApp(is) => format!(".gApp [{}]", join_usizes(is)),
                    StepRule::HAppK(is) => format!(".hAppK [{}]", join_usizes(is)),
                    StepRule::HApp(i0, is) => format!(".hApp {i0} [{}]", join_usizes(is)),
                    StepRule::PsiApp(i0) => format!(".psiApp {i0}"),
                    StepRule::KApp => ".kApp".to_owned(),
                    StepRule::PsiKApp => ".psiKApp".to_owned(),
                };
                format!("⟨{}, {}, {}, {rule_s}⟩", st.f, st.x, st.r)
            })
            .collect();
        format!(
            "⟨{}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}⟩",
            self.mode,
            self.g,
            self.p,
            self.q,
            self.r,
            self.nodes.len(),
            self.steps.len(),
            self.root_step,
            build_binmap(&node_exprs, ".G"),
            build_binmap(&pure_exprs, "false"),
            build_binmap(&krule_exprs, "none"),
            build_binmap(&step_exprs, "⟨0, 0, 0, .kRule⟩"),
        )
    }
}

fn join_usizes(xs: &[usize]) -> String {
    let mut s = String::new();
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        let _ = write!(s, "{x}");
    }
    s
}

fn build_binmap(arr: &[String], default: &str) -> String {
    if arr.is_empty() {
        return format!("(.leaf {default})");
    }
    if arr.len() == 1 {
        return format!("(.leaf {})", arr[0]);
    }
    let evens: Vec<String> = arr.iter().step_by(2).cloned().collect();
    let odds: Vec<String> = arr.iter().skip(1).step_by(2).cloned().collect();
    format!(
        "(.node {} {})",
        build_binmap(&evens, default),
        build_binmap(&odds, default)
    )
}

fn nodes_to_term(nodes: &[Node], idx: usize, depth: u64) -> Option<Term> {
    if nodes.len() > 256 {
        return None;
    }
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

fn is_omega(t: &Term) -> bool {
    matches!(
        t,
        Term::Lam(b) if matches!(b.as_ref(), Term::App(f, a) if matches!((f.as_ref(), a.as_ref()), (Term::Var(0), Term::Var(0))))
    )
}

/// Unwraps `k` right-associated applications of `Var(var_idx)` (`<= max_k`).
fn unwrap_app_pow(mut t: &Term, var_idx: u32, max_k: usize) -> (usize, &Term) {
    let mut k = 0;
    while k < max_k {
        if let Term::App(f, a) = t {
            if matches!(f.as_ref(), Term::Var(v) if *v == var_idx) {
                k += 1;
                t = a;
                continue;
            }
        }
        break;
    }
    (k, t)
}

/// Unwraps consecutive `Lam` binders (`<= max_k`).
fn unwrap_lams(mut t: &Term, max_k: usize) -> (usize, &Term) {
    let mut k = 0;
    while k < max_k {
        if let Term::Lam(b) = t {
            k += 1;
            t = b;
            continue;
        }
        break;
    }
    (k, t)
}

/// Matches `(mode, g, p, q, r)` for the `KAlgebraNorm` combinator skeleton.
fn match_skeleton(root: &Term) -> Option<(usize, usize, usize, usize, usize)> {
    let Term::App(rf, ra) = root else {
        return None;
    };
    let (mode, g_term) = if is_omega(rf) {
        (0, ra.as_ref())
    } else if rf == ra {
        (1, ra.as_ref())
    } else {
        return None;
    };
    let Term::Lam(g_body) = g_term else {
        return None;
    };
    let (g, h_term) = unwrap_app_pow(g_body, 0, MAX_PARAM);
    if g == 0 {
        return None;
    }
    let Term::Lam(h_body) = h_term else {
        return None;
    };
    let (p, h_tail) = unwrap_app_pow(h_body, 1, MAX_PARAM);
    let Term::App(hv, psi_term) = h_tail else {
        return None;
    };
    if !matches!(hv.as_ref(), Term::Var(0)) {
        return None;
    }
    let Term::Lam(psi_body) = psi_term.as_ref() else {
        return None;
    };
    let (q, psi_app) = unwrap_lams(psi_body, MAX_PARAM);
    let Term::App(pf, pa) = psi_app else {
        return None;
    };
    let expected_b = u32::try_from(1 + q).ok()?;
    if !matches!(pf.as_ref(), Term::Var(v) if *v == expected_b) {
        return None;
    }
    let (r, psi_leaf) = unwrap_lams(pa, MAX_PARAM);
    let expected_c = u32::try_from(q + r).ok()?;
    if !matches!(psi_leaf, Term::Var(v) if *v == expected_c) {
        return None;
    }
    Some((mode, g, p, q, r))
}

fn exp_h(p: usize, da: i128, ma: u64) -> Option<(i128, u64)> {
    if p == 0 {
        return Some((1, 1));
    }
    let pi = i128::try_from(p).ok()?;
    let d = pi.checked_mul(da)?.checked_add(1)?;
    let ma1 = i128::from(ma).checked_add(1)?;
    let m2 = ma1.checked_add((pi - 1).checked_mul(da)?)?;
    let mm = ma1.max(m2);
    Some((d, u64::try_from(mm).ok()?))
}

fn exp_psi(q: usize, r: usize, db: i128, mb: u64) -> Option<(i128, u64)> {
    let qi = i128::try_from(q).ok()?;
    let ri = i128::try_from(r).ok()?;
    let d = db.checked_sub(qi)?.checked_sub(ri)?;
    let mm = mb.saturating_sub(r as u64);
    Some((d, mm))
}

struct Synth {
    g: usize,
    p: usize,
    q: usize,
    r: usize,
    nodes: Vec<SymNode>,
    node_id: HashMap<SymNode, usize>,
    k_cache: Vec<Option<(i128, u64)>>,
    pure_cache: Vec<bool>,
    steps: Vec<CertStep>,
    step_idx: HashMap<(usize, usize), usize>,
}

impl Synth {
    fn new(g: usize, p: usize, q: usize, r: usize) -> Self {
        let mut node_id = HashMap::new();
        node_id.insert(SymNode::G, 0);
        Self {
            g,
            p,
            q,
            r,
            nodes: vec![SymNode::G],
            node_id,
            k_cache: vec![Some((1, 1))],
            pure_cache: vec![true],
            steps: Vec::new(),
            step_idx: HashMap::new(),
        }
    }

    fn intern(&mut self, nd: SymNode) -> Option<usize> {
        if let Some(&id) = self.node_id.get(&nd) {
            return Some(id);
        }
        if self.nodes.len() >= MAX_NODES {
            return None;
        }
        let id = self.nodes.len();
        let (pv, kv) = match nd {
            SymNode::G => (true, Some((1, 1))),
            SymNode::H(a) => (
                self.pure_cache[a],
                self.k_cache[a].and_then(|(da, ma)| exp_h(self.p, da, ma)),
            ),
            SymNode::Psi(b) => (
                self.pure_cache[b],
                self.k_cache[b].and_then(|(db, mb)| exp_psi(self.q, self.r, db, mb)),
            ),
            SymNode::K(_, _) => (false, None),
        };
        self.nodes.push(nd);
        self.node_id.insert(nd, id);
        self.pure_cache.push(pv);
        self.k_cache.push(kv);
        Some(id)
    }

    fn mk_k(&mut self, n: u64, x: usize) -> Option<usize> {
        if n == 0 {
            return Some(x);
        }
        if let SymNode::K(n2, bx) = self.nodes[x] {
            let sum = n.checked_add(n2)?;
            return self.intern(SymNode::K(sum, bx));
        }
        self.intern(SymNode::K(n, x))
    }

    fn eval_app(&mut self, f: usize, x: usize, depth: usize) -> Option<(usize, usize)> {
        if depth > MAX_DEPTH || self.steps.len() >= MAX_STEPS {
            return None;
        }
        if let Some(&idx) = self.step_idx.get(&(f, x)) {
            return Some((self.steps[idx].r, idx));
        }
        let nf = self.nodes[f];
        let nx = self.nodes[x];
        let (res, rule) = if let SymNode::K(n, y) = nf {
            if n == 0 {
                return None;
            }
            (self.mk_k(n - 1, y)?, StepRule::KApp)
        } else if let (SymNode::K(m, bx), Some((d, mm))) = (nx, self.k_cache[f]) {
            if m >= mm {
                let rn = i128::from(m).checked_sub(d)?;
                let r_u64 = u64::try_from(rn).ok()?;
                (self.mk_k(r_u64, bx)?, StepRule::KRule)
            } else {
                self.eval_non_krule(f, x, nf, nx, depth)?
            }
        } else {
            self.eval_non_krule(f, x, nf, nx, depth)?
        };
        if self.steps.len() >= MAX_STEPS {
            return None;
        }
        let idx = self.steps.len();
        self.steps.push(CertStep { f, x, r: res, rule });
        self.step_idx.insert((f, x), idx);
        Some((res, idx))
    }

    fn eval_non_krule(
        &mut self,
        _f: usize,
        x: usize,
        nf: SymNode,
        nx: SymNode,
        depth: usize,
    ) -> Option<(usize, StepRule)> {
        match nf {
            SymNode::G => {
                let mut cur = self.intern(SymNode::H(x))?;
                let mut is = Vec::with_capacity(self.g);
                for _ in 0..self.g {
                    let (nxt, idx) = self.eval_app(x, cur, depth + 1)?;
                    cur = nxt;
                    is.push(idx);
                }
                Some((cur, StepRule::GApp(is)))
            }
            SymNode::H(a) => {
                if let SymNode::K(m, bx) = nx {
                    if m == 0 {
                        return None;
                    }
                    let mut cur = self.mk_k(m - 1, bx)?;
                    let mut is = Vec::with_capacity(self.p);
                    for _ in 0..self.p {
                        let (nxt, idx) = self.eval_app(a, cur, depth + 1)?;
                        cur = nxt;
                        is.push(idx);
                    }
                    Some((cur, StepRule::HAppK(is)))
                } else {
                    let px = self.intern(SymNode::Psi(x))?;
                    let (mut cur, i0) = self.eval_app(x, px, depth + 1)?;
                    let mut is = Vec::with_capacity(self.p);
                    for _ in 0..self.p {
                        let (nxt, idx) = self.eval_app(a, cur, depth + 1)?;
                        cur = nxt;
                        is.push(idx);
                    }
                    Some((cur, StepRule::HApp(i0, is)))
                }
            }
            SymNode::Psi(b) => {
                if let SymNode::K(nb, bb) = self.nodes[b] {
                    if nb == 0 {
                        return None;
                    }
                    let h = u64::try_from(self.q).ok()?.checked_add(nb - 1)?;
                    Some((self.mk_k(h, bb)?, StepRule::PsiKApp))
                } else {
                    let kx = self.mk_k(u64::try_from(self.r).ok()?, x)?;
                    let (r0, i0) = self.eval_app(b, kx, depth + 1)?;
                    let res = self.mk_k(u64::try_from(self.q).ok()?, r0)?;
                    Some((res, StepRule::PsiApp(i0)))
                }
            }
            SymNode::K(_, _) => None,
        }
    }
}

/// Attempts to prove `HasNormalForm` via an affine `K`-algebra DAG certificate.
pub fn prove_k_algebra_nodes(tree: &[Node]) -> Option<KAlgebraCert> {
    let root = nodes_to_term(tree, 0, 0)?;
    let (mode, g, p, q, r) = match_skeleton(&root)?;
    let mut synth = Synth::new(g, p, q, r);
    let (res_id, root_step) = synth.eval_app(0, 0, 0)?;
    let (k_height, pure_inner) = match synth.nodes[res_id] {
        SymNode::K(n, inner) if synth.pure_cache[inner] => (n, inner),
        _ if synth.pure_cache[res_id] => (0, res_id),
        _ => return None,
    };
    Some(KAlgebraCert {
        mode,
        g,
        p,
        q,
        r,
        nodes: synth.nodes,
        steps: synth.steps,
        root_step,
        k_height,
        pure_inner,
    })
}
