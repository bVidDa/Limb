//! Open-Wrapper Repeated-Application `K`-Peel Divergence prover (`BAR`).
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, deterministic, zero per-LID hardcoding.
//! Mirrors `lean/Theory/AppRepPeel.lean`: detects terms that head-reduce in `pre_k` steps to
//! `P(D, n0) P(D, n0)` where `P(D, n) = \x. x D (\_. x)^n` (`D` closed under 1 binder), and whose
//! symbolic body `D[P] D[D[P]]` head-reduces in `loop_k` steps to `Q(P) (K Q(P)) Q(P) ...`
//! where `Q(z) = \x. z x (\_. x)`.

use limb_codec::{Node, APP};
use std::sync::Arc;

const MAX_PRE_STEPS: usize = 12;
const MAX_LOOP_STEPS: usize = 40;
const MAX_SUBST_BUDGET: usize = 8_000;
const MAX_TERM_SIZE: usize = 2_000;

/// Verified `BAR` divergence certificate accepted by
/// `Limb.Theory.AppRepPeel.verifyBlcBarLine`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AppRepPeelCert {
    pub d_blc: String,
    pub pre_k: usize,
    pub n0: usize,
    pub loop_k: usize,
}

impl AppRepPeelCert {
    /// Format into the canonical `BAR` wire line: `BAR <bits> <D_blc> <preK> <n0> <loopK>`.
    pub fn format_blc(&self, bits: &str) -> String {
        format!(
            "BAR {bits} {} {} {} {}",
            self.d_blc, self.pre_k, self.n0, self.loop_k
        )
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ATerm {
    Var(usize),
    PVar,
    Lam(Arc<ATerm>),
    App(Arc<ATerm>, Arc<ATerm>),
}

impl ATerm {
    fn from_nodes(nodes: &[Node]) -> Option<Self> {
        fn go(nodes: &[Node], idx: usize, depth: u64) -> Option<ATerm> {
            let n = nodes.get(idx)?;
            let d_in = depth.checked_add(n.k)?;
            let mut t = if n.v == APP {
                let f = go(nodes, idx + 1, d_in)?;
                let a = go(nodes, n.right, d_in)?;
                ATerm::App(Arc::new(f), Arc::new(a))
            } else {
                if n.v >= d_in {
                    return None;
                }
                ATerm::Var((d_in - 1 - n.v) as usize)
            };
            for _ in 0..n.k {
                t = ATerm::Lam(Arc::new(t));
            }
            Some(t)
        }
        if nodes.is_empty() {
            return None;
        }
        go(nodes, 0, 0)
    }

    fn size(&self) -> usize {
        match self {
            ATerm::Var(_) | ATerm::PVar => 1,
            ATerm::Lam(b) => 1 + b.size(),
            ATerm::App(f, a) => 1 + f.size() + a.size(),
        }
    }

    fn closed(&self, d: usize) -> bool {
        match self {
            ATerm::Var(i) => *i < d,
            ATerm::PVar => false,
            ATerm::Lam(b) => b.closed(d + 1),
            ATerm::App(f, a) => f.closed(d) && a.closed(d),
        }
    }

    fn encode_open_blc(&self) -> String {
        fn go(t: &ATerm, out: &mut String) {
            match t {
                ATerm::Var(i) => {
                    for _ in 0..=*i {
                        out.push('1');
                    }
                    out.push('0');
                }
                ATerm::PVar => {}
                ATerm::Lam(b) => {
                    out.push_str("00");
                    go(b, out);
                }
                ATerm::App(f, a) => {
                    out.push_str("01");
                    go(f, out);
                    go(a, out);
                }
            }
        }
        let mut out = String::new();
        go(self, &mut out);
        out
    }
}

fn lift(t: &ATerm, cut: usize) -> ATerm {
    match t {
        ATerm::Var(i) => ATerm::Var(if *i < cut { *i } else { *i + 1 }),
        ATerm::PVar => ATerm::PVar,
        ATerm::Lam(b) => ATerm::Lam(Arc::new(lift(b, cut + 1))),
        ATerm::App(f, a) => ATerm::App(Arc::new(lift(f, cut)), Arc::new(lift(a, cut))),
    }
}

fn subst_capped(t: &ATerm, k: usize, u: &ATerm, budget: &mut usize) -> Option<ATerm> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    match t {
        ATerm::Var(i) if *i < k => Some(ATerm::Var(*i)),
        ATerm::Var(i) if *i == k => {
            let sz = u.size();
            if sz > *budget {
                return None;
            }
            *budget -= sz;
            Some(u.clone())
        }
        ATerm::Var(i) => Some(ATerm::Var(*i - 1)),
        ATerm::PVar => Some(ATerm::PVar),
        ATerm::Lam(b) => {
            let ul = lift(u, 0);
            Some(ATerm::Lam(Arc::new(subst_capped(b, k + 1, &ul, budget)?)))
        }
        ATerm::App(f, a) => Some(ATerm::App(
            Arc::new(subst_capped(f, k, u, budget)?),
            Arc::new(subst_capped(a, k, u, budget)?),
        )),
    }
}

fn head_step(t: &ATerm) -> Option<ATerm> {
    match t {
        ATerm::App(f, a) => {
            if let ATerm::Lam(b) = f.as_ref() {
                let mut bgt = MAX_SUBST_BUDGET;
                return subst_capped(b, 0, a, &mut bgt);
            }
            let f2 = head_step(f)?;
            Some(ATerm::App(Arc::new(f2), a.clone()))
        }
        _ => None,
    }
}

fn is_k_var1(t: &ATerm) -> bool {
    matches!(t, ATerm::Lam(b) if matches!(b.as_ref(), ATerm::Var(1)))
}

fn build_step_q() -> ATerm {
    // \x. (P x) (\_. x)
    ATerm::Lam(Arc::new(ATerm::App(
        Arc::new(ATerm::App(
            Arc::new(ATerm::PVar),
            Arc::new(ATerm::Var(0)),
        )),
        Arc::new(ATerm::Lam(Arc::new(ATerm::Var(1)))),
    )))
}

/// Extract `(D, n0)` if `cur == app p p` where `p = \x. applyArgs (x D) [(\_. x)^n0]` and `closed 1 D`.
fn match_app_rep_self(cur: &ATerm) -> Option<(&ATerm, usize)> {
    let ATerm::App(f, a) = cur else { return None };
    if f != a {
        return None;
    }
    let ATerm::Lam(b) = f.as_ref() else {
        return None;
    };
    let mut body = b.as_ref();
    let mut n0 = 0usize;
    while let ATerm::App(bf, ba) = body {
        if is_k_var1(ba) {
            body = bf.as_ref();
            n0 += 1;
        } else {
            break;
        }
    }
    let ATerm::App(hd, d) = body else {
        return None;
    };
    if matches!(hd.as_ref(), ATerm::Var(0)) && d.closed(1) {
        Some((d.as_ref(), n0))
    } else {
        None
    }
}

fn verify_symbolic_loop(d: &ATerm) -> Option<usize> {
    let mut bgt = MAX_SUBST_BUDGET;
    let dp = subst_capped(d, 0, &ATerm::PVar, &mut bgt)?;
    let ddp = subst_capped(d, 0, &dp, &mut bgt)?;
    let step_q = build_step_q();
    let k_step_q = ATerm::Lam(Arc::new(step_q.clone()));

    let mut head = dp;
    let mut stk = vec![ddp];
    for loop_k in 1..=MAX_LOOP_STEPS {
        while let ATerm::App(f, a) = head {
            stk.insert(0, (*a).clone());
            head = (*f).clone();
        }
        if let ATerm::Lam(b) = head {
            if stk.is_empty() {
                return None;
            }
            let arg = stk.remove(0);
            let mut sb = MAX_SUBST_BUDGET;
            head = subst_capped(&b, 0, &arg, &mut sb)?;
        } else {
            return None;
        }
        if head.size() > MAX_TERM_SIZE || stk.len() > 64 {
            return None;
        }
        while let ATerm::App(f, a) = head {
            stk.insert(0, (*a).clone());
            head = (*f).clone();
        }
        if head == step_q && stk.len() >= 2 && stk[0] == k_step_q && stk[1] == step_q {
            return Some(loop_k);
        }
    }
    None
}

/// Search for a verified `BAR` divergence proof on a decoded `Node` tape.
pub fn find_app_rep_peel_nodes(tree: &[Node]) -> Option<AppRepPeelCert> {
    let mut cur = ATerm::from_nodes(tree)?;
    for pre_k in 0..=MAX_PRE_STEPS {
        if cur.size() > MAX_TERM_SIZE {
            return None;
        }
        if let Some((d, n0)) = match_app_rep_self(&cur) {
            if let Some(loop_k) = verify_symbolic_loop(d) {
                return Some(AppRepPeelCert {
                    d_blc: d.encode_open_blc(),
                    pre_k,
                    n0,
                    loop_k,
                });
            }
        }
        cur = head_step(&cur)?;
    }
    None
}
