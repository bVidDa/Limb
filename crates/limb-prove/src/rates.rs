//! Affine rate-wrapper non-termination prover matching `lean/Theory/Rates.lean`.
//!
//! Searches for terms reducing (along head-spine beta steps, optionally under outer
//! lambdas and extra spine arguments) to `F F` where `F = λx. x^(p+1) (λy. z)` and
//! the exact abstract evaluator `eval_sym` proves `z` takes `a*r + b + 1` wrappers
//! for every positive outer rate `r + 1`. Every emitted [`RateCert`] is guaranteed
//! verifiable by `Limb.Theory.Rates.checkLine`.

use crate::schemes::{decode_term, SchemeTerm};
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

const MAX_TERM_NODES: usize = 512;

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
enum Cap {
    Z(usize),
    B(usize, usize),
}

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
enum Sym {
    Cap(Cap),
    X(usize),
    Y(usize, usize, usize, usize, usize, Cap),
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

/// Search for an affine-rate divergence certificate for closed natural rank `lid`.
pub fn find_rate(lid_rank: u64, max_steps: usize) -> Option<RateCert> {
    let (mut cur, mut pre) = (decode_term(lid_rank)?, Vec::new());
    for step in 0..=max_steps {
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
        if step == max_steps || !cur.fits_budget(MAX_TERM_NODES) {
            break;
        }
        let mut path = String::from("r");
        cur = head_step(&cur, &mut path)?;
        pre.push(path);
    }
    None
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
        for n in [0u64, 1, 2, 13, 17, 21_185, 951_705, 187_976_169] {
            assert!(find_rate(n, 6).is_none(), "must not prove LID {n}");
        }
    }
}
