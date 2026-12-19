//! Pure-beta ExponentStack (Lambweh Note 46) normalization prover and `BExp` emitter.
//!
//! Runs up to `max_cut = 40` weak-head beta reductions and checks whether the resulting spine
//! reduces via the symbolic `(A_i, B_i)` stack (`D = λy z. z (λw. y w y)`, `R t = λw. t w t`,
//! `A_i = R^i D`, `B_i = R^i (D D)`). Emits `BExp <bits> <cut>` accepted 1:1 by
//! `lean/Theory/ExponentStack.lean::verifyBlcExpStack`. `wasm32`-clean, zero floats.

use crate::fast::{self, TermOp};
use limb_codec::{blc, Node};

pub const MAX_CUT: usize = 40;
const MAX_ROUNDS: usize = 65;
const MAX_STACK_LEN: usize = 256;
const MAX_LETTER_DEPTH: usize = 64;
const MAX_WH_TERM_SIZE: usize = 4096;

/// Completed ExponentStack normalization witness, serializable as `BExp <bits> <cut>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExpStackProof {
    pub bits: String,
    pub cut: usize,
    pub rounds: usize,
    pub init_len: usize,
}

impl ExpStackProof {
    /// Format as an ASCII wire certificate line (`BExp <bits> <cut>`).
    pub fn to_wire(&self) -> String {
        format!("BExp {} {}", self.bits, self.cut)
    }
}

#[derive(Clone, PartialEq, Eq)]
enum Term {
    Var(u32),
    Lam(Box<Term>),
    App(Box<Term>, Box<Term>),
}

#[derive(Clone, PartialEq, Eq)]
enum Exp {
    Lit(u64),
    AddPow(Box<Exp>, Box<Exp>),
}

impl Exp {
    fn add_pow_opt(j: Exp, i: Exp) -> Exp {
        if let (Exp::Lit(jv), Exp::Lit(iv)) = (&j, &i) {
            if *iv <= 12 {
                if let Some(sum) = jv.checked_add(1u64 << *iv) {
                    return Exp::Lit(sum);
                }
            }
        }
        Exp::AddPow(Box::new(j), Box::new(i))
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Tag {
    A,
    B,
}

fn ops_to_term(ops: &[TermOp], pos: usize) -> Option<Term> {
    match *ops.get(pos)? {
        TermOp::Var(i) => Some(Term::Var(u32::try_from(i).ok()?)),
        TermOp::Lam => Some(Term::Lam(Box::new(ops_to_term(ops, pos + 1)?))),
        TermOp::App(jump) => Some(Term::App(
            Box::new(ops_to_term(ops, pos + 1)?),
            Box::new(ops_to_term(ops, pos + jump)?),
        )),
    }
}

fn shift_term(t: &Term, d: i32, cutoff: u32) -> Term {
    match t {
        Term::Var(i) => Term::Var(if *i >= cutoff {
            (*i as i32 + d) as u32
        } else {
            *i
        }),
        Term::Lam(b) => Term::Lam(Box::new(shift_term(b, d, cutoff + 1))),
        Term::App(f, a) => Term::App(
            Box::new(shift_term(f, d, cutoff)),
            Box::new(shift_term(a, d, cutoff)),
        ),
    }
}

fn subst_term(body: &Term, idx: u32, arg: &Term) -> Term {
    match body {
        Term::Var(i) if *i == idx => arg.clone(),
        Term::Var(i) if *i > idx => Term::Var(*i - 1),
        Term::Var(i) => Term::Var(*i),
        Term::Lam(b) => Term::Lam(Box::new(subst_term(b, idx + 1, &shift_term(arg, 1, 0)))),
        Term::App(f, a) => Term::App(
            Box::new(subst_term(f, idx, arg)),
            Box::new(subst_term(a, idx, arg)),
        ),
    }
}

fn term_size(t: &Term) -> usize {
    match t {
        Term::Var(_) => 1,
        Term::Lam(b) => 1 + term_size(b),
        Term::App(f, a) => 1 + term_size(f) + term_size(a),
    }
}

fn is_closed_at(t: &Term, depth: u32) -> bool {
    match t {
        Term::Var(i) => *i < depth,
        Term::Lam(b) => is_closed_at(b, depth + 1),
        Term::App(f, a) => is_closed_at(f, depth) && is_closed_at(a, depth),
    }
}

/// One weak-head beta contraction (mirrors `ExponentStack.lean::whPath`).
fn wh_step(t: &Term, max_size: usize) -> Option<Term> {
    let Term::App(f, a) = t else { return None };
    let res = match f.as_ref() {
        Term::Lam(b) => subst_term(b, 0, a),
        _ => Term::App(Box::new(wh_step(f, max_size)?), a.clone()),
    };
    (term_size(&res) <= max_size).then_some(res)
}

fn make_d_term() -> Term {
    let inner = Term::App(
        Box::new(Term::App(Box::new(Term::Var(2)), Box::new(Term::Var(0)))),
        Box::new(Term::Var(2)),
    );
    Term::Lam(Box::new(Term::Lam(Box::new(Term::App(
        Box::new(Term::Var(0)),
        Box::new(Term::Lam(Box::new(inner))),
    )))))
}

fn read_letter(t: &Term, d_term: &Term, dd_term: &Term) -> Option<(Tag, Exp)> {
    let mut cur = t;
    for depth in 0..MAX_LETTER_DEPTH {
        if cur == d_term {
            return Some((Tag::A, Exp::Lit(depth as u64)));
        }
        if cur == dd_term {
            return Some((Tag::B, Exp::Lit(depth as u64)));
        }
        let Term::Lam(body) = cur else { return None };
        let Term::App(left, right) = body.as_ref() else {
            return None;
        };
        let Term::App(x1, v0) = left.as_ref() else {
            return None;
        };
        if **v0 != Term::Var(0) || x1 != right || !is_closed_at(x1, 0) {
            return None;
        }
        cur = right.as_ref();
    }
    None
}

fn split_spine(t: &Term) -> (&Term, Vec<&Term>) {
    let mut args = Vec::new();
    let mut cur = t;
    while let Term::App(f, a) = cur {
        args.push(a.as_ref());
        cur = f.as_ref();
    }
    args.reverse();
    (cur, args)
}

fn run_stack(mut stack: Vec<(Tag, Exp)>) -> Option<usize> {
    for round in 0..MAX_ROUNDS {
        if stack.is_empty() {
            return None;
        }
        if stack.len() == 1 {
            return Some(round);
        }
        let (tag, idx) = stack[0].clone();
        match tag {
            Tag::B => {
                let Exp::Lit(k) = idx else { return None };
                let ku = usize::try_from(k).ok()?;
                if ku.checked_add(stack.len() - 2)?.checked_add(1)? > MAX_STACK_LEN {
                    return None;
                }
                let mut next = Vec::with_capacity(stack.len() + ku);
                next.push(stack[1].clone());
                next.push((Tag::A, Exp::Lit(1)));
                for j in 0..k {
                    next.push((Tag::B, Exp::Lit(j)));
                }
                next.extend_from_slice(&stack[2..]);
                stack = next;
            }
            Tag::A => {
                let (base, j) = stack[1].clone();
                if stack.len() == 2 {
                    return Some(round);
                }
                let y = (base, Exp::add_pow_opt(j, idx));
                let mut next = Vec::with_capacity(stack.len() - 1);
                next.push(stack[2].clone());
                next.push(y);
                next.extend_from_slice(&stack[3..]);
                stack = next;
            }
        }
    }
    None
}

fn prove_term(term: &Term, bits: String, max_cut: usize) -> Option<ExpStackProof> {
    let cap = max_cut.min(MAX_CUT);
    let d_term = make_d_term();
    let dd_term = Term::App(Box::new(d_term.clone()), Box::new(d_term.clone()));
    let mut cur = term.clone();
    for cut in 0..=cap {
        let (hd, args) = split_spine(&cur);
        if let Some(hl) = read_letter(hd, &d_term, &dd_term) {
            let mut stack = Vec::with_capacity(1 + args.len());
            stack.push(hl);
            if args.iter().all(|a| {
                read_letter(a, &d_term, &dd_term)
                    .map(|l| stack.push(l))
                    .is_some()
            }) {
                let init_len = stack.len();
                if let Some(rounds) = run_stack(stack) {
                    return Some(ExpStackProof {
                        bits,
                        cut,
                        rounds,
                        init_len,
                    });
                }
            }
        }
        cur = wh_step(&cur, MAX_WH_TERM_SIZE)?;
    }
    None
}

/// Prove full pure-beta normalization of a closed `Node` tree via ExponentStack (`max_cut = 40`).
pub fn prove_exponent_stack_nodes(tree: &[Node]) -> Option<ExpStackProof> {
    prove_exponent_stack_nodes_with_max_cut(tree, MAX_CUT)
}

/// Prove full pure-beta normalization of a closed `Node` tree with custom `max_cut`.
pub fn prove_exponent_stack_nodes_with_max_cut(
    tree: &[Node],
    max_cut: usize,
) -> Option<ExpStackProof> {
    let mut ops = Vec::new();
    fast::read_term(tree, 0, 0, &mut ops)?;
    prove_term(&ops_to_term(&ops, 0)?, blc::format_blc(tree)?, max_cut)
}

/// Prove full pure-beta normalization of a closed BLC bitstring via ExponentStack.
pub fn prove_exponent_stack_blc(bits: &str) -> Option<ExpStackProof> {
    prove_exponent_stack_nodes(&blc::parse_blc(bits)?)
}
