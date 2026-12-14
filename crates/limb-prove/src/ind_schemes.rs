//! Inductive parametric divergence scheme prover (`IH` & `IR`) matching `lean/Theory/IndSchemes.lean`.
//! Pure Rust, `wasm32`-clean, zero floats, zero new crates.

use crate::counter_ir::{extract_counter_ir_nodes, ExtractOpts, ModelKind, TraceProfile};
use crate::rates::nodes_to_term;
use crate::schemes::{decode_term, SchemeTerm};
use limb_codec::Node;
use std::collections::HashSet;
use SchemeTerm::{App as SApp, Lam as SLam, Var as SVar};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IndMode {
    H,
    R,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Lin {
    pub a: usize,
    pub b: usize,
}
impl Lin {
    pub const fn eval(self, n: usize) -> usize {
        self.a * n + self.b
    }
    pub const fn comp(self, k: Self) -> Self {
        Self {
            a: self.a * k.a,
            b: self.a * k.b + self.b,
        }
    }
}
const fn lin(a: usize, b: usize) -> Lin {
    Lin { a, b }
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Tmpl {
    Var(usize),
    Lam(Box<Tmpl>),
    App(Box<Tmpl>, Box<Tmpl>),
    Rep(usize, Lin, Box<Tmpl>),
}
use Tmpl::{App, Lam, Rep, Var};
fn lam(b: Tmpl) -> Tmpl {
    Lam(Box::new(b))
}
fn app(f: Tmpl, a: Tmpl) -> Tmpl {
    App(Box::new(f), Box::new(a))
}
fn rep(c: usize, l: Lin, b: Tmpl) -> Tmpl {
    Rep(c, l, Box::new(b))
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum IndOp {
    B(String),
    H(String),
    U(String),
    F(String, usize),
    Z(String, Option<usize>),
    S(String, Option<Lin>),
    M(String, usize, Lin),
    C(String, usize),
}
/// Inductive macro-lemma (`base1_ops == None` => `I1`/`Nat.rec`, `Some` => `I2`/`Nat.strongRecOn`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RuleSpec {
    pub strict: bool,
    pub arity: usize,
    pub lhs: Tmpl,
    pub rhs: Tmpl,
    pub base0_ops: Vec<IndOp>,
    pub base1_ops: Option<Vec<IndOp>>,
    pub step_ops: Vec<IndOp>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IndSchemeCert {
    pub lid: u64,
    pub mode: IndMode,
    pub pre: Vec<String>,
    pub required: String,
    pub left: String,
    pub ctxs: Vec<String>,
    pub rules: Vec<RuleSpec>,
    pub state: Tmpl,
    pub n0: usize,
    pub step: Lin,
    pub ops: Vec<IndOp>,
    pub pos: String,
}

fn fmt_tmpl(t: &Tmpl) -> String {
    match t {
        Var(i) => format!("v{i}"),
        Lam(b) => format!("l{}", fmt_tmpl(b)),
        App(f, a) => format!("a{}{}", fmt_tmpl(f), fmt_tmpl(a)),
        Rep(ci, l, b) => format!("r{ci}:{}:{}:{}", l.a, l.b, fmt_tmpl(b)),
    }
}
fn fmt_ops(ops: &[IndOp]) -> String {
    if ops.is_empty() {
        return "-".into();
    }
    ops.iter()
        .map(|op| match op {
            IndOp::B(p) => format!("b:{p}"),
            IndOp::H(p) => format!("h:{p}"),
            IndOp::U(p) => format!("u:{p}"),
            IndOp::F(p, c) => format!("f:{p}:{c}"),
            IndOp::Z(p, None) => format!("z:{p}"),
            IndOp::Z(p, Some(c)) => format!("z:{p}:{c}"),
            IndOp::S(p, None) => format!("s:{p}"),
            IndOp::S(p, Some(l)) => format!("s:{p}:{}:{}", l.a, l.b),
            IndOp::M(p, r, k) => format!("m:{p}:{r}:{}:{}", k.a, k.b),
            IndOp::C(p, i) => format!("c:{p}:{i}"),
        })
        .collect::<Vec<_>>()
        .join(",")
}
impl IndSchemeCert {
    fn fmt_with(&self, head: &str) -> String {
        let j = |xs: &[String], s: &str| {
            if xs.is_empty() {
                "-".into()
            } else {
                xs.join(s)
            }
        };
        let rs: Vec<_> = self
            .rules
            .iter()
            .map(|r| {
                let (l, rh, b0, st) = (
                    fmt_tmpl(&r.lhs),
                    fmt_tmpl(&r.rhs),
                    fmt_ops(&r.base0_ops),
                    fmt_ops(&r.step_ops),
                );
                let s = usize::from(r.strict);
                match &r.base1_ops {
                    None => format!("I1|{s}|{}|{l}|{rh}|{b0}|{st}", r.arity),
                    Some(b1) => format!("I2|{s}|{}|{l}|{rh}|{b0}|{}|{st}", r.arity, fmt_ops(b1)),
                }
            })
            .collect();
        let (st, op) = (fmt_tmpl(&self.state), fmt_ops(&self.ops));
        format!(
            "{head} {} {} {} {} {} {st} {} {}:{} {op} {}",
            j(&self.pre, ","),
            self.required,
            self.left,
            j(&self.ctxs, ","),
            j(&rs, ";"),
            self.n0,
            self.step.a,
            self.step.b,
            self.pos
        )
    }
    pub fn format_lean(&self) -> String {
        let t = if self.mode == IndMode::H { "IH" } else { "IR" };
        self.fmt_with(&format!("{t} {}", self.lid))
    }
    pub fn format_blc(&self, blc: &str) -> String {
        let t = if self.mode == IndMode::H { "H" } else { "R" };
        self.fmt_with(&format!("BInd {t} {blc}"))
    }
}
pub fn format_ind_scheme_batch(certs: &[IndSchemeCert]) -> String {
    certs
        .iter()
        .map(|c| format!("{}\n", c.format_lean()))
        .collect()
}

fn from_scheme(t: &SchemeTerm) -> Tmpl {
    match t {
        SVar(i) => Var(*i),
        SLam(b) => lam(from_scheme(b)),
        SApp(f, a) => app(from_scheme(f), from_scheme(a)),
    }
}

// Exact mirror of `lean/Theory/IndSchemes.lean`

impl Tmpl {
    fn size(&self) -> usize {
        match self {
            Var(_) => 1,
            Lam(b) | Rep(_, _, b) => 1 + b.size(),
            App(f, a) => 1 + f.size() + a.size(),
        }
    }
    fn valid(&self, ctxs: &[Self], d: Option<usize>) -> bool {
        match self {
            Var(i) => d.is_none_or(|lim| *i < lim),
            Lam(b) => b.valid(ctxs, d.map(|x| x + 1)),
            App(f, a) => f.valid(ctxs, d) && a.valid(ctxs, d),
            Rep(ci, _, b) => {
                ctxs.get(*ci).is_some_and(|c| c.valid(&[], Some(1))) && b.valid(ctxs, d)
            }
        }
    }
    fn eval(&self, ctxs: &[Self], n: usize) -> Option<Self> {
        match self {
            Var(i) => Some(Var(*i)),
            Lam(b) => Some(lam(b.eval(ctxs, n)?)),
            App(f, a) => Some(app(f.eval(ctxs, n)?, a.eval(ctxs, n)?)),
            Rep(ci, l, b) => {
                let (c, base, k) = (ctxs.get(*ci)?, b.eval(ctxs, n)?, l.eval(n));
                (k <= 64).then(|| (0..k).fold(base, |x, _| c.subst(0, &x)))
            }
        }
    }
    fn map_var(&self, d: usize, f: &dyn Fn(usize, usize) -> Option<Self>) -> Option<Self> {
        match self {
            Var(i) => f(d, *i),
            Lam(b) => Some(lam(b.map_var(d + 1, f)?)),
            App(fn_, a) => Some(app(fn_.map_var(d, f)?, a.map_var(d, f)?)),
            Rep(ci, l, b) => Some(rep(*ci, *l, b.map_var(d, f)?)),
        }
    }
    fn shift(&self, sh: usize, cut: usize) -> Self {
        self.map_var(cut, &|c, i| Some(Var(if i < c { i } else { i + sh })))
            .unwrap()
    }
    fn subst(&self, k: usize, u: &Self) -> Self {
        self.map_var(k, &|d, i| {
            Some(if i < d {
                Var(i)
            } else if i == d {
                u.shift(d - k, 0)
            } else {
                Var(i - 1)
            })
        })
        .unwrap()
    }
    fn inst(&self, sig: &[Self]) -> Self {
        self.map_var(0, &|d, i| {
            Some(if i < d {
                Var(i)
            } else {
                sig.get(i - d).map_or(Var(i), |u| u.shift(d, 0))
            })
        })
        .unwrap()
    }
    fn unlift(&self, cut: usize, sh: usize) -> Option<Self> {
        self.map_var(cut, &|c, i| {
            (i < c)
                .then_some(Var(i))
                .or_else(|| (i >= c + sh).then(|| Var(i - sh)))
        })
    }
    fn subst_n(&self, k: Lin) -> Self {
        match self {
            Var(i) => Var(*i),
            Lam(b) => lam(b.subst_n(k)),
            App(f, a) => app(f.subst_n(k), a.subst_n(k)),
            Rep(ci, l, b) => rep(*ci, l.comp(k), b.subst_n(k)),
        }
    }
    fn neutral(&self) -> bool {
        matches!(self, Var(_)) || matches!(self, App(f, _) if f.neutral())
    }
    fn at_bits(&self, bits: &[bool], focus: bool) -> Option<&Self> {
        match (bits.split_first(), self) {
            (None, _) => Some(self),
            (Some((false, q)), Lam(b)) if focus => b.at_bits(q, true),
            (Some((false, q)), App(f, _)) if !focus || f.neutral() => f.at_bits(q, focus),
            (Some((true, q)), App(f, a)) if focus && f.neutral() => a.at_bits(q, true),
            _ => None,
        }
    }
    fn head_beta(&self) -> Option<String> {
        let (mut cur, mut p) = (self, String::from("r"));
        while let App(f, _) = cur {
            if matches!(f.as_ref(), Lam(_)) {
                return Some(p);
            }
            p.push('0');
            cur = f;
        }
        None
    }
}

type Rule = (bool, usize, Tmpl, Tmpl);
fn match_hole(d: usize, pat: &Tmpl, sub: &Tmpl) -> Option<Tmpl> {
    match (pat, sub) {
        (Var(i), s) => (*i == d).then(|| s.unlift(0, d)).flatten(),
        (Lam(pb), Lam(sb)) => match_hole(d + 1, pb, sb),
        (App(pf, pa), App(sf, sa)) => match_hole(d, pf, sf).or_else(|| match_hole(d, pa, sa)),
        _ => None,
    }
}
fn match_aux(d: usize, env: &mut [Option<Tmpl>], pat: &Tmpl, sub: &Tmpl) -> bool {
    match (pat, sub) {
        (Var(i), s) if *i < d => s == &Var(*i),
        (Var(i), s) => s.unlift(0, d).is_some_and(|u| match env.get_mut(i - d) {
            Some(sl @ None) => {
                *sl = Some(u);
                true
            }
            Some(Some(p)) => *p == u,
            None => false,
        }),
        (Lam(pb), Lam(sb)) => match_aux(d + 1, env, pb, sb),
        (App(pf, pa), App(sf, sa)) => match_aux(d, env, pf, sf) && match_aux(d, env, pa, sa),
        (Rep(pc, pl, pb), Rep(sc, sl, sb)) if pc == sc && pl == sl => match_aux(d, env, pb, sb),
        _ => false,
    }
}
fn match_rule(ctxs: &[Tmpl], arity: usize, lhs: &Tmpl, sub: &Tmpl) -> Option<Vec<Tmpl>> {
    let mut env = vec![None; arity];
    let sig =
        match_aux(0, &mut env, lhs, sub).then(|| env.into_iter().collect::<Option<Vec<_>>>())??;
    (sig.len() == arity && sig.iter().all(|u| u.valid(ctxs, None)) && lhs.inst(&sig) == *sub)
        .then_some(sig)
}
fn parse_bits(s: &str) -> Option<Vec<bool>> {
    s.strip_prefix('r')?
        .bytes()
        .map(|b| (b == b'0' || b == b'1').then_some(b == b'1'))
        .collect()
}
fn fold_once(ctxs: &[Tmpl], ci: usize, t: &Tmpl, only_rep: bool) -> Option<Tmpl> {
    let c = ctxs.get(ci).filter(|c| c.valid(&[], Some(1)))?;
    let inn = match_hole(0, c, t).filter(|x| x.valid(ctxs, None) && c.subst(0, x) == *t)?;
    match inn {
        Rep(c2, l, b) if c2 == ci => Some(Rep(ci, lin(l.a, l.b + 1), b)),
        x if !only_rep => Some(rep(ci, lin(0, 1), x)),
        _ => None,
    }
}
struct Ev<'a>(&'a [Tmpl], &'a [Rule], &'a [Rule]);
impl Ev<'_> {
    fn root(&self, op: &IndOp, t: &Tmpl) -> Option<(Tmpl, bool)> {
        use IndOp::*;
        match (op, t) {
            (B(_) | H(_), App(f, a)) => match f.as_ref() {
                Lam(b) => Some((b.subst(0, a), matches!(op, H(_)))),
                _ => None,
            },
            (U(_), Rep(ci, l, b)) if l.b > 0 => {
                let c = self.0.get(*ci).filter(|c| c.valid(&[], Some(1)))?;
                Some((
                    c.subst(0, &rep(*ci, lin(l.a, l.b - 1), b.as_ref().clone())),
                    false,
                ))
            }
            (F(_, ci), _) => Some((fold_once(self.0, *ci, t, false)?, false)),
            (Z(_, None), Rep(_, Lin { a: 0, b: 0 }, b)) => Some((b.as_ref().clone(), false)),
            (Z(_, Some(ci)), _) => self
                .0
                .get(*ci)
                .filter(|c| c.valid(&[], Some(1)))
                .map(|_| (rep(*ci, lin(0, 0), t.clone()), false)),
            (S(_, None), Rep(c1, l1, inn)) => match inn.as_ref() {
                Rep(c2, l2, b) if c1 == c2 => {
                    Some((Rep(*c1, lin(l1.a + l2.a, l1.b + l2.b), b.clone()), false))
                }
                _ => None,
            },
            (S(_, Some(l1)), Rep(ci, l, b)) if l1.a <= l.a && l1.b <= l.b => Some((
                rep(*ci, *l1, Rep(*ci, lin(l.a - l1.a, l.b - l1.b), b.clone())),
                false,
            )),
            (M(_, ri, k), _) => {
                let r = self.1.get(*ri)?;
                Some((
                    r.3.subst_n(*k)
                        .inst(&match_rule(self.0, r.1, &r.2.subst_n(*k), t)?),
                    r.0,
                ))
            }
            (C(_, ii), _) => {
                let r = self.2.get(*ii)?;
                Some((r.3.inst(&match_rule(self.0, r.1, &r.2, t)?), r.0))
            }
            _ => None,
        }
    }
    fn at(&self, op: &IndOp, bits: &[bool], t: &Tmpl) -> Option<(Tmpl, bool)> {
        match (bits.split_first(), t) {
            (None, _) => self.root(op, t),
            (Some((false, q)), App(f, a)) => {
                let (f2, s) = self.at(op, q, f)?;
                Some((App(Box::new(f2), a.clone()), s))
            }
            (Some((true, q)), App(f, a)) => {
                Some((App(f.clone(), Box::new(self.at(op, q, a)?.0)), false))
            }
            (Some((false, q)), Lam(b)) => Some((lam(self.at(op, q, b)?.0), false)),
            _ => None,
        }
    }
    fn run(&self, ops: &[IndOp], start: &Tmpl) -> Option<(Tmpl, bool)> {
        let (mut cur, mut strict) = (start.clone(), false);
        for op in ops {
            let p = match op {
                IndOp::B(p)
                | IndOp::H(p)
                | IndOp::U(p)
                | IndOp::F(p, _)
                | IndOp::Z(p, _)
                | IndOp::S(p, _)
                | IndOp::M(p, _, _)
                | IndOp::C(p, _) => p,
            };
            let (nxt, s1) = self.at(op, &parse_bits(p)?, &cur)?;
            if matches!(op, IndOp::H(_)) && !s1 {
                return None;
            }
            cur = nxt;
            strict |= s1;
        }
        Some((cur, strict))
    }
}
fn beta_at(t: &Tmpl, p: &str) -> Option<Tmpl> {
    Some(Ev(&[], &[], &[]).run(&[IndOp::B(p.into())], t)?.0)
}
fn verify_rules(ctxs: &[Tmpl], specs: &[RuleSpec]) -> Option<Vec<Rule>> {
    let mut acc = Vec::with_capacity(specs.len());
    for sp in specs {
        if !sp.lhs.valid(ctxs, Some(sp.arity)) || !sp.rhs.valid(ctxs, Some(sp.arity)) {
            return None;
        }
        let r = (sp.strict, sp.arity, sp.lhs.clone(), sp.rhs.clone());
        let chk = |ihs: &[Rule], ops: &[IndOp], k: Lin| {
            Ev(ctxs, &acc, ihs)
                .run(ops, &sp.lhs.subst_n(k))
                .is_some_and(|(o, s)| o == sp.rhs.subst_n(k) && (!sp.strict || s))
        };
        let ok = match &sp.base1_ops {
            None => {
                chk(&[], &sp.base0_ops, lin(0, 0))
                    && chk(std::slice::from_ref(&r), &sp.step_ops, lin(1, 1))
            }
            Some(b1) => {
                chk(&[], &sp.base0_ops, lin(0, 0))
                    && chk(&[], b1, lin(0, 1))
                    && chk(
                        &[
                            r.clone(),
                            (r.0, r.1, r.2.subst_n(lin(1, 1)), r.3.subst_n(lin(1, 1))),
                        ],
                        &sp.step_ops,
                        lin(1, 2),
                    )
            }
        };
        if !ok {
            return None;
        }
        acc.push(r);
    }
    Some(acc)
}
fn verify_ind_exact(root: &Tmpl, ctxs: &[Tmpl], cert: &IndSchemeCert) -> bool {
    let Some(v) = cert
        .pre
        .iter()
        .try_fold(root.clone(), |v, p| beta_at(&v, p))
    else {
        return false;
    };
    let (Some(rb), Some(lb), Some(pb)) = (
        parse_bits(&cert.required),
        parse_bits(&cert.left),
        parse_bits(&cert.pos),
    ) else {
        return false;
    };
    let Some(b) = v.at_bits(&rb, true).and_then(|s| s.at_bits(&lb, false)) else {
        return false;
    };
    if (cert.mode == IndMode::R && !lb.is_empty())
        || !cert.state.valid(ctxs, None)
        || cert.state.eval(ctxs, cert.n0).as_ref() != Some(b)
    {
        return false;
    }
    let Some(rules) = verify_rules(ctxs, &cert.rules) else {
        return false;
    };
    let Some((out, strict)) = Ev(ctxs, &rules, &[]).run(&cert.ops, &cert.state) else {
        return false;
    };
    let exp = cert.state.subst_n(cert.step);
    match cert.mode {
        IndMode::H => strict && out.at_bits(&pb, false) == Some(&exp),
        IndMode::R => !pb.is_empty() && out.at_bits(&pb, true) == Some(&exp),
    }
}

// General automatic searcher

fn mine_contexts(s0: &Tmpl, s1: &Tmpl) -> Vec<Tmpl> {
    fn walk(d: usize, s0: &Tmpl, s1: &Tmpl) -> Vec<Tmpl> {
        if *s1 == s0.shift(d, 0) {
            return vec![Var(d)];
        }
        match s1 {
            Lam(b) => walk(d + 1, s0, b).into_iter().take(8).map(lam).collect(),
            App(f, a) => {
                let mut out: Vec<_> = walk(d, s0, f)
                    .into_iter()
                    .map(|x| App(Box::new(x), a.clone()))
                    .collect();
                out.extend(
                    walk(d, s0, a)
                        .into_iter()
                        .map(|x| App(f.clone(), Box::new(x))),
                );
                out.truncate(8);
                out
            }
            _ => vec![],
        }
    }
    let mut res = Vec::new();
    for c in walk(0, s0, s1) {
        if c != Var(0)
            && c.valid(&[], Some(1))
            && c.unlift(0, 1).is_none()
            && c.subst(0, s0) == *s1
            && !res.contains(&c)
        {
            res.push(c);
        }
    }
    res
}
fn diff_holes(t0: &Tmpl, t1: &Tmpl, out: &mut Vec<(Tmpl, Tmpl)>) -> bool {
    if t0 == t1 {
        return true;
    }
    let (s0, s1) = (t0.size(), t1.size());
    let can = || out.len() < 4 && s1 > s0 && s1 <= s0 + 16 && !mine_contexts(t0, t1).is_empty();
    match (t0, t1) {
        (App(f0, a0), App(f1, a1)) if f0 == f1 => diff_holes(a0, a1, out),
        (App(f0, a0), App(f1, a1)) if a0 == a1 => diff_holes(f0, f1, out),
        (App(f0, a0), App(f1, a1)) if !can() => diff_holes(f0, f1, out) && diff_holes(a0, a1, out),
        (Lam(b0), Lam(b1)) if !can() => diff_holes(b0, b1, out),
        _ if can() => {
            out.push((t0.clone(), t1.clone()));
            true
        }
        _ => false,
    }
}
fn build_state(c: &Tmpl, step: Lin, n0: usize, t0: &Tmpl, t1: &Tmpl) -> Option<Tmpl> {
    if t0 == t1 {
        return Some(t0.clone());
    }
    let strip = |t: &Tmpl| {
        let (mut cur, mut k) = (t.clone(), 0usize);
        while let Some(inn) = (k < 12)
            .then(|| match_hole(0, c, &cur).filter(|x| c.subst(0, x) == cur))
            .flatten()
        {
            cur = inn;
            k += 1;
        }
        (k, cur)
    };
    let ((k0, b0), (k1, b1)) = (strip(t0), strip(t1));
    if b0 == b1 && k1 > k0 {
        let den = if step.a == 1 {
            step.b
        } else {
            (step.a - 1) * n0 + step.b * usize::from(n0 > 0)
        };
        let a = (den > 0 && (k1 - k0) % den == 0).then(|| (k1 - k0) / den)?;
        return Some(rep(0, lin(a, k0.checked_sub(a * n0)?), b0));
    }
    match (t0, t1) {
        (Lam(x0), Lam(x1)) => Some(lam(build_state(c, step, n0, x0, x1)?)),
        (App(f0, a0), App(f1, a1)) => Some(app(
            build_state(c, step, n0, f0, f1)?,
            build_state(c, step, n0, a0, a1)?,
        )),
        _ => None,
    }
}
fn walk_tmpl<T>(
    t: &Tmpl,
    p: &mut String,
    skip: bool,
    focus: bool,
    f: &impl Fn(&Tmpl, &str) -> Option<T>,
) -> Option<T> {
    if !skip {
        if let Some(hit) = f(t, p) {
            return Some(hit);
        }
    }
    let kids: &[(Option<char>, &Tmpl, bool)] = match t {
        Var(_) => &[],
        Rep(_, _, b) if !focus => &[(None, b, false)],
        Lam(b) => &[(Some('0'), b, false)],
        App(fn_, a) if !focus || fn_.neutral() => &[
            (Some('0'), fn_, !focus && matches!(fn_.as_ref(), Lam(_))),
            (Some('1'), a, false),
        ],
        _ => &[],
    };
    for &(ch, s, sk) in kids {
        if let Some(c) = ch {
            p.push(c);
        }
        let r = walk_tmpl(s, p, sk, focus, f);
        if ch.is_some() {
            p.pop();
        }
        if r.is_some() {
            return r;
        }
    }
    None
}
fn align_goal(
    ctxs: &[Tmpl],
    cur: &Tmpl,
    goal: &Tmpl,
    path: &str,
    out: &mut Vec<IndOp>,
) -> Option<Tmpl> {
    if cur == goal {
        return Some(cur.clone());
    }
    if let Rep(ci, l, b) = goal {
        if let Some(fld) = fold_once(ctxs, *ci, cur, false) {
            out.push(IndOp::F(path.into(), *ci));
            return align_goal(ctxs, &fld, goal, path, out);
        }
        if let Rep(c1, l1, inn) = cur {
            if let Rep(c2, l2, base) = inn.as_ref() {
                if c1 == c2 && c1 == ci {
                    out.push(IndOp::S(path.into(), None));
                    return align_goal(
                        ctxs,
                        &Rep(*c1, lin(l1.a + l2.a, l1.b + l2.b), base.clone()),
                        goal,
                        path,
                        out,
                    );
                }
            }
        }
        if l.a == 0 && l.b == 0 && cur == b.as_ref() {
            out.push(IndOp::Z(path.into(), Some(*ci)));
            return Some(goal.clone());
        }
    }
    match (cur, goal) {
        (Lam(bc), Lam(bg)) => Some(lam(align_goal(ctxs, bc, bg, &format!("{path}0"), out)?)),
        (App(fc, ac), App(fg, ag)) => Some(app(
            align_goal(ctxs, fc, fg, &format!("{path}0"), out)?,
            align_goal(ctxs, ac, ag, &format!("{path}1"), out)?,
        )),
        _ => None,
    }
}

struct Sym<'a>(&'a [Tmpl], Vec<RuleSpec>, Vec<Rule>);
impl Sym<'_> {
    fn step(&self, ihs: &[Rule], cur: &Tmpl, op: &IndOp) -> Option<(Tmpl, bool)> {
        Ev(self.0, &self.2, ihs).run(std::slice::from_ref(op), cur)
    }
    fn zero_op(t: &Tmpl) -> Option<IndOp> {
        walk_tmpl(t, &mut String::from("r"), false, false, &|u, s| {
            matches!(u, Rep(_, Lin { a: 0, b: 0 }, _)).then(|| IndOp::Z(s.into(), None))
        })
    }
    fn synth(&mut self, lhs: &Tmpl, arity: usize, depth: usize) -> Option<usize> {
        if let Some(i) = self.2.iter().position(|r| r.1 == arity && r.2 == *lhs) {
            return Some(i);
        }
        if depth == 0 || self.2.len() >= 4 {
            return None;
        }
        let (mut bcur, mut bops) = (lhs.subst_n(lin(0, 0)), Vec::new());
        while let Some(op) = Self::zero_op(&bcur) {
            bcur = self.step(&[], &bcur, &op)?.0;
            bops.push(op);
        }
        for k in 0..=2 {
            if k > 0 {
                let Some(op) = bcur.head_beta().map(IndOp::H) else {
                    break;
                };
                let Some((nxt, _)) = self.step(&[], &bcur, &op) else {
                    break;
                };
                bops.push(op);
                bcur = nxt;
            }
            if !bcur.valid(self.0, Some(arity)) {
                continue;
            }
            let ih = (false, arity, lhs.clone(), bcur.clone());
            let bs = bops.iter().any(|o| matches!(o, IndOp::H(_)));
            if let Some((step_ops, ss)) = self.run_sym(
                &[ih],
                &lhs.subst_n(lin(1, 1)),
                &bcur.subst_n(lin(1, 1)),
                depth - 1,
                14,
            ) {
                self.1.push(RuleSpec {
                    strict: bs && ss,
                    arity,
                    lhs: lhs.clone(),
                    rhs: bcur.clone(),
                    base0_ops: bops.clone(),
                    base1_ops: None,
                    step_ops,
                });
                if let Some(nr) = verify_rules(self.0, &self.1) {
                    self.2 = nr;
                    return Some(self.2.len() - 1);
                }
                self.1.pop();
            }
        }
        None
    }
    fn pick(&mut self, ihs: &[Rule], cur: &Tmpl, depth: usize) -> Option<IndOp> {
        if let Some(op) = Self::zero_op(cur).or_else(|| cur.head_beta().map(IndOp::H)) {
            return Some(op);
        }
        if let Some(op) = walk_tmpl(cur, &mut String::from("r"), false, false, &|u, s| {
            (0..self.0.len())
                .find_map(|ci| fold_once(self.0, ci, u, true).map(|_| IndOp::F(s.into(), ci)))
        }) {
            return Some(op);
        }
        let (mut t, mut p) = (cur, String::from("r"));
        while let App(f, a) = t {
            if let Some(ii) = ihs
                .iter()
                .position(|r| match_rule(self.0, r.1, &r.2, t).is_some())
            {
                return Some(IndOp::C(p, ii));
            }
            if let Rep(ci, l1, _) = f.as_ref() {
                if let Rep(c2, l2, _) = a.as_ref() {
                    if ci == c2 && l1.a > 0 && l1.a == l2.a {
                        if l1.b > 0 {
                            return Some(IndOp::S(format!("{p}0"), Some(lin(l1.a, 0))));
                        }
                        if l2.b > 0 {
                            return Some(IndOp::S(format!("{p}1"), Some(lin(l2.a, 0))));
                        }
                        let lhs = app(rep(*ci, lin(1, 0), Var(0)), rep(*ci, lin(1, 0), Var(1)));
                        if let Some(ri) = self.synth(&lhs, 2, depth) {
                            return Some(IndOp::M(p, ri, lin(l1.a, 0)));
                        }
                    }
                }
                if l1.b > 0 {
                    return Some(IndOp::U(format!("{p}0")));
                }
                if l1.a > 0 {
                    let lhs = app(rep(*ci, lin(1, 0), Var(0)), Var(1));
                    return self
                        .synth(&lhs, 2, depth)
                        .map(|ri| IndOp::M(p, ri, lin(l1.a, 0)));
                }
                return None;
            }
            p.push('0');
            t = f;
        }
        None
    }
    fn run_sym(
        &mut self,
        ihs: &[Rule],
        start: &Tmpl,
        goal: &Tmpl,
        depth: usize,
        budget: usize,
    ) -> Option<(Vec<IndOp>, bool)> {
        let (mut cur, mut ops, mut strict) = (start.clone(), Vec::new(), false);
        for _ in 0..=budget {
            let mut ex = Vec::new();
            if align_goal(self.0, &cur, goal, "r", &mut ex).as_ref() == Some(goal) {
                ops.extend(ex);
                return Some((ops, strict));
            }
            if ops.len() == budget {
                break;
            }
            let op = ihs
                .iter()
                .position(|r| match_rule(self.0, r.1, &r.2, &cur).is_some())
                .map(|i| IndOp::C("r".into(), i))
                .or_else(|| self.pick(ihs, &cur, depth))?;
            let (nxt, s1) = self.step(ihs, &cur, &op)?;
            ops.push(op);
            cur = nxt;
            strict |= s1;
        }
        None
    }
    fn prove(
        &mut self,
        ctx: &Ctx<'_>,
        state: &Tmpl,
        n0: usize,
        step: Lin,
    ) -> Option<IndSchemeCert> {
        let (goal, mut cur, mut ops, mut strict) =
            (state.subst_n(step), state.clone(), Vec::new(), false);
        for _ in 0..32 {
            let mut hit = None;
            if strict {
                let (mut t, mut pos) = (&cur, String::from("r"));
                loop {
                    let mut ex = Vec::new();
                    if align_goal(self.0, t, &goal, &pos, &mut ex).as_ref() == Some(&goal) {
                        hit = Some((IndMode::H, pos, ex));
                        break;
                    }
                    let App(f, _) = t else { break };
                    pos.push('0');
                    t = f;
                }
            }
            if hit.is_none() && ctx.4 == "r" {
                hit = walk_tmpl(&cur, &mut String::from("r"), true, true, &|u, s| {
                    let mut ex = Vec::new();
                    (align_goal(self.0, u, &goal, s, &mut ex).as_ref() == Some(&goal))
                        .then(|| (IndMode::R, s.into(), ex))
                });
            }
            if let Some((mode, pos, ex)) = hit {
                let cert = IndSchemeCert {
                    lid: ctx.0,
                    mode,
                    pre: ctx.2.to_vec(),
                    required: ctx.3.into(),
                    left: ctx.4.into(),
                    ctxs: self.0.iter().map(fmt_tmpl).collect(),
                    rules: self.1.clone(),
                    state: state.clone(),
                    n0,
                    step,
                    ops: [ops.as_slice(), ex.as_slice()].concat(),
                    pos,
                };
                if verify_ind_exact(ctx.1, self.0, &cert) {
                    return Some(cert);
                }
            }
            let op = self.pick(&[], &cur, 2)?;
            let (nxt, s1) = self.step(&[], &cur, &op)?;
            ops.push(op);
            cur = nxt;
            strict |= s1;
        }
        None
    }
}

struct Ctx<'a>(u64, &'a Tmpl, &'a [String], &'a str, &'a str);

fn search_entry(ctx: &Ctx<'_>, entry: &Tmpl, steps: &[Lin]) -> Option<IndSchemeCert> {
    if ctx.4 == "r" {
        if let Some(c) = Sym(&[], vec![], vec![]).prove(ctx, entry, 0, lin(1, 0)) {
            return Some(c);
        }
    }
    let (mut trace, mut cur) = (vec![entry.clone()], entry.clone());
    while trace.len() <= 96 && cur.size() <= 1024 {
        let Some(nxt) = cur.head_beta().and_then(|p| beta_at(&cur, &p)) else {
            break;
        };
        trace.push(nxt.clone());
        cur = nxt;
    }
    let (t0, sz0, mut tried) = (&trace[0], trace[0].size(), HashSet::new());
    for t1_full in trace.iter().skip(1) {
        let mut t1 = t1_full;
        for _ in 0..4 {
            let (sz1, mut holes) = (t1.size(), Vec::new());
            if sz1 > sz0 && sz1 <= sz0 + 48 && diff_holes(t0, t1, &mut holes) && !holes.is_empty() {
                for c in mine_contexts(&holes[0].0, &holes[0].1) {
                    if !holes.iter().all(|(h0, h1)| c.subst(0, h0) == *h1) {
                        continue;
                    }
                    let ctxs = [c.clone()];
                    for &step in steps {
                        for n0 in [0usize, 1] {
                            let Some(st) = build_state(&c, step, n0, t0, t1) else {
                                continue;
                            };
                            if tried.insert((c.clone(), st.clone(), n0, step))
                                && st.eval(&ctxs, n0).as_ref() == Some(t0)
                            {
                                let res = Sym(&ctxs, vec![], vec![]).prove(ctx, &st, n0, step);
                                if res.is_some() {
                                    return res;
                                }
                            }
                        }
                    }
                }
            }
            let App(f, _) = t1 else { break };
            t1 = f;
        }
    }
    None
}

fn find_ind(lid: u64, root: Tmpl, model: Option<ModelKind>) -> Option<IndSchemeCert> {
    let steps: &[Lin] = match model {
        Some(ModelKind::Double) => &[lin(2, 0), lin(2, 1), lin(1, 1), lin(1, 2)],
        _ => &[lin(1, 1), lin(1, 2), lin(2, 0), lin(2, 1)],
    };
    let (mut cur, mut pre, mut seen) = (root.clone(), Vec::new(), HashSet::new());
    for step in 0..=24 {
        let (mut cl, mut req) = (&cur, String::from("r"));
        for _ in 0..=2 {
            let (mut sp, mut left) = (cl, String::from("r"));
            for _ in 0..=4 {
                if seen.insert(sp.clone()) {
                    if let Some(c) = search_entry(&Ctx(lid, &root, &pre, &req, &left), sp, steps) {
                        return Some(c);
                    }
                }
                let App(f, _) = sp else { break };
                left.push('0');
                sp = f;
            }
            let Lam(b) = cl else { break };
            req.push('0');
            cl = b;
        }
        if step == 24 || cur.size() > 1024 {
            break;
        }
        let p = cur.head_beta()?;
        cur = beta_at(&cur, &p)?;
        pre.push(p);
    }
    None
}

fn find_from_nodes(lid: u64, tree: &[Node], term: Option<SchemeTerm>) -> Option<IndSchemeCert> {
    let opts = ExtractOpts {
        max_events: 4096,
        ..Default::default()
    };
    let ir = extract_counter_ir_nodes(tree, &opts);
    (ir.profile != TraceProfile::Normal)
        .then(|| find_ind(lid, from_scheme(&term?), ir.model_kind))
        .flatten()
}
pub fn find_ind_scheme_nodes(tree: &[Node]) -> Option<IndSchemeCert> {
    find_from_nodes(0, tree, nodes_to_term(tree))
}
pub fn find_ind_scheme(lid: u64) -> Option<IndSchemeCert> {
    let mut tree = Vec::new();
    limb_codec::lid::decode(lid, 0, &mut tree)?;
    find_from_nodes(lid, &tree, decode_term(lid))
}
#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn proves_inductive_schemes_automatically() {
        for lid in [140_067_405u64, 168_008_265] {
            let c = find_ind_scheme(lid).unwrap();
            assert!(c.mode == IndMode::H && c.format_lean().starts_with(&format!("IH {lid} ")));
            assert!(c.format_blc("0010").starts_with("BInd H 0010 "));
        }
        let mut tree = Vec::new();
        limb_codec::lid::decode(140_067_405, 0, &mut tree).unwrap();
        assert!(find_ind_scheme_nodes(&tree)
            .unwrap()
            .format_blc("0010")
            .starts_with("BInd H 0010 "));
        let w = lam(lam(app(Var(1), Var(1))));
        assert_eq!(
            find_ind(0, app(w.clone(), w), None).unwrap().mode,
            IndMode::R
        );
        assert!([0u64, 1, 2, 13, 17, 21_185]
            .into_iter()
            .all(|n| find_ind_scheme(n).is_none()));
    }
}
