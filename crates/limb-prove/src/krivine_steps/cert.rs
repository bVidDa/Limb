//! Core AST, symbolic full-β VM, independent verifier, and `BKS` wire formatter
//! mirroring `lean/Theory/KrivineParamStepsCore.lean` and `KrivineParamSteps.lean`.

use limb_codec::{Node, APP};
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Term {
    Var(usize),
    Lam(Arc<Term>),
    App(Arc<Term>, Arc<Term>),
}

impl Term {
    pub fn from_nodes(nodes: &[Node]) -> Option<Self> {
        fn go(nodes: &[Node], idx: usize, depth: u64) -> Option<Term> {
            let n = nodes.get(idx)?;
            let d_in = depth.checked_add(n.k)?;
            let mut t = if n.v == APP {
                Term::App(
                    Arc::new(go(nodes, idx + 1, d_in)?),
                    Arc::new(go(nodes, n.right, d_in)?),
                )
            } else {
                if n.v >= d_in {
                    return None;
                }
                Term::Var((d_in - 1 - n.v) as usize)
            };
            for _ in 0..n.k {
                t = Term::Lam(Arc::new(t));
            }
            Some(t)
        }
        (!nodes.is_empty()).then(|| go(nodes, 0, 0)).flatten()
    }
}

pub(crate) fn lam(b: Term) -> Term {
    Term::Lam(Arc::new(b))
}
pub(crate) fn app(f: Term, a: Term) -> Term {
    Term::App(Arc::new(f), Arc::new(a))
}

pub(crate) fn term_closed(t: &Term, d: usize) -> bool {
    match t {
        Term::Var(i) => *i < d,
        Term::Lam(b) => term_closed(b, d + 1),
        Term::App(f, a) => term_closed(f, d) && term_closed(a, d),
    }
}

pub(crate) fn term_size_capped(t: &Term, cap: usize) -> usize {
    fn go(t: &Term, cap: usize, acc: &mut usize) {
        if *acc > cap {
            return;
        }
        *acc += 1;
        match t {
            Term::Var(_) => {}
            Term::Lam(b) => go(b, cap, acc),
            Term::App(f, a) => {
                go(f, cap, acc);
                go(a, cap, acc);
            }
        }
    }
    let mut acc = 0usize;
    go(t, cap, &mut acc);
    acc
}

pub(crate) fn term_size(t: &Term) -> usize {
    term_size_capped(t, 12_001)
}

pub(crate) fn term_lift(t: &Term, cut: usize) -> Term {
    match t {
        Term::Var(i) => Term::Var(if *i < cut { *i } else { *i + 1 }),
        Term::Lam(b) => lam(term_lift(b, cut + 1)),
        Term::App(f, a) => app(term_lift(f, cut), term_lift(a, cut)),
    }
}

pub(crate) fn term_lift0(t: &Term, k: usize) -> Term {
    let mut cur = t.clone();
    for _ in 0..k {
        cur = term_lift(&cur, 0);
    }
    cur
}

pub(crate) fn term_subst_capped(t: &Term, k: usize, u: &Term, bgt: &mut usize) -> Option<Term> {
    if *bgt == 0 {
        return None;
    }
    *bgt -= 1;
    match t {
        Term::Var(i) if *i < k => Some(Term::Var(*i)),
        Term::Var(i) if *i == k => {
            let sz = term_size_capped(u, *bgt);
            if sz > *bgt {
                return None;
            }
            *bgt -= sz;
            Some(u.clone())
        }
        Term::Var(i) => Some(Term::Var(*i - 1)),
        Term::Lam(b) => {
            let ul = term_lift(u, 0);
            Some(lam(term_subst_capped(b, k + 1, &ul, bgt)?))
        }
        Term::App(f, a) => Some(app(
            term_subst_capped(f, k, u, bgt)?,
            term_subst_capped(a, k, u, bgt)?,
        )),
    }
}

pub(crate) fn term_lo_step(t: &Term, max_sz: usize) -> Option<Term> {
    match t {
        Term::App(f, a) => {
            if let Term::Lam(b) = f.as_ref() {
                let mut bgt = max_sz;
                return term_subst_capped(b, 0, a, &mut bgt);
            }
            if let Some(f2) = term_lo_step(f, max_sz) {
                return Some(app(f2, (**a).clone()));
            }
            term_lo_step(a, max_sz).map(|a2| app((**f).clone(), a2))
        }
        Term::Lam(b) => term_lo_step(b, max_sz).map(lam),
        Term::Var(_) => None,
    }
}

pub(crate) fn term_lo_nf(t: &Term, max_steps: usize, max_sz: usize) -> (Term, usize, bool) {
    let mut cur = t.clone();
    for k in 0..max_steps {
        if term_size(&cur) > max_sz {
            return (cur, k, false);
        }
        match term_lo_step(&cur, max_sz) {
            Some(nxt) => cur = nxt,
            None => return (cur, k, true),
        }
    }
    (cur, max_steps, false)
}

pub(crate) fn term_wrap_n(w: &Term, n: u32, base: &Term) -> Term {
    let mut cur = base.clone();
    for _ in 0..n {
        let mut bgt = 12_000usize;
        match term_subst_capped(w, 0, &cur, &mut bgt) {
            Some(nxt) => cur = nxt,
            None => break,
        }
    }
    cur
}

pub(crate) fn term_split_apps(mut t: Term) -> (Term, Vec<Term>) {
    let mut args = Vec::new();
    while let Term::App(f, a) = t {
        args.push((*a).clone());
        t = (*f).clone();
    }
    args.reverse();
    (t, args)
}

pub(crate) fn term_abstract_sub(t: &Term, sub: &Term, d: usize) -> (Term, usize) {
    if t == &term_lift0(sub, d) {
        return (Term::Var(d), 1);
    }
    match t {
        Term::Var(i) => (Term::Var(if *i < d { *i } else { *i + 1 }), 0),
        Term::Lam(b) => {
            let (b2, c) = term_abstract_sub(b, sub, d + 1);
            (lam(b2), c)
        }
        Term::App(f, a) => {
            let (f2, cf) = term_abstract_sub(f, sub, d);
            let (a2, ca) = term_abstract_sub(a, sub, d);
            (app(f2, a2), cf + ca)
        }
    }
}

pub(crate) fn encode_open_blc(t: &Term) -> String {
    fn go(t: &Term, out: &mut String) {
        match t {
            Term::Var(i) => {
                for _ in 0..=*i {
                    out.push('1');
                }
                out.push('0');
            }
            Term::Lam(b) => {
                out.push_str("00");
                go(b, out);
            }
            Term::App(f, a) => {
                out.push_str("01");
                go(f, out);
                go(a, out);
            }
        }
    }
    let mut out = String::new();
    go(t, &mut out);
    out
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PTerm {
    BVar(u32),
    TVar(u32),
    Const(Term),
    Lam(Box<PTerm>),
    App(Box<PTerm>, Box<PTerm>),
    Wrap {
        wid: usize,
        a: u32,
        a2: u32,
        b: u32,
        base: Box<PTerm>,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PStkItem {
    Single(PTerm),
    Rep { a: u32, b: u32, blk: Vec<PTerm> },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum SOp {
    Beta,
    UnfoldWrap,
    UnfoldRep,
    LoArg {
        idx: usize,
        k: usize,
    },
    LoHead {
        k: usize,
    },
    ApplyIH {
        env: Vec<PTerm>,
    },
    ApplyLemma {
        lid: usize,
        c: u32,
        d: u32,
        mc: u32,
        mc2: u32,
        md: u32,
        env: Vec<PTerm>,
    },
    EnterLam,
    PickRig(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopMode {
    KMode,
    WMode,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StepLemmaCert {
    pub lhs_head: PTerm,
    pub lhs_stk: Vec<PStkItem>,
    pub rhs_head: PTerm,
    pub rhs_stk: Vec<PStkItem>,
    pub strict: bool,
    pub base_ops: Vec<SOp>,
    pub step_ops: Vec<SOp>,
}

/// Verified `BKS` divergence certificate accepted by
/// `Limb.Theory.KrivineParamSteps.verifyBlcStepsLine`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KrivineStepsCert {
    pub(crate) wrappers: Vec<Term>,
    pub(crate) lemmas: Vec<StepLemmaCert>,
    pub(crate) mode: LoopMode,
    pub(crate) pre_ops: Vec<SOp>,
    pub(crate) n0: u32,
    pub(crate) init_xs: Vec<PTerm>,
    pub(crate) inv_head: PTerm,
    pub(crate) inv_stk: Vec<PStkItem>,
    pub(crate) loop_ops: Vec<SOp>,
    pub(crate) step_c: u32,
    pub(crate) step_d: u32,
    pub(crate) next_xs: Vec<PTerm>,
}

impl KrivineStepsCert {
    pub fn mode(&self) -> LoopMode {
        self.mode
    }
    pub fn num_lemmas(&self) -> usize {
        self.lemmas.len()
    }
    pub fn format_blc(&self, bits: &str) -> String {
        let mut out = Vec::with_capacity(64);
        out.push("BKS".to_string());
        out.push(bits.to_string());
        out.push(self.wrappers.len().to_string());
        for w in &self.wrappers {
            out.push(encode_open_blc(w));
        }
        out.push(self.lemmas.len().to_string());
        for lem in &self.lemmas {
            push_pterm(&lem.lhs_head, &mut out);
            push_stk_vec(&lem.lhs_stk, &mut out);
            push_pterm(&lem.rhs_head, &mut out);
            push_stk_vec(&lem.rhs_stk, &mut out);
            out.push(if lem.strict { "1" } else { "0" }.to_string());
            push_sops_vec(&lem.base_ops, &mut out);
            push_sops_vec(&lem.step_ops, &mut out);
        }
        out.push(
            match self.mode {
                LoopMode::KMode => "K",
                LoopMode::WMode => "W",
            }
            .to_string(),
        );
        push_sops_vec(&self.pre_ops, &mut out);
        out.push(self.n0.to_string());
        push_pterm_vec(&self.init_xs, &mut out);
        push_pterm(&self.inv_head, &mut out);
        push_stk_vec(&self.inv_stk, &mut out);
        push_sops_vec(&self.loop_ops, &mut out);
        out.push(self.step_c.to_string());
        out.push(self.step_d.to_string());
        push_pterm_vec(&self.next_xs, &mut out);
        out.join(" ")
    }
}

impl PTerm {
    pub fn from_term(t: &Term) -> Self {
        match t {
            Term::Var(i) => PTerm::BVar(*i as u32),
            Term::Lam(b) => PTerm::Lam(Box::new(PTerm::from_term(b))),
            Term::App(f, a) => {
                PTerm::App(Box::new(PTerm::from_term(f)), Box::new(PTerm::from_term(a)))
            }
        }
    }
    pub fn ok(&self, nw: usize) -> bool {
        match self {
            PTerm::BVar(_) | PTerm::TVar(_) => true,
            PTerm::Const(t) => term_closed(t, 0),
            PTerm::Lam(b) => b.ok(nw),
            PTerm::App(f, a) => f.ok(nw) && a.ok(nw),
            PTerm::Wrap { wid, base, .. } => *wid < nw && base.ok(nw),
        }
    }
    pub fn plift(&self, cut: u32) -> PTerm {
        match self {
            PTerm::BVar(i) => PTerm::BVar(if *i < cut { *i } else { *i + 1 }),
            PTerm::TVar(i) => PTerm::TVar(*i),
            PTerm::Const(t) => PTerm::Const(t.clone()),
            PTerm::Lam(b) => PTerm::Lam(Box::new(b.plift(cut + 1))),
            PTerm::App(f, a) => PTerm::App(Box::new(f.plift(cut)), Box::new(a.plift(cut))),
            PTerm::Wrap {
                wid,
                a,
                a2,
                b,
                base,
            } => PTerm::Wrap {
                wid: *wid,
                a: *a,
                a2: *a2,
                b: *b,
                base: Box::new(base.plift(cut)),
            },
        }
    }
    pub fn plift0(&self, k: u32) -> PTerm {
        let mut cur = self.clone();
        for _ in 0..k {
            cur = cur.plift(0);
        }
        cur
    }
    pub fn psubst(&self, k: u32, u: &PTerm) -> PTerm {
        match self {
            PTerm::BVar(i) if *i < k => PTerm::BVar(*i),
            PTerm::BVar(i) if *i == k => u.clone(),
            PTerm::BVar(i) => PTerm::BVar(*i - 1),
            PTerm::TVar(i) => PTerm::TVar(*i),
            PTerm::Const(t) => PTerm::Const(t.clone()),
            PTerm::Lam(b) => PTerm::Lam(Box::new(b.psubst(k + 1, &u.plift(0)))),
            PTerm::App(f, a) => PTerm::App(Box::new(f.psubst(k, u)), Box::new(a.psubst(k, u))),
            PTerm::Wrap {
                wid,
                a,
                a2,
                b,
                base,
            } => PTerm::Wrap {
                wid: *wid,
                a: *a,
                a2: *a2,
                b: *b,
                base: Box::new(base.psubst(k, u)),
            },
        }
    }
    #[allow(clippy::too_many_arguments)]
    pub fn inst2(
        &self,
        c: u32,
        d: u32,
        mc: u32,
        mc2: u32,
        md: u32,
        env: &[PTerm],
        bd: u32,
    ) -> PTerm {
        match self {
            PTerm::BVar(i) => PTerm::BVar(*i),
            PTerm::TVar(i) => env
                .get(*i as usize)
                .cloned()
                .unwrap_or(PTerm::BVar(0))
                .plift0(bd),
            PTerm::Const(t) => PTerm::Const(t.clone()),
            PTerm::Lam(b) => PTerm::Lam(Box::new(b.inst2(c, d, mc, mc2, md, env, bd + 1))),
            PTerm::App(f, a) => PTerm::App(
                Box::new(f.inst2(c, d, mc, mc2, md, env, bd)),
                Box::new(a.inst2(c, d, mc, mc2, md, env, bd)),
            ),
            PTerm::Wrap {
                wid,
                a,
                a2,
                b,
                base,
            } => PTerm::Wrap {
                wid: *wid,
                a: *a * c + *a2 * mc,
                a2: *a2 * mc2,
                b: *a * d + *a2 * md + *b,
                base: Box::new(base.inst2(c, d, mc, mc2, md, env, bd)),
            },
        }
    }
    pub fn inst(&self, c: u32, d: u32, env: &[PTerm], bd: u32) -> PTerm {
        self.inst2(c, d, 0, 1, 0, env, bd)
    }
    pub fn eval(&self, ws: &[Term], d: u32, n: u32, xs: &[Term]) -> Term {
        match self {
            PTerm::BVar(i) => Term::Var(*i as usize),
            PTerm::TVar(i) => term_lift0(
                &xs.get(*i as usize).cloned().unwrap_or(Term::Var(0)),
                d as usize,
            ),
            PTerm::Const(t) => t.clone(),
            PTerm::Lam(b) => lam(b.eval(ws, d + 1, n, xs)),
            PTerm::App(f, a) => app(f.eval(ws, d, n, xs), a.eval(ws, d, n, xs)),
            PTerm::Wrap {
                wid, a, b, base, ..
            } => term_wrap_n(&ws[*wid], *a * n + *b, &base.eval(ws, d, n, xs)),
        }
    }
    pub fn max_tvar(&self) -> Option<u32> {
        match self {
            PTerm::BVar(_) | PTerm::Const(_) => None,
            PTerm::TVar(i) => Some(*i),
            PTerm::Lam(b) | PTerm::Wrap { base: b, .. } => b.max_tvar(),
            PTerm::App(f, a) => f.max_tvar().max(a.max_tvar()),
        }
    }
    pub fn size(&self) -> usize {
        match self {
            PTerm::BVar(_) | PTerm::TVar(_) => 1,
            PTerm::Const(t) => term_size(t),
            PTerm::Lam(b) => 1 + b.size(),
            PTerm::App(f, a) => 1 + f.size() + a.size(),
            PTerm::Wrap { base, .. } => 2 + base.size(),
        }
    }
    pub fn expand_const(&self) -> PTerm {
        match self {
            PTerm::Const(t) => PTerm::from_term(t),
            PTerm::Lam(b) => PTerm::Lam(Box::new(b.expand_const())),
            PTerm::App(f, a) => PTerm::App(Box::new(f.expand_const()), Box::new(a.expand_const())),
            PTerm::Wrap {
                wid,
                a,
                a2,
                b,
                base,
            } => PTerm::Wrap {
                wid: *wid,
                a: *a,
                a2: *a2,
                b: *b,
                base: Box::new(base.expand_const()),
            },
            other => other.clone(),
        }
    }
}

pub(crate) fn inst_stk2(
    stk: &[PStkItem],
    c: u32,
    d: u32,
    mc: u32,
    mc2: u32,
    md: u32,
    env: &[PTerm],
) -> Vec<PStkItem> {
    stk.iter()
        .map(|it| match it {
            PStkItem::Single(t) => PStkItem::Single(t.inst2(c, d, mc, mc2, md, env, 0)),
            PStkItem::Rep { a, b, blk } => PStkItem::Rep {
                a: *a * c,
                b: *a * d + *b,
                blk: blk
                    .iter()
                    .map(|t| t.inst2(c, d, mc, mc2, md, env, 0))
                    .collect(),
            },
        })
        .collect()
}

pub(crate) fn inst_stk(stk: &[PStkItem], c: u32, d: u32, env: &[PTerm]) -> Vec<PStkItem> {
    inst_stk2(stk, c, d, 0, 1, 0, env)
}

pub(crate) fn ok_stk(stk: &[PStkItem], nw: usize) -> bool {
    stk.iter().all(|it| match it {
        PStkItem::Single(t) => t.ok(nw),
        PStkItem::Rep { blk, .. } => blk.iter().all(|t| t.ok(nw)),
    })
}

fn push_pterm(p: &PTerm, out: &mut Vec<String>) {
    match p {
        PTerm::BVar(i) => {
            out.push("b".into());
            out.push(i.to_string());
        }
        PTerm::TVar(i) => {
            out.push("t".into());
            out.push(i.to_string());
        }
        PTerm::Const(t) => {
            if term_closed(t, 0) {
                out.push("c".into());
                out.push(encode_open_blc(t));
            } else {
                push_pterm(&PTerm::from_term(t), out);
            }
        }
        PTerm::Lam(b) => {
            out.push("l".into());
            push_pterm(b, out);
        }
        PTerm::App(f, a) => {
            out.push("a".into());
            push_pterm(f, out);
            push_pterm(a, out);
        }
        PTerm::Wrap {
            wid,
            a,
            a2,
            b,
            base,
        } => {
            if *a2 > 0 {
                out.push("w2".into());
                out.push(wid.to_string());
                out.push(a.to_string());
                out.push(a2.to_string());
            } else {
                out.push("w".into());
                out.push(wid.to_string());
                out.push(a.to_string());
            }
            out.push(b.to_string());
            push_pterm(base, out);
        }
    }
}

fn push_pterm_vec(xs: &[PTerm], out: &mut Vec<String>) {
    out.push(xs.len().to_string());
    for x in xs {
        push_pterm(x, out);
    }
}

fn push_stk_vec(stk: &[PStkItem], out: &mut Vec<String>) {
    out.push(stk.len().to_string());
    for it in stk {
        match it {
            PStkItem::Single(t) => {
                out.push("s".into());
                push_pterm(t, out);
            }
            PStkItem::Rep { a, b, blk } => {
                out.push("r".into());
                out.push(a.to_string());
                out.push(b.to_string());
                push_pterm_vec(blk, out);
            }
        }
    }
}

fn push_sops_vec(ops: &[SOp], out: &mut Vec<String>) {
    out.push(ops.len().to_string());
    for op in ops {
        match op {
            SOp::Beta => out.push("B".into()),
            SOp::UnfoldWrap => out.push("UW".into()),
            SOp::UnfoldRep => out.push("UR".into()),
            SOp::LoArg { idx, k } => {
                out.push("LA".into());
                out.push(idx.to_string());
                out.push(k.to_string());
            }
            SOp::LoHead { k } => {
                out.push("LH".into());
                out.push(k.to_string());
            }
            SOp::ApplyIH { env } => {
                out.push("IH".into());
                push_pterm_vec(env, out);
            }
            SOp::ApplyLemma {
                lid,
                c,
                d,
                mc,
                mc2,
                md,
                env,
            } => {
                if *mc > 0 || *mc2 > 0 || *md > 0 {
                    out.push("AL2".into());
                    out.push(lid.to_string());
                    out.push(c.to_string());
                    out.push(d.to_string());
                    out.push(mc.to_string());
                    out.push(mc2.to_string());
                    out.push(md.to_string());
                } else {
                    out.push("AL".into());
                    out.push(lid.to_string());
                    out.push(c.to_string());
                    out.push(d.to_string());
                }
                push_pterm_vec(env, out);
            }
            SOp::EnterLam => out.push("EL".into()),
            SOp::PickRig(idx) => {
                out.push("PR".into());
                out.push(idx.to_string());
            }
        }
    }
}
