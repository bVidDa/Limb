//! Exact Rust mirror of `lean/Theory/KrivineParam.lean`:
//! `PTerm`, `PStkItem`, `POp`, `KrivineParamCert`, independent verifier, and `BKP` wire emitter.

use crate::schemes::SchemeTerm;
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

/// Parametric term with De Bruijn bound vars, schematic `TVar`s, closed constants, and 1-hole wraps.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PTerm {
    BVar(u32),
    TVar(u32),
    Const(SchemeTerm),
    Lam(Box<PTerm>),
    App(Box<PTerm>, Box<PTerm>),
    Wrap {
        wid: usize,
        a: u32,
        b: u32,
        base: Box<PTerm>,
    },
}

/// Parametric Krivine stack item: a single argument or a linearly-repeated block.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum PStkItem {
    Single(PTerm),
    Rep { a: u32, b: u32, blk: Vec<PTerm> },
}

/// Symbolic Krivine VM operation mirroring `Limb.Theory.KrivineParam.POp`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum POp {
    Beta,
    UnfoldWrap,
    UnfoldRep,
    ApplyIH {
        env: Vec<PTerm>,
    },
    ApplyLemma {
        lid: usize,
        c: u32,
        d: u32,
        env: Vec<PTerm>,
    },
    EnterLam,
    PickRig(usize),
}

/// Loop soundness mode: exact-stack `KMove` (`K`) or polymorphic-tail `Head` (`W`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoopMode {
    KMode,
    WMode,
}

/// Stratified inductive lemma certificate (`n = 0` base + `n + 1` step with IH at `n`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LemmaCert {
    pub lhs_head: PTerm,
    pub lhs_stk: Vec<PStkItem>,
    pub rhs_head: PTerm,
    pub rhs_stk: Vec<PStkItem>,
    pub strict: bool,
    pub base_ops: Vec<POp>,
    pub step_ops: Vec<POp>,
}

/// Complete `BKP` divergence certificate verifiable by `Limb.Theory.KrivineParam`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KrivineParamCert {
    pub(crate) wrappers: Vec<SchemeTerm>,
    pub(crate) lemmas: Vec<LemmaCert>,
    pub(crate) mode: LoopMode,
    pub(crate) pre_ops: Vec<POp>,
    pub(crate) n0: u32,
    pub(crate) init_xs: Vec<PTerm>,
    pub(crate) inv_head: PTerm,
    pub(crate) inv_stk: Vec<PStkItem>,
    pub(crate) loop_ops: Vec<POp>,
    pub(crate) step_c: u32,
    pub(crate) step_d: u32,
    pub(crate) next_xs: Vec<PTerm>,
}

impl KrivineParamCert {
    /// Loop soundness mode (`KMode` or `WMode`).
    pub fn mode(&self) -> LoopMode {
        self.mode
    }
}

// ============================================================================
// Term Helpers (Operating Directly on `crate::schemes::SchemeTerm`)
// ============================================================================

pub(crate) fn lam(b: SchemeTerm) -> SchemeTerm {
    Lam(Arc::new(b))
}

pub(crate) fn app(f: SchemeTerm, a: SchemeTerm) -> SchemeTerm {
    App(Arc::new(f), Arc::new(a))
}

pub(crate) fn term_closed(t: &SchemeTerm, d: usize) -> bool {
    match t {
        Var(i) => *i < d,
        Lam(b) => term_closed(b, d + 1),
        App(f, a) => term_closed(f, d) && term_closed(a, d),
    }
}

pub(crate) fn term_size(t: &SchemeTerm) -> usize {
    match t {
        Var(_) => 1,
        Lam(b) => 1 + term_size(b),
        App(f, a) => 1 + term_size(f) + term_size(a),
    }
}

pub(crate) fn term_lift(t: &SchemeTerm, cut: usize) -> SchemeTerm {
    match t {
        Var(i) => Var(if *i < cut { *i } else { *i + 1 }),
        Lam(b) => lam(term_lift(b, cut + 1)),
        App(f, a) => app(term_lift(f, cut), term_lift(a, cut)),
    }
}

pub(crate) fn term_lift0(t: &SchemeTerm, k: usize) -> SchemeTerm {
    let mut cur = t.clone();
    for _ in 0..k {
        cur = term_lift(&cur, 0);
    }
    cur
}

pub(crate) fn term_subst(t: &SchemeTerm, k: usize, u: &SchemeTerm) -> SchemeTerm {
    match t {
        Var(i) if *i < k => Var(*i),
        Var(i) if *i == k => u.clone(),
        Var(i) => Var(*i - 1),
        Lam(b) => lam(term_subst(b, k + 1, &term_lift(u, 0))),
        App(f, a) => app(term_subst(f, k, u), term_subst(a, k, u)),
    }
}

pub(crate) fn term_size_capped(t: &SchemeTerm, cap: usize) -> Option<usize> {
    fn go(t: &SchemeTerm, rem: &mut usize) -> bool {
        if *rem == 0 {
            return false;
        }
        *rem -= 1;
        match t {
            Var(_) => true,
            Lam(b) => go(b, rem),
            App(f, a) => go(f, rem) && go(a, rem),
        }
    }
    let mut rem = cap;
    go(t, &mut rem).then_some(cap - rem)
}

pub(crate) fn term_lift_by_capped(
    t: &SchemeTerm,
    cut: usize,
    delta: usize,
    budget: &mut usize,
) -> Option<SchemeTerm> {
    if *budget == 0 {
        return None;
    }
    *budget -= 1;
    match t {
        Var(i) => Some(Var(if *i < cut { *i } else { *i + delta })),
        Lam(b) => Some(lam(term_lift_by_capped(b, cut + 1, delta, budget)?)),
        App(f, a) => Some(app(
            term_lift_by_capped(f, cut, delta, budget)?,
            term_lift_by_capped(a, cut, delta, budget)?,
        )),
    }
}

pub(crate) fn term_subst_capped(
    t: &SchemeTerm,
    k: usize,
    u: &SchemeTerm,
    budget: &mut usize,
) -> Option<SchemeTerm> {
    fn go(
        t: &SchemeTerm,
        k: usize,
        u: &SchemeTerm,
        shift: usize,
        budget: &mut usize,
    ) -> Option<SchemeTerm> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        match t {
            Var(i) if *i < k => Some(Var(*i)),
            Var(i) if *i == k => {
                if shift == 0 {
                    let sz = term_size_capped(u, *budget)?;
                    *budget -= sz;
                    Some(u.clone())
                } else {
                    term_lift_by_capped(u, 0, shift, budget)
                }
            }
            Var(i) => Some(Var(*i - 1)),
            Lam(b) => Some(lam(go(b, k + 1, u, shift + 1, budget)?)),
            App(f, a) => Some(app(
                go(f, k, u, shift, budget)?,
                go(a, k, u, shift, budget)?,
            )),
        }
    }
    go(t, k, u, 0, budget)
}

pub(crate) fn term_wrap_n(w: &SchemeTerm, n: u32, base: &SchemeTerm) -> SchemeTerm {
    let mut cur = base.clone();
    for _ in 0..n {
        cur = term_subst(w, 0, &cur);
    }
    cur
}

pub(crate) fn term_split_apps(mut t: SchemeTerm) -> (SchemeTerm, Vec<SchemeTerm>) {
    let mut args = Vec::new();
    while let App(f, a) = t {
        args.push((*a).clone());
        t = (*f).clone();
    }
    args.reverse();
    (t, args)
}

pub(crate) fn term_abstract_sub(t: &SchemeTerm, sub: &SchemeTerm, d: usize) -> (SchemeTerm, usize) {
    let shifted = term_lift0(sub, d);
    if t == &shifted {
        return (Var(d), 1);
    }
    match t {
        Var(i) => (Var(if *i < d { *i } else { *i + 1 }), 0),
        Lam(b) => {
            let (b2, c) = term_abstract_sub(b, sub, d + 1);
            (lam(b2), c)
        }
        App(f, a) => {
            let (f2, cf) = term_abstract_sub(f, sub, d);
            let (a2, ca) = term_abstract_sub(a, sub, d);
            (app(f2, a2), cf + ca)
        }
    }
}

pub(crate) fn encode_open_blc(t: &SchemeTerm) -> String {
    fn go(t: &SchemeTerm, out: &mut String) {
        match t {
            Var(i) => {
                for _ in 0..=*i {
                    out.push('1');
                }
                out.push('0');
            }
            Lam(b) => {
                out.push_str("00");
                go(b, out);
            }
            App(f, a) => {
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

// ============================================================================
// `PTerm` Operations & Structural/Semantic Equivalence
// ============================================================================

impl PTerm {
    pub fn from_term(t: &SchemeTerm) -> Self {
        match t {
            Var(i) => PTerm::BVar(*i as u32),
            Lam(b) => PTerm::Lam(Box::new(PTerm::from_term(b))),
            App(f, a) => PTerm::App(Box::new(PTerm::from_term(f)), Box::new(PTerm::from_term(a))),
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
            PTerm::Wrap { wid, a, b, base } => PTerm::Wrap {
                wid: *wid,
                a: *a,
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
            PTerm::Wrap { wid, a, b, base } => PTerm::Wrap {
                wid: *wid,
                a: *a,
                b: *b,
                base: Box::new(base.psubst(k, u)),
            },
        }
    }

    pub fn inst(&self, c: u32, d: u32, env: &[PTerm], bd: u32) -> PTerm {
        match self {
            PTerm::BVar(i) => PTerm::BVar(*i),
            PTerm::TVar(i) => env
                .get(*i as usize)
                .cloned()
                .unwrap_or(PTerm::BVar(0))
                .plift0(bd),
            PTerm::Const(t) => PTerm::Const(t.clone()),
            PTerm::Lam(b) => PTerm::Lam(Box::new(b.inst(c, d, env, bd + 1))),
            PTerm::App(f, a) => PTerm::App(
                Box::new(f.inst(c, d, env, bd)),
                Box::new(a.inst(c, d, env, bd)),
            ),
            PTerm::Wrap { wid, a, b, base } => PTerm::Wrap {
                wid: *wid,
                a: *a * c,
                b: *a * d + *b,
                base: Box::new(base.inst(c, d, env, bd)),
            },
        }
    }

    pub fn eval(&self, ws: &[SchemeTerm], d: u32, n: u32, xs: &[SchemeTerm]) -> SchemeTerm {
        match self {
            PTerm::BVar(i) => Var(*i as usize),
            PTerm::TVar(i) => {
                let base = xs.get(*i as usize).cloned().unwrap_or(Var(0));
                term_lift0(&base, d as usize)
            }
            PTerm::Const(t) => t.clone(),
            PTerm::Lam(b) => lam(b.eval(ws, d + 1, n, xs)),
            PTerm::App(f, a) => app(f.eval(ws, d, n, xs), a.eval(ws, d, n, xs)),
            PTerm::Wrap { wid, a, b, base } => {
                term_wrap_n(&ws[*wid], *a * n + *b, &base.eval(ws, d, n, xs))
            }
        }
    }

    pub fn max_tvar(&self) -> Option<u32> {
        match self {
            PTerm::BVar(_) | PTerm::Const(_) => None,
            PTerm::TVar(i) => Some(*i),
            PTerm::Lam(b) => b.max_tvar(),
            PTerm::App(f, a) => match (f.max_tvar(), a.max_tvar()) {
                (Some(x), Some(y)) => Some(x.max(y)),
                (Some(x), None) | (None, Some(x)) => Some(x),
                (None, None) => None,
            },
            PTerm::Wrap { base, .. } => base.max_tvar(),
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
}

pub(crate) fn inst_stk(stk: &[PStkItem], c: u32, d: u32, env: &[PTerm]) -> Vec<PStkItem> {
    stk.iter()
        .map(|it| match it {
            PStkItem::Single(t) => PStkItem::Single(t.inst(c, d, env, 0)),
            PStkItem::Rep { a, b, blk } => PStkItem::Rep {
                a: *a * c,
                b: *a * d + *b,
                blk: blk.iter().map(|t| t.inst(c, d, env, 0)).collect(),
            },
        })
        .collect()
}

pub(crate) fn ok_stk(stk: &[PStkItem], nw: usize) -> bool {
    stk.iter().all(|it| match it {
        PStkItem::Single(t) => t.ok(nw),
        PStkItem::Rep { blk, .. } => blk.iter().all(|t| t.ok(nw)),
    })
}

pub(crate) fn flatten_wrap(p: &PTerm) -> PTerm {
    match p {
        PTerm::Wrap { wid, a, b, base } => match flatten_wrap(base) {
            PTerm::Wrap {
                wid: wid2,
                a: a2,
                b: b2,
                base: base2,
            } if wid2 == *wid => PTerm::Wrap {
                wid: *wid,
                a: *a + a2,
                b: *b + b2,
                base: base2,
            },
            inner => PTerm::Wrap {
                wid: *wid,
                a: *a,
                b: *b,
                base: Box::new(inner),
            },
        },
        other => other.clone(),
    }
}

fn unfold_one_wrap(ws: &[SchemeTerm], wid: usize, a: u32, b: u32, base: &PTerm) -> PTerm {
    PTerm::from_term(&ws[wid]).psubst(
        0,
        &PTerm::Wrap {
            wid,
            a,
            b,
            base: Box::new(base.clone()),
        },
    )
}

pub(crate) fn p_equiv(ws: &[SchemeTerm], fuel: usize, p0: &PTerm, q0: &PTerm) -> bool {
    if p0 == q0 {
        return true;
    }
    if fuel == 0 {
        return false;
    }
    let p = flatten_wrap(p0);
    let q = flatten_wrap(q0);
    if p == q {
        return true;
    }
    if let PTerm::Wrap {
        a: 0, b: 0, base, ..
    } = &p
    {
        return p_equiv(ws, fuel - 1, base, &q);
    }
    if let PTerm::Wrap {
        a: 0, b: 0, base, ..
    } = &q
    {
        return p_equiv(ws, fuel - 1, &p, base);
    }
    if let (
        PTerm::Wrap {
            wid: w1,
            a: a1,
            b: b1,
            base: base1,
        },
        PTerm::Wrap {
            wid: w2,
            a: a2,
            b: b2,
            base: base2,
        },
    ) = (&p, &q)
    {
        if w1 == w2 && a1 == a2 {
            return if b1 == b2 {
                p_equiv(ws, fuel - 1, base1, base2)
            } else if b1 > b2 {
                let lhs = PTerm::Wrap {
                    wid: *w1,
                    a: 0,
                    b: b1 - b2,
                    base: base1.clone(),
                };
                p_equiv(ws, fuel - 1, &lhs, base2)
            } else {
                let rhs = PTerm::Wrap {
                    wid: *w2,
                    a: 0,
                    b: b2 - b1,
                    base: base2.clone(),
                };
                p_equiv(ws, fuel - 1, base1, &rhs)
            };
        }
    }
    if let PTerm::Wrap { wid, a, b, base } = &p {
        if *b > 0 {
            let unf = unfold_one_wrap(ws, *wid, *a, *b - 1, base);
            return p_equiv(ws, fuel - 1, &unf, &q);
        }
    }
    if let PTerm::Wrap { wid, a, b, base } = &q {
        if *b > 0 {
            let unf = unfold_one_wrap(ws, *wid, *a, *b - 1, base);
            return p_equiv(ws, fuel - 1, &p, &unf);
        }
    }
    if let PTerm::Const(t) = &p {
        return p_equiv(ws, fuel - 1, &PTerm::from_term(t), &q);
    }
    if let PTerm::Const(t) = &q {
        return p_equiv(ws, fuel - 1, &p, &PTerm::from_term(t));
    }
    match (&p, &q) {
        (PTerm::Lam(b1), PTerm::Lam(b2)) => p_equiv(ws, fuel - 1, b1, b2),
        (PTerm::App(f1, a1), PTerm::App(f2, a2)) => {
            p_equiv(ws, fuel - 1, f1, f2) && p_equiv(ws, fuel - 1, a1, a2)
        }
        _ => false,
    }
}

pub(crate) fn stk_prefix_equiv(
    ws: &[SchemeTerm],
    fuel: usize,
    cur: &[PStkItem],
    pat: &[PStkItem],
) -> Option<Vec<PStkItem>> {
    if fuel == 0 {
        return None;
    }
    if pat.is_empty() {
        return Some(cur.to_vec());
    }
    if let Some(PStkItem::Rep { a: 0, b: 0, .. }) = pat.first() {
        return stk_prefix_equiv(ws, fuel - 1, cur, &pat[1..]);
    }
    if let Some(PStkItem::Rep { a: 0, b: 0, .. }) = cur.first() {
        return stk_prefix_equiv(ws, fuel - 1, &cur[1..], pat);
    }
    if cur.is_empty() {
        return None;
    }
    match (&cur[0], &pat[0]) {
        (PStkItem::Single(t1), PStkItem::Single(t2)) => p_equiv(ws, 40, t1, t2)
            .then(|| stk_prefix_equiv(ws, fuel - 1, &cur[1..], &pat[1..]))
            .flatten(),
        (
            PStkItem::Rep {
                a: a1,
                b: b1,
                blk: blk1,
            },
            PStkItem::Rep {
                a: a2,
                b: b2,
                blk: blk2,
            },
        ) if blk1.len() == blk2.len()
            && a1 == a2
            && blk1
                .iter()
                .zip(blk2.iter())
                .all(|(x, y)| p_equiv(ws, 40, x, y)) =>
        {
            if b1 == b2 {
                stk_prefix_equiv(ws, fuel - 1, &cur[1..], &pat[1..])
            } else if b1 > b2 {
                let mut next = vec![PStkItem::Rep {
                    a: 0,
                    b: b1 - b2,
                    blk: blk1.clone(),
                }];
                next.extend_from_slice(&cur[1..]);
                stk_prefix_equiv(ws, fuel - 1, &next, &pat[1..])
            } else {
                let mut next = vec![PStkItem::Rep {
                    a: 0,
                    b: b2 - b1,
                    blk: blk2.clone(),
                }];
                next.extend_from_slice(&pat[1..]);
                stk_prefix_equiv(ws, fuel - 1, &cur[1..], &next)
            }
        }
        (PStkItem::Rep { a, b, blk }, PStkItem::Single(_)) if *b > 0 => {
            let mut next: Vec<PStkItem> = blk.iter().cloned().map(PStkItem::Single).collect();
            next.push(PStkItem::Rep {
                a: *a,
                b: *b - 1,
                blk: blk.clone(),
            });
            next.extend_from_slice(&cur[1..]);
            stk_prefix_equiv(ws, fuel - 1, &next, pat)
        }
        (PStkItem::Single(_), PStkItem::Rep { a, b, blk }) if *b > 0 => {
            let mut next: Vec<PStkItem> = blk.iter().cloned().map(PStkItem::Single).collect();
            next.push(PStkItem::Rep {
                a: *a,
                b: *b - 1,
                blk: blk.clone(),
            });
            next.extend_from_slice(&pat[1..]);
            stk_prefix_equiv(ws, fuel - 1, cur, &next)
        }
        _ => None,
    }
}

pub(crate) fn stk_exact_equiv(ws: &[SchemeTerm], cur: &[PStkItem], pat: &[PStkItem]) -> bool {
    stk_prefix_equiv(ws, 80, cur, pat).is_some_and(|tail| {
        tail.iter()
            .all(|it| matches!(it, PStkItem::Rep { a: 0, b: 0, .. }))
    })
}

pub(crate) fn push_apps(mut head: PTerm, stk: &mut Vec<PStkItem>) -> PTerm {
    let mut pushed = Vec::new();
    while let PTerm::App(f, a) = head {
        pushed.push(PStkItem::Single(*a));
        head = *f;
    }
    if !pushed.is_empty() {
        pushed.reverse();
        pushed.append(stk);
        *stk = pushed;
    }
    head
}

// ============================================================================
// Symbolic VM & Independent Verifier (Exact Mirror of `KrivineParam.lean`)
// ============================================================================

#[derive(Clone, Debug)]
pub(crate) struct SymState {
    pub head: PTerm,
    pub stk: Vec<PStkItem>,
    pub strict: bool,
}

pub(crate) fn exec_ops(
    ws: &[SchemeTerm],
    lemmas: &[LemmaCert],
    ih_lemma: Option<&LemmaCert>,
    allow_kmove: bool,
    mut st: SymState,
    ops: &[POp],
) -> Result<SymState, String> {
    for (step_i, op) in ops.iter().enumerate() {
        st.head = push_apps(st.head, &mut st.stk);
        match op {
            POp::Beta => {
                let body = match st.head {
                    PTerm::Lam(b) => *b,
                    PTerm::Const(Lam(b)) => PTerm::from_term(&b),
                    other => return Err(format!("op {step_i} Beta: head not Lam: {other:?}")),
                };
                if st.stk.is_empty() {
                    return Err(format!("op {step_i} Beta: empty stack"));
                }
                let PStkItem::Single(arg) = st.stk.remove(0) else {
                    return Err(format!("op {step_i} Beta: top of stk not Single"));
                };
                st.head = body.psubst(0, &arg);
                st.strict = true;
            }
            POp::UnfoldWrap => {
                st.head = flatten_wrap(&st.head);
                match st.head {
                    PTerm::Wrap {
                        a: 0, b: 0, base, ..
                    } => st.head = *base,
                    PTerm::Wrap { wid, a, b, base } if b > 0 => {
                        st.head = unfold_one_wrap(ws, wid, a, b - 1, &base);
                    }
                    other => return Err(format!("op {step_i} UnfoldWrap: {other:?}")),
                }
            }
            POp::UnfoldRep => {
                if st.stk.is_empty() {
                    return Err(format!("op {step_i} UnfoldRep: empty stack"));
                }
                match st.stk.remove(0) {
                    PStkItem::Rep { a: 0, b: 0, .. } => {}
                    PStkItem::Rep { a, b, blk } if b > 0 => {
                        let mut prefix: Vec<PStkItem> =
                            blk.iter().cloned().map(PStkItem::Single).collect();
                        prefix.push(PStkItem::Rep { a, b: b - 1, blk });
                        prefix.extend(st.stk);
                        st.stk = prefix;
                    }
                    other => return Err(format!("op {step_i} UnfoldRep: {other:?}")),
                }
            }
            POp::ApplyIH { env } => {
                let lem = ih_lemma.ok_or_else(|| format!("op {step_i} ApplyIH forbidden"))?;
                if !env.iter().all(|e| e.ok(ws.len())) {
                    return Err(format!("op {step_i} ApplyIH: env not ok"));
                }
                apply_lem_step(ws, lem, 1, 0, env, &mut st, step_i)?;
            }
            POp::ApplyLemma { lid, c, d, env } => {
                let lem = lemmas
                    .get(*lid)
                    .ok_or_else(|| format!("op {step_i} ApplyLemma: bad lid {lid}"))?;
                if !env.iter().all(|e| e.ok(ws.len())) {
                    return Err(format!("op {step_i} ApplyLemma: env not ok"));
                }
                apply_lem_step(ws, lem, *c, *d, env, &mut st, step_i)?;
            }
            POp::EnterLam => {
                if !allow_kmove {
                    return Err(format!("op {step_i} EnterLam forbidden"));
                }
                if !st
                    .stk
                    .iter()
                    .all(|it| matches!(it, PStkItem::Rep { a: 0, b: 0, .. }))
                {
                    return Err(format!("op {step_i} EnterLam: non-empty stack"));
                }
                st.stk.clear();
                st.head = match st.head {
                    PTerm::Lam(b) => *b,
                    PTerm::Const(Lam(b)) => PTerm::from_term(&b),
                    other => return Err(format!("op {step_i} EnterLam: {other:?}")),
                };
                st.strict = true;
            }
            POp::PickRig(idx) => {
                if !allow_kmove || !matches!(st.head, PTerm::BVar(_)) || *idx >= st.stk.len() {
                    return Err(format!("op {step_i} PickRig({idx}) invalid"));
                }
                if !(0..=*idx).all(|j| matches!(st.stk[j], PStkItem::Single(_))) {
                    return Err(format!("op {step_i} PickRig({idx}): non-Single prefix"));
                }
                let PStkItem::Single(picked) = st.stk[*idx].clone() else {
                    return Err(format!("op {step_i} PickRig({idx}): bad item"));
                };
                st.head = picked;
                st.stk.clear();
                st.strict = true;
            }
        }
    }
    st.head = push_apps(st.head, &mut st.stk);
    Ok(st)
}

fn apply_lem_step(
    ws: &[SchemeTerm],
    lem: &LemmaCert,
    c: u32,
    d: u32,
    env: &[PTerm],
    st: &mut SymState,
    step_i: usize,
) -> Result<(), String> {
    let lhs_h = lem.lhs_head.inst(c, d, env, 0);
    let lhs_s = inst_stk(&lem.lhs_stk, c, d, env);
    if !p_equiv(ws, 60, &st.head, &lhs_h) {
        return Err(format!("op {step_i} lemma head mismatch"));
    }
    let tail = stk_prefix_equiv(ws, 80, &st.stk, &lhs_s)
        .ok_or_else(|| format!("op {step_i} lemma stk mismatch"))?;
    st.head = lem.rhs_head.inst(c, d, env, 0);
    let mut ns = inst_stk(&lem.rhs_stk, c, d, env);
    ns.extend(tail);
    st.stk = ns;
    st.strict = st.strict || lem.strict;
    Ok(())
}
