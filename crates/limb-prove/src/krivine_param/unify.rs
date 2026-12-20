//! Anti-unification, structural pattern matching, and CEGLG lemma generalization
//! for `KrivineParam` (`BKP`).

use super::cert::{
    flatten_wrap, inst_stk, p_equiv, stk_exact_equiv, stk_prefix_equiv, PStkItem, PTerm,
};
use super::eval::{refold_pterm, unshift_pterm};
use crate::schemes::SchemeTerm;
use std::collections::HashMap;
use SchemeTerm::{App, Lam};

#[derive(Default)]
pub(crate) struct AntiUnifier {
    pub vars: Vec<(PTerm, PTerm)>,
    pub has_growing_param: bool,
}

impl AntiUnifier {
    pub(crate) fn unify_pterm(&mut self, p1: &PTerm, p2: &PTerm, d: u32) -> Option<PTerm> {
        if p1 == p2 {
            return Some(p1.clone());
        }
        let q1 = flatten_wrap(p1);
        let q2 = flatten_wrap(p2);
        if q1 == q2 {
            return Some(q1);
        }
        if let (
            PTerm::Wrap {
                wid: w1,
                a: 0,
                b: b1,
                base: base1,
            },
            PTerm::Wrap {
                wid: w2,
                a: 0,
                b: b2,
                base: base2,
            },
        ) = (&q1, &q2)
        {
            if w1 == w2 && b2 > b1 && b2 - b1 <= 4 {
                if let Some(ub) = self.unify_pterm(base1, base2, d) {
                    self.has_growing_param = true;
                    return Some(PTerm::Wrap {
                        wid: *w1,
                        a: b2 - b1,
                        b: *b1,
                        base: Box::new(ub),
                    });
                }
            }
        }
        if let PTerm::Wrap {
            wid: w2,
            a: 0,
            b: b2,
            base: base2,
        } = &q2
        {
            if *b2 > 0 && *b2 <= 4 {
                if let Some(ub) = self.unify_pterm(&q1, base2, d) {
                    self.has_growing_param = true;
                    return Some(PTerm::Wrap {
                        wid: *w2,
                        a: *b2,
                        b: 0,
                        base: Box::new(ub),
                    });
                }
            }
        }
        if let PTerm::Const(t1) = &q1 {
            if !matches!(&q2, PTerm::Const(_)) {
                return self.unify_pterm(&PTerm::from_term(t1), &q2, d);
            }
        }
        if let PTerm::Const(t2) = &q2 {
            if !matches!(&q1, PTerm::Const(_)) {
                return self.unify_pterm(&q1, &PTerm::from_term(t2), d);
            }
        }
        match (&q1, &q2) {
            (PTerm::Lam(b1), PTerm::Lam(b2)) => {
                Some(PTerm::Lam(Box::new(self.unify_pterm(b1, b2, d + 1)?)))
            }
            (PTerm::App(f1, a1), PTerm::App(f2, a2)) => Some(PTerm::App(
                Box::new(self.unify_pterm(f1, f2, d)?),
                Box::new(self.unify_pterm(a1, a2, d)?),
            )),
            (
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
            ) if w1 == w2 && a1 == a2 && b1 == b2 => Some(PTerm::Wrap {
                wid: *w1,
                a: *a1,
                b: *b1,
                base: Box::new(self.unify_pterm(base1, base2, d)?),
            }),
            _ => {
                let u1 = unshift_pterm(&q1, d, 0)?;
                let u2 = unshift_pterm(&q2, d, 0)?;
                for (i, (v1, v2)) in self.vars.iter().enumerate() {
                    if v1 == &u1 && v2 == &u2 {
                        return Some(PTerm::TVar(i as u32));
                    }
                }
                if self.vars.len() >= 6 {
                    return None;
                }
                let id = self.vars.len() as u32;
                self.vars.push((u1, u2));
                Some(PTerm::TVar(id))
            }
        }
    }

    pub(crate) fn unify_stk_item(&mut self, s1: &PStkItem, s2: &PStkItem) -> Option<PStkItem> {
        match (s1, s2) {
            (PStkItem::Single(t1), PStkItem::Single(t2)) => {
                Some(PStkItem::Single(self.unify_pterm(t1, t2, 0)?))
            }
            (
                PStkItem::Rep {
                    a: 0,
                    b: b1,
                    blk: blk1,
                },
                PStkItem::Rep {
                    a: 0,
                    b: b2,
                    blk: blk2,
                },
            ) if blk1.len() == blk2.len() && b2 >= b1 => {
                let mut ublk = Vec::new();
                for (x, y) in blk1.iter().zip(blk2.iter()) {
                    ublk.push(self.unify_pterm(x, y, 0)?);
                }
                if b2 > b1 {
                    self.has_growing_param = true;
                }
                Some(PStkItem::Rep {
                    a: b2 - b1,
                    b: *b1,
                    blk: ublk,
                })
            }
            (
                PStkItem::Single(t1),
                PStkItem::Rep {
                    a: 0,
                    b: b2,
                    blk: blk2,
                },
            ) if blk2.len() == 1 && *b2 >= 2 => {
                let ut = self.unify_pterm(t1, &blk2[0], 0)?;
                self.has_growing_param = true;
                Some(PStkItem::Rep {
                    a: b2 - 1,
                    b: 1,
                    blk: vec![ut],
                })
            }
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct MatchRes {
    pub c: u32,
    pub d: u32,
    pub env: Vec<PTerm>,
}

#[allow(clippy::too_many_arguments)]
fn match_pterm(
    ws: &[SchemeTerm],
    pat: &PTerm,
    cur: &PTerm,
    bd: u32,
    c_opt: &mut Option<u32>,
    d_opt: &mut Option<u32>,
    env: &mut HashMap<u32, PTerm>,
    mismatch_hint: &mut Option<(PTerm, PTerm)>,
) -> bool {
    let p = flatten_wrap(pat);
    let q = refold_pterm(ws, cur);
    match &p {
        PTerm::TVar(i) => {
            let Some(cand) = unshift_pterm(&q, bd, 0) else {
                return false;
            };
            if let Some(prev) = env.get(i) {
                p_equiv(ws, 30, prev, &cand)
            } else {
                env.insert(*i, cand);
                true
            }
        }
        PTerm::BVar(i) => matches!(q, PTerm::BVar(j) if *i == j),
        PTerm::Const(t) => {
            if p_equiv(ws, 30, &p, &q) {
                true
            } else {
                if mismatch_hint.is_none() {
                    if let Some(u) = unshift_pterm(&q, bd, 0) {
                        *mismatch_hint = Some((PTerm::Const(t.clone()), u));
                    }
                }
                false
            }
        }
        PTerm::Lam(pb) => match &q {
            PTerm::Lam(qb) => match_pterm(ws, pb, qb, bd + 1, c_opt, d_opt, env, mismatch_hint),
            PTerm::Const(Lam(qb)) => match_pterm(
                ws,
                pb,
                &PTerm::from_term(qb),
                bd + 1,
                c_opt,
                d_opt,
                env,
                mismatch_hint,
            ),
            _ => false,
        },
        PTerm::App(pf, pa) => match &q {
            PTerm::App(qf, qa) => {
                match_pterm(ws, pf, qf, bd, c_opt, d_opt, env, mismatch_hint)
                    && match_pterm(ws, pa, qa, bd, c_opt, d_opt, env, mismatch_hint)
            }
            PTerm::Const(App(qf, qa)) => {
                match_pterm(
                    ws,
                    pf,
                    &PTerm::from_term(qf),
                    bd,
                    c_opt,
                    d_opt,
                    env,
                    mismatch_hint,
                ) && match_pterm(
                    ws,
                    pa,
                    &PTerm::from_term(qa),
                    bd,
                    c_opt,
                    d_opt,
                    env,
                    mismatch_hint,
                )
            }
            _ => false,
        },
        PTerm::Wrap {
            wid: pw,
            a: pa,
            b: pb,
            base: pbase,
        } => {
            if *pa == 0 {
                if let PTerm::Wrap {
                    wid: qw,
                    a: 0,
                    b: qb,
                    base: qbase,
                } = &q
                {
                    if pw == qw && qb >= pb {
                        let rem = if qb == pb {
                            (**qbase).clone()
                        } else {
                            PTerm::Wrap {
                                wid: *qw,
                                a: 0,
                                b: qb - pb,
                                base: qbase.clone(),
                            }
                        };
                        return match_pterm(ws, pbase, &rem, bd, c_opt, d_opt, env, mismatch_hint);
                    }
                }
                if *pb > 0 {
                    let unf = PTerm::from_term(&ws[*pw]).psubst(
                        0,
                        &PTerm::Wrap {
                            wid: *pw,
                            a: 0,
                            b: pb - 1,
                            base: pbase.clone(),
                        },
                    );
                    return match_pterm(ws, &unf, &q, bd, c_opt, d_opt, env, mismatch_hint);
                }
                return match_pterm(ws, pbase, &q, bd, c_opt, d_opt, env, mismatch_hint);
            }
            if let PTerm::Wrap {
                wid: qw,
                a: qa,
                b: qb,
                base: qbase,
            } = &q
            {
                if pw != qw || qa % pa != 0 {
                    return false;
                }
                let c_val = qa / pa;
                if c_opt.is_some_and(|prev| prev != c_val) {
                    return false;
                }
                *c_opt = Some(c_val);
                let d_cands: Vec<u32> = if let Some(fixed_d) = *d_opt {
                    vec![fixed_d]
                } else if *qb >= *pb {
                    (0..=(qb - pb) / pa).rev().collect()
                } else {
                    vec![]
                };
                for d_val in d_cands {
                    if pa * d_val + pb > *qb {
                        continue;
                    }
                    let rem_b = qb - (pa * d_val + pb);
                    let rem_q = if rem_b == 0 {
                        (**qbase).clone()
                    } else {
                        PTerm::Wrap {
                            wid: *qw,
                            a: 0,
                            b: rem_b,
                            base: qbase.clone(),
                        }
                    };
                    let (mut ec, mut cc, mut dc, mut hc) =
                        (env.clone(), *c_opt, Some(d_val), mismatch_hint.clone());
                    if match_pterm(ws, pbase, &rem_q, bd, &mut cc, &mut dc, &mut ec, &mut hc) {
                        *c_opt = cc;
                        *d_opt = dc;
                        *env = ec;
                        *mismatch_hint = hc;
                        return true;
                    }
                    if mismatch_hint.is_none() && hc.is_some() {
                        *mismatch_hint = hc;
                    }
                }
                return false;
            }
            if *pb == 0
                && (c_opt.is_none() || *c_opt == Some(0))
                && (d_opt.is_none() || *d_opt == Some(0))
            {
                let (mut ec, mut cc, mut dc) = (env.clone(), Some(0), Some(0));
                if match_pterm(ws, pbase, &q, bd, &mut cc, &mut dc, &mut ec, mismatch_hint) {
                    *c_opt = cc;
                    *d_opt = dc;
                    *env = ec;
                    return true;
                }
            }
            false
        }
    }
}

pub(crate) fn match_state(
    ws: &[SchemeTerm],
    pat_h: &PTerm,
    pat_s: &[PStkItem],
    cur_h: &PTerm,
    cur_s: &[PStkItem],
    fix_cd: Option<(u32, u32)>,
    exact_stk: bool,
) -> (Option<MatchRes>, Option<(PTerm, PTerm)>) {
    let mut c_opt = fix_cd.map(|x| x.0);
    let mut d_opt = fix_cd.map(|x| x.1);
    let mut env_map = HashMap::new();
    let mut hint = None;

    if !match_pterm(
        ws,
        pat_h,
        cur_h,
        0,
        &mut c_opt,
        &mut d_opt,
        &mut env_map,
        &mut hint,
    ) || cur_s.len() < pat_s.len()
        || (exact_stk && cur_s.len() != pat_s.len())
    {
        return (None, hint);
    }
    for (ps, cs) in pat_s.iter().zip(cur_s.iter()) {
        match (ps, cs) {
            (PStkItem::Single(pt), PStkItem::Single(ct)) => {
                if !match_pterm(
                    ws,
                    pt,
                    ct,
                    0,
                    &mut c_opt,
                    &mut d_opt,
                    &mut env_map,
                    &mut hint,
                ) {
                    return (None, hint);
                }
            }
            (
                PStkItem::Rep {
                    a: pa,
                    b: pb,
                    blk: pblk,
                },
                PStkItem::Rep {
                    a: qa,
                    b: qb,
                    blk: qblk,
                },
            ) if pblk.len() == qblk.len() => {
                for (pt, ct) in pblk.iter().zip(qblk.iter()) {
                    if !match_pterm(
                        ws,
                        pt,
                        ct,
                        0,
                        &mut c_opt,
                        &mut d_opt,
                        &mut env_map,
                        &mut hint,
                    ) {
                        return (None, hint);
                    }
                }
                if *pa > 0 {
                    if qa % pa != 0 || *qb < *pb {
                        return (None, hint);
                    }
                    let c_val = qa / pa;
                    if c_opt.is_some_and(|pc| pc != c_val) {
                        return (None, hint);
                    }
                    c_opt = Some(c_val);
                    let d_val = (qb - pb) / pa;
                    if pa * d_val + pb != *qb || d_opt.is_some_and(|pd| pd != d_val) {
                        return (None, hint);
                    }
                    d_opt = Some(d_val);
                } else if *qa != 0 || *qb != *pb {
                    return (None, hint);
                }
            }
            _ => return (None, hint),
        }
    }
    let c = c_opt.unwrap_or(1);
    let d = d_opt.unwrap_or(0);
    let max_v = env_map.keys().copied().max().map_or(0, |m| m + 1);
    let mut env = vec![PTerm::BVar(0); max_v as usize];
    for (k, v) in env_map {
        env[k as usize] = v;
    }
    let inst_h = pat_h.inst(c, d, &env, 0);
    let inst_s = inst_stk(pat_s, c, d, &env);
    if !p_equiv(ws, 60, cur_h, &inst_h) {
        return (None, hint);
    }
    let stk_ok = if exact_stk {
        stk_exact_equiv(ws, cur_s, &inst_s)
    } else {
        stk_prefix_equiv(ws, 80, cur_s, &inst_s).is_some()
    };
    if stk_ok {
        (Some(MatchRes { c, d, env }), None)
    } else {
        (None, hint)
    }
}

pub(crate) fn strip_tvar_wrap_offset(p: &PTerm) -> (PTerm, bool) {
    match p {
        PTerm::Wrap { wid, a, b, base } if *a > 0 && *b > 0 && matches!(**base, PTerm::TVar(_)) => {
            (
                PTerm::Wrap {
                    wid: *wid,
                    a: *a,
                    b: 0,
                    base: base.clone(),
                },
                true,
            )
        }
        PTerm::Wrap { wid, a, b, base } => {
            let (b2, ch) = strip_tvar_wrap_offset(base);
            (
                PTerm::Wrap {
                    wid: *wid,
                    a: *a,
                    b: *b,
                    base: Box::new(b2),
                },
                ch,
            )
        }
        PTerm::Lam(b) => {
            let (b2, ch) = strip_tvar_wrap_offset(b);
            (PTerm::Lam(Box::new(b2)), ch)
        }
        PTerm::App(f, a) => {
            let (f2, cf) = strip_tvar_wrap_offset(f);
            let (a2, ca) = strip_tvar_wrap_offset(a);
            (PTerm::App(Box::new(f2), Box::new(a2)), cf || ca)
        }
        _ => (p.clone(), false),
    }
}

pub(crate) fn strip_stk_tvar_offset(stk: &[PStkItem]) -> (Vec<PStkItem>, bool) {
    let mut changed = false;
    let out = stk
        .iter()
        .map(|it| match it {
            PStkItem::Single(t) => {
                let (t2, ch) = strip_tvar_wrap_offset(t);
                changed |= ch;
                PStkItem::Single(t2)
            }
            PStkItem::Rep { a, b, blk } => {
                let nb = blk
                    .iter()
                    .map(|t| {
                        let (t2, ch) = strip_tvar_wrap_offset(t);
                        changed |= ch;
                        t2
                    })
                    .collect();
                PStkItem::Rep {
                    a: *a,
                    b: *b,
                    blk: nb,
                }
            }
        })
        .collect();
    (out, changed)
}

pub(crate) fn replace_pterm(
    ws: &[SchemeTerm],
    p: &PTerm,
    target: &PTerm,
    repl: &PTerm,
) -> (PTerm, bool) {
    if p_equiv(ws, 20, p, target) {
        return (repl.clone(), true);
    }
    match p {
        PTerm::BVar(_) | PTerm::TVar(_) | PTerm::Const(_) => (p.clone(), false),
        PTerm::Lam(b) => {
            let (b2, ch) = replace_pterm(ws, b, target, repl);
            (PTerm::Lam(Box::new(b2)), ch)
        }
        PTerm::App(f, a) => {
            let (f2, cf) = replace_pterm(ws, f, target, repl);
            let (a2, ca) = replace_pterm(ws, a, target, repl);
            (PTerm::App(Box::new(f2), Box::new(a2)), cf || ca)
        }
        PTerm::Wrap { wid, a, b, base } => {
            let (b2, ch) = replace_pterm(ws, base, target, repl);
            (
                PTerm::Wrap {
                    wid: *wid,
                    a: *a,
                    b: *b,
                    base: Box::new(b2),
                },
                ch,
            )
        }
    }
}

pub(crate) fn max_tvar_in_sig(
    lhs_h: &PTerm,
    lhs_s: &[PStkItem],
    rhs_h: &PTerm,
    rhs_s: &[PStkItem],
) -> Option<u32> {
    [lhs_h.max_tvar(), rhs_h.max_tvar()]
        .into_iter()
        .chain(lhs_s.iter().flat_map(|it| match it {
            PStkItem::Single(t) => vec![t.max_tvar()],
            PStkItem::Rep { blk, .. } => blk.iter().map(PTerm::max_tvar).collect(),
        }))
        .chain(rhs_s.iter().flat_map(|it| match it {
            PStkItem::Single(t) => vec![t.max_tvar()],
            PStkItem::Rep { blk, .. } => blk.iter().map(PTerm::max_tvar).collect(),
        }))
        .flatten()
        .max()
}

pub(crate) fn generalize_lemma_sig(
    ws: &[SchemeTerm],
    lhs_h: &PTerm,
    lhs_s: &[PStkItem],
    rhs_h: &PTerm,
    rhs_s: &[PStkItem],
    target: &PTerm,
) -> Option<(PTerm, Vec<PStkItem>, PTerm, Vec<PStkItem>)> {
    let next_v = max_tvar_in_sig(lhs_h, lhs_s, rhs_h, rhs_s).map_or(0, |m| m + 1);
    if next_v >= 6 {
        return None;
    }
    let tv = PTerm::TVar(next_v);
    let mut changed = false;
    let mut ns_lhs = Vec::new();
    for it in lhs_s {
        match it {
            PStkItem::Single(t) => {
                let (t2, ch) = replace_pterm(ws, t, target, &tv);
                changed |= ch;
                ns_lhs.push(PStkItem::Single(t2));
            }
            PStkItem::Rep { a, b, blk } => {
                let mut nb = Vec::new();
                for t in blk {
                    let (t2, ch) = replace_pterm(ws, t, target, &tv);
                    changed |= ch;
                    nb.push(t2);
                }
                ns_lhs.push(PStkItem::Rep {
                    a: *a,
                    b: *b,
                    blk: nb,
                });
            }
        }
    }
    let mut nh_lhs = lhs_h.clone();
    if !changed {
        let (h2, ch) = replace_pterm(ws, lhs_h, target, &tv);
        nh_lhs = h2;
        changed |= ch;
    }
    if !changed {
        return None;
    }
    let (nh_rhs, _) = replace_pterm(ws, rhs_h, target, &tv);
    let ns_rhs = rhs_s
        .iter()
        .map(|it| match it {
            PStkItem::Single(t) => PStkItem::Single(replace_pterm(ws, t, target, &tv).0),
            PStkItem::Rep { a, b, blk } => PStkItem::Rep {
                a: *a,
                b: *b,
                blk: blk
                    .iter()
                    .map(|t| replace_pterm(ws, t, target, &tv).0)
                    .collect(),
            },
        })
        .collect();
    Some((nh_lhs, ns_lhs, nh_rhs, ns_rhs))
}

pub(crate) fn collect_wrap_const_bases(p: &PTerm, out: &mut Vec<PTerm>) {
    match p {
        PTerm::Wrap { base, .. } => {
            if matches!(**base, PTerm::Const(_)) {
                if !out.contains(base) {
                    out.push((**base).clone());
                }
            } else {
                collect_wrap_const_bases(base, out);
            }
        }
        PTerm::App(f, a) => {
            collect_wrap_const_bases(f, out);
            collect_wrap_const_bases(a, out);
        }
        PTerm::Lam(b) => collect_wrap_const_bases(b, out),
        _ => {}
    }
}
