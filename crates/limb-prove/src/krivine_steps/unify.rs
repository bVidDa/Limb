//! Anti-unification, 2-parameter `(n, m)` `AL2` matching, and lemma generalization for `BKS`.

use super::cert::{inst_stk2, PStkItem, PTerm, Term};
use super::vm::{flatten_wrap, p_equiv, stk_exact_equiv, stk_prefix_equiv};
use super::{refold_pterm, unshift_pterm};
use std::collections::HashMap;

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
        let (q1, q2) = (flatten_wrap(p1), flatten_wrap(p2));
        if q1 == q2 {
            return Some(q1);
        }
        if let (
            PTerm::Wrap {
                wid: w1,
                a: 0,
                a2: 0,
                b: b1,
                base: base1,
            },
            PTerm::Wrap {
                wid: w2,
                a: 0,
                a2: 0,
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
                        a2: 0,
                        b: *b1,
                        base: Box::new(ub),
                    });
                }
            }
        }
        if let PTerm::Wrap {
            wid: w2,
            a: 0,
            a2: 0,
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
                        a2: 0,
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
                    a2: m1,
                    b: b1,
                    base: base1,
                },
                PTerm::Wrap {
                    wid: w2,
                    a: a2,
                    a2: m2,
                    b: b2,
                    base: base2,
                },
            ) if w1 == w2 && a1 == a2 && m1 == m2 && b1 == b2 => Some(PTerm::Wrap {
                wid: *w1,
                a: *a1,
                a2: *m1,
                b: *b1,
                base: Box::new(self.unify_pterm(base1, base2, d)?),
            }),
            _ => {
                let (u1, u2) = (unshift_pterm(&q1, d, 0)?, unshift_pterm(&q2, d, 0)?);
                if let Some((i, _)) = self
                    .vars
                    .iter()
                    .enumerate()
                    .find(|(_, (v1, v2))| v1 == &u1 && v2 == &u2)
                {
                    return Some(PTerm::TVar(i as u32));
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
                let mut ublk = Vec::with_capacity(blk1.len());
                for (x, y) in blk1.iter().zip(blk2) {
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
    pub mc: u32,
    pub mc2: u32,
    pub md: u32,
    pub env: Vec<PTerm>,
}

#[allow(clippy::too_many_arguments)]
fn match_pterm(
    ws: &[Term],
    pat: &PTerm,
    cur: &PTerm,
    bd: u32,
    c_opt: &mut Option<u32>,
    d_opt: &mut Option<u32>,
    m_opt: &mut Option<(u32, u32, u32)>,
    env: &mut HashMap<u32, PTerm>,
    hint: &mut Option<(PTerm, PTerm)>,
) -> bool {
    let (p, q) = (flatten_wrap(pat), refold_pterm(ws, cur));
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
                if hint.is_none() {
                    if let Some(u) = unshift_pterm(&q, bd, 0) {
                        *hint = Some((PTerm::Const(t.clone()), u));
                    }
                }
                false
            }
        }
        PTerm::Lam(pb) => match &q {
            PTerm::Lam(qb) => match_pterm(ws, pb, qb, bd + 1, c_opt, d_opt, m_opt, env, hint),
            PTerm::Const(Term::Lam(qb)) => match_pterm(
                ws,
                pb,
                &PTerm::from_term(qb),
                bd + 1,
                c_opt,
                d_opt,
                m_opt,
                env,
                hint,
            ),
            _ => false,
        },
        PTerm::App(pf, pa) => match &q {
            PTerm::App(qf, qa) => {
                match_pterm(ws, pf, qf, bd, c_opt, d_opt, m_opt, env, hint)
                    && match_pterm(ws, pa, qa, bd, c_opt, d_opt, m_opt, env, hint)
            }
            PTerm::Const(Term::App(qf, qa)) => {
                match_pterm(
                    ws,
                    pf,
                    &PTerm::from_term(qf),
                    bd,
                    c_opt,
                    d_opt,
                    m_opt,
                    env,
                    hint,
                ) && match_pterm(
                    ws,
                    pa,
                    &PTerm::from_term(qa),
                    bd,
                    c_opt,
                    d_opt,
                    m_opt,
                    env,
                    hint,
                )
            }
            _ => false,
        },
        PTerm::Wrap {
            wid: pw,
            a: pa,
            a2: pa2,
            b: pb,
            base: pbase,
        } => {
            if *pa == 0 && *pa2 == 0 {
                if let PTerm::Wrap {
                    wid: qw,
                    a: 0,
                    a2: 0,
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
                                a2: 0,
                                b: qb - pb,
                                base: qbase.clone(),
                            }
                        };
                        return match_pterm(ws, pbase, &rem, bd, c_opt, d_opt, m_opt, env, hint);
                    }
                }
                if *pb > 0 {
                    let unf = PTerm::from_term(&ws[*pw]).psubst(
                        0,
                        &PTerm::Wrap {
                            wid: *pw,
                            a: 0,
                            a2: 0,
                            b: pb - 1,
                            base: pbase.clone(),
                        },
                    );
                    return match_pterm(ws, &unf, &q, bd, c_opt, d_opt, m_opt, env, hint);
                }
                return match_pterm(ws, pbase, &q, bd, c_opt, d_opt, m_opt, env, hint);
            }
            if *pa == 0 && *pa2 > 0 {
                if let PTerm::Wrap {
                    wid: qw,
                    a: qa,
                    a2: qa2,
                    b: qb,
                    base: qbase,
                } = &q
                {
                    if pw != qw {
                        return false;
                    }
                    let m_cands: Vec<(u32, u32, u32)> = if let Some(pm) = *m_opt {
                        if *qa >= pa2 * pm.0 && *qa2 >= pa2 * pm.1 && *qb >= pa2 * pm.2 + pb {
                            vec![pm]
                        } else {
                            vec![]
                        }
                    } else if qa % pa2 == 0 && qa2 % pa2 == 0 && qb >= pb {
                        (0..=(qb - pb) / pa2)
                            .rev()
                            .map(|md| (qa / pa2, qa2 / pa2, md))
                            .collect()
                    } else {
                        vec![]
                    };
                    for (mc, mc2, md) in m_cands {
                        let (ra, ra2, rb) = (qa - pa2 * mc, qa2 - pa2 * mc2, qb - (pa2 * md + pb));
                        let rem_q = if ra == 0 && ra2 == 0 && rb == 0 {
                            (**qbase).clone()
                        } else {
                            PTerm::Wrap {
                                wid: *qw,
                                a: ra,
                                a2: ra2,
                                b: rb,
                                base: qbase.clone(),
                            }
                        };
                        let (mut ec, mut cc, mut dc, mut mm, mut hc) = (
                            env.clone(),
                            *c_opt,
                            *d_opt,
                            Some((mc, mc2, md)),
                            hint.clone(),
                        );
                        if match_pterm(
                            ws, pbase, &rem_q, bd, &mut cc, &mut dc, &mut mm, &mut ec, &mut hc,
                        ) {
                            *c_opt = cc;
                            *d_opt = dc;
                            *m_opt = mm;
                            *env = ec;
                            *hint = hc;
                            return true;
                        }
                    }
                }
                return false;
            }
            if let PTerm::Wrap {
                wid: qw,
                a: qa,
                a2: qa2,
                b: qb,
                base: qbase,
            } = &q
            {
                if pw != qw {
                    return false;
                }
                let c_cands: Vec<u32> = if let Some(pc) = *c_opt {
                    if *qa >= pa * pc {
                        vec![pc]
                    } else {
                        vec![]
                    }
                } else {
                    let max_c = qa / pa;
                    if max_c == 0 {
                        vec![]
                    } else if max_c == 1 {
                        vec![1]
                    } else {
                        vec![max_c, 1]
                    }
                };
                for c_val in c_cands {
                    let rem_a = qa - pa * c_val;
                    let d_cands: Vec<u32> = if let Some(fd) = *d_opt {
                        vec![fd]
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
                        let rem_q = if rem_a == 0 && *qa2 == 0 && rem_b == 0 {
                            (**qbase).clone()
                        } else {
                            PTerm::Wrap {
                                wid: *qw,
                                a: rem_a,
                                a2: *qa2,
                                b: rem_b,
                                base: qbase.clone(),
                            }
                        };
                        let (mut ec, mut cc, mut dc, mut mm, mut hc) =
                            (env.clone(), Some(c_val), Some(d_val), *m_opt, hint.clone());
                        if match_pterm(
                            ws, pbase, &rem_q, bd, &mut cc, &mut dc, &mut mm, &mut ec, &mut hc,
                        ) {
                            *c_opt = cc;
                            *d_opt = dc;
                            *m_opt = mm;
                            *env = ec;
                            *hint = hc;
                            return true;
                        }
                        if hint.is_none() && hc.is_some() {
                            *hint = hc;
                        }
                    }
                }
                return false;
            }
            if *pb == 0 && c_opt.is_none_or(|c| c == 0) && d_opt.is_none_or(|d| d == 0) {
                let (mut ec, mut cc, mut dc, mut mm) = (env.clone(), Some(0), Some(0), *m_opt);
                if match_pterm(ws, pbase, &q, bd, &mut cc, &mut dc, &mut mm, &mut ec, hint) {
                    *c_opt = cc;
                    *d_opt = dc;
                    *m_opt = mm;
                    *env = ec;
                    return true;
                }
            }
            false
        }
    }
}

pub(crate) fn match_state(
    ws: &[Term],
    pat_h: &PTerm,
    pat_s: &[PStkItem],
    cur_h: &PTerm,
    cur_s: &[PStkItem],
    fix_cd: Option<(u32, u32)>,
    exact_stk: bool,
) -> (Option<MatchRes>, Option<(PTerm, PTerm)>) {
    let (mut c_opt, mut d_opt) = (fix_cd.map(|x| x.0), fix_cd.map(|x| x.1));
    let mut m_opt = fix_cd.map(|_| (0, 1, 0));
    let (mut env_map, mut hint) = (HashMap::new(), None);
    if !match_pterm(
        ws,
        pat_h,
        cur_h,
        0,
        &mut c_opt,
        &mut d_opt,
        &mut m_opt,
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
                    &mut m_opt,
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
                for (pt, ct) in pblk.iter().zip(qblk) {
                    if !match_pterm(
                        ws,
                        pt,
                        ct,
                        0,
                        &mut c_opt,
                        &mut d_opt,
                        &mut m_opt,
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
                    let cv = qa / pa;
                    let dv = (qb - pb) / pa;
                    if c_opt.is_some_and(|p| p != cv)
                        || pa * dv + pb != *qb
                        || d_opt.is_some_and(|p| p != dv)
                    {
                        return (None, hint);
                    }
                    c_opt = Some(cv);
                    d_opt = Some(dv);
                } else if *qa != 0 || *qb != *pb {
                    return (None, hint);
                }
            }
            _ => return (None, hint),
        }
    }
    let (c, d, (mc, mc2, md)) = (
        c_opt.unwrap_or(1),
        d_opt.unwrap_or(0),
        m_opt.unwrap_or((0, 0, 0)),
    );
    let max_v = env_map.keys().copied().max().map_or(0, |m| m + 1);
    let mut env = vec![PTerm::BVar(0); max_v as usize];
    for (k, v) in env_map {
        env[k as usize] = v;
    }
    let (ih, is) = (
        pat_h.inst2(c, d, mc, mc2, md, &env, 0),
        inst_stk2(pat_s, c, d, mc, mc2, md, &env),
    );
    if !p_equiv(ws, 60, cur_h, &ih) {
        return (None, hint);
    }
    let ok = if exact_stk {
        stk_exact_equiv(ws, cur_s, &is)
    } else {
        stk_prefix_equiv(ws, 80, cur_s, &is).is_some()
    };
    if ok {
        (
            Some(MatchRes {
                c,
                d,
                mc,
                mc2,
                md,
                env,
            }),
            None,
        )
    } else {
        (None, hint)
    }
}

pub(crate) fn strip_tvar_offset(p: &PTerm) -> (PTerm, bool) {
    match p {
        PTerm::Wrap {
            wid,
            a,
            a2: 0,
            b,
            base,
        } if *a > 0 && *b > 0 && matches!(**base, PTerm::TVar(_)) => (
            PTerm::Wrap {
                wid: *wid,
                a: *a,
                a2: 0,
                b: 0,
                base: base.clone(),
            },
            true,
        ),
        PTerm::Wrap {
            wid,
            a,
            a2,
            b,
            base,
        } => {
            let (b2, c) = strip_tvar_offset(base);
            (
                PTerm::Wrap {
                    wid: *wid,
                    a: *a,
                    a2: *a2,
                    b: *b,
                    base: Box::new(b2),
                },
                c,
            )
        }
        PTerm::Lam(b) => {
            let (b2, c) = strip_tvar_offset(b);
            (PTerm::Lam(Box::new(b2)), c)
        }
        PTerm::App(f, a) => {
            let (f2, cf) = strip_tvar_offset(f);
            let (a2, ca) = strip_tvar_offset(a);
            (PTerm::App(Box::new(f2), Box::new(a2)), cf || ca)
        }
        _ => (p.clone(), false),
    }
}

pub(crate) fn strip_stk_offset(stk: &[PStkItem]) -> (Vec<PStkItem>, bool) {
    let mut ch = false;
    let out = stk
        .iter()
        .map(|it| match it {
            PStkItem::Single(t) => {
                let (t2, c) = strip_tvar_offset(t);
                ch |= c;
                PStkItem::Single(t2)
            }
            PStkItem::Rep { a, b, blk } => PStkItem::Rep {
                a: *a,
                b: *b,
                blk: blk
                    .iter()
                    .map(|t| {
                        let (t2, c) = strip_tvar_offset(t);
                        ch |= c;
                        t2
                    })
                    .collect(),
            },
        })
        .collect();
    (out, ch)
}

pub(crate) fn replace_pterm(ws: &[Term], p: &PTerm, tgt: &PTerm, repl: &PTerm) -> (PTerm, bool) {
    if p_equiv(ws, 20, p, tgt) {
        return (repl.clone(), true);
    }
    match p {
        PTerm::BVar(_) | PTerm::TVar(_) | PTerm::Const(_) => (p.clone(), false),
        PTerm::Lam(b) => {
            let (b2, c) = replace_pterm(ws, b, tgt, repl);
            (PTerm::Lam(Box::new(b2)), c)
        }
        PTerm::App(f, a) => {
            let (f2, cf) = replace_pterm(ws, f, tgt, repl);
            let (a2, ca) = replace_pterm(ws, a, tgt, repl);
            (PTerm::App(Box::new(f2), Box::new(a2)), cf || ca)
        }
        PTerm::Wrap {
            wid,
            a,
            a2,
            b,
            base,
        } => {
            let (b2, c) = replace_pterm(ws, base, tgt, repl);
            (
                PTerm::Wrap {
                    wid: *wid,
                    a: *a,
                    a2: *a2,
                    b: *b,
                    base: Box::new(b2),
                },
                c,
            )
        }
    }
}

pub(crate) fn max_tvar_sig(
    lh: &PTerm,
    ls: &[PStkItem],
    rh: &PTerm,
    rs: &[PStkItem],
) -> Option<u32> {
    let stk_max = |s: &[PStkItem]| {
        s.iter()
            .filter_map(|it| match it {
                PStkItem::Single(t) => t.max_tvar(),
                PStkItem::Rep { blk, .. } => blk.iter().filter_map(PTerm::max_tvar).max(),
            })
            .max()
    };
    [lh.max_tvar(), rh.max_tvar(), stk_max(ls), stk_max(rs)]
        .into_iter()
        .flatten()
        .max()
}

#[allow(clippy::type_complexity)]
pub(crate) fn generalize_sig_repl(
    ws: &[Term],
    lh: &PTerm,
    ls: &[PStkItem],
    rh: &PTerm,
    rs: &[PStkItem],
    tgt: &PTerm,
    keep_wrap: Option<usize>,
) -> Option<(PTerm, Vec<PStkItem>, PTerm, Vec<PStkItem>, u32)> {
    let nv = max_tvar_sig(lh, ls, rh, rs).map_or(0, |m| m + 1);
    if nv >= 6 {
        return None;
    }
    let repl = match keep_wrap {
        Some(wid) => PTerm::Wrap {
            wid,
            a: 0,
            a2: 0,
            b: 1,
            base: Box::new(PTerm::TVar(nv)),
        },
        None => PTerm::TVar(nv),
    };
    let mut ch = false;
    let map_stk = |s: &[PStkItem], fl: &mut bool| -> Vec<PStkItem> {
        s.iter()
            .map(|it| match it {
                PStkItem::Single(t) => {
                    let (t2, c) = replace_pterm(ws, t, tgt, &repl);
                    *fl |= c;
                    PStkItem::Single(t2)
                }
                PStkItem::Rep { a, b, blk } => PStkItem::Rep {
                    a: *a,
                    b: *b,
                    blk: blk
                        .iter()
                        .map(|t| {
                            let (t2, c) = replace_pterm(ws, t, tgt, &repl);
                            *fl |= c;
                            t2
                        })
                        .collect(),
                },
            })
            .collect()
    };
    let nls = map_stk(ls, &mut ch);
    let nlh = if !ch {
        let (h2, c) = replace_pterm(ws, lh, tgt, &repl);
        ch |= c;
        h2
    } else {
        lh.clone()
    };
    if !ch {
        return None;
    }
    let mut dummy = false;
    Some((
        nlh,
        nls,
        replace_pterm(ws, rh, tgt, &repl).0,
        map_stk(rs, &mut dummy),
        nv,
    ))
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
