//! Equivalence, symbolic leftmost-outermost reduction, symbolic VM, and independent verifier
//! mirroring `lean/Theory/KrivineParamStepsCore.lean` and `KrivineParamSteps.lean`.

use super::cert::{
    inst_stk, inst_stk2, ok_stk, term_closed, KrivineStepsCert, LoopMode, PStkItem, PTerm, SOp,
    StepLemmaCert, Term,
};

pub(crate) fn flatten_wrap(p: &PTerm) -> PTerm {
    match p {
        PTerm::Wrap {
            wid,
            a,
            a2,
            b,
            base,
        } => match flatten_wrap(base) {
            PTerm::Wrap {
                wid: w2,
                a: ai,
                a2: m2,
                b: b2,
                base: base2,
            } if w2 == *wid => PTerm::Wrap {
                wid: *wid,
                a: *a + ai,
                a2: *a2 + m2,
                b: *b + b2,
                base: base2,
            },
            inner => PTerm::Wrap {
                wid: *wid,
                a: *a,
                a2: *a2,
                b: *b,
                base: Box::new(inner),
            },
        },
        other => other.clone(),
    }
}

pub(crate) fn unfold_one_wrap(
    ws: &[Term],
    wid: usize,
    a: u32,
    a2: u32,
    b: u32,
    base: &PTerm,
) -> PTerm {
    PTerm::from_term(&ws[wid]).psubst(
        0,
        &PTerm::Wrap {
            wid,
            a,
            a2,
            b,
            base: Box::new(base.clone()),
        },
    )
}

pub(crate) fn p_equiv(ws: &[Term], fuel: usize, p0: &PTerm, q0: &PTerm) -> bool {
    let mut nodes = 800usize;
    p_equiv_bgt(ws, fuel, p0, q0, &mut nodes)
}

fn p_equiv_bgt(ws: &[Term], fuel: usize, p0: &PTerm, q0: &PTerm, nodes: &mut usize) -> bool {
    if p0 == q0 {
        return true;
    }
    if fuel == 0 || *nodes == 0 || p0.size() > 2500 || q0.size() > 2500 {
        return false;
    }
    *nodes -= 1;
    let (p, q) = (flatten_wrap(p0), flatten_wrap(q0));
    if p == q {
        return true;
    }
    if let PTerm::Wrap {
        a: 0,
        a2: 0,
        b: 0,
        base,
        ..
    } = &p
    {
        return p_equiv_bgt(ws, fuel - 1, base, &q, nodes);
    }
    if let PTerm::Wrap {
        a: 0,
        a2: 0,
        b: 0,
        base,
        ..
    } = &q
    {
        return p_equiv_bgt(ws, fuel - 1, &p, base, nodes);
    }
    if let (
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
    ) = (&p, &q)
    {
        if w1 == w2 && a1 == a2 && m1 == m2 {
            return if b1 == b2 {
                p_equiv_bgt(ws, fuel - 1, base1, base2, nodes)
            } else if b1 > b2 {
                p_equiv_bgt(
                    ws,
                    fuel - 1,
                    &PTerm::Wrap {
                        wid: *w1,
                        a: 0,
                        a2: 0,
                        b: b1 - b2,
                        base: base1.clone(),
                    },
                    base2,
                    nodes,
                )
            } else {
                p_equiv_bgt(
                    ws,
                    fuel - 1,
                    base1,
                    &PTerm::Wrap {
                        wid: *w2,
                        a: 0,
                        a2: 0,
                        b: b2 - b1,
                        base: base2.clone(),
                    },
                    nodes,
                )
            };
        }
    }
    if let PTerm::Wrap {
        wid,
        a,
        a2,
        b,
        base,
    } = &p
    {
        if *b > 0 {
            return p_equiv_bgt(
                ws,
                fuel - 1,
                &unfold_one_wrap(ws, *wid, *a, *a2, *b - 1, base),
                &q,
                nodes,
            );
        }
    }
    if let PTerm::Wrap {
        wid,
        a,
        a2,
        b,
        base,
    } = &q
    {
        if *b > 0 {
            return p_equiv_bgt(
                ws,
                fuel - 1,
                &p,
                &unfold_one_wrap(ws, *wid, *a, *a2, *b - 1, base),
                nodes,
            );
        }
    }
    if let PTerm::Const(t) = &p {
        return p_equiv_bgt(ws, fuel - 1, &PTerm::from_term(t), &q, nodes);
    }
    if let PTerm::Const(t) = &q {
        return p_equiv_bgt(ws, fuel - 1, &p, &PTerm::from_term(t), nodes);
    }
    match (&p, &q) {
        (PTerm::Lam(b1), PTerm::Lam(b2)) => p_equiv_bgt(ws, fuel - 1, b1, b2, nodes),
        (PTerm::App(f1, a1), PTerm::App(f2, a2)) => {
            p_equiv_bgt(ws, fuel - 1, f1, f2, nodes) && p_equiv_bgt(ws, fuel - 1, a1, a2, nodes)
        }
        _ => false,
    }
}

pub(crate) fn stk_prefix_equiv(
    ws: &[Term],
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
            && blk1.iter().zip(blk2).all(|(x, y)| p_equiv(ws, 40, x, y)) =>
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

pub(crate) fn stk_exact_equiv(ws: &[Term], cur: &[PStkItem], pat: &[PStkItem]) -> bool {
    stk_prefix_equiv(ws, 80, cur, pat).is_some_and(|t| {
        t.iter()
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

pub(crate) fn lo_step_pterm(ws: &[Term], fuel: usize, p: &PTerm) -> Option<PTerm> {
    let mut nodes = 250usize;
    lo_step_pterm_bgt(ws, fuel, p, &mut nodes)
}

fn lo_step_pterm_bgt(ws: &[Term], fuel: usize, p: &PTerm, nodes: &mut usize) -> Option<PTerm> {
    if fuel == 0 || *nodes == 0 {
        return None;
    }
    *nodes -= 1;
    match p {
        PTerm::Const(t) => lo_step_pterm_bgt(ws, fuel, &PTerm::from_term(t), nodes),
        PTerm::App(f, a) => {
            match flatten_wrap(f) {
                PTerm::Lam(b) => return Some(b.psubst(0, a)),
                PTerm::Const(Term::Lam(b)) => return Some(PTerm::from_term(&b).psubst(0, a)),
                PTerm::Wrap {
                    wid,
                    a: wa,
                    a2: wa2,
                    b: wb,
                    base,
                } if wb > 0 => {
                    let unf = unfold_one_wrap(ws, wid, wa, wa2, wb - 1, &base);
                    if let Some(res) = lo_step_pterm_bgt(
                        ws,
                        fuel - 1,
                        &PTerm::App(Box::new(unf), a.clone()),
                        nodes,
                    ) {
                        return Some(res);
                    }
                }
                PTerm::Wrap {
                    a: 0,
                    a2: 0,
                    b: 0,
                    base,
                    ..
                } => {
                    if let Some(res) =
                        lo_step_pterm_bgt(ws, fuel - 1, &PTerm::App(base, a.clone()), nodes)
                    {
                        return Some(res);
                    }
                }
                _ => {}
            }
            if let Some(f2) = lo_step_pterm_bgt(ws, fuel - 1, f, nodes) {
                return Some(PTerm::App(Box::new(f2), a.clone()));
            }
            lo_step_pterm_bgt(ws, fuel - 1, a, nodes).map(|a2| PTerm::App(f.clone(), Box::new(a2)))
        }
        PTerm::Lam(b) => {
            lo_step_pterm_bgt(ws, fuel - 1, b, nodes).map(|b2| PTerm::Lam(Box::new(b2)))
        }
        PTerm::Wrap {
            wid,
            a,
            a2,
            b,
            base,
        } => lo_step_pterm_bgt(ws, fuel - 1, base, nodes).map(|b2| PTerm::Wrap {
            wid: *wid,
            a: *a,
            a2: *a2,
            b: *b,
            base: Box::new(b2),
        }),
        PTerm::BVar(_) | PTerm::TVar(_) => None,
    }
}

pub(crate) fn lo_walk_pterm(ws: &[Term], k: usize, p: &PTerm) -> Option<PTerm> {
    let mut cur = p.expand_const();
    for _ in 0..k {
        cur = lo_step_pterm(ws, 60, &cur)?;
        if cur.size() > 2500 {
            return None;
        }
    }
    Some(cur)
}

#[derive(Clone, Debug)]
pub(crate) struct SymState {
    pub head: PTerm,
    pub stk: Vec<PStkItem>,
    pub strict: bool,
}

#[allow(clippy::too_many_arguments)]
fn apply_lem_step(
    ws: &[Term],
    lem: &StepLemmaCert,
    c: u32,
    d: u32,
    mc: u32,
    mc2: u32,
    md: u32,
    env: &[PTerm],
    st: &mut SymState,
) -> Result<(), String> {
    let lhs_h = lem.lhs_head.inst2(c, d, mc, mc2, md, env, 0);
    let lhs_s = inst_stk2(&lem.lhs_stk, c, d, mc, mc2, md, env);
    if !p_equiv(ws, 60, &st.head, &lhs_h) {
        return Err("lemma head mismatch".into());
    }
    let tail = stk_prefix_equiv(ws, 80, &st.stk, &lhs_s).ok_or("lemma stk mismatch")?;
    st.head = lem.rhs_head.inst2(c, d, mc, mc2, md, env, 0);
    let mut ns = inst_stk2(&lem.rhs_stk, c, d, mc, mc2, md, env);
    ns.extend(tail);
    st.stk = ns;
    st.strict = st.strict || lem.strict;
    Ok(())
}

pub(crate) fn exec_sops(
    ws: &[Term],
    lemmas: &[StepLemmaCert],
    ih_lem: Option<&StepLemmaCert>,
    allow_k: bool,
    mut st: SymState,
    ops: &[SOp],
) -> Result<SymState, String> {
    for op in ops {
        st.head = push_apps(st.head, &mut st.stk);
        match op {
            SOp::Beta => {
                let body = match st.head {
                    PTerm::Lam(b) => *b,
                    PTerm::Const(Term::Lam(b)) => PTerm::from_term(&b),
                    _ => return Err("Beta: head not Lam".into()),
                };
                if st.stk.is_empty() {
                    return Err("Beta: empty stk".into());
                }
                let PStkItem::Single(arg) = st.stk.remove(0) else {
                    return Err("Beta: top not Single".into());
                };
                st.head = body.psubst(0, &arg);
                st.strict = true;
            }
            SOp::UnfoldWrap => match flatten_wrap(&st.head) {
                PTerm::Wrap {
                    a: 0,
                    a2: 0,
                    b: 0,
                    base,
                    ..
                } => st.head = *base,
                PTerm::Wrap {
                    wid,
                    a,
                    a2,
                    b,
                    base,
                } if b > 0 => st.head = unfold_one_wrap(ws, wid, a, a2, b - 1, &base),
                _ => return Err("UnfoldWrap failed".into()),
            },
            SOp::UnfoldRep => {
                if st.stk.is_empty() {
                    return Err("UnfoldRep: empty".into());
                }
                match st.stk.remove(0) {
                    PStkItem::Rep { a: 0, b: 0, .. } => {}
                    PStkItem::Rep { a, b, blk } if b > 0 => {
                        let mut pref: Vec<PStkItem> =
                            blk.iter().cloned().map(PStkItem::Single).collect();
                        pref.push(PStkItem::Rep { a, b: b - 1, blk });
                        pref.extend(st.stk);
                        st.stk = pref;
                    }
                    _ => return Err("UnfoldRep failed".into()),
                }
            }
            SOp::LoArg { idx, k } => {
                let Some(PStkItem::Single(arg)) = st.stk.get(*idx) else {
                    return Err("LoArg: not Single".into());
                };
                st.stk[*idx] = PStkItem::Single(lo_walk_pterm(ws, *k, arg).ok_or("LoArg failed")?);
            }
            SOp::LoHead { k } => {
                st.head = lo_walk_pterm(ws, *k, &st.head).ok_or("LoHead failed")?
            }
            SOp::ApplyIH { env } => {
                let lem = ih_lem.ok_or("ApplyIH forbidden")?;
                if !env.iter().all(|e| e.ok(ws.len())) {
                    return Err("ApplyIH env".into());
                }
                apply_lem_step(ws, lem, 1, 0, 0, 1, 0, env, &mut st)?;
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
                let lem = lemmas.get(*lid).ok_or("ApplyLemma lid")?;
                if !env.iter().all(|e| e.ok(ws.len())) {
                    return Err("ApplyLemma env".into());
                }
                apply_lem_step(ws, lem, *c, *d, *mc, *mc2, *md, env, &mut st)?;
            }
            SOp::EnterLam => {
                if !allow_k
                    || !st
                        .stk
                        .iter()
                        .all(|it| matches!(it, PStkItem::Rep { a: 0, b: 0, .. }))
                {
                    return Err("EnterLam invalid".into());
                }
                st.stk.clear();
                st.head = match st.head {
                    PTerm::Lam(b) => *b,
                    PTerm::Const(Term::Lam(b)) => PTerm::from_term(&b),
                    _ => return Err("EnterLam head".into()),
                };
                st.strict = true;
            }
            SOp::PickRig(idx) => {
                if !allow_k || !matches!(st.head, PTerm::BVar(_)) || *idx >= st.stk.len() {
                    return Err("PickRig invalid".into());
                }
                if !(0..=*idx).all(|j| matches!(st.stk[j], PStkItem::Single(_))) {
                    return Err("PickRig prefix".into());
                }
                let PStkItem::Single(picked) = st.stk[*idx].clone() else {
                    return Err("PickRig item".into());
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

pub(crate) fn verify_steps_cert(cert: &KrivineStepsCert, init: &Term) -> Result<(), String> {
    let nw = cert.wrappers.len();
    if !cert.wrappers.iter().all(|w| term_closed(w, 1)) {
        return Err("wrapper not closed(1)".into());
    }
    let mut proved = Vec::new();
    for (lid, lem) in cert.lemmas.iter().enumerate() {
        if !lem.lhs_head.ok(nw)
            || !ok_stk(&lem.lhs_stk, nw)
            || !lem.rhs_head.ok(nw)
            || !ok_stk(&lem.rhs_stk, nw)
        {
            return Err(format!("lemma {lid}: not ok"));
        }
        let max_v = lem
            .lhs_head
            .max_tvar()
            .max(lem.rhs_head.max_tvar())
            .unwrap_or(0);
        let id_env: Vec<PTerm> = (0..=max_v.max(8)).map(PTerm::TVar).collect();
        for (c, d, ih, ops) in [
            (0u32, 0u32, None, &lem.base_ops),
            (1u32, 1u32, Some(lem), &lem.step_ops),
        ] {
            let st = SymState {
                head: lem.lhs_head.inst(c, d, &id_env, 0),
                stk: inst_stk(&lem.lhs_stk, c, d, &id_env),
                strict: false,
            };
            let end = exec_sops(&cert.wrappers, &proved, ih, false, st, ops)?;
            let (eh, es) = (
                lem.rhs_head.inst(c, d, &id_env, 0),
                inst_stk(&lem.rhs_stk, c, d, &id_env),
            );
            if !p_equiv(&cert.wrappers, 60, &end.head, &eh)
                || !stk_exact_equiv(&cert.wrappers, &end.stk, &es)
                || (lem.strict && !end.strict)
            {
                return Err(format!("lemma {lid}: match/strict failed"));
            }
        }
        proved.push(lem.clone());
    }
    if !cert.inv_head.ok(nw)
        || !ok_stk(&cert.inv_stk, nw)
        || !cert.init_xs.iter().all(|x| x.ok(nw))
        || !cert.next_xs.iter().all(|x| x.ok(nw))
    {
        return Err("inv/xs not ok".into());
    }
    let chk_mode = |end: &SymState, eh: &PTerm, es: &[PStkItem]| -> Result<(), String> {
        if !p_equiv(&cert.wrappers, 60, &end.head, eh) {
            return Err("head mismatch".into());
        }
        let ok = match cert.mode {
            LoopMode::KMode => stk_exact_equiv(&cert.wrappers, &end.stk, es),
            LoopMode::WMode => stk_prefix_equiv(&cert.wrappers, 80, &end.stk, es).is_some(),
        };
        ok.then_some(()).ok_or_else(|| "stack mismatch".into())
    };
    let pre = exec_sops(
        &cert.wrappers,
        &proved,
        None,
        true,
        SymState {
            head: PTerm::from_term(init),
            stk: Vec::new(),
            strict: false,
        },
        &cert.pre_ops,
    )?;
    chk_mode(
        &pre,
        &cert.inv_head.inst(0, cert.n0, &cert.init_xs, 0),
        &inst_stk(&cert.inv_stk, 0, cert.n0, &cert.init_xs),
    )?;
    let lp = exec_sops(
        &cert.wrappers,
        &proved,
        None,
        cert.mode == LoopMode::KMode,
        SymState {
            head: cert.inv_head.clone(),
            stk: cert.inv_stk.clone(),
            strict: false,
        },
        &cert.loop_ops,
    )?;
    if !lp.strict {
        return Err("loop not strict".into());
    }
    chk_mode(
        &lp,
        &cert
            .inv_head
            .inst(cert.step_c, cert.step_d, &cert.next_xs, 0),
        &inst_stk(&cert.inv_stk, cert.step_c, cert.step_d, &cert.next_xs),
    )
}
