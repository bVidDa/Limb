use super::*;

// ============================================================================
// Mode `S2` Automatic Searcher (Multi-Phase Symmetric-Peel Unary Counter)
// ============================================================================

#[derive(Clone, PartialEq, Eq)]
struct AtomTerm {
    k: usize,
    d: usize,
    base: SchemeTerm,
}

enum OutTerm {
    Const(SchemeTerm),
    Arg(usize, usize),
}

fn parse_out_spec(w0: &SchemeTerm, n_vars: usize, t: &SchemeTerm) -> Option<OutTerm> {
    if closed(0, t) {
        return Some(OutTerm::Const(t.clone()));
    }
    let mut cur = t.clone();
    for add_d in 0..=3usize {
        if let Var(i) = cur {
            return (i < n_vars).then_some(OutTerm::Arg(i, add_d));
        }
        cur = unwrap_one_scoped(0, n_vars, w0, &cur)?;
    }
    None
}

fn parse_out_spine(w0: &SchemeTerm, n_vars: usize, rhs: &SchemeTerm) -> Option<Vec<OutTerm>> {
    let (hd, args) = split_apps(rhs);
    let mut res = Vec::with_capacity(1 + args.len());
    res.push(parse_out_spec(w0, n_vars, &hd)?);
    for a in args {
        res.push(parse_out_spec(w0, n_vars, &a)?);
    }
    Some(res)
}

fn encode_outs(outs: &[OutTerm]) -> Vec<S2Out> {
    outs.iter()
        .map(|o| match o {
            OutTerm::Const(t) => S2Out::Const(encode_open_blc(t)),
            OutTerm::Arg(i, d) => S2Out::Arg(*i, *d),
        })
        .collect()
}

fn inst_outs(args: &[AtomTerm], outs: &[OutTerm]) -> Option<Vec<AtomTerm>> {
    outs.iter()
        .map(|o| match o {
            OutTerm::Const(c) => Some(AtomTerm {
                k: 0,
                d: 0,
                base: c.clone(),
            }),
            OutTerm::Arg(i, d) => args.get(*i).map(|a| AtomTerm {
                k: a.k,
                d: a.d + *d,
                base: a.base.clone(),
            }),
        })
        .collect()
}

fn try_rule(
    w0: &SchemeTerm,
    head_term: &SchemeTerm,
    var_start: usize,
    max_ar: usize,
    max_k: usize,
    args_prefix: &[AtomTerm],
    rest: &[AtomTerm],
) -> Option<(usize, usize, Vec<S2Out>, Vec<AtomTerm>)> {
    for arity in 1..=max_ar {
        let vars: Vec<SchemeTerm> = (var_start..var_start + arity).map(Var).collect();
        let mut cur = apply_args(head_term.clone(), &vars);
        for k_step in 1..=max_k {
            let Some(nxt) = head_step(&cur) else { break };
            cur = nxt;
            if let Some(outs) = parse_out_spine(w0, var_start + arity, &cur) {
                let mut args = args_prefix.to_vec();
                args.extend_from_slice(&rest[..arity]);
                if let Some(mut nh) = inst_outs(&args, &outs) {
                    nh.extend_from_slice(&rest[arity..]);
                    return Some((arity, k_step, encode_outs(&outs), nh));
                }
            }
        }
    }
    None
}

fn simulate_s2(w0: &SchemeTerm, swap: bool, init: &[AtomTerm]) -> Option<Vec<S2Op>> {
    let target: Vec<AtomTerm> = init
        .iter()
        .map(|a| AtomTerm {
            k: a.k,
            d: a.d + a.k,
            base: a.base.clone(),
        })
        .collect();
    let (mut sp, mut ops, mut strict) = (init.to_vec(), Vec::new(), false);
    for _ in 0..MAX_S2_OPS {
        if strict && sp == target {
            return Some(ops);
        }
        if sp.is_empty() || sp.len() > 10 {
            return None;
        }
        if sp[0].k == 0 && sp[0].d == 0 {
            let (arity, k_step, out, nh) =
                try_rule(w0, &sp[0].base, 0, (sp.len() - 1).min(3), 4, &[], &sp[1..])?;
            sp = nh;
            ops.push(S2Op::HeadRule { arity, k_step, out });
            strict = true;
            continue;
        }
        if sp.len() >= 2 {
            let (mk, md) = (sp[0].k.min(sp[1].k), sp[0].d.min(sp[1].d));
            if !swap && (mk > 0 || md > 0) {
                sp[0].k -= mk;
                sp[0].d -= md;
                sp[1].k -= mk;
                sp[1].d -= md;
                ops.push(S2Op::Peel { dk: mk, dd: md });
                continue;
            }
            if swap {
                let (ek, ed) = (mk - (mk % 2), md - (md % 2));
                if ek > 0 || ed > 0 {
                    sp[0].k -= ek;
                    sp[0].d -= ed;
                    sp[1].k -= ek;
                    sp[1].d -= ed;
                    ops.push(S2Op::Peel { dk: ek, dd: ed });
                    continue;
                }
                if md >= 1 {
                    let a0 = AtomTerm {
                        k: sp[1].k,
                        d: sp[1].d - 1,
                        base: sp[1].base.clone(),
                    };
                    let a1 = AtomTerm {
                        k: sp[0].k,
                        d: sp[0].d - 1,
                        base: sp[0].base.clone(),
                    };
                    sp[0] = a0;
                    sp[1] = a1;
                    ops.push(S2Op::Peel { dk: 0, dd: 1 });
                    continue;
                }
            }
        }
        if sp[0].d >= 1 && sp.len() >= 2 {
            let inner = AtomTerm {
                k: sp[0].k,
                d: sp[0].d - 1,
                base: sp[0].base.clone(),
            };
            if let Some((arity, k_step, out, nh)) =
                try_rule(w0, w0, 1, (sp.len() - 1).min(2), 3, &[inner], &sp[1..])
            {
                sp = nh;
                ops.push(S2Op::WrapRule { arity, k_step, out });
                strict = true;
                continue;
            }
        }
        return None;
    }
    None
}

pub(super) fn search_s2(t: &SchemeTerm) -> Option<CounterLoopCert> {
    let trace = head_trace(t, 96);
    let mut valid_w = Vec::new();
    for w0 in discover_wrappers(0, &trace) {
        let lhs = app(w0.clone(), subst(0, &Var(1), &w0));
        if let Some(k) = find_k_lo(&lhs, 8, |u| *u == app(Var(0), Var(1))) {
            if k > 0 {
                valid_w.push((w0, false, k));
            }
        } else if let Some(k) = find_k_lo(&lhs, 8, |u| *u == app(Var(1), Var(0))) {
            if k > 0 {
                valid_w.push((w0, true, k));
            }
        }
    }
    if valid_w.is_empty() {
        return None;
    }
    let spines: Vec<Vec<SchemeTerm>> = trace
        .iter()
        .map(|u| {
            let (hd, mut args) = split_apps(u);
            args.insert(0, hd);
            args
        })
        .collect();
    for (w0, swap, k_peel) in valid_w {
        let decs: Vec<Vec<(usize, SchemeTerm)>> = spines
            .iter()
            .map(|sp| sp.iter().map(|a| unwrap_all(0, &w0, a)).collect())
            .collect();
        for i in 0..decs.len().min(50) {
            let len = decs[i].len();
            if !(2..=5).contains(&len) {
                continue;
            }
            for j in (i + 1)..decs.len() {
                if decs[j].len() != len
                    || !(0..len)
                        .all(|m| decs[i][m].1 == decs[j][m].1 && decs[j][m].0 >= decs[i][m].0)
                {
                    continue;
                }
                let ks: Vec<usize> = (0..len).map(|m| decs[j][m].0 - decs[i][m].0).collect();
                if ks.iter().all(|&k| k == 0) || ks[0] != 0 {
                    continue;
                }
                for &mult in if swap {
                    &[1usize, 2][..]
                } else {
                    &[1usize][..]
                } {
                    let init: Vec<AtomTerm> = (0..len)
                        .map(|m| AtomTerm {
                            k: ks[m] * mult,
                            d: decs[i][m].0,
                            base: decs[i][m].1.clone(),
                        })
                        .collect();
                    if let Some(ops) = simulate_s2(&w0, swap, &init) {
                        return Some(CounterLoopCert::S2(S2Cert {
                            cut: i,
                            swap,
                            k_peel,
                            w0: encode_open_blc(&w0),
                            init: init
                                .iter()
                                .map(|a| S2Atom {
                                    k: a.k,
                                    d: a.d,
                                    base: encode_open_blc(&a.base),
                                })
                                .collect(),
                            ops,
                        }));
                    }
                }
            }
        }
    }
    None
}
