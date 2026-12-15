//! General CDCL SAT synthesizer targeting `lean/Theory/CounterMarks.lean` (`Tag P`).
//!
//! Encodes `Fin Q × Nat` pushdown safe marking automata (`Q <= 10`) with pre-fixed `K`-unwrapper
//! counter states `(q, s1, -, q, s0)`, ground counter depths `0..=3`, symbolic shift rules
//! (`s0->s0`, `s0->s1`, `s1->s0`, `s1->s1`, `s2->s0`, `s2->s1`), curried 2-layer canonical
//! dispatch (`Q <= 9` + spine), and finite `Tag P` (`Q <= 10`, `with_zero`, `out_zero`,
//! `Style::Absorb`/`Aux`/`Free`, `lams ∈ 0..=2`). Every model is validated by
//! `counter_marks::verify_p` and greedily minimized.
//! Pure Rust, `wasm32-unknown-unknown` compatible, zero floats, deterministic conflict/clause caps.

mod cnf;

use crate::cdcl::Sat;
use crate::counter_marks::{verify_p, CExpr, CounterMarkCert, CounterMarkKind, CounterRule};
use crate::rates::nodes_to_term;
use crate::schemes::{contract, decode_term, SchemeTerm};
use cnf::{
    cr, Arena, CandRule, Cnf, Nk, Spec, Style, F_CU, F_OZ, F_SH, F_SP, F_WZ, MAX_TERM_NODES,
    TAG_NONE,
};
use limb_codec::Node;
use std::collections::{HashSet, VecDeque};
use CExpr::C;

const MAX_REDEXES: usize = 16;

fn has_k_wrapper(t: &SchemeTerm) -> bool {
    fn uses(u: &SchemeTerm, d: usize) -> bool {
        match u {
            SchemeTerm::Var(i) => *i == d,
            SchemeTerm::Lam(b) => uses(b, d + 1),
            SchemeTerm::App(f, x) => uses(f, d) || uses(x, d),
        }
    }
    match t {
        SchemeTerm::Var(_) => false,
        SchemeTerm::Lam(b) => !uses(b, 0) || has_k_wrapper(b),
        SchemeTerm::App(f, x) => has_k_wrapper(f) || has_k_wrapper(x),
    }
}

struct CandState(SchemeTerm, Arena, u16, Vec<String>, usize, usize);

fn collect_redexes(t: &SchemeTerm, path: &mut String, out: &mut Vec<String>) {
    if out.len() >= MAX_REDEXES {
        return;
    }
    let kids: &[(char, &SchemeTerm)] = match t {
        SchemeTerm::Var(_) => &[],
        SchemeTerm::Lam(b) => &[('0', b)],
        SchemeTerm::App(f, a) => {
            if matches!(f.as_ref(), SchemeTerm::Lam(_)) {
                out.push(path.clone());
            }
            &[('0', f), ('1', a)]
        }
    };
    for &(ch, s) in kids {
        path.push(ch);
        collect_redexes(s, path, out);
        path.pop();
    }
}

fn collect_candidates(root: &SchemeTerm, max_pre: usize, max_cands: usize) -> Vec<CandState> {
    let (mut terms, mut vis) = (
        vec![(root.clone(), Vec::new())],
        HashSet::from([root.clone()]),
    );
    let mut q = VecDeque::from([(root.clone(), Vec::<String>::new())]);
    let (mut pbuf, mut rpaths) = (String::with_capacity(32), Vec::with_capacity(MAX_REDEXES));
    while let Some((cur, pre)) = q.pop_front() {
        if pre.len() >= max_pre || terms.len() >= max_cands {
            continue;
        }
        rpaths.clear();
        pbuf.replace_range(.., "r");
        collect_redexes(&cur, &mut pbuf, &mut rpaths);
        for p in &rpaths {
            if terms.len() >= max_cands {
                break;
            }
            let Some(next) = contract(&cur, p).filter(|n| n.fits_budget(MAX_TERM_NODES)) else {
                continue;
            };
            if vis.insert(next.clone()) {
                let npre = [pre.as_slice(), std::slice::from_ref(p)].concat();
                terms.push((next.clone(), npre.clone()));
                if npre.len() < max_pre && terms.len() < max_cands {
                    q.push_back((next, npre));
                }
            }
        }
    }
    let (mut out, mut seen) = (Vec::new(), HashSet::new());
    for (t, pre) in terms {
        let mut cur = &t;
        for lams in 0..=2 {
            let mut ce = cur;
            for extra in 0..=1 {
                if seen.insert((lams, extra, ce.clone())) {
                    if let Some((arena, rid)) = Arena::from_scheme(ce) {
                        out.push(CandState(ce.clone(), arena, rid, pre.clone(), lams, extra));
                    }
                }
                if lams > 0 {
                    break;
                }
                let SchemeTerm::App(f, _) = ce else { break };
                ce = f;
            }
            let SchemeTerm::Lam(b) = cur else { break };
            cur = b;
        }
    }
    out.sort_by_key(|c| (c.5, c.3.len(), c.1.nodes.len(), c.4));
    out.truncate(max_cands);
    out
}

fn minimize_rules(q: usize, mut rs: Vec<CounterRule>, st: &CandState) -> Vec<CounterRule> {
    let step = if rs.len() > 32 { 8 } else { 1 };
    let mut i = rs.len();
    while i > 0 {
        let lo = i.saturating_sub(step);
        let rm: Vec<_> = rs.drain(lo..i).collect();
        if !verify_p(q, &rs, st.4, st.5, &st.0) {
            rs.splice(lo..lo, rm);
        }
        i = lo;
    }
    rs
}

fn solve_cfg(
    st: &CandState,
    spec: Spec,
    bud: &mut (usize, usize),
) -> Option<(usize, Vec<CounterRule>)> {
    let (q, k_cnt, _, style, fl, local_bud, _) = spec;
    let (spine, curried) = (fl & F_SP != 0, fl & F_CU != 0);
    if bud.0 == 0 || bud.1 == 0 || (st.5 > 0 && style != Style::Absorb) {
        return None;
    }
    let mut b = Cnf::new(&st.1, spec);
    let init_env = vec![0u8; st.4];
    let goals = if spine {
        let Nk::App(f, arg) = st.1.nodes[st.2 as usize] else {
            return None;
        };
        let Nk::Lam(body) = st.1.nodes[f as usize] else {
            return None;
        };
        let g1 = b.derive(arg, &init_env)[b.lay.gs(2, 0)];
        let mut benv = vec![b.lay.g[2][0]];
        benv.extend_from_slice(&init_env);
        vec![g1, b.derive(body, &benv)[1]]
    } else {
        vec![b.derive(st.2, &init_env)[1]]
    };
    bud.1 = bud.1.saturating_sub(b.cnf.len());
    if b.overflow || goals.contains(&0) {
        return None;
    }
    for g in goals.into_iter().filter(|&g| g != 1) {
        b.push(vec![g]);
    }
    let n_rules = b.rules.len();
    let mut sat = Sat::new((b.nvars - 2) as usize, if curried { 0 } else { n_rules });
    let mut buf = Vec::new();
    for cl in std::mem::take(&mut b.cnf) {
        buf.clear();
        buf.extend(
            cl.into_iter()
                .map(|x| ((x.unsigned_abs() - 2) << 1) | u32::from(x < 0)),
        );
        sat.add_slice(&buf);
    }
    if curried && k_cnt == 1 && q >= 8 {
        let disp = [
            (b.lay.g[2][0], 3u8),
            (TAG_NONE, 4),
            (b.lay.g[2][1], 5),
            (b.lay.g[2][2], 6),
            (1, 7),
        ];
        for (ri, &rule) in b.rules.iter().enumerate() {
            if let CandRule::G(2, arg, out) = rule {
                let qb = b.lay.qd[out as usize].0;
                if let Some(&(_, tgt)) = disp.iter().find(|&&(a, _)| a == arg) {
                    if qb == tgt {
                        sat.add(vec![(ri as u32) << 1]);
                    } else if qb != 3 {
                        sat.add(vec![((ri as u32) << 1) | 1]);
                    }
                }
            }
        }
    }
    let (q_out, mut rem_local) = (if spine { q + 1 } else { q }, local_bud.min(bud.0));
    for _ in 0..2 {
        if rem_local == 0 || bud.0 == 0 {
            break;
        }
        let (model_opt, used) = sat.solve_counted(rem_local.min(bud.0));
        bud.0 = bud.0.saturating_sub(used);
        rem_local = rem_local.saturating_sub(used);
        let model = model_opt?;
        let mut rs = b.decode_rules(&model);
        if spine {
            rs.push(cr(q, C(0), Some((2, C(0))), 1, C(0)));
        }
        if verify_p(q_out, &rs, st.4, st.5, &st.0) {
            return Some((q_out, minimize_rules(q_out, rs, st)));
        }
        let block: Vec<u32> = (0..n_rules)
            .filter(|&i| model[i])
            .map(|i| ((i as u32) << 1) | 1)
            .collect();
        if block.is_empty() {
            break;
        }
        sat.add(block);
    }
    None
}

const K_FAST: &[Spec] = &[
    (4, 1, 2, Style::Absorb, F_SH, 600, 60_000),
    (5, 1, 2, Style::Absorb, F_WZ | F_SH, 800, 80_000),
    (6, 2, 2, Style::Absorb, F_SH, 1_000, 100_000),
    (9, 1, 3, Style::Absorb, F_SH | F_SP | F_CU, 2_500, 110_000),
    (6, 2, 2, Style::Aux, F_SH | F_SP, 1_200, 120_000),
    (6, 1, 2, Style::Free, F_WZ | F_OZ | F_SH, 800, 90_000),
];
const K_DEEP: &[Spec] = &[
    (5, 1, 3, Style::Absorb, F_SH | F_SP, 1_000, 90_000),
    (8, 1, 3, Style::Absorb, F_SH | F_SP | F_CU, 1_800, 100_000),
    (9, 1, 3, Style::Aux, F_SH | F_SP | F_CU, 2_000, 110_000),
    (6, 2, 2, Style::Absorb, F_WZ | F_SH, 1_200, 120_000),
];
const FINITE: &[Spec] = &[
    (6, 0, 0, Style::Free, F_WZ | F_OZ, 700, 160_000),
    (6, 0, 0, Style::Absorb, F_WZ | F_OZ, 600, 120_000),
    (7, 0, 0, Style::Free, F_WZ | F_OZ | F_SP, 800, 160_000),
    (8, 0, 0, Style::Free, F_WZ | F_OZ | F_SP, 900, 160_000),
    (8, 0, 0, Style::Absorb, F_WZ | F_OZ | F_SP, 700, 140_000),
];

fn run_specs(
    lid: u64,
    cands: &[CandState],
    specs: &[Spec],
    bud: &mut (usize, usize),
) -> Option<CounterMarkCert> {
    for &spec in specs {
        let lim = cands
            .len()
            .min(if spec.4 & (F_SP | F_CU) != 0 { 1 } else { 2 });
        for st in &cands[..lim] {
            if let Some((q_states, rules)) = solve_cfg(st, spec, bud) {
                return Some(CounterMarkCert {
                    lid,
                    pre: st.3.clone(),
                    lams: st.4,
                    extra: st.5,
                    kind: CounterMarkKind::Pushdown { q_states, rules },
                });
            }
            if bud.0 == 0 || bud.1 == 0 {
                return None;
            }
        }
    }
    None
}

fn synth_term(lid: u64, root: &SchemeTerm, fast: bool) -> Option<CounterMarkCert> {
    let cands = collect_candidates(root, if fast { 1 } else { 2 }, if fast { 2 } else { 4 });
    if cands.is_empty() {
        return None;
    }
    // `has_k_wrapper` only orders counter-first vs finite-first; never locks out either phase,
    // and each phase receives its own dedicated conflict/clause budget.
    let has_k = has_k_wrapper(root);
    let mut k_bud = if fast {
        (3_500, 240_000)
    } else {
        (7_500, 520_000)
    };
    let mut fin_bud = if fast {
        (1_200, 140_000)
    } else {
        (2_500, 320_000)
    };
    let run_k = |kb: &mut (usize, usize)| {
        let fast_slice = if fast && !has_k { &K_FAST[..3] } else { K_FAST };
        run_specs(lid, &cands, fast_slice, kb).or_else(|| {
            (!fast)
                .then(|| run_specs(lid, &cands, K_DEEP, kb))
                .flatten()
        })
    };
    let run_fin = |fb: &mut (usize, usize)| {
        let sp = if fast { &FINITE[..2] } else { FINITE };
        run_specs(lid, &cands, sp, fb)
    };
    if has_k {
        run_k(&mut k_bud).or_else(|| run_fin(&mut fin_bud))
    } else {
        run_fin(&mut fin_bud).or_else(|| run_k(&mut k_bud))
    }
}

/// General CDCL SAT `Tag P` counter-mark synthesizer for closed natural rank `lid`.
pub fn synth_counter_mark(lid: u64) -> Option<CounterMarkCert> {
    synth_term(lid, &decode_term(lid)?, false)
}

/// General CDCL SAT `Tag P` counter-mark synthesizer on a closed `Node` slice (`lid: 0`).
pub fn synth_counter_mark_nodes(tree: &[Node]) -> Option<CounterMarkCert> {
    synth_term(0, &nodes_to_term(tree)?, false)
}

/// Bounded fast (`< 300 ms`) CDCL SAT `Tag P` synthesizer on a closed `Node` slice (`lid: 0`).
pub fn synth_counter_mark_fast_nodes(tree: &[Node]) -> Option<CounterMarkCert> {
    synth_term(0, &nodes_to_term(tree)?, true)
}
