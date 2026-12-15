//! General 2-variable `Tag I` CDCL SAT synthesizer targeting `lean/Theory/IndexedMarks.lean`
//! (`isSafeI` + `checkSymI`).
//!
//! Encodes `Fin Q × Nat` 2-variable `(X, Y)` indexed safe marking automata (`Q <= 7`, `max_g = 2`)
//! with ground rules, `K`-peel / `I`-peel / cross-state `K`-peel / `K`-wrapper (fixed or
//! SAT-selectable), all 1-variable counter shifts `[(0,0), (0,1), (1,0), (1,1), (2,0), (2,1)]`,
//! counter-to-ground shifts `(qf, c0, qa:x_ao, qb, c0)`, and 2-variable cross-counter rules
//! `(qf, x_a, qa:y_b, qb, c0)` and `(qf, x_a, qa:y_b, qb, y_c)`. Every model is validated by an
//! exact mirror of `isSafeI` + `checkSymI` with greedy rule minimization and up to 2
//! blocking-clause retries. Pure Rust, `wasm32`-clean, zero floats, strict conflict/clause caps.

#[path = "sat/cnf.rs"]
mod cnf;
#[path = "sat/verify.rs"]
mod verify;

use crate::cdcl::Sat;
use crate::indexed_marks::{IndexedMarkCert, IndexedMarkKind};
use cnf::{Cnf, PeelMode, Spec, Style, F_CROSS, F_CROSS_LITE, F_OZ, F_WZ};
use limb_codec::Node;
use std::collections::{HashSet, VecDeque};
use verify::{
    contract, decode_term, minimize_i, nodes_to_term, Arena, IAuto, Term, MAX_TERM_NODES,
};

const MAX_REDEXES: usize = 16;

fn has_k_wrapper(t: &Term) -> bool {
    fn uses(u: &Term, d: usize) -> bool {
        match u {
            Term::Var(i) => *i == d,
            Term::Lam(b) => uses(b, d + 1),
            Term::App(f, x) => uses(f, d) || uses(x, d),
        }
    }
    match t {
        Term::Var(_) => false,
        Term::Lam(b) => !uses(b, 0) || has_k_wrapper(b),
        Term::App(f, x) => has_k_wrapper(f) || has_k_wrapper(x),
    }
}

struct CandState(Term, Arena, u16, Vec<String>, usize);

fn collect_redexes(t: &Term, path: &mut String, out: &mut Vec<String>) {
    if out.len() >= MAX_REDEXES {
        return;
    }
    let kids: &[(char, &Term)] = match t {
        Term::Var(_) => &[],
        Term::Lam(b) => &[('0', b)],
        Term::App(f, a) => {
            if matches!(f.as_ref(), Term::Lam(_)) {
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

fn collect_candidates(root: &Term, max_pre: usize, max_cands: usize) -> Vec<CandState> {
    let (mut terms, mut vis) = (
        vec![(root.clone(), Vec::new())],
        HashSet::from([root.clone()]),
    );
    let mut q = VecDeque::from([(root.clone(), Vec::<String>::new())]);
    let (mut pbuf, mut rpaths) = (String::with_capacity(32), Vec::with_capacity(MAX_REDEXES));
    while let Some((cur, pre)) = q.pop_front() {
        if pre.len() >= max_pre || terms.len() >= max_cands * 2 {
            continue;
        }
        rpaths.clear();
        pbuf.replace_range(.., "r");
        collect_redexes(&cur, &mut pbuf, &mut rpaths);
        for p in &rpaths {
            if terms.len() >= max_cands * 2 {
                break;
            }
            let Some(next) = contract(&cur, p).filter(|n| n.fits(MAX_TERM_NODES)) else {
                continue;
            };
            if vis.insert(next.clone()) {
                let npre = [pre.as_slice(), std::slice::from_ref(p)].concat();
                terms.push((next.clone(), npre.clone()));
                if npre.len() < max_pre && terms.len() < max_cands * 2 {
                    q.push_back((next, npre));
                }
            }
        }
    }
    let (mut out, mut seen) = (Vec::new(), HashSet::new());
    for (t, pre) in terms {
        let mut cur = &t;
        for lams in 0..=1 {
            if seen.insert((lams, cur.clone())) {
                if let Some((arena, rid)) = Arena::from_term(cur) {
                    out.push(CandState(cur.clone(), arena, rid, pre.clone(), lams));
                }
            }
            let Term::Lam(b) = cur else { break };
            cur = b;
        }
    }
    out.sort_by_key(|c| (c.3.len(), c.1.nodes.len(), c.4));
    out.truncate(max_cands);
    if out.len() > 2 {
        out[1..].reverse();
    }
    out
}

fn solve_cfg(st: &CandState, spec: Spec, bud: &mut (usize, usize)) -> Option<IndexedMarkKind> {
    let (q, _, _, style, fl, local_bud, _) = spec;
    if bud.0 == 0 || bud.1 == 0 {
        return None;
    }
    let mut b = Cnf::new(&st.1, spec);
    let init_env = vec![0u8; st.4];
    let g = b.derive(st.2, &init_env)[1];
    bud.1 = bud.1.saturating_sub(b.cnf.len());
    if b.overflow || g == 0 {
        return None;
    }
    if g != 1 {
        b.push(vec![g]);
    }
    let (n_vars, n_rules) = ((b.nvars - 2) as usize, b.num_rules());
    let base_cnf: Vec<Vec<u32>> = std::mem::take(&mut b.cnf)
        .into_iter()
        .map(|cl| {
            cl.into_iter()
                .map(|x| ((x.unsigned_abs() - 2) << 1) | u32::from(x < 0))
                .collect()
        })
        .collect();
    let abs_q = (style == Style::Absorb && fl & F_OZ == 0).then_some(1);
    let nz_qs: Vec<usize> = if abs_q.is_some() {
        (1..q).collect()
    } else {
        Vec::new()
    };
    let mut blocks: Vec<Vec<u32>> = Vec::new();
    let mut rem_local = local_bud.min(bud.0);
    for _ in 0..3 {
        if rem_local == 0 || bud.0 == 0 {
            break;
        }
        let mut sat = Sat::new(n_vars, n_rules);
        for cl in &base_cnf {
            sat.add_slice(cl);
        }
        for bl in &blocks {
            sat.add_slice(bl);
        }
        let (model_opt, used) = sat.solve_counted(rem_local.min(bud.0));
        bud.0 = bud.0.saturating_sub(used);
        rem_local = rem_local.saturating_sub(used);
        let model = model_opt?;
        let rs = b.decode_rules(&model, st.4 > 0 || fl & (F_WZ | F_OZ) != 0);
        let bad_qs = vec![1];
        let auto = IAuto {
            q,
            bad_qs: &bad_qs,
            abs_q,
            nz_qs: &nz_qs,
            target_q: 1,
            rs: &rs,
        };
        if auto.verify(st.4, &st.0) {
            let rules = minimize_i(q, abs_q, &nz_qs, rs, st.4, &st.0);
            return Some(IndexedMarkKind::Indexed {
                q_states: q,
                bad_qs,
                abs_q,
                nz_qs,
                target_q: 1,
                rules,
            });
        }
        let block: Vec<u32> = (0..n_rules)
            .filter(|&i| model[i])
            .map(|i| ((i as u32) << 1) | 1)
            .collect();
        if block.is_empty() {
            break;
        }
        blocks.push(block);
    }
    None
}

const SPECS_K: &[Spec] = &[
    (
        5,
        2,
        PeelMode::ICross,
        Style::Absorb,
        F_CROSS,
        1_400,
        120_000,
    ),
    (5, 1, PeelMode::K, Style::Absorb, F_CROSS, 1_000, 100_000),
    (
        6,
        2,
        PeelMode::ICross,
        Style::Absorb,
        F_CROSS,
        1_200,
        140_000,
    ),
    (6, 1, PeelMode::K, Style::Absorb, F_CROSS, 1_000, 120_000),
    (5, 1, PeelMode::Sat, Style::Absorb, F_CROSS, 1_000, 120_000),
    (
        6,
        1,
        PeelMode::K,
        Style::Free,
        F_WZ | F_OZ | F_CROSS,
        900,
        140_000,
    ),
];

const SPECS_I: &[Spec] = &[
    (
        6,
        1,
        PeelMode::I,
        Style::Absorb,
        F_CROSS_LITE,
        6_500,
        80_000,
    ),
    (
        5,
        1,
        PeelMode::I,
        Style::Absorb,
        F_CROSS_LITE,
        1_000,
        80_000,
    ),
    (6, 1, PeelMode::I, Style::Absorb, F_CROSS, 1_000, 120_000),
    (
        5,
        2,
        PeelMode::ICross,
        Style::Absorb,
        F_CROSS,
        1_000,
        100_000,
    ),
    (6, 1, PeelMode::Sat, Style::Absorb, F_CROSS, 900, 120_000),
    (
        7,
        1,
        PeelMode::I,
        Style::Absorb,
        F_CROSS_LITE,
        1_000,
        120_000,
    ),
];

fn run_specs(
    lid: u64,
    cands: &[CandState],
    specs: &[Spec],
    bud: &mut (usize, usize),
) -> Option<IndexedMarkCert> {
    for &spec in specs {
        for st in cands {
            if let Some(kind) = solve_cfg(st, spec, bud) {
                return Some(IndexedMarkCert {
                    lid,
                    pre: st.3.clone(),
                    lams: st.4,
                    extra: 0,
                    kind,
                });
            }
            if bud.0 == 0 || bud.1 == 0 {
                return None;
            }
        }
    }
    None
}

fn synth_term(lid: u64, root: &Term, fast: bool) -> Option<IndexedMarkCert> {
    let cands = collect_candidates(root, if fast { 2 } else { 4 }, if fast { 3 } else { 6 });
    if cands.is_empty() {
        return None;
    }
    // `has_k_wrapper` only orders `SPECS_K` vs `SPECS_I`; never locks out either family.
    let has_k = has_k_wrapper(root);
    let mut b1 = if fast {
        (2_500, 200_000)
    } else if has_k {
        (7_500, 480_000)
    } else {
        (18_000, 520_000)
    };
    let mut b2 = if fast {
        (1_500, 150_000)
    } else {
        (2_000, 180_000)
    };
    let (s1, s2) = if has_k {
        (SPECS_K, SPECS_I)
    } else {
        (SPECS_I, SPECS_K)
    };
    let (s1, s2) = if fast { (&s1[..2], &s2[..2]) } else { (s1, s2) };
    run_specs(lid, &cands, s1, &mut b1).or_else(|| run_specs(lid, &cands, s2, &mut b2))
}

/// General 2-variable `Tag I` CDCL SAT synthesizer for closed natural rank `lid`.
pub fn synth_tag_i(lid: u64) -> Option<IndexedMarkCert> {
    synth_term(lid, &decode_term(lid)?, false)
}

/// General 2-variable `Tag I` CDCL SAT synthesizer on a closed `Node` slice (`lid: 0`).
pub fn synth_tag_i_nodes(tree: &[Node]) -> Option<IndexedMarkCert> {
    synth_term(0, &nodes_to_term(tree)?, false)
}

/// Bounded fast 2-variable `Tag I` CDCL SAT synthesizer on a closed `Node` slice (`lid: 0`).
pub fn synth_tag_i_fast_nodes(tree: &[Node]) -> Option<IndexedMarkCert> {
    synth_term(0, &nodes_to_term(tree)?, true)
}
