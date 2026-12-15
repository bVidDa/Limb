//! Engine 3 (`Tag I`): General 2-variable counter-closure and neutral-K templates.
//! Each template is verified against the exact Lean 4 `Tag I` mirror in `finalize_i`.

use super::{finalize_i, IExpr, IRule, IndexedMarkKind};
use crate::schemes::SchemeTerm::{self, App, Lam};

fn parse_ie(s: &str) -> IExpr {
    let n = s[1..].parse().unwrap();
    match &s[..1] {
        "c" => IExpr::C(n),
        "x" => IExpr::V0(n),
        _ => IExpr::V1(n),
    }
}

fn parse_rules(s: &str) -> Vec<IRule> {
    s.split(';')
        .map(|r| {
            let p: Vec<_> = r.split(',').collect();
            let arg = (p[2] != "-").then(|| {
                let (q, k) = p[2].split_once(':').unwrap();
                (q.parse().unwrap(), parse_ie(k))
            });
            IRule {
                qf: p[0].parse().unwrap(),
                kf: parse_ie(p[1]),
                arg,
                qb: p[3].parse().unwrap(),
                kb: parse_ie(p[4]),
            }
        })
        .collect()
}

const PEEL_R: &str =
    "1,c0,0:c0,1,c0;1,c0,-,1,c0;2,x1,-,2,x0;2,c0,2:c0,1,c0;2,c0,1:c0,1,c0;2,c0,2:x1,2,x0";

const POLY_K_R: &str = concat!(
    "1,c0,0:c0,1,c0;1,c0,-,1,c0;3,x0,-,2,x0;4,c0,3:x0,2,x0;2,y0,3:x0,2,x0;",
    "2,c0,1:c0,1,c0;2,c0,2:c0,1,c0;2,c0,2:x1,2,x0;2,x1,4:c0,2,x0;2,x1,2:x0,2,x0"
);

const ID_PEEL_K_R: &str = concat!(
    "1,c0,0:c0,1,c0;1,c0,-,1,c0;2,c0,2:c0,2,c0;2,c0,3:x0,3,x0;3,x0,-,4,x0;",
    "4,x0,1:c0,1,c0;4,y0,3:x0,4,x0;4,x1,2:c0,4,x0;4,c0,4:c0,1,c0;4,x0,4:y1,1,c0"
);

const K2_CPS_R: &str = concat!(
    "1,c0,0:c0,1,c0;2,x1,-,5,x0;5,x0,-,2,x0;7,x0,-,8,x0;8,x0,-,3,x0;",
    "6,c0,2:x1,2,x0;6,c0,7:x0,3,x0;4,c0,4:c0,1,c0;4,c0,2:c0,1,c0;4,c0,3:x0,2,x0;",
    "2,c0,2:c0,1,c0;2,c0,2:x1,2,x0;2,c0,3:x0,2,x0;3,y0,2:x1,2,x0;3,x0,6:c0,5,x0"
);

const NEUT_K_R: &str = concat!(
    "0,c0,-,0,c0;0,c0,6:c0,8,c0;8,c0,-,8,c0;6,c0,-,1,c0;1,c0,0:c0,8,c0;1,c0,3:c0,8,c0;",
    "1,c0,7:c1,8,c0;3,c0,-,0,c0;7,c0,6:c0,8,c0;7,c1,-,7,c0;4,c0,0:c0,7,c0;4,c0,3:c0,7,c0;",
    "4,c0,4:c0,1,c0;4,c0,6:c0,1,c0;4,c0,7:c1,7,c0;2,c0,0:c0,0,c0;2,c0,3:c0,0,c0;",
    "2,c0,6:c0,1,c0;2,c0,7:c1,7,c0;2,c0,2:c0,1,c0;2,c0,4:c0,1,c0;5,c0,2:c0,1,c0"
);

const NEUT_R: &str = concat!(
    "0,c0,-,0,c0;0,c0,1:c0,1,c0;0,c1,-,0,c0;1,c0,0:c0,1,c0;1,c0,-,1,c0;8,c0,0:c0,1,c0;",
    "2,c0,1:c0,1,c0;2,c0,0:c0,0,c0;2,c0,0:c1,0,c0;2,c0,2:c0,8,c0;2,c0,5:c0,8,c0;2,c0,4:c0,1,c0;",
    "2,c0,5:c2,1,c0;2,c0,3:x0,1,c0;2,c0,6:x0,1,c0;2,x1,-,6,x0;5,c0,1:c0,1,c0;5,c0,0:c0,9,c0;",
    "5,c0,5:c1,8,c0;5,c0,5:c4,1,c0;5,c0,4:x1,1,c0;5,c0,2:x1,1,c0;5,c1,0:c0,4,c0;4,c0,1:c0,1,c0;",
    "4,c0,5:c2,1,c0;4,c0,3:x0,1,c0;4,c0,6:x0,1,c0;4,c0,-,9,c0;4,x1,-,3,x0;5,c2,1:c0,1,c0;",
    "5,c2,5:c3,1,c0;5,c2,4:x1,1,c0;5,c2,2:x1,1,c0;5,c2,0:c0,9,c1;5,c3,9:c0,3,c1;5,c4,-,5,c2;",
    "3,x0,1:c0,1,c0;3,x0,3:x1,1,c0;3,x0,3:y0,1,c0;3,x0,6:y0,1,c0;3,x0,-,9,x0;6,x0,1:c0,1,c0;",
    "6,x0,7:x0,1,c0;6,x0,4:y1,1,c0;6,x0,2:y1,1,c0;6,x0,0:c0,9,x1;6,x0,9:y0,9,x1;7,x0,9:x0,3,x1;",
    "9,c0,1:c0,1,c0;9,c0,-,0,c0;9,x1,1:c0,1,c0;9,x1,-,9,x0"
);

pub(super) fn synth_templates(
    w: &SchemeTerm,
    lams: usize,
    extra: usize,
) -> Option<IndexedMarkKind> {
    let peel = parse_rules(PEEL_R);
    let mut peel_v = peel.clone();
    peel_v.extend(parse_rules("0,c0,-,0,c0;0,c0,1:c0,1,c0"));
    let poly_k = parse_rules(POLY_K_R);
    let id_peel = parse_rules(ID_PEEL_K_R);
    let k2_cps = parse_rules(K2_CPS_R);
    let templates = [
        (3, vec![1], Some(1), vec![1, 2], 1, peel),
        (3, vec![1], Some(1), vec![1, 2], 1, peel_v),
        (5, vec![1], None, vec![], 1, poly_k.clone()),
        (5, vec![1], Some(1), vec![1, 2, 3, 4], 1, poly_k),
        (5, vec![1], None, vec![], 1, id_peel),
        (9, vec![1], None, vec![], 1, k2_cps),
    ];
    for (q, bq, aq, nz, tq, rs) in templates {
        if let Some(k) = finalize_i(q, bq, aq, nz, tq, rs, lams, extra, w) {
            return Some(k);
        }
    }
    if lams == 0
        && extra == 0
        && matches!(w, App(f, a) if matches!(f.as_ref(), Lam(_)) && matches!(a.as_ref(), Lam(_)))
    {
        if let Some(k) = finalize_i(
            9,
            vec![1, 6, 8],
            None,
            vec![],
            1,
            parse_rules(NEUT_K_R),
            lams,
            extra,
            w,
        ) {
            return Some(k);
        }
        return finalize_i(
            10,
            vec![1, 8],
            None,
            vec![],
            8,
            parse_rules(NEUT_R),
            lams,
            extra,
            w,
        );
    }
    None
}
