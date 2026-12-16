//! Sufficient condition for beta normalization. See docs/BLC43.md.

use limb_codec::Node;
use limb_prove::fast::{dev, read_term, TermOp};

/// Check a typing in the family T(0) = o, T(i+1) = T(i) -> T(i).
/// Start at relative level zero. A common shift by the number of lambdas
/// makes every level nonnegative, without changing any equality tested here.
fn checks(t: &[TermOp], level: i32, env: &mut Vec<i32>) -> bool {
    use TermOp::*;
    match t {
        [Var(i)] => env.iter().rev().nth(*i) == Some(&level),
        [Lam, body @ ..] => {
            env.push(level - 1);
            let ok = checks(body, level - 1, env);
            env.pop();
            ok
        }
        [App(j), ..] if (2..t.len()).contains(j) => {
            checks(&t[1..*j], level + 1, env) && checks(&t[*j..], level, env)
        }
        _ => false,
    }
}

/// Return the number of complete developments to a simply typed reduct.
/// Strong normalization of the reduct gives existence of a normal form for
/// the input. Failure, including hitting a resource limit, is inconclusive.
pub(super) fn typed_reduct(tree: &[Node], rounds: usize) -> Option<usize> {
    let mut term = Vec::new();
    let mut next = Vec::new();
    let mut env = Vec::new();
    read_term(tree, 0, 0, &mut term)?;
    let limit = rounds.min(3);
    for round in 0..=limit {
        // Bound recursive traversal even when development duplicates a subtree.
        if term.len() > 256 {
            return None;
        }
        if checks(&term, 0, &mut env) {
            return Some(round);
        }
        if round == limit {
            break;
        }
        next.clear();
        dev(&term, &mut next)?;
        if next == term {
            break;
        }
        std::mem::swap(&mut term, &mut next);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use limb_codec::blc::parse_blc;

    const CASES: [(&str, usize); 2] = [
        ("0100010110101000000111001110000101111011010", 1),
        ("0100011010000110011000000111001110000111010", 3),
    ];

    #[test]
    fn finds_typed_reducts_at_the_expected_rounds() {
        for (bits, depth) in CASES {
            let tree = parse_blc(bits).unwrap();
            assert_eq!(typed_reduct(&tree, depth - 1), None);
            assert_eq!(typed_reduct(&tree, depth), Some(depth));
        }
    }

    #[test]
    #[ignore = "runs the full deep Phase B search on two 43-bit inputs"]
    fn census_recognizes_both_inputs() {
        use crate::census::{resolve_survivor, CensusConfig, PhaseBOutcome, PhaseBWorker};
        use limb_prove::extended_tables::{extended_plan, extended_tables};
        use limb_prove::fast::Plan;

        let cfg = CensusConfig::default();
        let plan = Plan::catalog_default(cfg.dev_rounds, cfg.table_width);
        let ext = extended_plan(4, extended_tables().len());
        let mut worker = PhaseBWorker::default();
        for (bits, _) in CASES {
            let tree = parse_blc(bits).unwrap();
            assert!(matches!(
                resolve_survivor(&tree, &cfg, &plan, &ext, &mut worker),
                PhaseBOutcome::Normal { .. }
            ));
        }
    }

    #[test]
    fn small_positive_answers_agree_with_normal_order() {
        use crate::enumerate_closed;
        use limb_codec::Status;
        use limb_eval::machine::Machine;

        let mut machine = Machine::default();
        for bits in 4..=22 {
            enumerate_closed(bits, &mut |tree, _| {
                if typed_reduct(tree, 3).is_some() {
                    assert!(matches!(
                        machine.run_blc_width(tree, 0, 1024, 4096),
                        Some((Status::Normal, _, _))
                    ));
                }
            });
        }
    }

    #[test]
    fn checks_scopes_and_rejects_self_application() {
        for bits in ["0010", "00000111010", "0000011100111010", "0100100010"] {
            assert_eq!(typed_reduct(&parse_blc(bits).unwrap(), 0), Some(0));
        }
        // Delta is normal but untypable. Omega is a fixed point of dev.
        for bits in ["00011010", "010001101000011010"] {
            assert_eq!(typed_reduct(&parse_blc(bits).unwrap(), 3), None);
        }
        // Erasure gives a typable reduct even though the operand is Omega.
        let erase = parse_blc("01000010010001101000011010").unwrap();
        assert_eq!(typed_reduct(&erase, 3), Some(1));
    }
}
