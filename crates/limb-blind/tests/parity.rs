//! Bit-for-bit pure-β parity tests (`BlindSession == limb_eval::Engine`) and strict
//! negative pure-β guard tests for `limb-blind`.

mod common;

use blind_codec::Node as BlindNode;
use blind_core::Pool;
use common::{
    app_closed, build_multi_tick, build_single_tick, call_n, church, compile_blind_nodes,
    compile_pid, ord, proj, shift_closed, wrap_bridged_terms,
};
use limb_blind::{
    recognize_compiled_pid, try_eval_compiled_pid, BitBudget, BlindSession, Limits, Node, Status,
};
use limb_codec::lambda::parse_lam;
use limb_codec::prelude::decode_church;
use limb_eval::Engine;
use num_bigint::BigUint;

fn assert_parity_accel(session: &mut BlindSession, raw: &mut Engine, term: &[Node], label: &str) {
    let limits = Limits {
        context: 0,
        steps: 2_000_000,
        nodes: 1_000_000,
    };
    let mut raw_out = Vec::new();
    let (raw_status, _) = raw
        .normalize_tree(term, limits, &mut raw_out)
        .expect("raw normalize_tree");
    assert_eq!(
        raw_status,
        Status::Normal,
        "{label}: raw failed to normalize"
    );

    let got = session
        .normalize_tree(term, limits)
        .expect("session normalize_tree");
    assert!(got.accelerated, "{label}: expected Blind acceleration");
    assert_eq!(got.status, Status::Normal, "{label}: status mismatch");
    assert!(
        got.steps <= limits.steps,
        "{label}: accelerated steps {} exceeded limits.steps {}",
        got.steps,
        limits.steps
    );
    assert_eq!(
        got.nodes, raw_out,
        "{label}: bit-for-bit pure-beta mismatch"
    );
}

fn assert_parity_fallback(
    session: &mut BlindSession,
    raw: &mut Engine,
    term: &[Node],
    limits: Limits,
    label: &str,
) {
    let mut raw_out = Vec::new();
    let raw_res = raw.normalize_tree(term, limits, &mut raw_out);
    let got_res = session.normalize_tree(term, limits);
    match (raw_res, got_res) {
        (None, None) => {}
        (Some((rs, rsteps)), Some(got)) => {
            assert!(!got.accelerated, "{label}: MUST NOT accelerate");
            assert_eq!(got.status, rs, "{label}: status mismatch");
            assert_eq!(
                got.steps, rsteps,
                "{label}: step count mismatch on fallback"
            );
            assert_eq!(got.nodes, raw_out, "{label}: nodes mismatch on fallback");
        }
        (r, g) => panic!("{label}: Option mismatch raw={r:?} got={g:?}"),
    }
}

fn test_vectors(w: usize) -> Vec<Vec<u64>> {
    let mut v = vec![
        vec![0; w],
        vec![1; w],
        (0..w).map(|i| if i % 2 == 0 { 2 } else { 0 }).collect(),
        (0..w).map(|i| [3, 1, 2, 0, 2][i % 5]).collect(),
    ];
    v.sort();
    v.dedup();
    v
}

#[test]
fn parity_named_programs_single_and_multitick() {
    let divmod_ast = vec![
        ord(&[0], &[], &[1, 2]),
        call_n(
            2,
            &[3],
            &[],
            vec![
                ord(&[1, 4], &[], &[5]),
                ord(&[6], &[], &[7, 8]),
                ord(&[8], &[], &[6]),
                ord(&[7], &[4], &[9]),
                ord(&[5], &[4], &[1, 10]),
                ord(&[5], &[], &[4]),
                ord(&[10], &[], &[4]),
                ord(&[3], &[], &[9]),
                ord(&[7], &[], &[3, 11]),
            ],
        ),
    ];
    type ProgramCase<'a> = (&'a str, Vec<BlindNode>, Vec<Vec<u64>>);
    let programs: Vec<ProgramCase<'_>> = vec![
        (
            "$dup",
            vec![ord(&[0], &[], &[1, 2])],
            vec![vec![0, 0, 0], vec![3, 1, 2]],
        ),
        (
            "$add",
            vec![ord(&[0], &[], &[1]), ord(&[2], &[], &[1])],
            vec![vec![3, 0, 5], vec![2, 4, 1]],
        ),
        (
            "$sub",
            vec![ord(&[0, 1], &[], &[]), ord(&[0], &[], &[2])],
            vec![vec![5, 2, 0], vec![2, 5, 1]],
        ),
        (
            "$mul",
            vec![call_n(
                0,
                &[],
                &[],
                vec![ord(&[1], &[], &[2, 3]), ord(&[3], &[], &[1])],
            )],
            vec![vec![0, 4, 0, 0], vec![3, 4, 0, 0]],
        ),
        (
            "$fib",
            vec![
                ord(&[0], &[], &[1]),
                ord(&[2], &[], &[0, 1]),
                ord(&[1], &[], &[2]),
            ],
            vec![vec![0, 0, 1]],
        ),
        (
            "$counter",
            vec![ord(&[0], &[1], &[2, 3]), ord(&[3], &[1], &[0])],
            vec![vec![1, 1, 0, 0], vec![2, 0, 3, 0]],
        ),
        (
            "$guarded_call_cnt",
            vec![call_n(
                0,
                &[1],
                &[2],
                vec![ord(&[1, 3], &[], &[4]), ord(&[4], &[], &[3])],
            )],
            vec![vec![5, 2, 10, 1, 0], vec![2, 5, 10, 1, 0]],
        ),
        (
            "$guarded_2guard",
            vec![ord(&[0], &[1, 2], &[3])],
            vec![vec![4, 1, 0, 2], vec![4, 2, 3, 2]],
        ),
        (
            "$divmod",
            divmod_ast,
            vec![vec![7, 0, 0, 1, 3, 0, 1, 0, 0, 0, 0, 0]],
        ),
    ];

    let (mut session, mut raw) = (BlindSession::new(), Engine::default());
    for (name, ast, inits) in programs {
        let (compiled, w) = compile_blind_nodes(&ast);
        let pid = recognize_compiled_pid(&compiled).unwrap_or_else(|| panic!("recognize {name}"));
        assert_eq!(pid.width, w, "{name} width");

        for init in &inits {
            for j in 0..w {
                let term = build_single_tick(&compiled, init, Some(&proj(w, j)));
                assert_parity_accel(
                    &mut session,
                    &mut raw,
                    &term,
                    &format!("{name} t=1 proj {j}"),
                );
            }
            let cps_term = build_single_tick(&compiled, init, None);
            assert_parity_accel(
                &mut session,
                &mut raw,
                &cps_term,
                &format!("{name} t=1 no-K"),
            );

            let ticks: &[u64] = match name {
                "$fib" => &[0, 1, 2, 3, 5, 8],
                "$mul" => &[0, 1, 2],
                "$divmod" => &[0, 1],
                _ => &[0, 1, 2, 3, 5, 10],
            };
            for &t in ticks {
                let mt_proj = build_multi_tick(&compiled, init, t, Some(&proj(w, 0)));
                assert_parity_accel(
                    &mut session,
                    &mut raw,
                    &mt_proj,
                    &format!("{name} T={t} proj 0"),
                );
                if t <= 3 && name != "$divmod" {
                    let mt_nok = build_multi_tick(&compiled, init, t, None);
                    assert_parity_accel(
                        &mut session,
                        &mut raw,
                        &mt_nok,
                        &format!("{name} T={t} no-K"),
                    );
                }
            }
        }
    }

    let (dup_compiled, _) = compile_blind_nodes(&[ord(&[0], &[], &[1, 2])]);
    let general_k = parse_lam("\\a b c f x. b f (c f x)").unwrap();
    let gen_term = build_single_tick(&dup_compiled, &[4, 1, 2], Some(&general_k));
    assert_parity_accel(&mut session, &mut raw, &gen_term, "$dup general K");
}

#[test]
fn parity_all_pids_1_to_50_and_nested_calls() {
    let (mut session, mut raw) = (BlindSession::new(), Engine::default());
    let mut total_checks = 0usize;

    for pid_num in (1u64..=50).chain([415, 11_151]) {
        let (compiled, w) = compile_pid(pid_num);
        let recognized = recognize_compiled_pid(&compiled)
            .unwrap_or_else(|| panic!("PID {pid_num} must be recognized"));
        assert_eq!(recognized.width, w, "PID {pid_num} width");

        for init in test_vectors(w) {
            for j in 0..w {
                let term = build_single_tick(&compiled, &init, Some(&proj(w, j)));
                assert_parity_accel(
                    &mut session,
                    &mut raw,
                    &term,
                    &format!("PID({pid_num}) init={init:?} j={j}"),
                );
                total_checks += 1;
            }
            let nok = build_single_tick(&compiled, &init, None);
            assert_parity_accel(
                &mut session,
                &mut raw,
                &nok,
                &format!("PID({pid_num}) init={init:?} no-K"),
            );
            total_checks += 1;
        }

        let init_mt: Vec<u64> = (0..w).map(|i| if i % 2 == 0 { 1 } else { 2 }).collect();
        for t in [1u64, 2, 3, 5, 10] {
            let mt = build_multi_tick(&compiled, &init_mt, t, Some(&proj(w, 0)));
            assert_parity_accel(
                &mut session,
                &mut raw,
                &mt,
                &format!("PID({pid_num}) T={t}"),
            );
            total_checks += 1;
        }
    }
    assert!(
        total_checks >= 500,
        "expected >= 500 checks, got {total_checks}"
    );
}

#[test]
fn parity_peid_to_lid_wrapped_expressions() {
    let (mut session, mut raw) = (BlindSession::new(), Engine::default());
    let (add_p, _) = compile_blind_nodes(&[ord(&[0], &[], &[1]), ord(&[2], &[], &[1])]);
    let (mul_p, _) = compile_blind_nodes(&[call_n(
        0,
        &[],
        &[],
        vec![ord(&[1], &[], &[2, 3]), ord(&[3], &[], &[1])],
    )]);
    let (fib_p, _) = compile_blind_nodes(&[
        ord(&[0], &[], &[1]),
        ord(&[2], &[], &[0, 1]),
        ord(&[1], &[], &[2]),
    ]);

    let mk_app_at = |f: Vec<Node>, a: Vec<Node>| -> Vec<Node> {
        let off = 1 + f.len();
        let mut out = Vec::with_capacity(off + a.len());
        out.push(Node::app(0, off));
        for n in f {
            out.push(if n.is_app() {
                Node::app(n.k, n.right + 1)
            } else {
                n
            });
        }
        for n in a {
            out.push(if n.is_app() {
                Node::app(n.k, n.right + off)
            } else {
                n
            });
        }
        out
    };
    let shifted_church = |n: u64, d: u64| -> Vec<Node> {
        let mut out = Vec::new();
        shift_closed(&church(n), d, 0, &mut out);
        out
    };
    let shifted_proj =
        |w: usize, j: usize, d: u64| -> Vec<Node> { vec![Node::var(w as u64, d + j as u64)] };

    // 1. Single-PID wrapped: ((λP_0. P_0 3 0 4 (λa b c. b)) L_add) => 7
    let mut b1 = vec![Node::var(0, 0)];
    for &v in &[3u64, 0, 4] {
        b1 = mk_app_at(b1, shifted_church(v, 1));
    }
    b1 = mk_app_at(b1, shifted_proj(3, 1, 1));
    let peid_add = wrap_bridged_terms(std::slice::from_ref(&add_p), b1);
    assert_parity_accel(&mut session, &mut raw, &peid_add, "PEID single $add");

    // 2. Nested 2-PID composition: add(mul(2, 3), 4) => 10
    let mut inner_mul = vec![Node::var(0, 1)];
    for &v in &[2u64, 3, 0, 0] {
        inner_mul = mk_app_at(inner_mul, shifted_church(v, 2));
    }
    inner_mul = mk_app_at(inner_mul, shifted_proj(4, 2, 2));
    let mut outer_add = vec![Node::var(0, 0)];
    outer_add = mk_app_at(outer_add, inner_mul);
    outer_add = mk_app_at(outer_add, shifted_church(0, 2));
    outer_add = mk_app_at(outer_add, shifted_church(4, 2));
    outer_add = mk_app_at(outer_add, shifted_proj(3, 1, 2));
    let peid_nested = wrap_bridged_terms(&[add_p.clone(), mul_p], outer_add);
    assert_parity_accel(
        &mut session,
        &mut raw,
        &peid_nested,
        "PEID nested add(mul(2,3), 4)",
    );
    let lim = Limits {
        context: 0,
        steps: 100_000,
        nodes: 100_000,
    };
    let res = session.normalize_tree(&peid_nested, lim).unwrap();
    assert_eq!(decode_church(&res.nodes), Some(BigUint::from(10u32)));
    assert_eq!(res.steps, 4);
    // PEID wrapper (2 bindings) + nested mul (1) + outer add (1) = 4 steps: steps=3 must fall back.
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &peid_nested,
        Limits {
            context: 0,
            steps: 3,
            nodes: 100_000,
        },
        "PEID nested steps=3",
    );

    // 3. Multi-tick wrapped: ((λP_0. 7 (λs. s P_0) (λk. k 0 0 1) proj_0) L_fib) => F_7 = 13
    let step_p0 = vec![Node::app(1, 2), Node::var(0, 1), Node::var(0, 0)];
    let mut init_fib = vec![
        Node::app(1, 0),
        Node::app(0, 0),
        Node::app(0, 0),
        Node::var(0, 1),
    ];
    for (j, &v) in [0u64, 0, 1].iter().enumerate() {
        let off = init_fib.len();
        init_fib[2 - j].right = off;
        shift_closed(&church(v), 2, off, &mut init_fib);
    }
    let b_fib = mk_app_at(
        mk_app_at(mk_app_at(shifted_church(7, 1), step_p0), init_fib),
        shifted_proj(3, 0, 1),
    );
    let peid_fib = wrap_bridged_terms(&[fib_p], b_fib);
    assert_parity_accel(&mut session, &mut raw, &peid_fib, "PEID multi-tick $fib(7)");
    let res_fib = session.normalize_tree(&peid_fib, lim).unwrap();
    assert_eq!(decode_church(&res_fib.nodes), Some(BigUint::from(13u32)));

    // 4. Wrapped with an unused non-PID binding alongside a real PID binding
    let mut b_unused = vec![Node::var(0, 0)];
    for &v in &[2u64, 0, 5] {
        b_unused = mk_app_at(b_unused, shifted_church(v, 2));
    }
    b_unused = mk_app_at(b_unused, shifted_proj(3, 1, 2));
    let peid_unused = wrap_bridged_terms(&[add_p, parse_lam("\\x. x").unwrap()], b_unused);
    assert_parity_accel(&mut session, &mut raw, &peid_unused, "PEID unused non-PID");
}

#[test]
fn strict_pure_beta_negative_guards_and_fallbacks() {
    let (mut session, mut raw) = (BlindSession::new(), Engine::default());
    let std_lim = Limits {
        context: 0,
        steps: 100_000,
        nodes: 100_000,
    };

    let (dup_p, _) = compile_blind_nodes(&[ord(&[0], &[], &[1, 2])]);
    let (add_p, _) = compile_blind_nodes(&[ord(&[0], &[], &[1]), ord(&[2], &[], &[1])]);
    let (fib_p, _) = compile_blind_nodes(&[
        ord(&[0], &[], &[1]),
        ord(&[2], &[], &[0, 1]),
        ord(&[1], &[], &[2]),
    ]);

    // 1. CRITICAL: I = \x. x passed as argument MUST NOT be accelerated as Church 1!
    let id_term = parse_lam("\\x. x").unwrap();
    let fib_with_id = app_closed(
        &app_closed(
            &app_closed(&app_closed(&fib_p, &church(0)), &church(0)),
            &id_term,
        ),
        &proj(3, 0),
    );
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &fib_with_id,
        std_lim,
        "$fib(I) != 1",
    );
    assert_eq!(
        session.normalize_tree(&fib_with_id, std_lim).unwrap().nodes,
        id_term
    );

    let dup_with_id = app_closed(
        &app_closed(
            &app_closed(&app_closed(&dup_p, &id_term), &church(0)),
            &church(0),
        ),
        &proj(3, 1),
    );
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &dup_with_id,
        std_lim,
        "$dup(I) != 1",
    );

    // 2. I = \x. x passed as multi-tick count N MUST NOT be accelerated!
    let mut step = vec![Node::app(1, 2), Node::var(0, 0)];
    shift_closed(&fib_p, 1, 2, &mut step);
    let mut init = vec![
        Node::app(1, 0),
        Node::app(0, 0),
        Node::app(0, 0),
        Node::var(0, 0),
    ];
    for (j, &v) in [0u64, 0, 1].iter().enumerate() {
        let off = init.len();
        init[2 - j].right = off;
        shift_closed(&church(v), 1, off, &mut init);
    }
    let mt_id = app_closed(
        &app_closed(&app_closed(&id_term, &step), &init),
        &proj(3, 0),
    );
    assert_parity_fallback(&mut session, &mut raw, &mt_id, std_lim, "multi-tick N=I");

    // 3. Non-Church argument (`true = \x y. x`) MUST NOT be accelerated!
    let church_true = parse_lam("\\x y. x").unwrap();
    let add_with_true = app_closed(
        &app_closed(
            &app_closed(&app_closed(&add_p, &church_true), &church(0)),
            &church(2),
        ),
        &proj(3, 1),
    );
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &add_with_true,
        std_lim,
        "$add(true)",
    );

    // 4. Open context (`limits.context > 0`) MUST NOT be accelerated!
    let open_lim = Limits {
        context: 1,
        steps: 1000,
        nodes: 1000,
    };
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &[Node::var(0, 0)],
        open_lim,
        "open ctx",
    );

    // 5. Arbitrary non-PID lambda terms (normalizing and diverging Omega) MUST NOT be accelerated!
    let small_lim = Limits {
        context: 0,
        steps: 100,
        nodes: 1000,
    };
    for (lbl, src) in [
        ("I", "\\x. x"),
        ("K", "\\x y. x"),
        ("S", "\\x y z. x z (y z)"),
        ("beta", "(\\x y. x) (\\a. a) (\\b. b)"),
        ("omega", "(\\x. x x) (\\x. x x)"),
    ] {
        let t = parse_lam(src).unwrap();
        assert_parity_fallback(&mut session, &mut raw, &t, small_lim, lbl);
    }

    // 6. Tight `limits.nodes` falls back cleanly without allocating giant Church numeral!
    let fib_10 = build_multi_tick(&fib_p, &[0, 0, 1], 10, Some(&proj(3, 0)));
    let tight_nodes = Limits {
        context: 0,
        steps: 1_000_000,
        nodes: 50,
    };
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &fib_10,
        tight_nodes,
        "tight limits.nodes",
    );

    // 7. `limits.steps == 0` falls back cleanly!
    let add_3_4 = build_single_tick(&add_p, &[3, 0, 4], Some(&proj(3, 1)));
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &add_3_4,
        Limits {
            context: 0,
            steps: 0,
            nodes: 1000,
        },
        "steps=0",
    );

    // 8. Tight `BitBudget` falls back cleanly to `limb-eval`!
    let mut tight_session = BlindSession::with_bit_budget(BitBudget {
        max_value_bits: Some(4),
        ..BitBudget::default()
    });
    assert_parity_fallback(
        &mut tight_session,
        &mut raw,
        &fib_10,
        Limits {
            context: 0,
            steps: 2_000_000,
            nodes: 1_000_000,
        },
        "tight BitBudget",
    );

    // 9. Tight `limits.steps` MUST NEVER be exceeded by multi-tick, nested calls, or continuations!
    let tight_mt = Limits {
        context: 0,
        steps: 5,
        nodes: 1_000_000,
    };
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &fib_10,
        tight_mt,
        "multi-tick T=10 with steps=5",
    );
    let exact_mt = Limits {
        context: 0,
        steps: 10,
        nodes: 1_000_000,
    };
    let ok_mt = session.normalize_tree(&fib_10, exact_mt).unwrap();
    assert!(ok_mt.accelerated);
    assert_eq!(ok_mt.status, Status::Normal);
    assert_eq!(ok_mt.steps, 10);
    assert!(ok_mt.steps <= exact_mt.steps);

    // Nested multi-tick inside single-tick: add(fib(10), 4) requires 10 + 1 = 11 steps.
    let nested_mt = app_closed(
        &app_closed(
            &app_closed(&app_closed(&add_p, &fib_10), &church(0)),
            &church(4),
        ),
        &proj(3, 1),
    );
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &nested_mt,
        Limits {
            context: 0,
            steps: 10,
            nodes: 1_000_000,
        },
        "nested add(fib(10), 4) with steps=10",
    );
    let ok_nested = session
        .normalize_tree(
            &nested_mt,
            Limits {
                context: 0,
                steps: 11,
                nodes: 1_000_000,
            },
        )
        .unwrap();
    assert!(ok_nested.accelerated);
    assert_eq!(ok_nested.status, Status::Normal);
    assert_eq!(ok_nested.steps, 11);
    assert_eq!(decode_church(&ok_nested.nodes), Some(BigUint::from(59u64)));

    // General continuation must share remaining `limits.steps` budget (`used + k_steps <= limits.steps`).
    let general_k = parse_lam("\\a b c f x. b f (c f x)").unwrap();
    let gen_term = build_single_tick(&dup_p, &[4, 1, 2], Some(&general_k));
    assert_parity_fallback(
        &mut session,
        &mut raw,
        &gen_term,
        Limits {
            context: 0,
            steps: 2,
            nodes: 1_000_000,
        },
        "$dup general K with steps=2",
    );
    let ok_gen = session
        .normalize_tree(
            &gen_term,
            Limits {
                context: 0,
                steps: 100,
                nodes: 1_000_000,
            },
        )
        .unwrap();
    assert!(ok_gen.accelerated);
    assert_eq!(ok_gen.status, Status::Normal);
    assert!(ok_gen.steps <= 100);
}

#[test]
fn direct_api_and_cache_reuse() {
    let (fib_p, w) = compile_blind_nodes(&[
        ord(&[0], &[], &[1]),
        ord(&[2], &[], &[0, 1]),
        ord(&[1], &[], &[2]),
    ]);
    let compiled = recognize_compiled_pid(&fib_p).expect("recognize $fib");
    assert_eq!(compiled.width, w);

    let mut pool = Pool::default();
    let inputs = [
        BigUint::from(0u32),
        BigUint::from(0u32),
        BigUint::from(1u32),
    ];
    assert_eq!(
        try_eval_compiled_pid(&compiled, &inputs, &BigUint::from(0u32), &mut pool),
        Some(inputs.to_vec())
    );
    let out30 =
        try_eval_compiled_pid(&compiled, &inputs, &BigUint::from(30u32), &mut pool).unwrap();
    assert_eq!(out30[0], BigUint::from(832_040u64));
    assert!(
        try_eval_compiled_pid(&compiled, &inputs[..2], &BigUint::from(1u32), &mut pool).is_none()
    );

    let mut session = BlindSession::new();
    let lim = Limits {
        context: 0,
        steps: 100_000,
        nodes: 2_000_000,
    };
    let t1 = build_multi_tick(&fib_p, &[0, 0, 1], 20, Some(&proj(3, 0)));
    let t2 = build_multi_tick(&fib_p, &[0, 0, 1], 30, Some(&proj(3, 0)));
    let o1 = session.normalize_tree(&t1, lim).unwrap();
    let o2 = session.normalize_tree(&t2, lim).unwrap();
    assert!(o1.accelerated && o2.accelerated);
    assert_eq!(decode_church(&o1.nodes), Some(BigUint::from(6_765u64)));
    assert_eq!(decode_church(&o2.nodes), Some(BigUint::from(832_040u64)));
    assert_eq!(session.cached_pids(), 1);
}
