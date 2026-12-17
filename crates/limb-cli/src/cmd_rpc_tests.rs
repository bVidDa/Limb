use super::*;

#[test]
fn symbolic_size_has_a_bound_instead_of_a_zero() {
    let rank = limb_ait::SizeRank::from_hyper(3, 17, 0);
    let mut j = JsonBuf::new();
    j.obj(|o| write_size(o, "bb_bits", &rank));
    let result = j.into_string();
    assert!(result.contains(r#""bb_bits":null"#));
    assert!(result.contains(r#""bb_bits_bound":">2^^^17""#));
}

#[test]
fn rpc_session_all_methods_and_soundness() {
    let mut s = RpcSession::new();

    let r_ping = json::parse(&s.handle_line(r#"{"id":1,"method":"ping"}"#)).unwrap();
    assert_eq!(r_ping.get("ok").unwrap().as_bool(), Some(true));
    assert_eq!(
        r_ping.get("result").unwrap().get("pong").unwrap().as_bool(),
        Some(true)
    );

    let r_ver = json::parse(&s.handle_line(r#"{"id":"v","method":"version"}"#)).unwrap();
    assert_eq!(r_ver.get("protocol").unwrap().as_str(), Some(PROTOCOL_ID));

    let r_eval = json::parse(&s.handle_line(
        r#"{"id":2,"method":"eval","params":{"lam":"pow (succ (succ zero)) zero","prelude":true,"decode":"church"}}"#,
    ))
    .unwrap();
    let res = r_eval.get("result").unwrap();
    assert_eq!(res.get("status").unwrap().as_str(), Some("normal"));
    assert_eq!(res.get("decoded").unwrap().as_str(), Some("1"));

    // Omega (LID 441): must return divergent WITH a Lean-verifiable cert, never bare Cycle.
    let r_prove =
        json::parse(&s.handle_line(r#"{"id":3,"method":"prove","params":{"lid":"441"}}"#)).unwrap();
    let pres = r_prove.get("result").unwrap();
    assert_eq!(pres.get("status").unwrap().as_str(), Some("divergent"));
    assert!(pres
        .get("cert")
        .unwrap()
        .as_str()
        .is_some_and(|c| !c.is_empty()));

    let r_golf = json::parse(
        &s.handle_line(r#"{"id":4,"method":"golf","params":{"lam":"(\\x. x) (\\y. y)"}}"#),
    )
    .unwrap();
    assert_eq!(
        r_golf
            .get("result")
            .unwrap()
            .get("best_blc")
            .unwrap()
            .as_str(),
        Some("0010")
    );

    let r_codec =
        json::parse(&s.handle_line(r#"{"id":5,"method":"codec","params":{"bin_nat":"42"}}"#))
            .unwrap();
    assert_eq!(
        r_codec
            .get("result")
            .unwrap()
            .get("bin_nat")
            .unwrap()
            .as_str(),
        Some("42")
    );

    let r_ait =
        json::parse(&s.handle_line(
            r#"{"id":6,"method":"ait","params":{"op":"bb","min_bits":4,"max_bits":10}}"#,
        ))
        .unwrap();
    assert_eq!(r_ait.get("ok").unwrap().as_bool(), Some(true));
}

#[test]
fn rpc_golf_accepts_rank_alias_and_dag_to_nodes_roundtrips() {
    let mut s = RpcSession::new();
    let r_lid = json::parse(&s.handle_line(
        r#"{"id":1,"method":"golf","params":{"lam":"(\\x. x) (\\y. y)","metric":"lid"}}"#,
    ))
    .unwrap();
    let r_rank = json::parse(&s.handle_line(
        r#"{"id":2,"method":"golf","params":{"lam":"(\\x. x) (\\y. y)","metric":"rank"}}"#,
    ))
    .unwrap();
    assert_eq!(r_rank.get("ok").unwrap().as_bool(), Some(true));
    let res_lid = r_lid.get("result").unwrap();
    let res_rank = r_rank.get("result").unwrap();
    assert_eq!(res_rank.get("metric").unwrap().as_str(), Some("lid"));
    assert_eq!(
        res_rank.get("best_lid").unwrap().as_str(),
        res_lid.get("best_lid").unwrap().as_str()
    );
    assert_eq!(
        res_rank.get("best_blc").unwrap().as_str(),
        res_lid.get("best_blc").unwrap().as_str()
    );

    // Roundtrip parity: normalize_dag_tree -> limb_codec::dag_to_nodes == normalize_tree.
    let mut engine = Engine::default();
    let closed =
        lambda::parse_lam_with_prelude("mul (succ (succ zero)) (succ (succ (succ zero)))").unwrap();
    let form = engine.normalize_dag_tree(&closed, 0, 50_000).unwrap();
    let unfolded = limb_codec::dag_to_nodes(&form.terms, 0, 10_000).unwrap();
    let mut nf_tree = Vec::new();
    let (status, steps) = engine
        .normalize_tree(
            &closed,
            Limits {
                context: 0,
                steps: 4_096,
                nodes: 10_000,
            },
            &mut nf_tree,
        )
        .unwrap();
    assert_eq!((status, steps), (Status::Normal, form.steps));
    assert_eq!(unfolded, nf_tree);
    assert_eq!(lambda::ast_nodes(&unfolded), lambda::ast_nodes(&nf_tree));

    // Open term (context = 2) roundtrip via normalize_dag_tree + dag_to_nodes.
    let open = vec![
        Node::app(0, 2),
        Node::var(1, 2),
        Node::app(1, 4),
        Node::var(0, 0),
        Node::var(0, 2),
    ];
    let open_form = engine.normalize_dag_tree(&open, 2, 10_000).unwrap();
    let open_unfolded = limb_codec::dag_to_nodes(&open_form.terms, 2, 1_000).unwrap();
    let mut open_nf = Vec::new();
    let (ostatus, osteps) = engine
        .normalize_tree(
            &open,
            Limits {
                context: 2,
                steps: 1_024,
                nodes: 1_000,
            },
            &mut open_nf,
        )
        .unwrap();
    assert_eq!((ostatus, osteps), (Status::Normal, open_form.steps));
    assert_eq!(open_unfolded, open_nf);
}

#[test]
fn rpc_rc1_harmonized_version_errors_and_null_aliases() {
    let mut s = RpcSession::new();
    let rv = json::parse(&s.handle_line(r#"{"id":1,"method":"version"}"#)).unwrap();
    let vres = rv.get("result").unwrap();
    assert_eq!(vres.get("project").unwrap().as_str(), Some("Limb-TILC"));
    assert_eq!(vres.get("repository").unwrap().as_str(), Some("Limb"));
    assert_eq!(
        vres.get("crate_version").unwrap().as_str(),
        Some(env!("CARGO_PKG_VERSION"))
    );
    assert_eq!(
        vres.get("formats").unwrap(),
        &JsonValue::Arr(vec![JsonValue::Str(FORMAT_ID.to_owned())])
    );

    let r_unk = json::parse(&s.handle_line(r#"{"id":2,"method":"bogus"}"#)).unwrap();
    assert_eq!(
        r_unk.get("error").unwrap().get("code").unwrap().as_str(),
        Some("method_not_found")
    );

    // Unified null-alias rule: primary null falls back to short alias; both null/absent use default.
    let r_alias = json::parse(&s.handle_line(
        r#"{"id":3,"method":"eval","params":{"lam":"pow (succ (succ zero)) zero","prelude":true,"max_steps":null,"steps":1}}"#,
    ))
    .unwrap();
    assert_eq!(
        r_alias
            .get("result")
            .unwrap()
            .get("status")
            .unwrap()
            .as_str(),
        Some("steps")
    );
    let r_def = json::parse(&s.handle_line(
        r#"{"id":4,"method":"eval","params":{"lam":"pow (succ (succ zero)) zero","prelude":true,"max_steps":null}}"#,
    ))
    .unwrap();
    assert_eq!(
        r_def.get("result").unwrap().get("status").unwrap().as_str(),
        Some("normal")
    );
    let r_max = json::parse(&s.handle_line(
        r#"{"id":5,"method":"eval","params":{"lam":"pow (succ (succ zero)) zero","prelude":true,"max_steps":1,"steps":4096}}"#,
    ))
    .unwrap();
    assert_eq!(
        r_max.get("result").unwrap().get("status").unwrap().as_str(),
        Some("steps")
    );
}

#[test]
fn ait_census_json_u128_beta_steps_and_certs_file_omits_blob() {
    let cfg = CensusConfig {
        emit_certs: true,
        ..Default::default()
    };
    let mut report = census_range(4, 18, cfg);
    assert!(report.total_certs() > 0);

    // When writing certs to a file (`--certs <path> --json`), omit huge `certs_text` blob.
    let mut j_file = JsonBuf::new();
    write_ait_census_json(4, 18, &report, false, Some("blc18.certs"), &mut j_file);
    let parsed_file = json::parse(&j_file.into_string()).unwrap();
    assert!(parsed_file.get("certs_text").is_none());
    assert_eq!(
        parsed_file.get("certs_file").unwrap().as_str(),
        Some("blc18.certs")
    );
    assert_eq!(
        parsed_file.get("certs_count").unwrap().as_usize().unwrap(),
        report.total_certs()
    );

    // Without `--certs` file (e.g. RPC), keep `certs_text`.
    let mut j_rpc = JsonBuf::new();
    write_ait_census_json(4, 18, &report, true, None, &mut j_rpc);
    let parsed_rpc = json::parse(&j_rpc.into_string()).unwrap();
    assert!(parsed_rpc
        .get("certs_text")
        .unwrap()
        .as_str()
        .is_some_and(|s| s.contains("B ")));
    assert!(parsed_rpc.get("certs_file").is_none());

    // `total_beta_steps()` sums in `u128` without wrapping `u64`.
    report.rows[0].beta_steps = u64::MAX;
    report.rows[1].beta_steps = u64::MAX;
    let expected: u128 = report.rows.iter().map(|r| u128::from(r.beta_steps)).sum();
    assert!(expected > u128::from(u64::MAX));
    assert_eq!(report.total_beta_steps(), expected);
    let mut j_big = JsonBuf::new();
    write_ait_census_json(4, 18, &report, false, None, &mut j_big);
    let parsed_big = json::parse(&j_big.into_string()).unwrap();
    assert_eq!(
        parsed_big
            .get("total_beta_steps")
            .unwrap()
            .as_biguint()
            .unwrap()
            .to_string(),
        expected.to_string()
    );
}
