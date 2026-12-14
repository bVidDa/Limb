use limb_codec::lambda::{blc_bit_len, parse_lam};
use limb_codec::lid;
use limb_prove::counter_ir::{
    extract_counter_ir_lid, extract_counter_ir_nodes, format_head_symbol, trace_head_events,
    CounterIr, ExtractOpts, ModelKind, TraceMode, TraceProfile,
};

fn simulate_machine(ir: &CounterIr, visits: usize) -> Vec<[i128; 3]> {
    assert!(ir.found);
    assert_eq!(ir.transitions.len(), ir.phases);
    let dim = ir.registers.len();
    assert_eq!(ir.initial_state.len(), dim);
    let mut state = ir.initial_state.clone();
    let mut phase = 0usize;
    let mut out = Vec::with_capacity(visits);
    for _ in 0..visits {
        out.push([state[0], state[1], state[2]]);
        let tr = &ir.transitions[phase];
        assert_eq!(tr.from_phase, phase);
        assert_eq!(tr.matrix_a.len(), dim);
        assert_eq!(tr.offset_b.len(), dim);
        let mut next = vec![0i128; dim];
        for i in 0..dim {
            let mut acc = tr.offset_b[i];
            for j in 0..dim {
                acc += tr.matrix_a[i][j] * state[j];
            }
            next[i] = acc;
        }
        state = next;
        phase = tr.to_phase;
    }
    out
}

fn verify_machine_matches_trace(tree: &[limb_codec::Node], ir: &CounterIr) {
    let (events, _) = trace_head_events(tree, ir.total_events, ir.trace_mode);
    let total_visits = ir.fit_visits + ir.verified_visits;
    let sim = simulate_machine(ir, total_visits);
    assert_eq!(sim[0][0], i128::from(ir.start_step));
    let mut holdout_checked = 0usize;
    for &[step, lams, stack] in &sim {
        let idx = usize::try_from(step).expect("non-negative step");
        assert!(
            idx < events.len(),
            "predicted step {idx} out of trace bounds"
        );
        let ev = events[idx];
        assert_eq!(i128::from(ev.step_idx), step);
        assert_eq!(i128::from(ev.exposed_lams), lams);
        assert_eq!(i128::from(ev.stack_depth), stack);
        let mut rendered = String::new();
        for w in 0..ir.marker_width {
            format_head_symbol(events[idx + w].head_symbol, &mut rendered);
        }
        assert_eq!(rendered, ir.marker);
        if idx + ir.marker_width > ir.train_events {
            holdout_checked += 1;
        }
    }
    assert_eq!(holdout_checked, ir.verified_visits);
}

#[test]
fn cubic_open_lids_219085353_and_400025097() {
    let opts = ExtractOpts::default();
    for lid_val in [219_085_353u64, 400_025_097u64] {
        let ir = extract_counter_ir_lid(lid_val, &opts).expect("valid LID");
        assert!(ir.found, "LID {lid_val} must detect a cubic law");
        assert_eq!(ir.schema, "limb-counter-ir-1");
        assert_eq!(ir.proof_status, "empirical_fit");
        assert_eq!(ir.model_kind, Some(ModelKind::Cubic));
        assert_eq!(ir.degree, 3);
        assert_eq!(ir.differences.d3_step, Some(16));
        assert_eq!(ir.differences.d2_lams, Some(8));
        assert!(
            ir.verified_visits >= 4,
            "verified_visits={}",
            ir.verified_visits
        );
        assert_eq!(ir.mismatches, 0);

        let json = ir.to_json();
        assert!(json.contains("\"schema\":\"limb-counter-ir-1\""));
        assert!(json.contains("\"proof_status\":\"empirical_fit\""));
        assert!(!json.contains("lean_proved"));
        assert!(!json.contains("formal_proof"));

        let mut tree = Vec::new();
        lid::decode(lid_val, 0, &mut tree).expect("decode");
        verify_machine_matches_trace(&tree, &ir);
    }
}

#[test]
fn quadratic_and_linear_open_terms() {
    let opts = ExtractOpts::default();
    let quad_lid = 272_148_777u64;
    let q = extract_counter_ir_lid(quad_lid, &opts).expect("valid LID");
    assert!(q.found);
    assert_eq!(q.model_kind, Some(ModelKind::Quadratic));
    assert_eq!(q.degree, 2);
    assert!(q.verified_visits >= 4);
    assert_eq!(q.mismatches, 0);
    let mut q_tree = Vec::new();
    lid::decode(quad_lid, 0, &mut q_tree).expect("decode");
    verify_machine_matches_trace(&q_tree, &q);

    let omega = parse_lam("(\\x. x x) (\\x. x x)").expect("parse omega");
    let lin = extract_counter_ir_nodes(
        &omega,
        &ExtractOpts {
            max_events: 4096,
            mode: TraceMode::Strong,
            source: "lam:omega".to_owned(),
        },
    );
    assert!(lin.found);
    assert_eq!(lin.model_kind, Some(ModelKind::Linear));
    assert_eq!(lin.degree, 1);
    assert_eq!(lin.profile, TraceProfile::NoLambda);
    assert_eq!(lin.differences.d1_step, Some(1));
    assert!(lin.verified_visits >= 4);
    assert_eq!(lin.mismatches, 0);
    verify_machine_matches_trace(&omega, &lin);
}

#[test]
fn normalizing_term_reports_no_law_found() {
    let tree = parse_lam("(\\f. \\x. f (f x)) (\\y. y) (\\z. z)").expect("parse nf");
    let ir = extract_counter_ir_nodes(
        &tree,
        &ExtractOpts {
            max_events: 4096,
            mode: TraceMode::Strong,
            source: "lam:nf".to_owned(),
        },
    );
    assert!(!ir.found);
    assert_eq!(ir.profile, TraceProfile::Normal);
    assert_eq!(ir.proof_status, "no_law_found");
    let json = ir.to_json();
    assert!(json.contains("\"schema\":\"limb-counter-ir-1\""));
    assert!(json.contains("\"proof_status\":\"no_law_found\""));
}

#[test]
fn wide_lam_term_over_43_bits() {
    let src = "(\\f. (\\x. f (x x)) (\\x. f (x x))) (\\r. \\a. \\b. \\c. r (\\z. a z) b c)";
    let tree = parse_lam(src).expect("parse wide lam");
    assert!(blc_bit_len(&tree) > 43, "bitlen={}", blc_bit_len(&tree));
    let ir = extract_counter_ir_nodes(
        &tree,
        &ExtractOpts {
            max_events: 8192,
            mode: TraceMode::Strong,
            source: "lam:wide43".to_owned(),
        },
    );
    assert!(ir.found);
    assert_eq!(ir.proof_status, "empirical_fit");
    assert!(ir.verified_visits >= 4);
    assert_eq!(ir.mismatches, 0);
    verify_machine_matches_trace(&tree, &ir);
}

#[test]
fn coupled_affine_open_lids_match_machine() {
    let opts = ExtractOpts::default();
    for lid_val in [70_571_529u64, 263_814_441u64] {
        let ir = extract_counter_ir_lid(lid_val, &opts).expect("valid LID");
        assert!(ir.found, "LID {lid_val} should extract a law");
        assert_eq!(ir.model_kind, Some(ModelKind::CoupledAffine));
        assert!(ir.verified_visits >= 4);
        assert_eq!(ir.mismatches, 0);
        let mut tree = Vec::new();
        lid::decode(lid_val, 0, &mut tree).expect("decode");
        verify_machine_matches_trace(&tree, &ir);
    }
}
