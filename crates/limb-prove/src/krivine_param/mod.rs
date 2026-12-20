//! General Parametric Stack-Polymorphic Inductive Krivine Return (`BKP`) prover.
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, deterministic, zero per-LID hardcoding.
//! Every emitted [`KrivineParamCert`] passes an independent Rust verification mirroring
//! `lean/Theory/KrivineParam.lean` before being returned, and formats into the exact `BKP` wire
//! line accepted by `Limb.Theory.KrivineParam.verifyBlcKrivineParamLine`.

mod cert;
mod eval;
mod synth;
mod unify;

pub use cert::{KrivineParamCert, LoopMode};

use crate::schemes::{nodes_to_scheme_term, SchemeTerm};
use cert::{
    encode_open_blc, exec_ops, inst_stk, ok_stk, p_equiv, stk_exact_equiv, stk_prefix_equiv,
    term_closed, term_size, LemmaCert, POp, PStkItem, PTerm, SymState,
};
use eval::run_concrete_trace;
use limb_codec::{blc, lid, Node};
use std::collections::{HashSet, VecDeque};

/// Default Böhm-tree BFS node limit for `KrivineParam` search.
const DEFAULT_BFS_NODES: usize = 1;

/// Independently verify a [`KrivineParamCert`] against a decoded `Node` tape.
pub fn check_param_cert(cert: &KrivineParamCert, nodes: &[Node]) -> bool {
    nodes_to_scheme_term(nodes).is_some_and(|root| verify_param_cert(cert, &root).is_ok())
}

/// Search for a verified `BKP` divergence proof on a decoded `Node` tape.
///
/// Runs the general parametric synthesizer (wrapper discovery, checkpoint anti-unification,
/// concrete stack-watermark oracle, and CEGLG inductive lemma synthesis) and gates any
/// candidate through [`verify_param_cert`] before returning `Some`.
pub fn find_krivine_param_nodes(nodes: &[Node]) -> Option<KrivineParamCert> {
    let root = nodes_to_scheme_term(nodes)?;
    let cert = solve_bkr_param(&root, DEFAULT_BFS_NODES)?;
    verify_param_cert(&cert, &root).ok()?;
    Some(cert)
}

/// Search for a verified `BKP` divergence proof on a BLC bitstring.
pub fn find_krivine_param_blc(bits: &str) -> Option<KrivineParamCert> {
    find_krivine_param_nodes(&blc::parse_blc(bits)?)
}

/// Search for a verified `BKP` divergence proof on a `nuevo-lambda` LID.
pub fn find_krivine_param_lid(id: u64) -> Option<KrivineParamCert> {
    let mut nodes = Vec::new();
    lid::decode(id, 0, &mut nodes)?;
    find_krivine_param_nodes(&nodes)
}

/// Top-level `BKR-Param` solver with Böhm-tree BFS (`EnterLam` + `PickRig`).
fn solve_bkr_param(root: &SchemeTerm, max_bfs_nodes: usize) -> Option<KrivineParamCert> {
    let mut total_budget = 60_000usize;
    let mut queue: VecDeque<(SchemeTerm, Vec<POp>)> = VecDeque::new();
    let mut visited: HashSet<SchemeTerm> = HashSet::new();
    queue.push_back((root.clone(), Vec::new()));
    visited.insert(root.clone());

    let mut explored = 0usize;
    while let Some((entry, pre_ops)) = queue.pop_front() {
        if explored >= max_bfs_nodes || total_budget == 0 {
            break;
        }
        explored += 1;

        if let Some(cert) = synth::synthesize_from_entry(root, &entry, &pre_ops, &mut total_budget)
        {
            return Some(cert);
        }

        let (_, rig_hit) = run_concrete_trace(&entry, 250, 3000);
        if let Some((_, stk, ops_to_rig)) = rig_hit {
            for (idx, arg) in stk.into_iter().enumerate() {
                if term_size(&arg) <= 1500 && visited.insert(arg.clone()) {
                    let mut next_pre = pre_ops.clone();
                    next_pre.extend_from_slice(&ops_to_rig);
                    next_pre.push(POp::PickRig(idx));
                    queue.push_back((arg, next_pre));
                }
            }
        }
    }
    None
}

// ============================================================================
// Independent Rust Verifier (Exact Mirror of `KrivineParam.checkParamCert`)
// ============================================================================

pub(crate) fn verify_param_cert(cert: &KrivineParamCert, init: &SchemeTerm) -> Result<(), String> {
    let nw = cert.wrappers.len();
    for (i, w) in cert.wrappers.iter().enumerate() {
        if !term_closed(w, 1) {
            return Err(format!("wrapper {i} not closed(1)"));
        }
    }
    let mut proved: Vec<LemmaCert> = Vec::new();
    for (lid, lem) in cert.lemmas.iter().enumerate() {
        if !lem.lhs_head.ok(nw)
            || !ok_stk(&lem.lhs_stk, nw)
            || !lem.rhs_head.ok(nw)
            || !ok_stk(&lem.rhs_stk, nw)
        {
            return Err(format!("lemma {lid}: not ok"));
        }
        let max_v = [lem.lhs_head.max_tvar(), lem.rhs_head.max_tvar()]
            .into_iter()
            .flatten()
            .max()
            .unwrap_or(0);
        let id_env: Vec<PTerm> = (0..=max_v.max(8)).map(PTerm::TVar).collect();

        for (label, c, d, ih, ops) in [
            ("base", 0u32, 0u32, None, &lem.base_ops),
            ("step", 1u32, 1u32, Some(lem), &lem.step_ops),
        ] {
            let st = SymState {
                head: lem.lhs_head.inst(c, d, &id_env, 0),
                stk: inst_stk(&lem.lhs_stk, c, d, &id_env),
                strict: false,
            };
            let end = exec_ops(&cert.wrappers, &proved, ih, false, st, ops)
                .map_err(|e| format!("lemma {lid} {label}: {e}"))?;
            let exp_h = lem.rhs_head.inst(c, d, &id_env, 0);
            let exp_s = inst_stk(&lem.rhs_stk, c, d, &id_env);
            if !p_equiv(&cert.wrappers, 60, &end.head, &exp_h)
                || !stk_exact_equiv(&cert.wrappers, &end.stk, &exp_s)
                || (lem.strict && !end.strict)
            {
                return Err(format!("lemma {lid} {label}: match/strict failed"));
            }
        }
        proved.push(lem.clone());
    }

    if !cert.inv_head.ok(nw)
        || !ok_stk(&cert.inv_stk, nw)
        || !cert.init_xs.iter().all(|x| x.ok(nw))
        || !cert.next_xs.iter().all(|x| x.ok(nw))
    {
        return Err("inv/xs not ok".to_string());
    }

    let pre_end = exec_ops(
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
    )
    .map_err(|e| format!("prefix: {e}"))?;
    let init_h = cert.inv_head.inst(0, cert.n0, &cert.init_xs, 0);
    let init_s = inst_stk(&cert.inv_stk, 0, cert.n0, &cert.init_xs);
    check_mode_match(
        &cert.wrappers,
        cert.mode,
        &pre_end,
        &init_h,
        &init_s,
        "prefix",
    )?;

    let loop_end = exec_ops(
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
    )
    .map_err(|e| format!("loop: {e}"))?;
    if !loop_end.strict {
        return Err("loop: not strict".to_string());
    }
    let next_h = cert
        .inv_head
        .inst(cert.step_c, cert.step_d, &cert.next_xs, 0);
    let next_s = inst_stk(&cert.inv_stk, cert.step_c, cert.step_d, &cert.next_xs);
    check_mode_match(
        &cert.wrappers,
        cert.mode,
        &loop_end,
        &next_h,
        &next_s,
        "loop",
    )
}

fn check_mode_match(
    ws: &[SchemeTerm],
    mode: LoopMode,
    end: &SymState,
    exp_h: &PTerm,
    exp_s: &[PStkItem],
    ctx: &str,
) -> Result<(), String> {
    if !p_equiv(ws, 60, &end.head, exp_h) {
        return Err(format!("{ctx}: head mismatch"));
    }
    let ok = match mode {
        LoopMode::KMode => stk_exact_equiv(ws, &end.stk, exp_s),
        LoopMode::WMode => stk_prefix_equiv(ws, 80, &end.stk, exp_s).is_some(),
    };
    if ok {
        Ok(())
    } else {
        Err(format!("{ctx}: stack mismatch"))
    }
}

// ============================================================================
// Wire Formatter (`BKP <bits> <payload...>`, Bit-for-Bit with `parseParamCert`)
// ============================================================================

fn push_pterm(p: &PTerm, out: &mut Vec<String>) {
    match p {
        PTerm::BVar(i) => {
            out.push("b".to_string());
            out.push(i.to_string());
        }
        PTerm::TVar(i) => {
            out.push("t".to_string());
            out.push(i.to_string());
        }
        PTerm::Const(t) => {
            if term_closed(t, 0) {
                out.push("c".to_string());
                out.push(encode_open_blc(t));
            } else {
                push_pterm(&PTerm::from_term(t), out);
            }
        }
        PTerm::Lam(b) => {
            out.push("l".to_string());
            push_pterm(b, out);
        }
        PTerm::App(f, a) => {
            out.push("a".to_string());
            push_pterm(f, out);
            push_pterm(a, out);
        }
        PTerm::Wrap { wid, a, b, base } => {
            out.push("w".to_string());
            out.push(wid.to_string());
            out.push(a.to_string());
            out.push(b.to_string());
            push_pterm(base, out);
        }
    }
}

fn push_pterm_vec(xs: &[PTerm], out: &mut Vec<String>) {
    out.push(xs.len().to_string());
    for x in xs {
        push_pterm(x, out);
    }
}

fn push_stk_vec(stk: &[PStkItem], out: &mut Vec<String>) {
    out.push(stk.len().to_string());
    for it in stk {
        match it {
            PStkItem::Single(t) => {
                out.push("s".to_string());
                push_pterm(t, out);
            }
            PStkItem::Rep { a, b, blk } => {
                out.push("r".to_string());
                out.push(a.to_string());
                out.push(b.to_string());
                push_pterm_vec(blk, out);
            }
        }
    }
}

fn push_ops_vec(ops: &[POp], out: &mut Vec<String>) {
    out.push(ops.len().to_string());
    for op in ops {
        match op {
            POp::Beta => out.push("B".to_string()),
            POp::UnfoldWrap => out.push("UW".to_string()),
            POp::UnfoldRep => out.push("UR".to_string()),
            POp::ApplyIH { env } => {
                out.push("IH".to_string());
                push_pterm_vec(env, out);
            }
            POp::ApplyLemma { lid, c, d, env } => {
                out.push("AL".to_string());
                out.push(lid.to_string());
                out.push(c.to_string());
                out.push(d.to_string());
                push_pterm_vec(env, out);
            }
            POp::EnterLam => out.push("EL".to_string()),
            POp::PickRig(idx) => {
                out.push("PR".to_string());
                out.push(idx.to_string());
            }
        }
    }
}

impl KrivineParamCert {
    /// Format into the canonical `BKP` wire line accepted by
    /// `Limb.Theory.KrivineParam.verifyBlcKrivineParamLine`.
    pub fn format_blc(&self, bits: &str) -> String {
        let mut out = Vec::with_capacity(64);
        out.push("BKP".to_string());
        out.push(bits.to_string());
        out.push(self.wrappers.len().to_string());
        for w in &self.wrappers {
            out.push(encode_open_blc(w));
        }
        out.push(self.lemmas.len().to_string());
        for lem in &self.lemmas {
            push_pterm(&lem.lhs_head, &mut out);
            push_stk_vec(&lem.lhs_stk, &mut out);
            push_pterm(&lem.rhs_head, &mut out);
            push_stk_vec(&lem.rhs_stk, &mut out);
            out.push(if lem.strict { "1" } else { "0" }.to_string());
            push_ops_vec(&lem.base_ops, &mut out);
            push_ops_vec(&lem.step_ops, &mut out);
        }
        out.push(match self.mode {
            LoopMode::KMode => "K".to_string(),
            LoopMode::WMode => "W".to_string(),
        });
        push_ops_vec(&self.pre_ops, &mut out);
        out.push(self.n0.to_string());
        push_pterm_vec(&self.init_xs, &mut out);
        push_pterm(&self.inv_head, &mut out);
        push_stk_vec(&self.inv_stk, &mut out);
        push_ops_vec(&self.loop_ops, &mut out);
        out.push(self.step_c.to_string());
        out.push(self.step_d.to_string());
        push_pterm_vec(&self.next_xs, &mut out);
        out.join(" ")
    }
}
