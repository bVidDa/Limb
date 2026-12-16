//! Persistent NDJSON RPC server (`limb rpc`, protocol `limb-rpc-1`) and shared JSON formatters
//! reused by one-shot `--json` flags across `eval`, `codec`, `golf`, `prove`, and `ait`.
//!
//! Zero external dependencies. Every `BigUint`, `u128` Q0.128 value, and `Rank` is serialized as an
//! exact base-10 JSON string (IEEE-754 safe), while both JSON numbers and base-10 strings are
//! accepted on input.

use crate::json::{self, JsonBuf, JsonValue};
use limb_ait::{
    bb_range, census_range, certify_omega, solomonoff_distribution, BbEntry, CensusConfig,
    CensusReport, OmegaCert, SolomonoffReport, MAX_BLC_BITS,
};
use limb_codec::boxchar::{self, Charset, DiagramStyle};
use limb_codec::{blc, edges, lambda, lid, prelude, Limits, Node, Status, FORMAT_ID};
use limb_eval::grammar::Budget;
use limb_eval::Engine;
use limb_index::golf::{golf_tree, GolfConfig, GolfResult, Metric};
use limb_prove::cert::unitary_path;
use limb_prove::fast::{Plan, Scratch};
use limb_prove::routes::{RouteArena, RouteMode, RouteOutcome};
use limb_prove::tables;
use limb_prove::tree::{prove_tree, TableCatalog, TreeCert, TreeProof, TreeProveOpts};
use num_bigint::BigUint;
use std::io::{self, BufRead, Write};

/// Wire protocol identifier emitted in every `limb rpc` response envelope.
pub const PROTOCOL_ID: &str = "limb-rpc-1";
const SDK_VERSION: &str = env!("CARGO_PKG_VERSION");
const NORMAL_CERT_MAX_STEPS: u64 = 4_096;
const NORMAL_CERT_MAX_NODES: usize = 16_384;
const ARENA_RESET_CALLS: u64 = 2_048;

pub fn status_str(status: Status) -> &'static str {
    match status {
        Status::Normal => "normal",
        Status::Steps => "steps",
        Status::Nodes => "nodes",
        Status::Cycle => "cycle",
    }
}

/// Persistent warm session amortizing `Engine`, `Scratch`, `RouteArena`, and `Plan` setup across
/// NDJSON requests for sub-0.1ms calls.
pub struct RpcSession {
    engine: Engine,
    scratch: Scratch,
    curated_arena: RouteArena,
    curated_plan: Plan<'static>,
    tree_buf: Vec<Node>,
    arena_calls: u64,
}

impl Default for RpcSession {
    fn default() -> Self {
        Self::new()
    }
}

impl RpcSession {
    pub fn new() -> Self {
        Self {
            engine: Engine::default(),
            scratch: Scratch::default(),
            curated_arena: RouteArena::default(),
            curated_plan: Plan::catalog_default(3, 32),
            tree_buf: Vec::with_capacity(256),
            arena_calls: 0,
        }
    }

    /// Process one NDJSON request line and return the compact single-line JSON response.
    pub fn handle_line(&mut self, line: &str) -> String {
        let req = match json::parse(line) {
            Ok(v) => v,
            Err(msg) => return error_envelope(None, "parse_error", &msg),
        };
        let id = req.get("id");
        let Some(method) = req.get("method").and_then(JsonValue::as_str) else {
            return error_envelope(id, "invalid_request", "missing string field 'method'");
        };
        let empty = JsonValue::Obj(Vec::new());
        let params = match req.get("params") {
            Some(p @ JsonValue::Obj(_)) => p,
            Some(JsonValue::Null) | None => &empty,
            Some(_) => return error_envelope(id, "invalid_params", "'params' must be an object"),
        };

        let mut payload = JsonBuf::new();
        let res = match method {
            "ping" => {
                payload.obj(|j| j.field_bool("pong", true));
                Ok(())
            }
            "version" => {
                payload.obj(|j| {
                    j.field_str("sdk_version", SDK_VERSION);
                    j.field_str("crate_version", env!("CARGO_PKG_VERSION"));
                    j.field_str("protocol", PROTOCOL_ID);
                    j.field_str("format", FORMAT_ID);
                    j.field_usize("max_blc_bits", MAX_BLC_BITS);
                });
                Ok(())
            }
            "eval" => self.rpc_eval(params, &mut payload),
            "prove" => self.rpc_prove(params, &mut payload),
            "golf" => self.rpc_golf(params, &mut payload),
            "codec" => self.rpc_codec(params, &mut payload),
            "ait" => self.rpc_ait(params, &mut payload),
            other => {
                return error_envelope(id, "unknown_method", &format!("unknown method '{other}'"));
            }
        };

        match res {
            Ok(()) => ok_envelope(id, &payload.into_string()),
            Err((code, msg)) => error_envelope(id, code, &msg),
        }
    }

    fn decode_input_tree(
        &self,
        params: &JsonValue,
        context: u64,
    ) -> Result<Vec<Node>, (&'static str, String)> {
        let prelude = opt_bool(params, "prelude", false)?;
        let has_lam = params.get("lam").is_some();
        let has_blc = params.get("blc").is_some();
        let has_lid = params.get("lid").is_some();
        let count = usize::from(has_lam) + usize::from(has_blc) + usize::from(has_lid);
        if count != 1 {
            return Err((
                "invalid_params",
                "specify exactly one of 'lam', 'blc', or 'lid'".to_owned(),
            ));
        }
        if let Some(v) = params.get("lam") {
            let src = v
                .as_str()
                .ok_or(("invalid_params", "'lam' must be a string".to_owned()))?;
            let res = if prelude {
                lambda::parse_lam_with_prelude(src)
            } else {
                lambda::parse_lam(src)
            };
            return res.map_err(|e| ("invalid_params", format!("lambda parse error: {e}")));
        }
        if let Some(v) = params.get("blc") {
            let bits = v
                .as_str()
                .ok_or(("invalid_params", "'blc' must be a string".to_owned()))?;
            return blc::parse_blc(bits)
                .ok_or(("invalid_params", "invalid BLC bitstring".to_owned()));
        }
        let rank = params
            .get("lid")
            .unwrap()
            .as_rank()
            .map_err(|e| ("invalid_params", e))?;
        let mut tree = Vec::new();
        rank.decode(context, &mut tree)
            .ok_or(("invalid_params", "LID decode overflow".to_owned()))?;
        Ok(tree)
    }

    fn rpc_eval(
        &mut self,
        params: &JsonValue,
        out: &mut JsonBuf,
    ) -> Result<(), (&'static str, String)> {
        let context = opt_u64(params, "context", 0)?;
        let steps = opt_u64(params, "steps", 4_096)?;
        let nodes = opt_u64(params, "nodes", 100_000)?;
        let work = opt_usize(params, "work", 320_000)?;
        let mode = opt_str(params, "mode", "auto")?;
        let decode_hint = params.get("decode").and_then(JsonValue::as_str);
        let tree = self.decode_input_tree(params, context)?;
        let limits = Limits {
            context,
            steps,
            nodes,
        };
        write_eval_tree_json(
            &mut self.engine,
            &tree,
            mode,
            limits,
            work,
            decode_hint,
            &mut self.tree_buf,
            out,
        )
        .map_err(|e| ("invalid_params", e))
    }

    fn rpc_prove(
        &mut self,
        params: &JsonValue,
        out: &mut JsonBuf,
    ) -> Result<(), (&'static str, String)> {
        let tree = self.decode_input_tree(params, 0)?;
        let opts = TreeProveOpts {
            max_steps: opt_u64(params, "steps", 4_096)?,
            max_nodes: opt_u64(params, "nodes", 100_000)?,
            dev_rounds: opt_usize(params, "dev_rounds", 3)?,
            grammar_work: opt_usize(params, "work", 320_000)?,
            deep: opt_bool(params, "deep", false)?,
            ..TreeProveOpts::default()
        };
        let input_blc = blc::format_blc(&tree).unwrap_or_default();
        let proof = self.prove_tree_warm(&tree, &opts);
        write_tree_proof_json(&input_blc, &proof, out);
        Ok(())
    }

    /// Warm fast-path prover reusing `RpcSession` state before falling back to full `prove_tree`.
    ///
    /// CRITICAL SOUNDNESS RULE: NEVER map `Status::Cycle` to `TreeProof::Divergent` without an
    /// independently Lean-verifiable `TreeCert`!
    fn prove_tree_warm(&mut self, tree: &[Node], opts: &TreeProveOpts) -> TreeProof {
        let limits = Limits {
            context: 0,
            steps: opts.max_steps,
            nodes: opts.max_nodes,
        };
        // Stage 0 warm: strong normal-order evaluation. Only Status::Normal returns early.
        if let Some((Status::Normal, steps)) =
            self.engine.normalize_tree(tree, limits, &mut self.tree_buf)
        {
            let nf_tree = self.tree_buf.clone();
            let node_cap = usize::try_from(opts.max_nodes)
                .unwrap_or(NORMAL_CERT_MAX_NODES)
                .min(NORMAL_CERT_MAX_NODES);
            let cert = (steps <= NORMAL_CERT_MAX_STEPS)
                .then(|| build_normal_cert_fast(tree, steps as usize, node_cap))
                .flatten();
            return TreeProof::Normal {
                steps,
                nf_tree,
                cert,
            };
        }

        // Stage 1 warm: curated 461 safe tables + periodic developments via warm Scratch & Plan.
        if opts.dev_rounds == 3 {
            if let Some(tp) = self.scratch.find_nodes(tree, &self.curated_plan, false) {
                return TreeProof::Divergent {
                    cert: TreeCert::TableOrPeriodic {
                        catalog: TableCatalog::Curated,
                        rounds: tp.rounds,
                        kind: tp.kind,
                        paths: Vec::new(),
                    },
                };
            }
        }

        // Stage 3 warm: curated RouteArena (periodically reset to bound daemon memory).
        if !opts.deep {
            self.arena_calls += 1;
            if self.arena_calls > ARENA_RESET_CALLS {
                self.curated_arena = RouteArena::default();
                self.arena_calls = 0;
            }
            if let Some(root) = self.curated_arena.load_nodes(tree) {
                let chain = [
                    (RouteMode::HeadLinear, 256, 2048),
                    (RouteMode::LightLinear, 256, 2048),
                    (RouteMode::BestFirst, 96, 1024),
                ];
                if let Some(outcome) =
                    self.curated_arena
                        .find_chain(0, root, &chain, tables::catalog())
                {
                    let cert = match outcome {
                        RouteOutcome::Route(r) => TreeCert::Route(r),
                        RouteOutcome::Table(d) => TreeCert::TableOrPeriodic {
                            catalog: TableCatalog::Curated,
                            rounds: d.rounds,
                            kind: d.kind,
                            paths: d.paths,
                        },
                    };
                    return TreeProof::Divergent { cert };
                }
            }
        }

        // Full 8-stage fallback (symbolic, compact, rates, patterns, extended tables, schemes).
        prove_tree(tree, opts)
    }

    fn rpc_golf(
        &mut self,
        params: &JsonValue,
        out: &mut JsonBuf,
    ) -> Result<(), (&'static str, String)> {
        let tree = self.decode_input_tree(params, 0)?;
        let metric = match opt_str(params, "metric", "blc")? {
            "blc" => Metric::Blc,
            "lid" => Metric::Lid,
            "nodes" => Metric::Nodes,
            other => {
                return Err((
                    "invalid_params",
                    format!("unknown metric '{other}'; expected blc|lid|nodes"),
                ))
            }
        };
        let cfg = GolfConfig {
            metric,
            enable_au: opt_bool(params, "enable_au", false)?,
            synth_stop: opt_u64(params, "synth_stop", 8_192)?,
            ..GolfConfig::default()
        };
        let res = golf_tree(&tree, &cfg).ok_or((
            "internal_error",
            "golf encoding/evaluation overflow".to_owned(),
        ))?;
        write_golf_json(&res, out);
        Ok(())
    }

    fn rpc_codec(
        &mut self,
        params: &JsonValue,
        out: &mut JsonBuf,
    ) -> Result<(), (&'static str, String)> {
        let context = opt_u64(params, "context", 0)?;
        let tree = if let Some(v) = params.get("church") {
            let n = v.as_biguint().map_err(|e| ("invalid_params", e))?;
            prelude::encode_church(&n).ok_or((
                "invalid_params",
                "church numeral exceeds MAX_PRELUDE_NODES".to_owned(),
            ))?
        } else if let Some(v) = params.get("bool") {
            let b = v
                .as_bool()
                .ok_or(("invalid_params", "'bool' must be boolean".to_owned()))?;
            prelude::encode_bool(b)
        } else if let Some(v) = params.get("bin_nat") {
            let n = v.as_biguint().map_err(|e| ("invalid_params", e))?;
            prelude::encode_bin_nat(&n).ok_or((
                "invalid_params",
                "bin_nat exceeds MAX_PRELUDE_NODES".to_owned(),
            ))?
        } else {
            self.decode_input_tree(params, context)?
        };
        let diagram = opt_bool(params, "diagram", false)?;
        let style = match opt_str(params, "style", "standard")? {
            "standard" => DiagramStyle::Standard,
            "alt" => DiagramStyle::Alt,
            other => return Err(("invalid_params", format!("invalid style '{other}'"))),
        };
        let charset = match opt_str(params, "charset", "unicode")? {
            "unicode" => Charset::Unicode,
            "ascii" => Charset::Ascii,
            other => return Err(("invalid_params", format!("invalid charset '{other}'"))),
        };
        write_codec_json(&tree, context, diagram, style, charset, out);
        Ok(())
    }

    fn rpc_ait(
        &mut self,
        params: &JsonValue,
        out: &mut JsonBuf,
    ) -> Result<(), (&'static str, String)> {
        let op = params.get("op").and_then(JsonValue::as_str).ok_or((
            "invalid_params",
            "ait requires string field 'op'".to_owned(),
        ))?;
        let cfg = CensusConfig {
            steps: opt_u64(params, "steps", 1_024)?,
            nodes: opt_u64(params, "nodes", 4_096)?,
            emit_certs: opt_bool(params, "emit_certs", false)?,
            ..CensusConfig::default()
        };
        match op {
            "census" => {
                let min_b = req_usize(params, "min_bits")?;
                let max_b = req_usize(params, "max_bits")?;
                check_bit_range(min_b, max_b)?;
                let report = census_range(min_b, max_b, cfg);
                write_ait_census_json(min_b, max_b, &report, cfg.emit_certs, out);
            }
            "bb" => {
                let min_b = req_usize(params, "min_bits")?;
                let max_b = req_usize(params, "max_bits")?;
                check_bit_range(min_b, max_b)?;
                let entries = bb_range(min_b, max_b, cfg);
                write_ait_bb_json(&entries, out);
            }
            "omega" => {
                let max_b = opt_usize(params, "max_bits", 30)?;
                check_max_bits(max_b, MAX_BLC_BITS)?;
                let cert = certify_omega(max_b, cfg);
                write_ait_omega_json(&cert, out);
            }
            "solomonoff" => {
                let max_b = req_usize(params, "max_bits")?;
                check_max_bits(max_b, limb_ait::solomonoff::MAX_SOLOMONOFF_BITS)?;
                let top_k = opt_usize(params, "top_k", 20)?;
                let report = solomonoff_distribution(max_b, top_k, cfg);
                write_ait_solomonoff_json(&report, out);
            }
            other => {
                return Err((
                    "invalid_params",
                    format!("unknown ait op '{other}'; expected census|bb|omega|solomonoff"),
                ))
            }
        }
        Ok(())
    }
}

fn build_normal_cert_fast(tree: &[Node], max_steps: usize, max_nodes: usize) -> Option<TreeCert> {
    let mut cur = tree.to_vec();
    let mut out = Vec::new();
    let mut paths = Vec::new();
    for _ in 0..max_steps {
        let Some(pos) = edges::first_redex(&cur) else {
            return Some(TreeCert::Normal {
                nf_blc: blc::format_blc(&cur),
                paths,
            });
        };
        if cur.len() > max_nodes {
            return None;
        }
        paths.push(unitary_path(&cur, pos)?);
        edges::contract(&cur, 0, pos, &mut out)?;
        std::mem::swap(&mut cur, &mut out);
    }
    (edges::first_redex(&cur).is_none() && cur.len() <= max_nodes).then(|| TreeCert::Normal {
        nf_blc: blc::format_blc(&cur),
        paths,
    })
}

fn ok_envelope(id: Option<&JsonValue>, result_json: &str) -> String {
    let mut j = JsonBuf::new();
    j.obj(|b| {
        b.field_raw_fn("id", |e| match id {
            Some(v) => v.write_to(e),
            None => e.raw("null"),
        });
        b.field_bool("ok", true);
        b.field_str("protocol", PROTOCOL_ID);
        b.field_raw_fn("result", |e| e.raw(result_json));
    });
    j.into_string()
}

fn error_envelope(id: Option<&JsonValue>, code: &str, message: &str) -> String {
    let mut j = JsonBuf::new();
    j.obj(|b| {
        b.field_raw_fn("id", |e| match id {
            Some(v) => v.write_to(e),
            None => e.raw("null"),
        });
        b.field_bool("ok", false);
        b.field_str("protocol", PROTOCOL_ID);
        b.field_raw_fn("error", |e| {
            e.obj(|err| {
                err.field_str("code", code);
                err.field_str("message", message);
            });
        });
    });
    j.into_string()
}

fn opt_bool(p: &JsonValue, key: &str, default: bool) -> Result<bool, (&'static str, String)> {
    match p.get(key) {
        None | Some(JsonValue::Null) => Ok(default),
        Some(v) => v
            .as_bool()
            .ok_or(("invalid_params", format!("'{key}' must be boolean"))),
    }
}

fn opt_u64(p: &JsonValue, key: &str, default: u64) -> Result<u64, (&'static str, String)> {
    match p.get(key) {
        None | Some(JsonValue::Null) => Ok(default),
        Some(v) => v
            .as_u64()
            .map_err(|e| ("invalid_params", format!("{key}: {e}"))),
    }
}

fn opt_usize(p: &JsonValue, key: &str, default: usize) -> Result<usize, (&'static str, String)> {
    match p.get(key) {
        None | Some(JsonValue::Null) => Ok(default),
        Some(v) => v
            .as_usize()
            .map_err(|e| ("invalid_params", format!("{key}: {e}"))),
    }
}

fn req_usize(p: &JsonValue, key: &str) -> Result<usize, (&'static str, String)> {
    p.get(key)
        .ok_or(("invalid_params", format!("missing required field '{key}'")))?
        .as_usize()
        .map_err(|e| ("invalid_params", format!("{key}: {e}")))
}

fn opt_str<'a>(
    p: &'a JsonValue,
    key: &str,
    default: &'a str,
) -> Result<&'a str, (&'static str, String)> {
    match p.get(key) {
        None | Some(JsonValue::Null) => Ok(default),
        Some(v) => v
            .as_str()
            .ok_or(("invalid_params", format!("'{key}' must be a string"))),
    }
}

fn check_bit_range(min_b: usize, max_b: usize) -> Result<(), (&'static str, String)> {
    if min_b > max_b || max_b > MAX_BLC_BITS {
        return Err((
            "invalid_params",
            format!("bit range {min_b}..={max_b} must satisfy min <= max <= {MAX_BLC_BITS}"),
        ));
    }
    Ok(())
}

fn check_max_bits(max_b: usize, limit: usize) -> Result<(), (&'static str, String)> {
    if !(4..=limit).contains(&max_b) {
        return Err(("invalid_params", format!("max_bits must be in 4..={limit}")));
    }
    Ok(())
}

// ---------- Shared canonical JSON formatters (reused by --json flags) ----------

#[allow(clippy::too_many_arguments)]
pub fn write_eval_tree_json(
    engine: &mut Engine,
    tree: &[Node],
    mode: &str,
    limits: Limits,
    work: usize,
    decode_hint: Option<&str>,
    nf_buf: &mut Vec<Node>,
    out: &mut JsonBuf,
) -> Result<(), String> {
    match mode {
        "auto" => {
            let (status, steps) = engine
                .normalize_tree(tree, limits, nf_buf)
                .ok_or("evaluation depth overflow")?;
            out.obj(|j| {
                j.field_str("mode", "auto");
                j.field_str("status", status_str(status));
                j.field_u64("steps", steps);
                if status == Status::Normal {
                    let nf_blc = blc::format_blc(nf_buf);
                    let nf_lam = lambda::format_lam(nf_buf);
                    let nf_lid = lid::encode(nf_buf, limits.context);
                    j.field_opt_str("blc", nf_blc.as_deref());
                    j.field_str("lam", &nf_lam);
                    j.field_opt_rank_str("lid", nf_lid.as_ref());
                    if let Some(hint) = decode_hint {
                        match hint {
                            "church" => {
                                let v = prelude::decode_church(nf_buf);
                                j.field_opt_big_str("decoded", v.as_ref());
                            }
                            "bin_nat" => {
                                let v = prelude::decode_bin_nat(nf_buf);
                                j.field_opt_big_str("decoded", v.as_ref());
                            }
                            "bool" => j.field_opt_bool("decoded", prelude::decode_bool(nf_buf)),
                            _ => {}
                        }
                    }
                }
            });
        }
        "dag" => {
            let form = engine
                .normalize_dag_tree(tree, limits.context, work)
                .ok_or("DAG budget exhausted or reentry")?;
            out.obj(|j| {
                j.field_str("mode", "dag");
                j.field_u64("steps", form.steps);
                j.field_u64("nodes", form.nodes);
                j.field_usize("terms", form.terms.len());
                j.field_usize("work", form.work);
                j.field_usize("hits", form.hits);
            });
        }
        "compact" => {
            let form = engine
                .normalize_compact_tree(tree, limits.context, Budget { work, bits: 65_536 })
                .ok_or("compact grammar budget exhausted")?;
            out.obj(|j| {
                j.field_str("mode", "compact");
                j.field_str("method", form.method);
                j.field_usize("rules", form.rules().len());
                j.field_big_str("nodes", &form.nodes);
                j.field_u64("nodes_bits", form.nodes.bits());
                j.field_big_str("binders", &form.binders);
                j.field_big_str("height", &form.height);
                j.field_opt_big_str("steps", form.steps.as_ref());
                j.field_usize("work", form.work);
            });
        }
        "symbolic" => {
            let (sym, cost) = engine
                .symbolic_tree(tree, Budget { work, bits: 65_536 })
                .ok_or("no symbolic form recognized")?;
            out.obj(|j| {
                j.field_str("mode", "symbolic");
                j.field_str("symbol", &sym.label());
                j.field_usize("work", cost);
            });
        }
        other => return Err(format!("unknown mode: {other}")),
    }
    Ok(())
}

pub fn write_codec_json(
    tree: &[Node],
    context: u64,
    with_diagram: bool,
    style: DiagramStyle,
    charset: Charset,
    out: &mut JsonBuf,
) {
    let blc_str = blc::format_blc(tree);
    let lid_rank = lid::encode(tree, context);
    let church = (context == 0)
        .then(|| prelude::decode_church(tree))
        .flatten();
    let boolean = (context == 0).then(|| prelude::decode_bool(tree)).flatten();
    let bin_nat = (context == 0)
        .then(|| prelude::decode_bin_nat(tree))
        .flatten();
    out.obj(|j| {
        j.field_opt_str("blc", blc_str.as_deref());
        j.field_str("lam", &lambda::format_lam(tree));
        j.field_str("db", &lambda::format_db(tree));
        j.field_opt_rank_str("lid", lid_rank.as_ref());
        j.field_usize("blc_bits", lambda::blc_bit_len(tree));
        j.field_usize("ast_nodes", lambda::ast_nodes(tree));
        j.field_opt_big_str("church", church.as_ref());
        j.field_opt_bool("bool", boolean);
        j.field_opt_big_str("bin_nat", bin_nat.as_ref());
        if with_diagram {
            let art = boxchar::render(tree, style, charset);
            j.field_opt_str("diagram", art.as_deref());
        }
    });
}

pub fn write_golf_json(res: &GolfResult, out: &mut JsonBuf) {
    let saved = if res.metric_before >= res.metric_after {
        &res.metric_before - &res.metric_after
    } else {
        BigUint::ZERO
    };
    let best_blc = blc::format_blc(&res.best_tree).unwrap_or_default();
    let best_lam = lambda::format_lam(&res.best_tree);
    out.obj(|j| {
        j.field_str("metric", res.metric.as_str());
        j.field_str("strategy", res.strategy);
        j.field_rank_str("input_lid", &res.input_rank);
        j.field_rank_str("best_lid", &res.best_rank);
        j.field_big_str("metric_before", &res.metric_before);
        j.field_big_str("metric_after", &res.metric_after);
        j.field_big_str("saved", &saved);
        j.field_usize("blc_before", res.blc_before);
        j.field_usize("blc_after", res.blc_after);
        j.field_usize("nodes_before", res.nodes_before);
        j.field_usize("nodes_after", res.nodes_after);
        j.field_str("best_blc", &best_blc);
        j.field_str("best_lam", &best_lam);
        j.field_opt_str("link", res.link.as_deref());
    });
}

pub fn write_tree_proof_json(input_blc: &str, proof: &TreeProof, out: &mut JsonBuf) {
    out.obj(|j| {
        j.field_str("blc", input_blc);
        match proof {
            TreeProof::Normal {
                steps,
                nf_tree,
                cert,
            } => {
                j.field_str("status", "normal");
                j.field_u64("steps", *steps);
                j.field_str("nf_blc", &blc::format_blc(nf_tree).unwrap_or_default());
                j.field_str("nf_lam", &lambda::format_lam(nf_tree));
                j.field_opt_str("cert_kind", cert.as_ref().map(TreeCert::kind_name));
                let payload = cert.as_ref().map(|c| c.format_blc(input_blc));
                j.field_opt_str("cert", payload.as_deref());
            }
            TreeProof::NormalSymbolic { symbol, work } => {
                j.field_str("status", "normal_symbolic");
                j.field_str("symbol", &symbol.label());
                j.field_usize("work", *work);
            }
            TreeProof::NormalCompact {
                method,
                rules,
                nodes,
                binders,
                height,
                steps,
                work,
            } => {
                j.field_str("status", "normal_compact");
                j.field_str("method", method);
                j.field_usize("rules", *rules);
                j.field_big_str("nodes", nodes);
                j.field_big_str("binders", binders);
                j.field_big_str("height", height);
                j.field_opt_big_str("steps", steps.as_ref());
                j.field_usize("work", *work);
            }
            TreeProof::Divergent { cert } => {
                j.field_str("status", "divergent");
                j.field_str("cert_kind", cert.kind_name());
                j.field_str("cert", &cert.format_blc(input_blc));
            }
            TreeProof::Unknown => {
                j.field_str("status", "unknown");
            }
        }
    });
}

fn write_size(out: &mut JsonBuf, key: &str, rank: &limb_ait::SizeRank) {
    let (value, bound) = limb_ait::bb::size_fields(rank);
    out.field_opt_big_str(key, value);
    if let Some(bound) = bound {
        out.field_str(&format!("{key}_bound"), &bound);
    }
}

pub fn write_ait_census_json(
    min_bits: usize,
    max_bits: usize,
    report: &CensusReport,
    emit_certs: bool,
    out: &mut JsonBuf,
) {
    out.obj(|j| {
        j.field_usize("min_bits", min_bits);
        j.field_usize("max_bits", max_bits);
        j.field_u64("total_closed", report.total_closed());
        j.field_u64("total_normal", report.total_normal());
        j.field_u64("total_divergent", report.total_divergent());
        j.field_u64("total_open", report.total_open());
        j.field_u64("total_beta_steps", report.total_beta_steps());
        j.field_raw_fn("rows", |arr| {
            arr.arr(|a| {
                for r in &report.rows {
                    a.elem(|e| {
                        e.obj(|o| {
                            o.field_usize("bits", r.bits);
                            o.field_u64("closed", r.closed);
                            o.field_u64("normal", r.normal);
                            o.field_u64("divergent", r.divergent);
                            o.field_u64("open", r.open);
                            o.field_u64("beta_steps", r.beta_steps);
                            write_size(o, "max_nf_bits", &r.max_nf_rank);
                            o.field_str("max_nf_witness", &r.max_nf_witness);
                            o.field_opt_str("max_nf_symbol", r.max_nf_symbol.as_deref());
                        });
                    });
                }
            });
        });
        j.field_usize("cert_count", report.total_certs());
        let certs_text = emit_certs.then(|| report.format_lean_certs());
        j.field_opt_str("certs_text", certs_text.as_deref());
        j.field_raw_fn("open_blc", |arr| {
            arr.arr(|a| {
                for b in &report.open_blc {
                    a.elem(|e| e.str_val(b));
                }
            });
        });
    });
}

pub fn write_ait_bb_json(entries: &[BbEntry], out: &mut JsonBuf) {
    out.arr(|a| {
        for e in entries {
            a.elem(|el| {
                el.obj(|o| {
                    o.field_usize("bits", e.bits);
                    o.field_u64("closed", e.closed);
                    o.field_u64("open", e.open);
                    write_size(o, "bb_bits", &e.bb_rank);
                    write_size(o, "cumulative_max", &e.cumulative_rank);
                    o.field_str("witness_blc", &e.witness_blc);
                    o.field_opt_str("symbol", e.symbol.as_deref());
                });
            });
        }
    });
}

pub fn write_ait_omega_json(cert: &OmegaCert, out: &mut JsonBuf) {
    out.obj(|j| {
        j.field_usize("max_bits", cert.max_bits);
        j.field_usize("q_bits", 128);
        j.field_big_str("k_closed_lo_q128", &cert.k_closed_lo);
        j.field_big_str("k_closed_hi_q128", &cert.k_closed_hi);
        j.field_big_str("census_normal_q128", &cert.census_normal_q128);
        j.field_big_str("census_divergent_q128", &cert.census_divergent_q128);
        j.field_u64("census_open", cert.census_open);
        j.field_big_str("structural_tail_lo_q128", &cert.structural_tail_lo_q128);
        j.field_big_str(
            "div_structural_tail_lo_q128",
            &cert.div_structural_tail_lo_q128,
        );
        j.field_big_str("lower_q128", &cert.lower_q128);
        j.field_big_str("upper_q128", &cert.upper_q128);
        j.field_str("lower_decimal", &cert.lower_decimal(38));
        j.field_str("upper_decimal", &cert.upper_decimal(38));
        j.field_str("lower_binary", &cert.lower_binary(64));
        j.field_str("upper_binary", &cert.upper_binary(64));
        j.field_str("certified_binary", &cert.certified_binary);
        j.field_usize("certified_digits", cert.certified_digits);
    });
}

pub fn write_ait_solomonoff_json(report: &SolomonoffReport, out: &mut JsonBuf) {
    out.obj(|j| {
        j.field_usize("max_bits", report.max_bits);
        j.field_usize("q_bits", 128);
        j.field_u64("total_programs", report.total_programs);
        j.field_u64("total_normal", report.total_normal);
        j.field_usize("total_distinct", report.total_distinct);
        j.field_big_str("total_mass_q128", &report.total_mass_q128);
        j.field_usize("compressed_count", report.compressed_count);
        j.field_raw_fn("entries", |arr| {
            arr.arr(|a| {
                for e in &report.entries {
                    let ratio = e.prior_ratio();
                    a.elem(|el| {
                        el.obj(|o| {
                            o.field_str("nf_blc", &e.nf_blc);
                            o.field_usize("nf_bits", e.nf_bits);
                            o.field_usize("k_bits", e.k_bits);
                            o.field_str("min_program_blc", &e.min_program_blc);
                            o.field_u64("count", e.count);
                            o.field_big_str("prior_q128", &e.prior_q128);
                            o.field_big_str("prior_num", &ratio.num);
                            o.field_big_str("prior_den", &ratio.den);
                            o.field_big_str("speed_prior_lo_q128", &e.speed_prior_lo_q128);
                            o.field_big_str("speed_prior_hi_q128", &e.speed_prior_hi_q128);
                            o.field_usize("min_levin_kt", e.min_levin_kt);
                        });
                    });
                }
            });
        });
    });
}

/// CLI entrypoint for `limb rpc`: persistent NDJSON loop over stdin/stdout.
pub fn cmd_rpc(args: &[String]) -> Result<(), String> {
    if args.iter().any(|a| a == "-h" || a == "--help") {
        println!(
            "limb rpc — Persistent NDJSON server (protocol: {PROTOCOL_ID})\n\
             Reads one JSON request per line from stdin, writes one JSON response per line to stdout.\n\
             Methods: ping, version, eval, prove, golf, codec, ait"
        );
        return Ok(());
    }
    if !args.is_empty() {
        return Err(format!("unknown rpc argument: {}", args[0]));
    }
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    let mut session = RpcSession::new();
    for line_res in stdin.lock().lines() {
        let line = line_res.map_err(|e| format!("stdin read error: {e}"))?;
        if line.trim().is_empty() {
            continue;
        }
        let resp = session.handle_line(&line);
        writeln!(out, "{resp}").map_err(|e| format!("stdout write error: {e}"))?;
        out.flush()
            .map_err(|e| format!("stdout flush error: {e}"))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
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
            json::parse(&s.handle_line(r#"{"id":3,"method":"prove","params":{"lid":"441"}}"#))
                .unwrap();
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

        let r_ait = json::parse(&s.handle_line(
            r#"{"id":6,"method":"ait","params":{"op":"bb","min_bits":4,"max_bits":10}}"#,
        ))
        .unwrap();
        assert_eq!(r_ait.get("ok").unwrap().as_bool(), Some(true));
    }
}
