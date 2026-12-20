//! Lean 4 `BlcVerify.lean` certificate representation (`TreeCert`) and formatting.
//!
//! Extracted from `tree.rs` to keep both modules concise and strictly `< 1000` LOC.
//! Pure Rust, zero floats, `wasm32-unknown-unknown` compatible.

use crate::app_rep_peel::AppRepPeelCert;
use crate::bohm_loop::BohmLoopCert;
use crate::counter_loop::ind_peel::IndPeelCert;
use crate::counter_loop::CounterLoopCert;
use crate::counter_marks::CounterMarkCert;
use crate::ctl::CtlCert;
use crate::dag_norm::DagNormCert;
use crate::demand_norm::DemandNormCert;
use crate::endo_classes_cert::EndoCert;
use crate::eta_postpone::EtaCert;
use crate::exponent_stack::ExpStackProof;
use crate::extended_tables::extended_tables;
use crate::hole_return::HoleReturnCert;
use crate::ind_schemes::{IndMode, IndSchemeCert};
use crate::indexed_marks::IndexedMarkCert;
use crate::isolated_pump::IsoPumpCert;
use crate::k_algebra::KAlgebraCert;
use crate::k_conveyor::KConveyorCert;
use crate::krivine_param::KrivineParamCert;
use crate::krivine_pds::KrivinePdsCert;
use crate::krivine_steps::KrivineStepsCert;
use crate::lambda_i::LambdaICert;
use crate::non_erasing_peel::NonErasingPeelCert;
use crate::patterns::{PatternCert, PatternKind};
use crate::pretrap::PreTrapCert;
use crate::rates::RateCert;
use crate::relay::RelayCert;
use crate::routes::{RouteCert, RouteKind};
use crate::schemes::{SchemeCert, SchemeMode};
use crate::synth_safe::InterCert;
use crate::system_f::SystemFCert;
use crate::tables::{self, format_lean_table, Table};
use crate::tau_marks::TauMarksCert;
use crate::towers2::Towers2Cert;
use crate::trap::ProofKind;
use crate::unitaries::{UnitaryCert, UnitaryKind};
use crate::word_machines::WordMachineCert;

/// Safe marking table catalog referenced by a [`TreeCert::TableOrPeriodic`] witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TableCatalog {
    Curated,
    Extended,
}

/// Lean-verifiable certificate targeting `lean/BlcVerify.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TreeCert {
    Normal {
        nf_blc: Option<String>,
        paths: Vec<String>,
    },
    TableOrPeriodic {
        catalog: TableCatalog,
        rounds: usize,
        kind: ProofKind,
        paths: Vec<String>,
    },
    Route(RouteCert),
    Pattern(PatternCert),
    Rate(RateCert),
    Unitary(UnitaryCert),
    Scheme(SchemeCert),
    SynthTable {
        table: Table,
        paths: Vec<String>,
    },
    Inter(InterCert),
    CounterMark(CounterMarkCert),
    IndexedMark(IndexedMarkCert),
    IndScheme(IndSchemeCert),
    Towers2(Towers2Cert),
    ReqWrap {
        pre_paths: Vec<String>,
        req_path: String,
        inner_blc: String,
        inner: Box<TreeCert>,
    },
    LambdaI(LambdaICert),
    Ctl(CtlCert),
    Relay(RelayCert),
    IsoPump(IsoPumpCert),
    TauMarks(TauMarksCert),
    HoleReturn(HoleReturnCert),
    WordMachine(WordMachineCert),
    BohmLoop(BohmLoopCert),
    ExpStack(ExpStackProof),
    EndoClass(EndoCert),
    DemandNorm(DemandNormCert),
    PreTrap(PreTrapCert),
    CounterLoop(CounterLoopCert),
    CounterLoopIndPeel(IndPeelCert),
    KrivineParam(KrivineParamCert),
    EtaPostpone(EtaCert),
    SystemF(SystemFCert),
    DagNorm(DagNormCert),
    KrivineSteps(KrivineStepsCert),
    AppRepPeel(AppRepPeelCert),
    KrivinePds(KrivinePdsCert),
    KConveyor(KConveyorCert),
    NonErasingPeel(NonErasingPeelCert),
    KAlgebra(KAlgebraCert),
}

fn append_paths(out: &mut String, paths: &[String]) {
    for p in paths {
        out.push(' ');
        out.push_str(p);
    }
}

fn join_or_dash(xs: &[String]) -> String {
    if xs.is_empty() {
        "-".to_owned()
    } else {
        xs.join(",")
    }
}

fn fmt_codes(xs: &[usize]) -> String {
    if xs.is_empty() {
        "-".to_owned()
    } else {
        xs.iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
}

fn concat_unitary_path(prefix: &str, suffix: &str) -> String {
    let p = prefix.strip_prefix('r').unwrap_or(prefix);
    let s = suffix.strip_prefix('r').unwrap_or(suffix);
    if p.is_empty() && s.is_empty() {
        "r".to_owned()
    } else {
        format!("r{p}{s}")
    }
}

/// Returns `true` iff the referenced safe marking table satisfies `unit_from1`
/// (mark `1` has only the single edge `(Some(0), 1)`), allowing direct dead-outer-lambda lifting.
pub(crate) fn table_is_unit_from1(catalog: TableCatalog, idx: usize) -> bool {
    let tbl = match catalog {
        TableCatalog::Curated => tables::catalog().get(idx),
        TableCatalog::Extended => extended_tables().get(idx),
    };
    tbl.is_some_and(|t| {
        t.by_fun
            .get(1)
            .is_some_and(|edges| edges.as_slice() == [(Some(0), 1)])
    })
}

impl TreeCert {
    /// Construct a strictly 1-layer [`TreeCert::ReqWrap`], flattening cleanly whenever
    /// `inner` is already a `ReqWrap` (so `BW` never nests inside `BW`).
    pub fn try_req_wrap(
        pre_paths: Vec<String>,
        req_path: String,
        inner_blc: String,
        inner: TreeCert,
    ) -> Option<Self> {
        match inner {
            Self::ReqWrap {
                pre_paths: inner_pre,
                req_path: inner_req,
                inner_blc: deep_blc,
                inner: deep_inner,
            } => {
                let outer_pure_lams = pre_paths.is_empty()
                    && req_path
                        .strip_prefix('r')
                        .unwrap_or(&req_path)
                        .bytes()
                        .all(|b| b == b'0');
                if inner_pre.is_empty() {
                    Some(Self::ReqWrap {
                        pre_paths,
                        req_path: concat_unitary_path(&req_path, &inner_req),
                        inner_blc: deep_blc,
                        inner: deep_inner,
                    })
                } else if outer_pure_lams {
                    let shifted_pre = inner_pre
                        .iter()
                        .map(|p| concat_unitary_path(&req_path, p))
                        .collect();
                    Some(Self::ReqWrap {
                        pre_paths: shifted_pre,
                        req_path: concat_unitary_path(&req_path, &inner_req),
                        inner_blc: deep_blc,
                        inner: deep_inner,
                    })
                } else {
                    None
                }
            }
            Self::EtaPostpone(_) => None,
            other => Some(Self::ReqWrap {
                pre_paths,
                req_path,
                inner_blc,
                inner: Box::new(other),
            }),
        }
    }

    /// Short human-readable tag identifying the certificate kind.
    pub fn kind_name(&self) -> &'static str {
        match self {
            Self::Normal { .. } => "normal",
            Self::TableOrPeriodic {
                kind: ProofKind::Table(_),
                catalog: TableCatalog::Curated,
                ..
            } => "table(curated)",
            Self::TableOrPeriodic {
                kind: ProofKind::Table(_),
                catalog: TableCatalog::Extended,
                ..
            } => "table(extended)",
            Self::TableOrPeriodic {
                kind: ProofKind::Periodic(_),
                ..
            } => "periodic",
            Self::Route(r) if r.kind == RouteKind::Head => "route(H)",
            Self::Route(_) => "route(R)",
            Self::Pattern(p) if p.kind == PatternKind::Head => "pattern(H)",
            Self::Pattern(_) => "pattern(R)",
            Self::Rate(_) => "rate",
            Self::Unitary(u) if u.kind == UnitaryKind::Unitary => "unitary",
            Self::Unitary(_) => "nested_rate",
            Self::Scheme(s) if s.mode == SchemeMode::H => "scheme(H)",
            Self::Scheme(_) => "scheme(R)",
            Self::SynthTable { .. } => "table(synth)",
            Self::Inter(_) => "intersection",
            Self::CounterMark(_) => "counter_mark",
            Self::IndexedMark(_) => "indexed_mark",
            Self::IndScheme(s) if s.mode == IndMode::H => "ind_scheme(H)",
            Self::IndScheme(_) => "ind_scheme(R)",
            Self::Towers2(_) => "towers2",
            Self::ReqWrap { .. } => "req_wrap",
            Self::LambdaI(_) => "lambda_i",
            Self::Ctl(_) => "ctl",
            Self::Relay(_) => "relay",
            Self::IsoPump(_) => "iso_pump",
            Self::TauMarks(_) => "tau_marks",
            Self::HoleReturn(_) => "hole_return",
            Self::WordMachine(_) => "word_machine",
            Self::BohmLoop(_) => "bohm_loop",
            Self::ExpStack(_) => "exp_stack",
            Self::EndoClass(_) => "endo_class",
            Self::DemandNorm(_) => "demand_norm",
            Self::PreTrap(_) => "pretrap",
            Self::CounterLoop(_) => "counter_loop",
            Self::CounterLoopIndPeel(_) => "counter_loop_ind_peel",
            Self::KrivineParam(_) => "krivine_param",
            Self::EtaPostpone(_) => "eta_postpone",
            Self::SystemF(_) => "system_f",
            Self::DagNorm(_) => "dag_norm",
            Self::KrivineSteps(_) => "krivine_steps",
            Self::AppRepPeel(_) => "app_rep_peel",
            Self::KrivinePds(_) => "krivine_pds",
            Self::KConveyor(_) => "k_conveyor",
            Self::NonErasingPeel(_) => "non_erasing_peel",
            Self::KAlgebra(_) => "k_algebra",
        }
    }

    /// Format a self-contained `lean/BlcVerify.lean` certificate payload for `blc_bits`.
    pub fn format_blc(&self, blc_bits: &str) -> String {
        match self {
            Self::Normal { nf_blc, paths } => {
                let mut out = format!("BN {blc_bits} {}", nf_blc.as_deref().unwrap_or("-"));
                append_paths(&mut out, paths);
                out
            }
            Self::TableOrPeriodic {
                catalog,
                rounds,
                kind,
                paths,
            } => {
                let mut out = match kind {
                    ProofKind::Table(idx) => {
                        let table = match catalog {
                            TableCatalog::Curated => &tables::catalog()[*idx],
                            TableCatalog::Extended => &extended_tables()[*idx],
                        };
                        format!("{}\nB {blc_bits} {rounds} 0", format_lean_table(table))
                    }
                    ProofKind::Periodic(period) => format!("B {blc_bits} {rounds} -{period}"),
                };
                append_paths(&mut out, paths);
                out
            }
            Self::Route(route) => {
                let tag = if route.kind == RouteKind::Head {
                    "BH"
                } else {
                    "BR"
                };
                let mut out = format!("{tag} {blc_bits} {}", route.prefix_paths.len());
                append_paths(&mut out, &route.prefix_paths);
                if route.left_depth > 0 || !route.select_path.is_empty() {
                    out.push_str(" p");
                    out.push_str(&route.select_path);
                    out.push_str(" q");
                    out.extend(std::iter::repeat_n('0', route.left_depth));
                }
                append_paths(&mut out, &route.cycle_paths);
                out
            }
            Self::Pattern(pat) => {
                let tag = if pat.kind == PatternKind::Head {
                    "H"
                } else {
                    "R"
                };
                let mut out = format!(
                    "BP {blc_bits} {tag} {} {} {}",
                    fmt_codes(&pat.before),
                    fmt_codes(&pat.stem),
                    fmt_codes(&pat.cycle),
                );
                for &(op, i, j) in &pat.rules {
                    out.push_str(&format!(" {op},{i},{j}"));
                }
                out
            }
            Self::Rate(rate) => format!(
                "BA {blc_bits} {} {} {} {} {} {}",
                join_or_dash(&rate.pre),
                rate.lams,
                rate.extra,
                rate.p,
                rate.a,
                rate.b
            ),
            Self::Unitary(u) => match u.kind {
                UnitaryKind::Unitary => format!(
                    "BU {blc_bits} {} {} {}",
                    join_or_dash(&u.pre),
                    u.lams,
                    u.extra
                ),
                UnitaryKind::NestedRate { p, a, b } => format!(
                    "BNR {blc_bits} {} {} {} {p} {a} {b}",
                    join_or_dash(&u.pre),
                    u.lams,
                    u.extra
                ),
            },
            Self::Scheme(sc) => {
                let tag = if sc.mode == SchemeMode::H { "H" } else { "R" };
                let mut out = format!(
                    "BS {tag} {blc_bits} {} {} {} {} {} {} {} {}",
                    join_or_dash(&sc.prefix),
                    sc.required,
                    sc.spine,
                    sc.pattern,
                    sc.initial,
                    join_or_dash(&sc.steps),
                    sc.ret,
                    sc.next
                );
                for ph in &sc.rest {
                    out.push_str(&format!(
                        " {} {} {} {}",
                        ph.pattern,
                        join_or_dash(&ph.steps),
                        ph.ret,
                        ph.next
                    ));
                }
                out
            }
            Self::SynthTable { table, paths } => {
                let mut out = format!("{}\nB {blc_bits} 0 0", format_lean_table(table));
                append_paths(&mut out, paths);
                out
            }
            Self::Inter(ic) => {
                let mut out = format!("BI {blc_bits} {}", join_or_dash(&ic.paths));
                for (f, a, b) in &ic.rows {
                    let args = if a.is_empty() {
                        "-".to_owned()
                    } else {
                        a.iter().map(u32::to_string).collect::<Vec<_>>().join(",")
                    };
                    out.push_str(&format!(" {f}:{args}:{b}"));
                }
                out
            }
            Self::CounterMark(cm) => cm.format_blc(blc_bits),
            Self::IndexedMark(im) => im.format_blc(blc_bits),
            Self::IndScheme(ind) => ind.format_blc(blc_bits),
            Self::Towers2(t2) => t2.format_blc(blc_bits),
            Self::ReqWrap {
                pre_paths,
                req_path,
                inner_blc,
                inner,
            } => {
                let pre = join_or_dash(pre_paths);
                let inner_str = inner.format_blc(inner_blc);
                if let Some((t_line, rest)) = inner_str.split_once('\n') {
                    format!("{t_line}\nBW {blc_bits} {pre} {req_path} {rest}")
                } else {
                    format!("BW {blc_bits} {pre} {req_path} {inner_str}")
                }
            }
            Self::LambdaI(li) => li.format_blc(blc_bits),
            Self::Ctl(c) => c.format_blc(blc_bits),
            Self::Relay(r) => r.format_blc(blc_bits),
            Self::IsoPump(p) => p.format_blc(blc_bits),
            Self::TauMarks(tm) => tm.format_blc(blc_bits),
            Self::HoleReturn(hr) => hr.format_blc(blc_bits),
            Self::WordMachine(wm) => wm.format_blc(blc_bits),
            Self::BohmLoop(bl) => bl.format_blc(blc_bits),
            Self::ExpStack(es) => es.to_wire(),
            Self::EndoClass(ec) => ec.wire.clone(),
            Self::DemandNorm(dn) => dn.format_blc(blc_bits),
            Self::PreTrap(pt) => pt.format_blc(blc_bits),
            Self::CounterLoop(cl) => cl.format_blc(blc_bits),
            Self::CounterLoopIndPeel(ip) => ip.format_blc(blc_bits),
            Self::KrivineParam(kp) => kp.format_blc(blc_bits),
            Self::EtaPostpone(ec) => ec.format_wire(),
            Self::SystemF(sf) => sf.format_blc(blc_bits),
            Self::DagNorm(dn) => dn.format_blc(blc_bits),
            Self::KrivineSteps(ks) => ks.format_blc(blc_bits),
            Self::AppRepPeel(ar) => ar.format_blc(blc_bits),
            Self::KrivinePds(kp) => kp.format_blc(blc_bits),
            Self::KConveyor(kc) => kc.format_blc(blc_bits),
            Self::NonErasingPeel(np) => np.format_blc(blc_bits),
            Self::KAlgebra(ka) => ka.format_blc(blc_bits),
        }
    }
}
