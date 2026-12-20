//! General pure-beta exponential inductive-peel divergence synthesizer & verifier (`BCL S4C/D/E`).
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, deterministic, zero per-LID/BLC
//! hardcoding. Discovers `S4C` (`AuxInd`), `S4D` (`KCancelInd`), and `S4E` (`OrdIdInd`)
//! certificates algebraically from head-reduction traces and gates every candidate through an
//! independent Rust verifier mirroring `lean/Theory/CounterLoopIndPeel.lean`.

use super::{
    app, closed, encode_open_blc, has_head_prefix, head_trace, lam, subst, term_size, walk_head,
};
use crate::schemes::{nodes_to_scheme_term, SchemeTerm};
use limb_codec::{blc, lid, Node};
use std::collections::HashSet;
use SchemeTerm::{App, Lam, Var};

const MAX_TRACE_CUT: usize = 16;
const MAX_LO_SIZE: usize = 8_192;

/// Verified `S4C` (`AuxInd`) certificate mirroring `Limb.Theory.CounterLoop.IndPeel.AuxCert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AuxIndCert {
    pub cut: usize,
    pub k_out0: usize,
    pub k_out: usize,
    pub k_a0: usize,
    pub k_as: usize,
    pub k_b1: usize,
    pub k_bs1: usize,
    pub k_bs2: usize,
    pub k_ma1: usize,
    pub k_a11: usize,
    pub k_a21: usize,
    pub k_c1: usize,
    pub k_cs1: usize,
    pub k_cs2: usize,
    pub m: String,
    pub base: String,
    pub aux1: String,
    pub aux2: String,
    pub w0: String,
}

/// Verified `S4D` (`KCancelInd`) certificate mirroring `Limb.Theory.CounterLoop.IndPeel.KCancelCert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KCancelIndCert {
    pub cut: usize,
    pub k_out: usize,
    pub k_base_k: usize,
    pub k_wk: usize,
    pub k_w_app: usize,
    pub k_w_aux: usize,
    pub k_aux_k: usize,
    pub k_m_aux_k: usize,
    pub m: String,
    pub aux: String,
    pub w0: String,
}

/// Verified `S4E` (`OrdIdInd`) certificate mirroring `Limb.Theory.CounterLoop.IndPeel.OrdIdCert`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrdIdIndCert {
    pub cut: usize,
    pub k_out: usize,
    pub k_wm: usize,
    pub k_base: usize,
    pub k_w_base: usize,
    pub k_w_aux: usize,
    pub k_aux_app: usize,
    pub k_w_app: usize,
    pub m: String,
    pub base: String,
    pub aux: String,
    pub w0: String,
}

/// Verified exponential inductive-peel divergence certificate (`BCL S4C/S4D/S4E`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum IndPeelCert {
    S4C(AuxIndCert),
    S4D(KCancelIndCert),
    S4E(OrdIdIndCert),
}

impl IndPeelCert {
    /// Wire mode tag (`S4C`, `S4D`, or `S4E`).
    pub fn mode(&self) -> &'static str {
        match self {
            Self::S4C(_) => "S4C",
            Self::S4D(_) => "S4D",
            Self::S4E(_) => "S4E",
        }
    }

    /// Format into the canonical `BCL S4*` wire line for
    /// `Limb.Theory.CounterLoop.IndPeel.verifyBlcIndPeelLine`.
    pub fn format_blc(&self, bits: &str) -> String {
        match self {
            Self::S4C(c) => format!(
                "BCL S4C {bits} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
                c.cut,
                c.k_out0,
                c.k_out,
                c.k_a0,
                c.k_as,
                c.k_b1,
                c.k_bs1,
                c.k_bs2,
                c.k_ma1,
                c.k_a11,
                c.k_a21,
                c.k_c1,
                c.k_cs1,
                c.k_cs2,
                c.m,
                c.base,
                c.aux1,
                c.aux2,
                c.w0
            ),
            Self::S4D(c) => format!(
                "BCL S4D {bits} {} {} {} {} {} {} {} {} {} {} {}",
                c.cut,
                c.k_out,
                c.k_base_k,
                c.k_wk,
                c.k_w_app,
                c.k_w_aux,
                c.k_aux_k,
                c.k_m_aux_k,
                c.m,
                c.aux,
                c.w0
            ),
            Self::S4E(c) => format!(
                "BCL S4E {bits} {} {} {} {} {} {} {} {} {} {} {} {}",
                c.cut,
                c.k_out,
                c.k_wm,
                c.k_base,
                c.k_w_base,
                c.k_w_aux,
                c.k_aux_app,
                c.k_w_app,
                c.m,
                c.base,
                c.aux,
                c.w0
            ),
        }
    }
}

/// Search for a verified `BCL S4C/S4D/S4E` inductive-peel divergence proof on a `Node` tape.
pub fn find_ind_peel_nodes(nodes: &[Node]) -> Option<IndPeelCert> {
    let t = nodes_to_scheme_term(nodes)?;
    search_s4c(&t)
        .or_else(|| search_s4d(&t))
        .or_else(|| search_s4e(&t))
}

/// Search for a verified `BCL S4C/S4D/S4E` inductive-peel divergence proof on a BLC bitstring.
pub fn find_ind_peel_blc(bits: &str) -> Option<IndPeelCert> {
    find_ind_peel_nodes(&blc::parse_blc(bits)?)
}

/// Search for a verified `BCL S4C/S4D/S4E` inductive-peel divergence proof on a `nuevo-lambda` LID.
pub fn find_ind_peel_lid(id: u64) -> Option<IndPeelCert> {
    let mut nodes = Vec::new();
    lid::decode(id, 0, &mut nodes)?;
    find_ind_peel_nodes(&nodes)
}

// ============================================================================
// Local Bounded Leftmost-Outermost Reduction & Head Prefix Collectors
// ============================================================================

fn lo_step_wide(t: &SchemeTerm) -> Option<SchemeTerm> {
    match t {
        App(f, a) => match f.as_ref() {
            Lam(b) => {
                let r = subst(0, a, b);
                (term_size(&r) <= MAX_LO_SIZE).then_some(r)
            }
            _ => lo_step_wide(f)
                .map(|f2| app(f2, (**a).clone()))
                .or_else(|| lo_step_wide(a).map(|a2| app((**f).clone(), a2))),
        },
        Lam(b) => lo_step_wide(b).map(lam),
        Var(_) => None,
    }
}

fn walk_lo_wide(k: usize, t: &SchemeTerm) -> Option<SchemeTerm> {
    (0..k).try_fold(t.clone(), |cur, _| lo_step_wide(&cur))
}

fn find_k_lo_wide(
    start: &SchemeTerm,
    lim: usize,
    pred: impl Fn(&SchemeTerm) -> bool,
) -> Option<usize> {
    let mut cur = start.clone();
    for k in 0..=lim {
        if pred(&cur) {
            return Some(k);
        }
        cur = lo_step_wide(&cur)?;
    }
    None
}

fn collect_head_prefixes(u: &SchemeTerm, out: &mut Vec<SchemeTerm>) {
    let mut cur = u;
    loop {
        out.push(cur.clone());
        match cur {
            App(f, _) => cur = f,
            _ => break,
        }
    }
}

// ============================================================================
// Independent Rust Verifiers (Exact 1:1 Mirror of `CounterLoopIndPeel.lean`)
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn verify_aux_raw(
    t: &SchemeTerm,
    cut: usize,
    k_out0: usize,
    k_out: usize,
    k_a0: usize,
    k_as: usize,
    k_b1: usize,
    k_bs1: usize,
    k_bs2: usize,
    k_ma1: usize,
    k_a11: usize,
    k_a21: usize,
    k_c1: usize,
    k_cs1: usize,
    k_cs2: usize,
    m: &SchemeTerm,
    base: &SchemeTerm,
    aux1: &SchemeTerm,
    aux2: &SchemeTerm,
    w0: &SchemeTerm,
) -> bool {
    if !(closed(0, m) && closed(0, base) && closed(0, aux1) && closed(0, aux2) && closed(1, w0))
        || k_out0 == 0
        || k_out == 0
    {
        return false;
    }
    let x1 = subst(0, base, w0);
    let Some(u) = walk_head(cut, t) else {
        return false;
    };
    has_head_prefix(&app(m.clone(), base.clone()), &u)
        && walk_head(k_out0, &app(m.clone(), base.clone())) == Some(app(m.clone(), x1.clone()))
        && walk_head(k_out, &app(m.clone(), Var(0)))
            == Some(app(app(Var(0), app(Var(0), Var(0))), w0.clone()))
        && walk_lo_wide(k_a0, &app(base.clone(), aux1.clone())) == Some(m.clone())
        && walk_lo_wide(k_as, &app(w0.clone(), aux1.clone())) == Some(app(Var(0), aux1.clone()))
        && walk_lo_wide(k_b1, &app(x1.clone(), aux2.clone())) == Some(aux1.clone())
        && walk_lo_wide(k_bs1, &app(w0.clone(), aux2.clone()))
            == Some(app(
                aux2.clone(),
                app(app(aux2.clone(), Var(0)), aux1.clone()),
            ))
        && walk_lo_wide(k_bs2, &app(app(aux2.clone(), Var(0)), aux1.clone()))
            == Some(app(
                app(Var(0), app(app(Var(0), aux1.clone()), aux1.clone())),
                aux1.clone(),
            ))
        && walk_lo_wide(k_ma1, &app(m.clone(), aux1.clone())) == Some(aux2.clone())
        && walk_lo_wide(k_a11, &app(aux1.clone(), aux1.clone())) == Some(aux1.clone())
        && walk_lo_wide(k_a21, &app(aux2.clone(), aux1.clone())) == Some(aux1.clone())
        && walk_lo_wide(k_c1, &app(x1.clone(), x1)) == Some(aux1.clone())
        && walk_lo_wide(k_cs1, &app(w0.clone(), w0.clone()))
            == Some(app(w0.clone(), app(app(w0.clone(), Var(0)), aux1.clone())))
        && walk_lo_wide(k_cs2, &app(app(w0.clone(), Var(0)), aux1.clone()))
            == Some(app(
                app(Var(0), app(app(Var(0), Var(0)), aux1.clone())),
                aux1.clone(),
            ))
}

#[allow(clippy::too_many_arguments)]
fn verify_kcancel_raw(
    t: &SchemeTerm,
    cut: usize,
    k_out: usize,
    k_base_k: usize,
    k_wk: usize,
    k_w_app: usize,
    k_w_aux: usize,
    k_aux_k: usize,
    k_m_aux_k: usize,
    m: &SchemeTerm,
    aux: &SchemeTerm,
    w0: &SchemeTerm,
) -> bool {
    if !(closed(0, m) && closed(0, aux) && closed(1, w0)) || k_out == 0 {
        return false;
    }
    let k0 = lam(Var(1));
    let k1 = lam(Var(2));
    let Some(u) = walk_head(cut, t) else {
        return false;
    };
    has_head_prefix(&app(m.clone(), m.clone()), &u)
        && walk_head(k_out, &app(m.clone(), Var(0))) == Some(app(Var(0), w0.clone()))
        && walk_lo_wide(k_base_k, &app(m.clone(), k0.clone())) == Some(Var(0))
        && walk_lo_wide(k_wk, &app(w0.clone(), k1.clone()))
            == Some(app(app(app(Var(1), k0.clone()), aux.clone()), k1.clone()))
        && walk_lo_wide(k_w_app, &app(w0.clone(), Var(1)))
            == Some(app(
                app(app(app(Var(1), k1), k0.clone()), aux.clone()),
                Var(1),
            ))
        && walk_lo_wide(k_w_aux, &app(w0.clone(), aux.clone())) == Some(aux.clone())
        && walk_lo_wide(k_aux_k, &app(app(aux.clone(), k0), aux.clone())) == Some(Var(0))
        && walk_lo_wide(
            k_m_aux_k,
            &app(
                app(app(m.clone(), aux.clone()), lam(m.clone())),
                aux.clone(),
            ),
        ) == Some(m.clone())
}

#[allow(clippy::too_many_arguments)]
fn verify_ord_id_raw(
    t: &SchemeTerm,
    cut: usize,
    k_out: usize,
    k_wm: usize,
    k_base: usize,
    k_w_base: usize,
    k_w_aux: usize,
    k_aux_app: usize,
    k_w_app: usize,
    m: &SchemeTerm,
    base: &SchemeTerm,
    aux: &SchemeTerm,
    w0: &SchemeTerm,
) -> bool {
    if !(closed(0, m) && closed(0, base) && closed(0, aux) && closed(1, w0)) || k_out == 0 {
        return false;
    }
    let Some(u) = walk_head(cut, t) else {
        return false;
    };
    has_head_prefix(&app(app(m.clone(), base.clone()), m.clone()), &u)
        && walk_head(k_out, &app(m.clone(), Var(0))) == Some(app(app(Var(0), Var(0)), w0.clone()))
        && walk_lo_wide(k_wm, &app(w0.clone(), m.clone()))
            == Some(app(app(m.clone(), app(m.clone(), Var(0))), m.clone()))
        && walk_lo_wide(k_base, &app(base.clone(), Var(0))) == Some(aux.clone())
        && walk_lo_wide(k_w_base, &app(w0.clone(), base.clone())) == Some(base.clone())
        && walk_lo_wide(k_w_aux, &app(w0.clone(), aux.clone())) == Some(app(Var(0), aux.clone()))
        && walk_lo_wide(k_aux_app, &app(aux.clone(), Var(0))) == Some(Var(0))
        && walk_lo_wide(k_w_app, &app(w0.clone(), Var(1)))
            == Some(app(app(Var(1), app(Var(1), Var(0))), Var(1)))
}

// ============================================================================
// Mode `S4C` (`AuxInd`) General Synthesizer
// ============================================================================

fn search_s4c(t: &SchemeTerm) -> Option<IndPeelCert> {
    let trace = head_trace(t, MAX_TRACE_CUT);
    let v0_self3 = app(Var(0), app(Var(0), Var(0)));
    let mut seen_mb = HashSet::new();

    for (cut, u) in trace.iter().enumerate() {
        let mut prefixes = Vec::new();
        collect_head_prefixes(u, &mut prefixes);
        for pref in prefixes {
            let App(m, base) = pref else { continue };
            if !closed(0, &m) || !closed(0, &base) || !seen_mb.insert((m.clone(), base.clone())) {
                continue;
            }
            // Extract `w0` from `M v0 ->+ (v0 (v0 v0)) w0`
            let m_tr = head_trace(&app((*m).clone(), Var(0)), 8);
            for (k_out, out_u) in m_tr.iter().enumerate().skip(1) {
                let App(lhs, w0) = out_u else { continue };
                if **lhs != v0_self3 || !closed(1, w0) {
                    continue;
                }
                let x1 = subst(0, &base, w0);
                let mb_tr = head_trace(&app((*m).clone(), (*base).clone()), 16);
                let Some(k_out0) = mb_tr
                    .iter()
                    .enumerate()
                    .skip(1)
                    .find_map(|(k, v)| (*v == app((*m).clone(), x1.clone())).then_some(k))
                else {
                    continue;
                };
                // Discover `aux1` along the LO trace of `x1 x1`
                let mut cur = app(x1.clone(), x1.clone());
                for k_c1 in 0..=80 {
                    if closed(0, &cur) && term_size(&cur) <= 40 {
                        let aux1 = &cur;
                        if let (Some(k_a0), Some(k_as), Some(k_a11), Some(k_cs1), Some(k_cs2)) = (
                            find_k_lo_wide(&app((*base).clone(), aux1.clone()), 16, |v| *v == *m),
                            find_k_lo_wide(&app((**w0).clone(), aux1.clone()), 16, |v| {
                                *v == app(Var(0), aux1.clone())
                            }),
                            find_k_lo_wide(&app(aux1.clone(), aux1.clone()), 16, |v| *v == *aux1),
                            find_k_lo_wide(&app((**w0).clone(), (**w0).clone()), 16, |v| {
                                *v == app(
                                    (**w0).clone(),
                                    app(app((**w0).clone(), Var(0)), aux1.clone()),
                                )
                            }),
                            find_k_lo_wide(
                                &app(app((**w0).clone(), Var(0)), aux1.clone()),
                                16,
                                |v| {
                                    *v == app(
                                        app(Var(0), app(app(Var(0), Var(0)), aux1.clone())),
                                        aux1.clone(),
                                    )
                                },
                            ),
                        ) {
                            // Discover `aux2` along the LO trace of `M aux1`
                            let mut cur2 = app((*m).clone(), aux1.clone());
                            for k_ma1 in 0..=16 {
                                if closed(0, &cur2) && term_size(&cur2) <= 64 {
                                    let aux2 = &cur2;
                                    if let (Some(k_a21), Some(k_bs1), Some(k_bs2), Some(k_b1)) = (
                                        find_k_lo_wide(&app(aux2.clone(), aux1.clone()), 16, |v| {
                                            *v == *aux1
                                        }),
                                        find_k_lo_wide(
                                            &app((**w0).clone(), aux2.clone()),
                                            16,
                                            |v| {
                                                *v == app(
                                                    aux2.clone(),
                                                    app(app(aux2.clone(), Var(0)), aux1.clone()),
                                                )
                                            },
                                        ),
                                        find_k_lo_wide(
                                            &app(app(aux2.clone(), Var(0)), aux1.clone()),
                                            16,
                                            |v| {
                                                *v == app(
                                                    app(
                                                        Var(0),
                                                        app(
                                                            app(Var(0), aux1.clone()),
                                                            aux1.clone(),
                                                        ),
                                                    ),
                                                    aux1.clone(),
                                                )
                                            },
                                        ),
                                        find_k_lo_wide(&app(x1.clone(), aux2.clone()), 64, |v| {
                                            *v == *aux1
                                        }),
                                    ) {
                                        if verify_aux_raw(
                                            t, cut, k_out0, k_out, k_a0, k_as, k_b1, k_bs1, k_bs2,
                                            k_ma1, k_a11, k_a21, k_c1, k_cs1, k_cs2, &m, &base,
                                            aux1, aux2, w0,
                                        ) {
                                            return Some(IndPeelCert::S4C(AuxIndCert {
                                                cut,
                                                k_out0,
                                                k_out,
                                                k_a0,
                                                k_as,
                                                k_b1,
                                                k_bs1,
                                                k_bs2,
                                                k_ma1,
                                                k_a11,
                                                k_a21,
                                                k_c1,
                                                k_cs1,
                                                k_cs2,
                                                m: encode_open_blc(&m),
                                                base: encode_open_blc(&base),
                                                aux1: encode_open_blc(aux1),
                                                aux2: encode_open_blc(aux2),
                                                w0: encode_open_blc(w0),
                                            }));
                                        }
                                    }
                                }
                                let Some(nxt2) = lo_step_wide(&cur2) else {
                                    break;
                                };
                                cur2 = nxt2;
                            }
                        }
                    }
                    let Some(nxt) = lo_step_wide(&cur) else {
                        break;
                    };
                    cur = nxt;
                }
            }
        }
    }
    None
}

// ============================================================================
// Mode `S4D` (`KCancelInd`) General Synthesizer
// ============================================================================

fn search_s4d(t: &SchemeTerm) -> Option<IndPeelCert> {
    let trace = head_trace(t, MAX_TRACE_CUT);
    let k0 = lam(Var(1));
    let k1 = lam(Var(2));
    let mut seen_m = HashSet::new();

    for (cut, u) in trace.iter().enumerate() {
        let mut prefixes = Vec::new();
        collect_head_prefixes(u, &mut prefixes);
        for pref in prefixes {
            let App(f, a) = pref else { continue };
            if f != a || !closed(0, &f) || !seen_m.insert(f.clone()) {
                continue;
            }
            let m = &*f;
            let Some(k_base_k) = find_k_lo_wide(&app(m.clone(), k0.clone()), 16, |v| *v == Var(0))
            else {
                continue;
            };
            // Extract `w0` from `M v0 ->+ v0 w0`
            let m_tr = head_trace(&app(m.clone(), Var(0)), 8);
            for (k_out, out_u) in m_tr.iter().enumerate().skip(1) {
                let App(lhs, w0) = out_u else { continue };
                if **lhs != Var(0) || !closed(1, w0) {
                    continue;
                }
                // Extract `aux` from `w0 k1 ->* ((v1 k0) aux) k1`
                let mut cur = app((**w0).clone(), k1.clone());
                for k_wk in 0..=16 {
                    if let App(inner1, r1) = &cur {
                        if **r1 == k1 {
                            if let App(inner2, aux) = inner1.as_ref() {
                                if **inner2 == app(Var(1), k0.clone()) && closed(0, aux) {
                                    if let (
                                        Some(k_w_app),
                                        Some(k_w_aux),
                                        Some(k_aux_k),
                                        Some(k_m_aux_k),
                                    ) = (
                                        find_k_lo_wide(&app((**w0).clone(), Var(1)), 16, |v| {
                                            *v == app(
                                                app(
                                                    app(app(Var(1), k1.clone()), k0.clone()),
                                                    (**aux).clone(),
                                                ),
                                                Var(1),
                                            )
                                        }),
                                        find_k_lo_wide(
                                            &app((**w0).clone(), (**aux).clone()),
                                            16,
                                            |v| *v == **aux,
                                        ),
                                        find_k_lo_wide(
                                            &app(app((**aux).clone(), k0.clone()), (**aux).clone()),
                                            16,
                                            |v| *v == Var(0),
                                        ),
                                        find_k_lo_wide(
                                            &app(
                                                app(
                                                    app(m.clone(), (**aux).clone()),
                                                    lam(m.clone()),
                                                ),
                                                (**aux).clone(),
                                            ),
                                            24,
                                            |v| *v == *m,
                                        ),
                                    ) {
                                        if verify_kcancel_raw(
                                            t, cut, k_out, k_base_k, k_wk, k_w_app, k_w_aux,
                                            k_aux_k, k_m_aux_k, m, aux, w0,
                                        ) {
                                            return Some(IndPeelCert::S4D(KCancelIndCert {
                                                cut,
                                                k_out,
                                                k_base_k,
                                                k_wk,
                                                k_w_app,
                                                k_w_aux,
                                                k_aux_k,
                                                k_m_aux_k,
                                                m: encode_open_blc(m),
                                                aux: encode_open_blc(aux),
                                                w0: encode_open_blc(w0),
                                            }));
                                        }
                                    }
                                }
                            }
                        }
                    }
                    let Some(nxt) = lo_step_wide(&cur) else {
                        break;
                    };
                    cur = nxt;
                }
            }
        }
    }
    None
}

// ============================================================================
// Mode `S4E` (`OrdIdInd`) General Synthesizer
// ============================================================================

fn search_s4e(t: &SchemeTerm) -> Option<IndPeelCert> {
    let trace = head_trace(t, MAX_TRACE_CUT);
    let v00 = app(Var(0), Var(0));
    let mut seen_mb = HashSet::new();

    for (cut, u) in trace.iter().enumerate() {
        let mut prefixes = Vec::new();
        collect_head_prefixes(u, &mut prefixes);
        for pref in prefixes {
            let App(mb, m2) = pref else { continue };
            let App(m, base) = mb.as_ref() else { continue };
            if *m != m2 || !closed(0, m) || !closed(0, base) {
                continue;
            }
            if !seen_mb.insert((m.clone(), base.clone())) {
                continue;
            }
            // Extract `w0` from `M v0 ->+ (v0 v0) w0`
            let m_tr = head_trace(&app((**m).clone(), Var(0)), 8);
            for (k_out, out_u) in m_tr.iter().enumerate().skip(1) {
                let App(lhs, w0) = out_u else { continue };
                if **lhs != v00 || !closed(1, w0) {
                    continue;
                }
                let Some(k_wm) = find_k_lo_wide(&app((**w0).clone(), (**m).clone()), 16, |v| {
                    *v == app(
                        app((**m).clone(), app((**m).clone(), Var(0))),
                        (**m).clone(),
                    )
                }) else {
                    continue;
                };
                let Some(k_w_base) =
                    find_k_lo_wide(&app((**w0).clone(), (**base).clone()), 16, |v| *v == **base)
                else {
                    continue;
                };
                let Some(k_w_app) = find_k_lo_wide(&app((**w0).clone(), Var(1)), 16, |v| {
                    *v == app(app(Var(1), app(Var(1), Var(0))), Var(1))
                }) else {
                    continue;
                };
                // Discover `aux` along the LO trace of `base v0`
                let mut cur = app((**base).clone(), Var(0));
                for k_base in 0..=16 {
                    if closed(0, &cur) && term_size(&cur) <= 40 {
                        let aux = &cur;
                        if let (Some(k_w_aux), Some(k_aux_app)) = (
                            find_k_lo_wide(&app((**w0).clone(), aux.clone()), 16, |v| {
                                *v == app(Var(0), aux.clone())
                            }),
                            find_k_lo_wide(&app(aux.clone(), Var(0)), 16, |v| *v == Var(0)),
                        ) {
                            if verify_ord_id_raw(
                                t, cut, k_out, k_wm, k_base, k_w_base, k_w_aux, k_aux_app, k_w_app,
                                m, base, aux, w0,
                            ) {
                                return Some(IndPeelCert::S4E(OrdIdIndCert {
                                    cut,
                                    k_out,
                                    k_wm,
                                    k_base,
                                    k_w_base,
                                    k_w_aux,
                                    k_aux_app,
                                    k_w_app,
                                    m: encode_open_blc(m),
                                    base: encode_open_blc(base),
                                    aux: encode_open_blc(aux),
                                    w0: encode_open_blc(w0),
                                }));
                            }
                        }
                    }
                    let Some(nxt) = lo_step_wide(&cur) else {
                        break;
                    };
                    cur = nxt;
                }
            }
        }
    }
    None
}
