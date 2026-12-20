//! `EndoClasses` v4 `ClsUnion` (`|`) orbit-cycle builder and wire-formatting helpers.
//!
//! Keeps `endo_classes_cert.rs` and `endo_classes.rs` well below the 1,000-LOC cap while
//! supporting arbitrary multi-step iterate cycles (`k <= 8`) and `D <k>` development prefixes.

use crate::endo_classes_cert::{
    AppRule, NormRule, SubRule, Val, Visit, VAL_ANY, VAL_E, VAL_E12, VAL_E2, VAL_E3, VAL_F, VAL_F2,
    VAL_N, VAL_S, VAL_S2, VAL_S3,
};
use std::collections::HashMap;
use std::fmt::Write;

/// Maximum orbit length explored by the `IterCycle` detector (`k <= 8`).
pub(crate) const MAX_ORBIT_CYCLE: usize = 8;

/// Initialize the 12 built-in base `EndoClasses` value nodes and their `NormRule`s.
pub(crate) fn init_base_state() -> (Vec<Val>, HashMap<Val, u32>, HashMap<u32, NormRule>) {
    let nodes = vec![
        Val::Number,
        Val::Sink,
        Val::Any,
        Val::Top,
        Val::Arr(VAL_S, VAL_S),
        Val::Arr(VAL_S, VAL_E),
        Val::Arr(VAL_S, VAL_S2),
        Val::Arr(VAL_E, VAL_S),
        Val::Arr(VAL_E, VAL_E),
        Val::Arr(VAL_E2, VAL_S),
        Val::Arr(VAL_E2, VAL_E2),
        Val::Inter(VAL_E, VAL_E2),
    ];
    let ids = nodes
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), i as u32))
        .collect();
    let mut norm: HashMap<u32, NormRule> = [
        VAL_N, VAL_S, VAL_ANY, VAL_E, VAL_S2, VAL_S3, VAL_F, VAL_E2, VAL_F2, VAL_E3,
    ]
    .into_iter()
    .map(|b| (b, NormRule::Base))
    .collect();
    norm.insert(VAL_E12, NormRule::InterL(VAL_E));
    (nodes, ids, norm)
}

/// Push dependency visit tasks for `AppRule::UnionL` (`is_right = false`) or `UnionR` (`true`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn visit_app_union(
    is_right: bool,
    f: u32,
    x: u32,
    y: u32,
    a: u32,
    b: u32,
    ya: u32,
    yb: u32,
    tasks: &mut Vec<Visit>,
) {
    tasks.push(Visit::Sub(yb, y));
    if is_right {
        tasks.push(Visit::App(f, b));
    } else {
        tasks.push(Visit::App(b, x));
    }
    tasks.push(Visit::Sub(ya, y));
    if is_right {
        tasks.push(Visit::App(f, a));
    } else {
        tasks.push(Visit::App(a, x));
    }
}

/// Write wire token for `NormRule::Union`.
pub(crate) fn write_norm_union(v: u32, a: u32, b: u32, r: &HashMap<u32, usize>, wire: &mut String) {
    let _ = write!(wire, " nu {} {} {}", r[&v], r[&a], r[&b]);
}

/// Write wire token for `SubRule::UnionL`, `SubRule::UnionR`, or `SubRule::UnionElim`.
pub(crate) fn write_sub_union(
    u: u32,
    v: u32,
    rule: SubRule,
    r: &HashMap<u32, usize>,
    wire: &mut String,
) {
    match rule {
        SubRule::UnionL(a, b) => {
            let _ = write!(wire, " ul {} {} {}", r[&v], r[&a], r[&b]);
        }
        SubRule::UnionR(a, b) => {
            let _ = write!(wire, " ur {} {} {}", r[&v], r[&a], r[&b]);
        }
        SubRule::UnionElim(a, b) => {
            let _ = write!(wire, " ue {} {} {} {}", r[&u], r[&v], r[&a], r[&b]);
        }
        _ => unreachable!(),
    }
}

/// Write wire token for `AppRule::UnionL` or `AppRule::UnionR`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn write_app_union(
    is_right: bool,
    f: u32,
    x: u32,
    y: u32,
    a: u32,
    b: u32,
    ya: u32,
    yb: u32,
    r: &HashMap<u32, usize>,
    wire: &mut String,
) {
    let tag = if is_right { "aur" } else { "aul" };
    let _ = write!(
        wire,
        " {tag} {} {} {} {} {} {} {}",
        r[&f], r[&x], r[&y], r[&a], r[&b], r[&ya], r[&yb]
    );
}

fn intern_union(
    a: u32,
    b: u32,
    nodes: &mut Vec<Val>,
    ids: &mut HashMap<Val, u32>,
    limit: usize,
) -> Option<u32> {
    let v = Val::Union(a, b);
    if let Some(&id) = ids.get(&v) {
        return Some(id);
    }
    if nodes.len() >= 3 * limit {
        return None;
    }
    let id = nodes.len() as u32;
    ids.insert(v.clone(), id);
    nodes.push(v);
    Some(id)
}

/// Build a right-associated `ClsUnion` chain `U = orbit[0] | (orbit[1] | ... | orbit[k-1])`
/// closing an iterate cycle `g(orbit[i]) = orbit[i+1]` (`i < k-1`), `g(orbit[k-1]) = orbit[j]`.
///
/// Records all required `SubRule` (`UnionL`/`UnionR`/`Trans`/`Refl`) and `AppRule::UnionR`
/// judgments so `appIter` directly certifies `ClsApp (ClsP g) x U` with `g(U) <= U`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_orbit_union(
    g: u32,
    orbit: &[u32],
    cycle_idx: usize,
    nodes: &mut Vec<Val>,
    ids: &mut HashMap<Val, u32>,
    limit: usize,
    sub_proofs: &mut HashMap<(u32, u32), SubRule>,
    app_proofs: &mut HashMap<(u32, u32), (u32, AppRule)>,
) -> Option<u32> {
    let k = orbit.len();
    if k < 2 || cycle_idx >= k {
        return None;
    }
    // Build right-associated chain u[k-1] = orbit[k-1], u[i] = Union(orbit[i], u[i+1]).
    let mut u = vec![0u32; k];
    u[k - 1] = orbit[k - 1];
    for i in (0..k - 1).rev() {
        u[i] = intern_union(orbit[i], u[i + 1], nodes, ids, limit)?;
    }
    let u_root = u[0];

    // Record subtyping: every u[i] <= u_root and every orbit[i] <= u_root.
    sub_proofs.entry((u_root, u_root)).or_insert(SubRule::Refl);
    for i in 0..k - 1 {
        sub_proofs
            .entry((orbit[i], u[i]))
            .or_insert(SubRule::UnionL(orbit[i], u[i + 1]));
        sub_proofs
            .entry((u[i + 1], u[i]))
            .or_insert(SubRule::UnionR(orbit[i], u[i + 1]));
    }
    for i in 2..k {
        sub_proofs
            .entry((u[i], u_root))
            .or_insert(SubRule::Trans(u[i - 1]));
    }
    for i in 1..k - 1 {
        sub_proofs
            .entry((orbit[i], u_root))
            .or_insert(SubRule::Trans(u[i]));
    }

    // Record app proofs: g(u[i]) <= u_root bottom-up using AppRule::UnionR.
    let mut prev_res = orbit[cycle_idx];
    for i in (0..k - 1).rev() {
        let left_res = orbit[i + 1];
        if !app_proofs.contains_key(&(g, orbit[i])) || !app_proofs.contains_key(&(g, u[i + 1])) {
            return None;
        }
        if !sub_proofs.contains_key(&(left_res, u_root))
            || !sub_proofs.contains_key(&(prev_res, u_root))
        {
            return None;
        }
        if let Some(&(existing, _)) = app_proofs.get(&(g, u[i])) {
            if existing != u_root && !sub_proofs.contains_key(&(existing, u_root)) {
                return None;
            }
            prev_res = existing;
        } else {
            app_proofs.insert(
                (g, u[i]),
                (
                    u_root,
                    AppRule::UnionR(orbit[i], u[i + 1], left_res, prev_res),
                ),
            );
            prev_res = u_root;
        }
    }
    if prev_res != u_root && !sub_proofs.contains_key(&(prev_res, u_root)) {
        return None;
    }
    Some(u_root)
}
