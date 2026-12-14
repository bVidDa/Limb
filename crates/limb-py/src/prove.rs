//! Divergence certificates, normal-form proofs, route search, proving queues,
//! rigid Ω destinations, and beta-meet unions.

use crate::{overflow, rank_to_py, PyRank, MAX_BLOCK_LEN};
use limb_codec::Limits;
use limb_prove::cert::{format_route_cert, prove_normal as rust_prove_normal};
use limb_prove::meet::Groups;
use limb_prove::queue::{Queue, QueueConfig};
use limb_prove::rigid::rigid_destination as rust_rigid_destination;
use limb_prove::routes::{search_route as rust_search_route, RouteKind, RouteMode, RouteOutcome};
use limb_prove::tables;
use limb_prove::trap::{prove_divergence as rust_prove_divergence, ProofKind};
use pyo3::exceptions::{PyOverflowError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyInt};
use rayon::prelude::*;

type DestinationRow = Option<(Py<PyAny>, String, usize)>;
type Meetings = (Vec<u64>, Vec<(u64, u64, String, String)>);
type ProveRangeResult = (u64, Vec<(u64, usize, i32)>, Vec<u64>);

/// Strict `u64` extractor rejecting `bool` (`TypeError`), negative ints (`ValueError`),
/// and values above `u64::MAX` (`OverflowError`).
pub(crate) struct StrictU64(pub(crate) u64);

impl<'py> FromPyObject<'py> for StrictU64 {
    fn extract_bound(v: &Bound<'py, PyAny>) -> PyResult<Self> {
        if v.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err("LID must be an int, not bool"));
        }
        if let Ok(n) = v.extract::<u64>() {
            return Ok(Self(n));
        }
        if v.is_instance_of::<PyInt>() {
            if v.lt(0)? {
                return Err(PyValueError::new_err("LID must be non-negative"));
            }
            return Err(PyOverflowError::new_err("LID exceeds u64 range"));
        }
        Err(PyTypeError::new_err("LID must be a non-negative int"))
    }
}

#[pyfunction]
#[pyo3(signature = (lid, max_rounds=4, max_period=8, max_nodes=16_384))]
fn prove_divergence(
    py: Python<'_>,
    lid: u64,
    max_rounds: usize,
    max_period: usize,
    max_nodes: usize,
) -> Option<(usize, String, Vec<String>)> {
    let cert =
        py.allow_threads(|| rust_prove_divergence(lid, max_rounds, max_period, max_nodes))?;
    let kind = match cert.kind {
        ProofKind::Table(idx) => format!("table:{idx}"),
        ProofKind::Periodic(p) => format!("periodic:{p}"),
    };
    Some((cert.rounds, kind, cert.paths))
}

#[pyfunction]
#[pyo3(signature = (lid, max_steps=256, max_nodes=4096))]
fn prove_normal(
    py: Python<'_>,
    lid: u64,
    max_steps: usize,
    max_nodes: usize,
) -> Option<(Option<u64>, Vec<String>)> {
    let cert = py.allow_threads(|| rust_prove_normal(lid, max_steps, max_nodes))?;
    Some((cert.target, cert.paths))
}

#[pyfunction]
#[pyo3(signature = (rank, max_steps=6, max_nodes=64))]
fn rigid_destination(
    py: Python<'_>,
    rank: PyRank,
    max_steps: usize,
    max_nodes: usize,
) -> PyResult<DestinationRow> {
    let res = py.allow_threads(|| rust_rigid_destination(&rank.0, max_steps, max_nodes));
    res.map(|d| Ok((rank_to_py(py, d.rank)?, d.route, d.redexes)))
        .transpose()
}

#[pyfunction]
#[pyo3(signature = (ids, steps=16, nodes=256))]
fn rigid_destinations(
    py: Python<'_>,
    ids: Vec<PyRank>,
    steps: usize,
    nodes: usize,
) -> PyResult<Vec<DestinationRow>> {
    let rows: Vec<_> = py.allow_threads(|| {
        ids.par_iter()
            .map(|r| rust_rigid_destination(&r.0, steps, nodes))
            .collect()
    });
    rows.into_iter()
        .map(|row| {
            row.map(|d| Ok((rank_to_py(py, d.rank)?, d.route, d.redexes)))
                .transpose()
        })
        .collect()
}

#[pyfunction]
#[pyo3(signature = (lid, mode="head", limit=48, cap=1024))]
fn search_route(
    py: Python<'_>,
    lid: StrictU64,
    mode: &str,
    limit: usize,
    cap: usize,
) -> PyResult<Option<(String, String)>> {
    let route_mode = match mode {
        "best" => RouteMode::BestFirst,
        "head" => RouteMode::HeadLinear,
        "light" => RouteMode::LightLinear,
        "full" => RouteMode::FullStrategies,
        _ => {
            return Err(PyValueError::new_err(
                "invalid route mode; expected 'best', 'head', 'light', or 'full'",
            ))
        }
    };
    let outcome = py.allow_threads(|| {
        let catalog = if route_mode == RouteMode::BestFirst {
            tables::catalog()
        } else {
            &[]
        };
        rust_search_route(lid.0, route_mode, limit, cap, catalog)
    });
    Ok(outcome.map(|res| match res {
        RouteOutcome::Route(cert) => {
            let tag = match cert.kind {
                RouteKind::Head => "H",
                RouteKind::Recurrence => "R",
            };
            (tag.to_owned(), format_route_cert(&cert))
        }
        RouteOutcome::Table(cert) => {
            let mut line = format!("C {} {}", cert.lid, cert.rounds);
            match cert.kind {
                ProofKind::Table(idx) => {
                    line.push(' ');
                    line.push_str(&idx.to_string());
                }
                ProofKind::Periodic(p) => {
                    line.push_str(" -");
                    line.push_str(&p.to_string());
                }
            }
            for p in &cert.paths {
                line.push(' ');
                line.push_str(p);
            }
            ("C".to_owned(), line)
        }
    }))
}

#[pyfunction]
#[pyo3(signature = (start, end, rounds=3, width=32, steps=256, nodes=4096))]
fn prove_range(
    py: Python<'_>,
    start: StrictU64,
    end: StrictU64,
    rounds: usize,
    width: usize,
    steps: u64,
    nodes: u64,
) -> PyResult<ProveRangeResult> {
    if end.0 < start.0 {
        return Err(PyValueError::new_err("end must be >= start"));
    }
    let span = end.0 - start.0;
    if span > MAX_BLOCK_LEN as u64 {
        return Err(PyValueError::new_err(
            "range length exceeds maximum (1048576)",
        ));
    }
    let cfg = QueueConfig {
        limits: Limits {
            context: 0,
            steps: steps.min(64),
            nodes,
        },
        rounds,
        width,
        priority: true,
        recovery_steps: steps,
        chunk_size: MAX_BLOCK_LEN,
    };
    let chunk = py
        .allow_threads(|| Queue::with_default_plan(cfg, Vec::new()).process_range(start.0, end.0))
        .ok_or_else(overflow)?;
    let mut certs = Vec::with_capacity(chunk.certificates.len());
    for (lid, proof) in chunk.certificates {
        let code = match proof.kind {
            ProofKind::Table(idx) => i32::try_from(idx).map_err(|_| overflow())?,
            ProofKind::Periodic(p) => -i32::try_from(p).map_err(|_| overflow())?,
        };
        certs.push((lid, proof.rounds, code));
    }
    Ok((chunk.normal_count, certs, chunk.pending))
}

#[pyfunction]
fn meetings(py: Python<'_>, ids: Vec<u64>) -> PyResult<Meetings> {
    py.allow_threads(|| {
        let mut groups = Groups::new(&ids)
            .ok_or_else(|| PyValueError::new_err("ids must be strictly increasing"))?;
        groups.discover().ok_or_else(overflow)?;
        let reps = groups.representatives();
        let edges = groups
            .links
            .into_iter()
            .map(|link| (link.left, link.right, link.path, link.other))
            .collect();
        Ok((reps, edges))
    })
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(prove_divergence, m)?)?;
    m.add_function(wrap_pyfunction!(prove_normal, m)?)?;
    m.add_function(wrap_pyfunction!(search_route, m)?)?;
    m.add_function(wrap_pyfunction!(prove_range, m)?)?;
    m.add_function(wrap_pyfunction!(rigid_destination, m)?)?;
    m.add_function(wrap_pyfunction!(rigid_destinations, m)?)?;
    m.add_function(wrap_pyfunction!(meetings, m)?)?;
    Ok(())
}
