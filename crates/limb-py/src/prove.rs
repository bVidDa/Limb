//! Divergence certificates, normal-form proofs, rigid Ω destinations, and beta-meet unions.

use crate::{overflow, rank_to_py, PyRank};
use limb_prove::cert::prove_normal as rust_prove_normal;
use limb_prove::meet::Groups;
use limb_prove::rigid::rigid_destination as rust_rigid_destination;
use limb_prove::trap::{prove_divergence as rust_prove_divergence, ProofKind};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use rayon::prelude::*;

type DestinationRow = Option<(Py<PyAny>, String, usize)>;
type Meetings = (Vec<u64>, Vec<(u64, u64, String, String)>);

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
    m.add_function(wrap_pyfunction!(rigid_destination, m)?)?;
    m.add_function(wrap_pyfunction!(rigid_destinations, m)?)?;
    m.add_function(wrap_pyfunction!(meetings, m)?)?;
    Ok(())
}
