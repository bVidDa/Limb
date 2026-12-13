//! Inverse beta index, DP predecessor extraction, and minimum-witness synthesis bindings.

use crate::{overflow, PyRank};
use limb_codec::Rank;
use limb_index::{extract, inverse, synthesis};
use pyo3::exceptions::{PyOverflowError, PyValueError};
use pyo3::prelude::*;

fn map_extract_err(err: extract::Error) -> PyErr {
    match err {
        extract::Error::Overflow => {
            PyOverflowError::new_err("target exceeds u128 or binder depth exceeds u64")
        }
        extract::Error::Budget => {
            PyValueError::new_err("max_work budget exhausted during predecessor extraction")
        }
    }
}

#[pyclass(frozen, module = "limb._native")]
struct InverseIndex(inverse::InverseIndex);

#[pymethods]
impl InverseIndex {
    #[new]
    fn new(py: Python<'_>, start: u64, count: usize) -> PyResult<Self> {
        py.allow_threads(|| inverse::InverseIndex::new(start, count))
            .map(Self)
            .map_err(PyOverflowError::new_err)
    }

    #[getter]
    fn start(&self) -> u64 {
        self.0.start()
    }

    #[getter]
    fn count(&self) -> usize {
        self.0.count()
    }

    #[getter]
    fn edges(&self) -> usize {
        self.0.edges()
    }

    #[getter]
    fn big_edges(&self) -> usize {
        self.0.big_edges()
    }

    #[getter]
    fn distinct(&self) -> usize {
        self.0.distinct()
    }

    #[getter]
    fn storage_bytes(&self) -> usize {
        self.0.storage_bytes()
    }

    fn __len__(&self) -> usize {
        self.0.edges()
    }

    fn multiplicity(&self, target: PyRank) -> usize {
        self.0.multiplicity(&target.0)
    }

    fn minimum(&self, target: PyRank) -> Option<(u64, String)> {
        self.0.minimum(&target.0)
    }

    fn predecessors(&self, py: Python<'_>, target: PyRank) -> Vec<(u64, String)> {
        py.allow_threads(|| self.0.predecessors(&target.0))
    }
}

#[pyfunction]
#[pyo3(signature = (rank, max_work=1_000_000))]
fn best_expansion(
    py: Python<'_>,
    rank: PyRank,
    max_work: usize,
) -> PyResult<Option<(u128, String)>> {
    py.allow_threads(|| extract::best_expansion(&rank.0, max_work))
        .map_err(map_extract_err)
}

#[pyfunction]
#[pyo3(signature = (targets, max_work=1_000_000))]
fn best_expansions(
    py: Python<'_>,
    targets: Vec<PyRank>,
    max_work: usize,
) -> PyResult<Vec<Option<(u128, String)>>> {
    let raw: Vec<Rank> = targets.into_iter().map(|r| r.0).collect();
    py.allow_threads(|| extract::best_expansions(&raw, max_work))
        .map_err(map_extract_err)
}

fn run_search(
    py: Python<'_>,
    targets: Vec<PyRank>,
    stop: u64,
    max_steps: usize,
    max_nodes: usize,
) -> PyResult<synthesis::Search> {
    let raw: Vec<Rank> = targets.into_iter().map(|r| r.0).collect();
    py.allow_threads(|| synthesis::search(&raw, stop, max_steps, max_nodes))
        .ok_or_else(overflow)
}

#[pyfunction]
#[pyo3(signature = (targets, stop, max_steps=64, max_nodes=256))]
fn synth_search(
    py: Python<'_>,
    targets: Vec<PyRank>,
    stop: u64,
    max_steps: usize,
    max_nodes: usize,
) -> PyResult<synthesis::Search> {
    run_search(py, targets, stop, max_steps, max_nodes)
}

#[pyfunction]
#[pyo3(signature = (targets, stop, max_steps=64, max_nodes=256))]
fn search_normals(
    py: Python<'_>,
    targets: Vec<PyRank>,
    stop: u64,
    max_steps: usize,
    max_nodes: usize,
) -> PyResult<synthesis::Search> {
    run_search(py, targets, stop, max_steps, max_nodes)
}

#[pyfunction]
#[pyo3(signature = (pairs, max_steps=64, max_nodes=256))]
fn normal_routes(
    py: Python<'_>,
    pairs: Vec<(u64, PyRank)>,
    max_steps: usize,
    max_nodes: usize,
) -> Option<Vec<String>> {
    let raw: Vec<(u64, Rank)> = pairs.into_iter().map(|(x, r)| (x, r.0)).collect();
    py.allow_threads(|| synthesis::routes(&raw, max_steps, max_nodes))
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<InverseIndex>()?;
    m.add_function(wrap_pyfunction!(best_expansion, m)?)?;
    m.add_function(wrap_pyfunction!(best_expansions, m)?)?;
    m.add_function(wrap_pyfunction!(synth_search, m)?)?;
    m.add_function(wrap_pyfunction!(search_normals, m)?)?;
    m.add_function(wrap_pyfunction!(normal_routes, m)?)?;
    Ok(())
}
