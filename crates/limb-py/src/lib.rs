//! Minimal PyO3 native extension (`limb._native`) exposing the full `limb` core to Python.

use limb_codec::{blc, lid, DagTerm, Limits, Rank, ResultRow, Status};
use limb_eval::{batch, grammar::Budget, Engine};
use limb_index::{extract, inverse, synthesis};
use limb_prove::cert::prove_normal as rust_prove_normal;
use limb_prove::rigid::rigid_destination as rust_rigid_destination;
use limb_prove::trap::{prove_divergence as rust_prove_divergence, ProofKind};
use num_bigint::BigUint;
use pyo3::exceptions::{PyOverflowError, PyValueError};
use pyo3::prelude::*;
use pyo3::IntoPyObjectExt;
use std::cell::RefCell;

thread_local! {
    static ENGINE: RefCell<Engine> = RefCell::new(Engine::default());
}

fn overflow() -> PyErr {
    PyOverflowError::new_err("depth or integer overflow in native engine")
}

fn status_label(status: Status) -> &'static str {
    match status {
        Status::Normal => "normal",
        Status::Steps => "steps",
        Status::Nodes => "nodes",
        Status::Cycle => "cycle",
    }
}

fn extract_rank(v: &Bound<'_, PyAny>) -> PyResult<Rank> {
    if let Ok(n) = v.extract::<u64>() {
        Ok(Rank::Small(n))
    } else {
        v.extract::<BigUint>().map(Rank::from)
    }
}

fn rank_to_py(py: Python<'_>, r: Rank) -> PyResult<Py<PyAny>> {
    match r {
        Rank::Small(n) => n.into_py_any(py),
        Rank::Big(n) => n.into_py_any(py),
    }
}

type NormRow = (&'static str, Option<Py<PyAny>>, u64);

fn row_to_py(py: Python<'_>, r: ResultRow) -> PyResult<NormRow> {
    Ok((
        status_label(r.status),
        r.rank.map(|n| rank_to_py(py, n)).transpose()?,
        r.steps,
    ))
}

#[pyfunction]
#[pyo3(signature = (bits, context=0))]
fn blc_to_lid(py: Python<'_>, bits: &str, context: u64) -> PyResult<Py<PyAny>> {
    let tree = blc::parse_blc(bits).ok_or_else(|| PyValueError::new_err("invalid BLC"))?;
    let rank = lid::encode(&tree, context).ok_or_else(overflow)?;
    rank_to_py(py, rank)
}

#[pyfunction]
#[pyo3(signature = (rank, context=0))]
fn lid_to_blc(rank: &Bound<'_, PyAny>, context: u64) -> PyResult<String> {
    let r = extract_rank(rank)?;
    let mut tree = Vec::new();
    r.decode(context, &mut tree).ok_or_else(overflow)?;
    blc::format_blc(&tree).ok_or_else(|| PyValueError::new_err("failed to format BLC"))
}

#[pyfunction]
#[pyo3(signature = (bits, steps=4096, nodes=100_000, context=0))]
fn normalize_blc(
    py: Python<'_>,
    bits: &str,
    steps: u64,
    nodes: u64,
    context: u64,
) -> PyResult<(&'static str, u64, String)> {
    let limits = Limits {
        context,
        steps,
        nodes,
    };
    let (status, k, nf) = py
        .allow_threads(|| ENGINE.with_borrow_mut(|e| e.normalize_blc(bits, limits)))
        .ok_or_else(|| PyValueError::new_err("invalid BLC or depth overflow"))?;
    Ok((status_label(status), k, nf))
}

#[pyfunction]
#[pyo3(signature = (rank, context=0, steps=256, nodes=4096))]
fn normalize(
    py: Python<'_>,
    rank: &Bound<'_, PyAny>,
    context: u64,
    steps: u64,
    nodes: u64,
) -> PyResult<NormRow> {
    let r = extract_rank(rank)?;
    let limits = Limits {
        context,
        steps,
        nodes,
    };
    let res = py
        .allow_threads(|| ENGINE.with_borrow_mut(|e| e.normalize(&r, limits)))
        .ok_or_else(overflow)?;
    row_to_py(py, res)
}

#[pyfunction]
#[pyo3(signature = (rank, context=0))]
fn step(py: Python<'_>, rank: &Bound<'_, PyAny>, context: u64) -> PyResult<Option<Py<PyAny>>> {
    let r = extract_rank(rank)?;
    ENGINE
        .with_borrow_mut(|e| e.step(&r, context))
        .ok_or_else(overflow)?
        .map(|n| rank_to_py(py, n))
        .transpose()
}

#[pyfunction]
fn reduce_at(
    py: Python<'_>,
    rank: &Bound<'_, PyAny>,
    context: u64,
    path: &str,
) -> PyResult<Py<PyAny>> {
    let r = extract_rank(rank)?;
    let out = ENGINE
        .with_borrow_mut(|e| e.at(&r, context, path))
        .ok_or_else(overflow)?
        .ok_or_else(|| PyValueError::new_err("path does not point to a beta redex"))?;
    rank_to_py(py, out)
}

#[pyfunction]
#[pyo3(signature = (rank, context=0))]
fn successors(
    py: Python<'_>,
    rank: &Bound<'_, PyAny>,
    context: u64,
) -> PyResult<Vec<(String, Py<PyAny>)>> {
    let r = extract_rank(rank)?;
    let pairs = ENGINE
        .with_borrow_mut(|e| e.successors(&r, context))
        .ok_or_else(overflow)?;
    pairs
        .into_iter()
        .map(|(p, y)| Ok((p, rank_to_py(py, y)?)))
        .collect()
}

type DagTuple = (Vec<(u8, u32, u32)>, u64, u64, usize, usize);

#[pyfunction]
#[pyo3(signature = (rank, context=0, work=5000))]
fn normalize_dag(
    py: Python<'_>,
    rank: &Bound<'_, PyAny>,
    context: u64,
    work: usize,
) -> PyResult<Option<DagTuple>> {
    let r = extract_rank(rank)?;
    let Some(res) =
        py.allow_threads(|| ENGINE.with_borrow_mut(|e| e.normalize_dag(&r, context, work)))
    else {
        return Ok(None);
    };
    let terms = res
        .terms
        .into_iter()
        .map(|t| match t {
            DagTerm::Var(i) => (0, i, 0),
            DagTerm::Lam(b) => (1, b, 0),
            DagTerm::App(f, a) => (2, f, a),
        })
        .collect();
    Ok(Some((terms, res.steps, res.nodes, res.work, res.hits)))
}

type CompactTuple = (
    &'static str,
    usize,
    BigUint,
    BigUint,
    BigUint,
    Option<BigUint>,
    usize,
);

#[pyfunction]
#[pyo3(signature = (rank, context=0, work=320_000, bits=65_536))]
fn normalize_compact(
    py: Python<'_>,
    rank: &Bound<'_, PyAny>,
    context: u64,
    work: usize,
    bits: u64,
) -> PyResult<Option<CompactTuple>> {
    let r = extract_rank(rank)?;
    let budget = Budget { work, bits };
    let res =
        py.allow_threads(|| ENGINE.with_borrow_mut(|e| e.normalize_compact(&r, context, budget)));
    Ok(res.map(|f| {
        (
            f.method,
            f.rules().len(),
            f.nodes,
            f.binders,
            f.height,
            f.steps,
            f.work,
        )
    }))
}

#[pyfunction]
#[pyo3(signature = (rank, work=8192, bits=65_536))]
fn analyze_symbolic(
    py: Python<'_>,
    rank: &Bound<'_, PyAny>,
    work: usize,
    bits: u64,
) -> PyResult<Option<(String, Option<u32>, usize)>> {
    let r = extract_rank(rank)?;
    let budget = Budget { work, bits };
    let res = py.allow_threads(|| ENGINE.with_borrow_mut(|e| e.symbolic(&r, budget)));
    Ok(res.map(|(sym, cost)| (sym.label(), sym.count().modulo(7), cost)))
}

#[pyfunction]
#[pyo3(signature = (start, len, steps=256, nodes=4096, parallel=true))]
fn counts(
    py: Python<'_>,
    start: u64,
    len: usize,
    steps: u64,
    nodes: u64,
    parallel: bool,
) -> PyResult<(u64, u64, u64, u64)> {
    let limits = Limits {
        context: 0,
        steps,
        nodes,
    };
    let mode = if parallel {
        batch::Mode::Parallel
    } else {
        batch::Mode::Batch
    };
    let c = py
        .allow_threads(|| batch::counts(start, len, limits, mode))
        .ok_or_else(overflow)?;
    Ok((c[0], c[1], c[2], c[3]))
}

type ScanTuple = ((u64, u64, u64, u64), Vec<(u64, &'static str)>);

#[pyfunction]
#[pyo3(signature = (start, len, steps=256, nodes=4096, parallel=true))]
fn scan(
    py: Python<'_>,
    start: u64,
    len: usize,
    steps: u64,
    nodes: u64,
    parallel: bool,
) -> PyResult<ScanTuple> {
    let limits = Limits {
        context: 0,
        steps,
        nodes,
    };
    let res = py
        .allow_threads(|| batch::scan(start, len, limits, parallel))
        .ok_or_else(overflow)?;
    let c = res.counts;
    let ex = res
        .exceptions
        .into_iter()
        .map(|(id, s)| (id, status_label(s)))
        .collect();
    Ok(((c[0], c[1], c[2], c[3]), ex))
}

#[pyfunction]
fn catalog() -> Vec<(u64, u64, u64, u64)> {
    limb_arith::catalog().to_vec()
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
    rank: &Bound<'_, PyAny>,
    max_steps: usize,
    max_nodes: usize,
) -> PyResult<Option<(Py<PyAny>, String, usize)>> {
    let r = extract_rank(rank)?;
    let res = py.allow_threads(|| rust_rigid_destination(&r, max_steps, max_nodes));
    res.map(|d| Ok((rank_to_py(py, d.rank)?, d.route, d.redexes)))
        .transpose()
}

#[pyclass(name = "InverseIndex")]
struct PyInverseIndex(inverse::InverseIndex);

#[pymethods]
impl PyInverseIndex {
    #[new]
    fn new(py: Python<'_>, start: u64, count: usize) -> PyResult<Self> {
        py.allow_threads(|| inverse::InverseIndex::new(start, count))
            .map(Self)
            .map_err(PyValueError::new_err)
    }

    #[getter]
    fn edges(&self) -> usize {
        self.0.edges()
    }

    #[getter]
    fn distinct(&self) -> usize {
        self.0.distinct()
    }

    fn multiplicity(&self, target: &Bound<'_, PyAny>) -> PyResult<usize> {
        Ok(self.0.multiplicity(&extract_rank(target)?))
    }

    fn minimum(&self, target: &Bound<'_, PyAny>) -> PyResult<Option<(u64, String)>> {
        Ok(self.0.minimum(&extract_rank(target)?))
    }

    fn predecessors(&self, target: &Bound<'_, PyAny>) -> PyResult<Vec<(u64, String)>> {
        Ok(self.0.predecessors(&extract_rank(target)?))
    }
}

#[pyfunction]
#[pyo3(signature = (rank, max_work=1_000_000))]
fn best_expansion(
    py: Python<'_>,
    rank: &Bound<'_, PyAny>,
    max_work: usize,
) -> PyResult<Option<(u128, String)>> {
    let r = extract_rank(rank)?;
    py.allow_threads(|| extract::best_expansion(&r, max_work))
        .map_err(|e| PyValueError::new_err(format!("extract error: {e:?}")))
}

#[pyfunction]
#[pyo3(signature = (targets, stop, max_steps=64, max_nodes=256))]
fn synth_search(
    py: Python<'_>,
    targets: Vec<Bound<'_, PyAny>>,
    stop: u64,
    max_steps: usize,
    max_nodes: usize,
) -> PyResult<(Vec<Option<u64>>, Option<u64>)> {
    let ranks: Vec<Rank> = targets.iter().map(extract_rank).collect::<PyResult<_>>()?;
    py.allow_threads(|| synthesis::search(&ranks, stop, max_steps, max_nodes))
        .ok_or_else(overflow)
}

#[pymodule]
fn _native(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(blc_to_lid, m)?)?;
    m.add_function(wrap_pyfunction!(lid_to_blc, m)?)?;
    m.add_function(wrap_pyfunction!(normalize_blc, m)?)?;
    m.add_function(wrap_pyfunction!(normalize, m)?)?;
    m.add_function(wrap_pyfunction!(step, m)?)?;
    m.add_function(wrap_pyfunction!(reduce_at, m)?)?;
    m.add_function(wrap_pyfunction!(successors, m)?)?;
    m.add_function(wrap_pyfunction!(normalize_dag, m)?)?;
    m.add_function(wrap_pyfunction!(normalize_compact, m)?)?;
    m.add_function(wrap_pyfunction!(analyze_symbolic, m)?)?;
    m.add_function(wrap_pyfunction!(counts, m)?)?;
    m.add_function(wrap_pyfunction!(scan, m)?)?;
    m.add_function(wrap_pyfunction!(catalog, m)?)?;
    m.add_function(wrap_pyfunction!(prove_divergence, m)?)?;
    m.add_function(wrap_pyfunction!(prove_normal, m)?)?;
    m.add_function(wrap_pyfunction!(rigid_destination, m)?)?;
    m.add_class::<PyInverseIndex>()?;
    m.add_function(wrap_pyfunction!(best_expansion, m)?)?;
    m.add_function(wrap_pyfunction!(synth_search, m)?)?;
    Ok(())
}
