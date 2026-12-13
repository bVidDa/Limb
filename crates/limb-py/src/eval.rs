//! Single-term evaluation, codec conversion, prepared handles, DAG evaluation, and benchmarks.

use crate::{overflow, rank_to_py, row_to_py, status_label, NormRow, PyRank, ENGINE};
use limb_codec::{blc, lid, DagTerm, Limits, Node, ResultRow, Status, APP};
use limb_eval::Engine;
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use std::time::Instant;

type Flat = Vec<(u64, Option<u64>)>;
type DagTuple = (Vec<(u8, u32, u32)>, u64, u64, usize, usize);

fn to_flat(t: &[Node]) -> Flat {
    t.iter()
        .map(|v| (v.k, (v.v != APP).then_some(v.v)))
        .collect()
}

#[pyclass(frozen, module = "limb._native")]
struct Prepared(limb_eval::Prepared);

#[pymethods]
impl Prepared {
    #[new]
    #[pyo3(signature = (rank, context=0))]
    fn new(rank: PyRank, context: u64) -> PyResult<Self> {
        limb_eval::Prepared::new(rank.0, context)
            .map(Self)
            .ok_or_else(overflow)
    }

    #[getter]
    fn nodes(&self) -> usize {
        self.0.nodes().len()
    }

    #[pyo3(signature = (steps=10_000, nodes=100_000))]
    fn normalize(&self, py: Python<'_>, steps: u64, nodes: u64) -> PyResult<NormRow> {
        let res = py
            .allow_threads(|| ENGINE.with_borrow_mut(|e| self.0.normalize(e, steps, nodes)))
            .ok_or_else(overflow)?;
        row_to_py(py, res)
    }

    fn step(&self, py: Python<'_>) -> PyResult<Option<Py<PyAny>>> {
        py.allow_threads(|| ENGINE.with_borrow_mut(|e| self.0.step(e)))
            .ok_or_else(overflow)?
            .map(|n| rank_to_py(py, n))
            .transpose()
    }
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
fn lid_to_blc(rank: PyRank, context: u64) -> PyResult<String> {
    let mut tree = Vec::new();
    rank.0.decode(context, &mut tree).ok_or_else(overflow)?;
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
    rank: PyRank,
    context: u64,
    steps: u64,
    nodes: u64,
) -> PyResult<NormRow> {
    let limits = Limits {
        context,
        steps,
        nodes,
    };
    let res = py
        .allow_threads(|| ENGINE.with_borrow_mut(|e| e.normalize(&rank.0, limits)))
        .ok_or_else(overflow)?;
    row_to_py(py, res)
}

#[pyfunction]
#[pyo3(signature = (rank, context=0))]
fn step(py: Python<'_>, rank: PyRank, context: u64) -> PyResult<Option<Py<PyAny>>> {
    py.allow_threads(|| ENGINE.with_borrow_mut(|e| e.step(&rank.0, context)))
        .ok_or_else(overflow)?
        .map(|n| rank_to_py(py, n))
        .transpose()
}

#[pyfunction]
fn reduce_at(py: Python<'_>, rank: PyRank, context: u64, path: &str) -> PyResult<Py<PyAny>> {
    let out = py
        .allow_threads(|| ENGINE.with_borrow_mut(|e| e.at(&rank.0, context, path)))
        .ok_or_else(overflow)?
        .ok_or_else(|| PyValueError::new_err("path does not point to a beta redex"))?;
    rank_to_py(py, out)
}

#[pyfunction]
#[pyo3(signature = (rank, context=0))]
fn successors(py: Python<'_>, rank: PyRank, context: u64) -> PyResult<Vec<(String, Py<PyAny>)>> {
    let pairs = py
        .allow_threads(|| ENGINE.with_borrow_mut(|e| e.successors(&rank.0, context)))
        .ok_or_else(overflow)?;
    pairs
        .into_iter()
        .map(|(p, y)| Ok((p, rank_to_py(py, y)?)))
        .collect()
}

#[pyfunction]
#[pyo3(signature = (input, context=0, steps=10_000, nodes=100_000))]
fn tree(
    py: Python<'_>,
    input: Flat,
    context: u64,
    steps: u64,
    nodes: u64,
) -> PyResult<(&'static str, Flat, u64)> {
    let mut t: Vec<Node> = Vec::with_capacity(input.len());
    let mut parents: Vec<(usize, u64)> = Vec::new();
    let mut depth = Some(context);
    for (k, v) in input {
        let d = depth
            .ok_or_else(|| PyValueError::new_err("excess nodes in flat tree"))?
            .checked_add(k)
            .ok_or_else(overflow)?;
        let i = t.len();
        t.push(Node {
            k,
            v: v.unwrap_or(APP),
            right: 0,
        });
        if let Some(level) = v {
            if level >= d {
                return Err(PyValueError::new_err("variable level out of scope"));
            }
            depth = parents.pop().map(|(index, outer)| {
                t[index].right = i + 1;
                outer
            });
        } else {
            parents.push((i, d));
            depth = Some(d);
        }
    }
    if depth.is_some() {
        return Err(PyValueError::new_err("incomplete flat tree"));
    }
    let limits = Limits {
        context,
        steps,
        nodes,
    };
    let (status, k, out) = py
        .allow_threads(|| {
            ENGINE.with_borrow_mut(|e| {
                let mut out = Vec::new();
                let (s, k) = e.normalize_tree(&t, limits, &mut out)?;
                Some((s, k, out))
            })
        })
        .ok_or_else(overflow)?;
    Ok((
        status_label(status),
        if status == Status::Normal {
            to_flat(&out)
        } else {
            Vec::new()
        },
        k,
    ))
}

#[pyfunction]
#[pyo3(signature = (rank, context=0, work=5000))]
fn normalize_dag(
    py: Python<'_>,
    rank: PyRank,
    context: u64,
    work: usize,
) -> PyResult<Option<DagTuple>> {
    let Some(res) =
        py.allow_threads(|| ENGINE.with_borrow_mut(|e| e.normalize_dag(&rank.0, context, work)))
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

#[pyfunction(name = "bench")]
#[pyo3(signature = (ranks, repeat, mode="lid"))]
fn benchmark(
    py: Python<'_>,
    ranks: Vec<PyRank>,
    repeat: usize,
    mode: &str,
) -> PyResult<(Vec<u128>, Vec<NormRow>)> {
    if !matches!(mode, "tree" | "plain" | "lid") || repeat == 0 {
        return Err(PyValueError::new_err(
            "invalid benchmark mode or repeat count",
        ));
    }
    let limits = Limits {
        context: 0,
        steps: 10_000,
        nodes: 100_000,
    };
    let (times, rows): (Vec<u128>, Vec<ResultRow>) = py.allow_threads(|| -> PyResult<_> {
        let mut times = Vec::with_capacity(repeat);
        let mut engine = Engine::default();
        let mut rows = Vec::with_capacity(ranks.len());
        if mode == "tree" {
            let mut trees = Vec::with_capacity(ranks.len());
            for r in &ranks {
                let mut t = Vec::new();
                r.0.decode(0, &mut t).ok_or_else(overflow)?;
                trees.push((t, Vec::new(), 0u64));
            }
            for j in 0..=repeat {
                let now = Instant::now();
                for (t, out, steps) in &mut trees {
                    let (s, k) = engine.normalize_tree(t, limits, out).ok_or_else(overflow)?;
                    if s != Status::Normal {
                        return Err(PyValueError::new_err(
                            "benchmark case did not normalize within budget",
                        ));
                    }
                    *steps = k;
                }
                let elapsed = now.elapsed().as_nanos();
                if j > 0 {
                    times.push(elapsed);
                }
                std::hint::black_box(&trees);
            }
            for (_, out, steps) in trees {
                let y = lid::encode(&out, 0).ok_or_else(overflow)?;
                rows.push(ResultRow {
                    status: Status::Normal,
                    rank: Some(y),
                    steps,
                });
            }
        } else {
            for j in 0..=repeat {
                rows.clear();
                let now = Instant::now();
                for r in &ranks {
                    let row = if mode == "lid" {
                        engine.normalize(&r.0, limits)
                    } else {
                        engine.plain(&r.0, limits)
                    }
                    .ok_or_else(overflow)?;
                    rows.push(row);
                }
                let elapsed = now.elapsed().as_nanos();
                if j > 0 {
                    times.push(elapsed);
                }
                std::hint::black_box(&rows);
            }
        }
        Ok((times, rows))
    })?;
    let py_rows = rows
        .into_iter()
        .map(|r| row_to_py(py, r))
        .collect::<PyResult<_>>()?;
    Ok((times, py_rows))
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<Prepared>()?;
    m.add_function(wrap_pyfunction!(blc_to_lid, m)?)?;
    m.add_function(wrap_pyfunction!(lid_to_blc, m)?)?;
    m.add_function(wrap_pyfunction!(normalize_blc, m)?)?;
    m.add_function(wrap_pyfunction!(normalize, m)?)?;
    m.add_function(wrap_pyfunction!(step, m)?)?;
    m.add_function(wrap_pyfunction!(reduce_at, m)?)?;
    m.add_function(wrap_pyfunction!(successors, m)?)?;
    m.add_function(wrap_pyfunction!(tree, m)?)?;
    m.add_function(wrap_pyfunction!(normalize_dag, m)?)?;
    m.add_function(wrap_pyfunction!(benchmark, m)?)?;
    Ok(())
}
