//! High-throughput interval normalization, census counting, scanning, and first-step batches.

use crate::{check_block_len, overflow, pack_rows, rank_to_py, status_names, BatchRow};
use limb_codec::Limits;
use limb_eval::batch;
use pyo3::exceptions::{PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyString};

type ScanTuple = ((u64, u64, u64, u64), Vec<(u64, Py<PyString>)>);

struct BatchMode(batch::Mode);

impl<'py> FromPyObject<'py> for BatchMode {
    fn extract_bound(v: &Bound<'py, PyAny>) -> PyResult<Self> {
        if v.is_instance_of::<PyBool>() {
            let parallel = v.extract::<bool>()?;
            return Ok(Self(if parallel {
                batch::Mode::Parallel
            } else {
                batch::Mode::Batch
            }));
        }
        if let Ok(mode) = v.extract::<&str>() {
            let parsed = match mode {
                "plain" => batch::Mode::Plain,
                "lid" => batch::Mode::Lid,
                "batch" => batch::Mode::Batch,
                "parallel" => batch::Mode::Parallel,
                _ => {
                    return Err(PyValueError::new_err(
                        "invalid batch mode; expected 'plain', 'lid', 'batch', or 'parallel'",
                    ))
                }
            };
            return Ok(Self(parsed));
        }
        Err(PyTypeError::new_err("batch mode must be a str or bool"))
    }
}

#[pyfunction]
#[pyo3(signature = (start, len, context=0, steps=256, nodes=4096))]
fn interval(
    py: Python<'_>,
    start: u64,
    len: usize,
    context: u64,
    steps: u64,
    nodes: u64,
) -> PyResult<Vec<BatchRow>> {
    check_block_len(len)?;
    let limits = Limits {
        context,
        steps,
        nodes,
    };
    let rows = py
        .allow_threads(|| batch::interval(start, len, limits))
        .ok_or_else(overflow)?;
    pack_rows(py, rows)
}

#[pyfunction]
#[pyo3(signature = (start, len, steps=256, nodes=4096, parallel=true, context=0))]
fn scan(
    py: Python<'_>,
    start: u64,
    len: usize,
    steps: u64,
    nodes: u64,
    parallel: bool,
    context: u64,
) -> PyResult<ScanTuple> {
    check_block_len(len)?;
    let limits = Limits {
        context,
        steps,
        nodes,
    };
    let res = py
        .allow_threads(|| batch::scan(start, len, limits, parallel))
        .ok_or_else(overflow)?;
    let names = status_names(py);
    let [a, b, c, d] = res.counts;
    let exceptions = res
        .exceptions
        .into_iter()
        .map(|(id, status)| (id, names[status as usize].clone_ref(py)))
        .collect();
    Ok(((a, b, c, d), exceptions))
}

#[pyfunction]
#[pyo3(signature = (start, len, context=0))]
fn first_steps(
    py: Python<'_>,
    start: u64,
    len: usize,
    context: u64,
) -> PyResult<Vec<Option<Py<PyAny>>>> {
    check_block_len(len)?;
    let rows = py
        .allow_threads(|| batch::first_steps(start, len, context))
        .ok_or_else(overflow)?;
    rows.into_iter()
        .map(|v| v.map(|n| rank_to_py(py, n)).transpose())
        .collect()
}

#[pyfunction]
#[pyo3(signature = (start, len, steps=256, nodes=4096, mode=None))]
fn counts(
    py: Python<'_>,
    start: u64,
    len: usize,
    steps: u64,
    nodes: u64,
    mode: Option<BatchMode>,
) -> PyResult<(u64, u64, u64, u64)> {
    let limits = Limits {
        context: 0,
        steps,
        nodes,
    };
    let m = mode.map_or(batch::Mode::Parallel, |b| b.0);
    let [a, b, c, d] = py
        .allow_threads(|| batch::counts(start, len, limits, m))
        .ok_or_else(overflow)?;
    Ok((a, b, c, d))
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(interval, m)?)?;
    m.add_function(wrap_pyfunction!(scan, m)?)?;
    m.add_function(wrap_pyfunction!(first_steps, m)?)?;
    m.add_function(wrap_pyfunction!(counts, m)?)?;
    Ok(())
}
