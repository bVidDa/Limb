//! PyO3 native extension (`limb._native`) exposing the full `limb` core to Python.

mod ait;
mod batch;
mod eval;
mod families;
mod golf;
mod grammar;
mod index;
mod lambda;
mod prove;
mod prove_tree;

use limb_codec::{Rank, ResultRow, Status};
use limb_eval::Engine;
use num_bigint::BigUint;
use pyo3::exceptions::{PyOverflowError, PyTypeError, PyValueError};
use pyo3::prelude::*;
use pyo3::types::{PyBool, PyInt, PyString};
use pyo3::IntoPyObjectExt;
use std::cell::RefCell;

pub(crate) const MAX_BLOCK_LEN: usize = 1 << 20;

thread_local! {
    pub(crate) static ENGINE: RefCell<Engine> = RefCell::new(Engine::default());
}

pub(crate) type NormRow = (&'static str, Option<Py<PyAny>>, u64);
pub(crate) type BatchRow = (Py<PyString>, Option<Py<PyAny>>, u64);

/// Wrapper around `limb_codec::Rank` implementing strict Python `int` extraction
/// (rejecting `bool` with `TypeError` and negative integers with `ValueError`).
pub(crate) struct PyRank(pub Rank);

impl<'py> FromPyObject<'py> for PyRank {
    fn extract_bound(v: &Bound<'py, PyAny>) -> PyResult<Self> {
        if v.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err("rank must be an int, not bool"));
        }
        if let Ok(n) = v.extract::<u64>() {
            return Ok(Self(Rank::Small(n)));
        }
        if v.is_instance_of::<PyInt>() {
            return v
                .extract::<BigUint>()
                .map(|n| Self(Rank::from(n)))
                .map_err(|_| PyValueError::new_err("rank must be non-negative"));
        }
        Err(PyTypeError::new_err("rank must be a non-negative int"))
    }
}

pub(crate) fn overflow() -> PyErr {
    PyOverflowError::new_err("depth or integer overflow in native engine")
}

pub(crate) fn check_block_len(len: usize) -> PyResult<()> {
    if len > MAX_BLOCK_LEN {
        return Err(PyValueError::new_err(
            "block length exceeds maximum (1048576)",
        ));
    }
    Ok(())
}

pub(crate) fn status_label(status: Status) -> &'static str {
    match status {
        Status::Normal => "normal",
        Status::Steps => "steps",
        Status::Nodes => "nodes",
        Status::Cycle => "cycle",
    }
}

pub(crate) fn status_names(py: Python<'_>) -> [Py<PyString>; 4] {
    [Status::Normal, Status::Steps, Status::Nodes, Status::Cycle]
        .map(|s| PyString::new(py, status_label(s)).unbind())
}

pub(crate) fn rank_to_py(py: Python<'_>, r: Rank) -> PyResult<Py<PyAny>> {
    match r {
        Rank::Small(n) => n.into_py_any(py),
        Rank::Big(n) => n.into_py_any(py),
    }
}

pub(crate) fn row_to_py(py: Python<'_>, r: ResultRow) -> PyResult<NormRow> {
    Ok((
        status_label(r.status),
        r.rank.map(|n| rank_to_py(py, n)).transpose()?,
        r.steps,
    ))
}

pub(crate) fn pack_rows(py: Python<'_>, rows: Vec<ResultRow>) -> PyResult<Vec<BatchRow>> {
    let names = status_names(py);
    rows.into_iter()
        .map(|r| {
            Ok((
                names[r.status as usize].clone_ref(py),
                r.rank.map(|n| rank_to_py(py, n)).transpose()?,
                r.steps,
            ))
        })
        .collect()
}

/// Strict non-negative arbitrary-precision integer extractor rejecting `bool` (`TypeError`)
/// and negative ints (`ValueError`).
pub(crate) struct StrictBigUint(pub BigUint);

impl<'py> FromPyObject<'py> for StrictBigUint {
    fn extract_bound(v: &Bound<'py, PyAny>) -> PyResult<Self> {
        if v.is_instance_of::<PyBool>() {
            return Err(PyTypeError::new_err("value must be an int, not bool"));
        }
        if v.is_instance_of::<PyInt>() {
            return v
                .extract::<BigUint>()
                .map(Self)
                .map_err(|_| PyValueError::new_err("value must be non-negative"));
        }
        Err(PyTypeError::new_err("value must be a non-negative int"))
    }
}

#[pymodule]
fn _native(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add("__version__", env!("CARGO_PKG_VERSION"))?;
    eval::register(m)?;
    batch::register(m)?;
    families::register(m)?;
    grammar::register(m)?;
    prove::register(m)?;
    index::register(m)?;
    lambda::register(m)?;
    ait::register(m)?;
    golf::register(m)?;
    prove_tree::register(m)?;
    Ok(())
}
