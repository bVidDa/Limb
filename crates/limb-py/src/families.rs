//! Compiled multi-step affine reduction families and static catalog bindings.

use crate::{check_block_len, overflow, pack_rows, row_to_py, BatchRow, NormRow, ENGINE};
use limb_arith::{Compiler, Jump, Rule};
use limb_codec::Limits;
use limb_eval::compiled;
use pyo3::exceptions::{PyIndexError, PyValueError};
use pyo3::prelude::*;

type FamilyRow = (Rule, usize, Option<String>, Option<(usize, usize)>);

#[pyclass(frozen, module = "limb._native")]
struct CompiledFamilies(Compiler);

#[pymethods]
impl CompiledFamilies {
    #[new]
    fn new(py: Python<'_>, limit: u64, depth: usize, max_rules: usize) -> PyResult<Self> {
        py.allow_threads(|| Compiler::new(limit, depth, max_rules))
            .map(Self)
            .map_err(PyValueError::new_err)
    }

    fn __len__(&self) -> usize {
        self.0.families().len()
    }

    #[getter]
    fn truncated(&self) -> bool {
        self.0.truncated()
    }

    fn family(&self, id: usize) -> PyResult<FamilyRow> {
        self.0
            .families()
            .get(id)
            .map(|f| (f.rule, f.steps, f.path.clone(), f.parents))
            .ok_or_else(|| PyIndexError::new_err(id))
    }

    fn jump(&self, n: u64, steps: usize) -> Option<Jump> {
        self.0.jump(n, steps)
    }

    fn verify(&self, py: Python<'_>) -> bool {
        py.allow_threads(|| self.0.verify())
    }

    fn coverage(&self, py: Python<'_>, start: u64, len: usize, steps: usize) -> PyResult<usize> {
        py.allow_threads(|| self.0.coverage(start, len, steps))
            .ok_or_else(overflow)
    }

    fn project(
        &self,
        py: Python<'_>,
        start: u64,
        len: usize,
        steps: usize,
    ) -> PyResult<Vec<Option<Jump>>> {
        check_block_len(len)?;
        py.allow_threads(|| self.0.project(start, len, steps))
            .ok_or_else(overflow)
    }

    #[pyo3(signature = (n, steps=256, nodes=4096))]
    fn normalize(&self, py: Python<'_>, n: u64, steps: u64, nodes: u64) -> PyResult<NormRow> {
        let limits = Limits {
            context: 0,
            steps,
            nodes,
        };
        let res = py
            .allow_threads(|| {
                ENGINE.with_borrow_mut(|e| compiled::normalize(&self.0, e, n, limits))
            })
            .ok_or_else(overflow)?;
        row_to_py(py, res)
    }

    #[pyo3(signature = (start, len, steps=256, nodes=4096))]
    fn interval(
        &self,
        py: Python<'_>,
        start: u64,
        len: usize,
        steps: u64,
        nodes: u64,
    ) -> PyResult<Vec<BatchRow>> {
        check_block_len(len)?;
        let limits = Limits {
            context: 0,
            steps,
            nodes,
        };
        let rows = py
            .allow_threads(|| compiled::interval(&self.0, start, len, limits))
            .ok_or_else(overflow)?;
        pack_rows(py, rows)
    }
}

#[pyfunction]
fn catalog() -> Vec<Rule> {
    limb_arith::catalog().to_vec()
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<CompiledFamilies>()?;
    m.add_function(wrap_pyfunction!(catalog, m)?)?;
    Ok(())
}
