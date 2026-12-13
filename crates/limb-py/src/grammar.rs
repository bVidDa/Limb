//! Compact normal-form tree grammars, symbolic iteration towers, and equivalence classification.

use crate::{PyRank, ENGINE};
use limb_codec::Rank;
use limb_eval::grammar::{self, Budget, Normal, Rule, Symbol};
use num_bigint::BigUint;
use pyo3::prelude::*;
use pyo3::types::PyTuple;
use pyo3::IntoPyObjectExt;

type ClassRow = (
    usize,
    bool,
    &'static str,
    Option<BigUint>,
    Option<BigUint>,
    Option<BigUint>,
    Option<BigUint>,
    usize,
    usize,
    Option<String>,
);

#[pyclass(frozen, module = "limb._native")]
struct CompactNormal(Normal);

#[pymethods]
impl CompactNormal {
    #[getter]
    fn nodes(&self) -> BigUint {
        self.0.nodes.clone()
    }

    #[getter]
    fn height(&self) -> BigUint {
        self.0.height.clone()
    }

    #[getter]
    fn binders(&self) -> BigUint {
        self.0.binders.clone()
    }

    #[getter]
    fn steps(&self) -> Option<BigUint> {
        self.0.steps.clone()
    }

    #[getter]
    fn work(&self) -> usize {
        self.0.work
    }

    #[getter]
    fn method(&self) -> &'static str {
        self.0.method
    }

    #[getter]
    fn context(&self) -> u64 {
        self.0.context
    }

    #[getter]
    fn rule_count(&self) -> usize {
        self.0.rules().len()
    }

    #[pyo3(signature = (length=1200, *, max_work=1_000_000))]
    fn prefix(&self, py: Python<'_>, length: usize, max_work: usize) -> Option<Vec<u64>> {
        py.allow_threads(|| self.0.prefix(length, max_work))
    }

    #[pyo3(signature = (path, *, max_work=1_000_000))]
    fn token(&self, py: Python<'_>, path: &str, max_work: usize) -> Option<u64> {
        py.allow_threads(|| self.0.token(path, max_work))
    }

    #[pyo3(signature = (path, *, max_work=1_000_000))]
    fn subtree(
        &self,
        py: Python<'_>,
        path: &str,
        max_work: usize,
    ) -> Option<(BigUint, BigUint, BigUint)> {
        py.allow_threads(|| self.0.subtree(path, max_work))
    }

    #[pyo3(signature = (level, *, modulus=None, max_work=1_000_000))]
    fn variable_count(
        &self,
        py: Python<'_>,
        level: u64,
        modulus: Option<u64>,
        max_work: usize,
    ) -> Option<BigUint> {
        py.allow_threads(|| self.0.variable_count(level, modulus, max_work))
    }

    #[pyo3(signature = (path, *, modulus=None, max_work=1_000_000))]
    fn binder_count(
        &self,
        py: Python<'_>,
        path: &str,
        modulus: Option<u64>,
        max_work: usize,
    ) -> Option<BigUint> {
        py.allow_threads(|| self.0.binder_count(path, modulus, max_work))
    }

    fn rules(&self, py: Python<'_>) -> PyResult<Vec<Py<PyAny>>> {
        self.0
            .rules()
            .iter()
            .map(|r| match r {
                Rule::Var(i) => ("v", *i).into_py_any(py),
                Rule::Param(i) => ("p", *i).into_py_any(py),
                Rule::Lam(b) => ("l", *b).into_py_any(py),
                Rule::App(f, x) => ("a", *f, *x).into_py_any(py),
                Rule::Rep(k, f, x) => ("r", *k, *f, *x).into_py_any(py),
                Rule::Call(b, args) => {
                    let mut row = Vec::with_capacity(args.len() + 2);
                    row.push("c".into_py_any(py)?);
                    row.push(b.into_py_any(py)?);
                    for &a in args {
                        row.push(a.into_py_any(py)?);
                    }
                    PyTuple::new(py, row)?.into_py_any(py)
                }
            })
            .collect()
    }
}

#[pyclass(frozen, module = "limb._native")]
struct Symbolic(Symbol, usize);

#[pymethods]
impl Symbolic {
    #[getter]
    fn label(&self) -> String {
        self.0.label()
    }

    #[getter]
    fn work(&self) -> usize {
        self.1
    }

    #[getter]
    fn is_church(&self) -> bool {
        self.0.template().is_none()
    }

    #[getter]
    fn seed(&self) -> Option<u64> {
        self.0.seed()
    }

    #[getter]
    fn bits_lower_bound(&self) -> u64 {
        self.0.count().bits_lower_bound()
    }

    #[getter]
    fn formula_size(&self) -> usize {
        self.0.count().size()
    }

    #[pyo3(signature = (*, max_bits=65_536))]
    fn value(&self, py: Python<'_>, max_bits: u64) -> Option<BigUint> {
        py.allow_threads(|| self.0.count().value(max_bits))
    }

    fn modulo(&self, m: u32) -> Option<u32> {
        self.0.count().modulo(m)
    }

    fn measures_mod(&self, m: u32) -> Option<(u32, u32, u32)> {
        self.0.measures_mod(m)
    }

    fn variable_mod(&self, level: u64, m: u32) -> Option<u32> {
        self.0.variable_mod(level, m)
    }

    fn token(&self, path: &str) -> Option<u64> {
        self.0.token(path)
    }
}

#[pyfunction]
#[pyo3(signature = (rank, context=0, work=320_000, bits=65_536))]
fn normalize_compact(
    py: Python<'_>,
    rank: PyRank,
    context: u64,
    work: usize,
    bits: u64,
) -> Option<CompactNormal> {
    let budget = Budget { work, bits };
    py.allow_threads(|| ENGINE.with_borrow_mut(|e| e.normalize_compact(&rank.0, context, budget)))
        .map(CompactNormal)
}

#[pyfunction]
#[pyo3(signature = (ranks, quotas, bits=65_536, parallel=true))]
fn first_compact(
    py: Python<'_>,
    ranks: Vec<PyRank>,
    quotas: Vec<usize>,
    bits: u64,
    parallel: bool,
) -> Vec<Option<(usize, &'static str)>> {
    let raw: Vec<Rank> = ranks.into_iter().map(|r| r.0).collect();
    py.allow_threads(|| grammar::first_compact(&raw, quotas, bits, parallel))
}

#[pyfunction]
#[pyo3(signature = (ranks, context=0, work=320_000, bits=65_536, length=1200, parallel=true))]
fn classify_compact(
    py: Python<'_>,
    ranks: Vec<PyRank>,
    context: u64,
    work: usize,
    bits: u64,
    length: usize,
    parallel: bool,
) -> Vec<Option<ClassRow>> {
    let raw: Vec<Rank> = ranks.into_iter().map(|r| r.0).collect();
    let budget = Budget { work, bits };
    py.allow_threads(|| grammar::classify(&raw, context, budget, length, parallel))
        .into_iter()
        .map(|opt| {
            opt.map(|r| {
                (
                    r.representative,
                    r.ambiguous,
                    r.method,
                    r.steps,
                    r.nodes,
                    r.binders,
                    r.height,
                    r.rules,
                    r.work,
                    r.symbol.map(|s| s.label()),
                )
            })
        })
        .collect()
}

#[pyfunction]
#[pyo3(signature = (rank, work=8192, bits=65_536))]
fn analyze_symbolic(py: Python<'_>, rank: PyRank, work: usize, bits: u64) -> Option<Symbolic> {
    let budget = Budget { work, bits };
    py.allow_threads(|| ENGINE.with_borrow_mut(|e| e.symbolic(&rank.0, budget)))
        .map(|(sym, cost)| Symbolic(sym, cost))
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<CompactNormal>()?;
    m.add_class::<Symbolic>()?;
    m.add_function(wrap_pyfunction!(normalize_compact, m)?)?;
    m.add_function(wrap_pyfunction!(first_compact, m)?)?;
    m.add_function(wrap_pyfunction!(classify_compact, m)?)?;
    m.add_function(wrap_pyfunction!(analyze_symbolic, m)?)?;
    Ok(())
}
