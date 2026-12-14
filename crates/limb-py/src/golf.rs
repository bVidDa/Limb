//! Certified pure-β compression bindings (`golf_lam`, `golf_blc`, `golf_lid`).

use crate::{overflow, rank_to_py, PyRank};
use limb_codec::{blc, lambda};
use limb_index::golf::{golf_rank, golf_tree, GolfConfig, GolfResult, Metric};
use num_bigint::BigUint;
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::PyDict;

fn parse_metric(metric: &str) -> PyResult<Metric> {
    match metric {
        "blc" => Ok(Metric::Blc),
        "lid" => Ok(Metric::Lid),
        "nodes" => Ok(Metric::Nodes),
        _ => Err(PyValueError::new_err(
            "metric must be 'blc', 'lid', or 'nodes'",
        )),
    }
}

fn make_config(metric: &str, enable_au: bool, synth_stop: u64) -> PyResult<GolfConfig> {
    Ok(GolfConfig {
        metric: parse_metric(metric)?,
        enable_au,
        synth_stop,
        ..GolfConfig::default()
    })
}

fn golf_to_py(py: Python<'_>, res: GolfResult) -> PyResult<Py<PyDict>> {
    let saved = if res.metric_before >= res.metric_after {
        &res.metric_before - &res.metric_after
    } else {
        BigUint::ZERO
    };
    let best_blc = blc::format_blc(&res.best_tree).unwrap_or_default();
    let best_lam = lambda::format_lam(&res.best_tree);

    let d = PyDict::new(py);
    d.set_item("metric", res.metric.as_str())?;
    d.set_item("strategy", res.strategy)?;
    d.set_item("input_lid", rank_to_py(py, res.input_rank)?)?;
    d.set_item("best_lid", rank_to_py(py, res.best_rank)?)?;
    d.set_item("metric_before", res.metric_before)?;
    d.set_item("metric_after", res.metric_after)?;
    d.set_item("saved", saved)?;
    d.set_item("blc_before", res.blc_before)?;
    d.set_item("blc_after", res.blc_after)?;
    d.set_item("nodes_before", res.nodes_before)?;
    d.set_item("nodes_after", res.nodes_after)?;
    d.set_item("best_blc", best_blc)?;
    d.set_item("best_lam", best_lam)?;
    d.set_item("link", res.link)?;
    Ok(d.unbind())
}

#[pyfunction]
#[pyo3(signature = (src, metric="blc", enable_au=false, synth_stop=8192, prelude=false))]
fn golf_lam(
    py: Python<'_>,
    src: &str,
    metric: &str,
    enable_au: bool,
    synth_stop: u64,
    prelude: bool,
) -> PyResult<Py<PyDict>> {
    let cfg = make_config(metric, enable_au, synth_stop)?;
    let tree = py
        .allow_threads(|| {
            if prelude {
                lambda::parse_lam_with_prelude(src)
            } else {
                lambda::parse_lam(src)
            }
        })
        .map_err(|e| PyValueError::new_err(e.to_string()))?;
    let res = py
        .allow_threads(|| golf_tree(&tree, &cfg))
        .ok_or_else(overflow)?;
    golf_to_py(py, res)
}

#[pyfunction]
#[pyo3(signature = (bits, metric="blc", enable_au=false, synth_stop=8192))]
fn golf_blc(
    py: Python<'_>,
    bits: &str,
    metric: &str,
    enable_au: bool,
    synth_stop: u64,
) -> PyResult<Py<PyDict>> {
    let cfg = make_config(metric, enable_au, synth_stop)?;
    let tree =
        blc::parse_blc(bits).ok_or_else(|| PyValueError::new_err("invalid BLC bitstring"))?;
    let res = py
        .allow_threads(|| golf_tree(&tree, &cfg))
        .ok_or_else(overflow)?;
    golf_to_py(py, res)
}

#[pyfunction]
#[pyo3(signature = (rank, metric="blc", enable_au=false, synth_stop=8192))]
fn golf_lid(
    py: Python<'_>,
    rank: PyRank,
    metric: &str,
    enable_au: bool,
    synth_stop: u64,
) -> PyResult<Py<PyDict>> {
    let cfg = make_config(metric, enable_au, synth_stop)?;
    let res = py
        .allow_threads(|| golf_rank(&rank.0, &cfg))
        .ok_or_else(overflow)?;
    golf_to_py(py, res)
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(golf_lam, m)?)?;
    m.add_function(wrap_pyfunction!(golf_blc, m)?)?;
    m.add_function(wrap_pyfunction!(golf_lid, m)?)?;
    Ok(())
}
