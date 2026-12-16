//! Exact Algorithmic Information Theory bindings (`limb-ait`): BLC census, Busy Beaver `BBλ`,
//! certified Chaitin's Omega `Ω_λ`, and Solomonoff / Kolmogorov / Levin distributions.
//!
//! Zero floating-point fields: every `BigUint` and `Q0.128` (`u128`) value is exposed as an
//! exact arbitrary-precision Python `int`.

use limb_ait::{
    bb_range, census_range, certify_omega, solomonoff_distribution, CensusConfig, MAX_BLC_BITS,
};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::PyDict;

fn write_size(out: &Bound<'_, PyDict>, key: &str, rank: &limb_ait::SizeRank) -> PyResult<()> {
    let (value, bound) = limb_ait::bb::size_fields(rank);
    out.set_item(key, value)?;
    if let Some(bound) = bound {
        out.set_item(format!("{key}_bound"), bound)?;
    }
    Ok(())
}

fn check_range(min_bits: usize, max_bits: usize) -> PyResult<()> {
    if min_bits > max_bits || max_bits > MAX_BLC_BITS {
        return Err(PyValueError::new_err(format!(
            "bit range {min_bits}..={max_bits} must satisfy min <= max <= {MAX_BLC_BITS}"
        )));
    }
    Ok(())
}

fn check_max_bits(max_bits: usize) -> PyResult<()> {
    if !(4..=MAX_BLC_BITS).contains(&max_bits) {
        return Err(PyValueError::new_err(format!(
            "max_bits must be in 4..={MAX_BLC_BITS}"
        )));
    }
    Ok(())
}

fn make_cfg(steps: u64, nodes: u64, emit_certs: bool, parallel: bool) -> CensusConfig {
    CensusConfig {
        steps,
        nodes,
        emit_certs,
        parallel,
        ..CensusConfig::default()
    }
}

#[pyfunction]
#[pyo3(signature = (min_bits, max_bits, steps=128, nodes=512, emit_certs=false, parallel=true))]
fn ait_census(
    py: Python<'_>,
    min_bits: usize,
    max_bits: usize,
    steps: u64,
    nodes: u64,
    emit_certs: bool,
    parallel: bool,
) -> PyResult<Py<PyDict>> {
    check_range(min_bits, max_bits)?;
    let cfg = make_cfg(steps, nodes, emit_certs, parallel);
    let report = py.allow_threads(|| census_range(min_bits, max_bits, cfg));

    let out = PyDict::new(py);
    out.set_item("min_bits", min_bits)?;
    out.set_item("max_bits", max_bits)?;
    out.set_item("total_closed", report.total_closed())?;
    out.set_item("total_normal", report.total_normal())?;
    out.set_item("total_divergent", report.total_divergent())?;
    out.set_item("total_open", report.total_open())?;
    out.set_item("total_beta_steps", report.total_beta_steps())?;

    let mut rows = Vec::with_capacity(report.rows.len());
    for r in &report.rows {
        let d = PyDict::new(py);
        d.set_item("bits", r.bits)?;
        d.set_item("closed", r.closed)?;
        d.set_item("normal", r.normal)?;
        d.set_item("normal_bypass", r.normal_bypass)?;
        d.set_item("normal_phase_b", r.normal_phase_b)?;
        d.set_item("divergent", r.divergent)?;
        d.set_item("divergent_table", r.divergent_table)?;
        d.set_item("divergent_periodic", r.divergent_periodic)?;
        d.set_item("divergent_route", r.divergent_route)?;
        d.set_item("open", r.open)?;
        d.set_item("beta_steps", r.beta_steps)?;
        write_size(&d, "max_nf_bits", &r.max_nf_rank)?;
        d.set_item("max_nf_witness", &r.max_nf_witness)?;
        d.set_item("max_nf_symbol", r.max_nf_symbol.as_deref())?;
        rows.push(d);
    }
    out.set_item("rows", rows)?;
    out.set_item("cert_count", report.total_certs())?;
    let certs_text = emit_certs.then(|| report.format_lean_certs());
    out.set_item("certs_text", certs_text)?;
    out.set_item("open_blc", &report.open_blc)?;
    Ok(out.unbind())
}

#[pyfunction]
#[pyo3(signature = (min_bits, max_bits, steps=128, nodes=512, parallel=true))]
fn ait_bb(
    py: Python<'_>,
    min_bits: usize,
    max_bits: usize,
    steps: u64,
    nodes: u64,
    parallel: bool,
) -> PyResult<Vec<Py<PyDict>>> {
    check_range(min_bits, max_bits)?;
    let cfg = make_cfg(steps, nodes, false, parallel);
    let entries = py.allow_threads(|| bb_range(min_bits, max_bits, cfg));
    entries
        .into_iter()
        .map(|e| {
            let d = PyDict::new(py);
            d.set_item("bits", e.bits)?;
            d.set_item("closed", e.closed)?;
            d.set_item("open", e.open)?;
            write_size(&d, "bb_bits", &e.bb_rank)?;
            write_size(&d, "cumulative_max", &e.cumulative_rank)?;
            d.set_item("witness_blc", e.witness_blc)?;
            d.set_item("symbol", e.symbol)?;
            Ok(d.unbind())
        })
        .collect()
}

#[pyfunction]
#[pyo3(signature = (max_bits=30, steps=128, nodes=512, parallel=true))]
fn ait_omega(
    py: Python<'_>,
    max_bits: usize,
    steps: u64,
    nodes: u64,
    parallel: bool,
) -> PyResult<Py<PyDict>> {
    check_max_bits(max_bits)?;
    let cfg = make_cfg(steps, nodes, false, parallel);
    let cert = py.allow_threads(|| certify_omega(max_bits, cfg));

    let out = PyDict::new(py);
    out.set_item("max_bits", cert.max_bits)?;
    out.set_item("q_bits", 128u32)?;
    out.set_item("k_closed_lo_q128", cert.k_closed_lo)?;
    out.set_item("k_closed_hi_q128", cert.k_closed_hi)?;
    out.set_item("census_normal_q128", cert.census_normal_q128)?;
    out.set_item("census_divergent_q128", cert.census_divergent_q128)?;
    out.set_item("census_open", cert.census_open)?;
    out.set_item("structural_total_lo_q128", cert.structural_total_lo_q128)?;
    out.set_item("structural_prefix_q128", cert.structural_prefix_q128)?;
    out.set_item("structural_tail_lo_q128", cert.structural_tail_lo_q128)?;
    out.set_item(
        "div_structural_total_lo_q128",
        cert.div_structural_total_lo_q128,
    )?;
    out.set_item(
        "div_structural_prefix_q128",
        cert.div_structural_prefix_q128,
    )?;
    out.set_item(
        "div_structural_tail_lo_q128",
        cert.div_structural_tail_lo_q128,
    )?;
    out.set_item("lower_q128", cert.lower_q128)?;
    out.set_item("upper_q128", cert.upper_q128)?;
    out.set_item("lower_decimal", cert.lower_decimal(38))?;
    out.set_item("upper_decimal", cert.upper_decimal(38))?;
    out.set_item("lower_binary", cert.lower_binary(64))?;
    out.set_item("upper_binary", cert.upper_binary(64))?;
    out.set_item("certified_binary", cert.certified_binary)?;
    out.set_item("certified_digits", cert.certified_digits)?;
    Ok(out.unbind())
}

#[pyfunction]
#[pyo3(signature = (max_bits, top_k=20, steps=128, nodes=512, parallel=true))]
fn ait_solomonoff(
    py: Python<'_>,
    max_bits: usize,
    top_k: usize,
    steps: u64,
    nodes: u64,
    parallel: bool,
) -> PyResult<Py<PyDict>> {
    if !(4..=limb_ait::solomonoff::MAX_SOLOMONOFF_BITS).contains(&max_bits) {
        return Err(PyValueError::new_err(format!(
            "max_bits must be in 4..={} for solomonoff (got {max_bits})",
            limb_ait::solomonoff::MAX_SOLOMONOFF_BITS
        )));
    }
    let cfg = make_cfg(steps, nodes, false, parallel);
    let report = py.allow_threads(|| solomonoff_distribution(max_bits, top_k, cfg));

    let out = PyDict::new(py);
    out.set_item("max_bits", report.max_bits)?;
    out.set_item("q_bits", 128u32)?;
    out.set_item("total_programs", report.total_programs)?;
    out.set_item("total_normal", report.total_normal)?;
    out.set_item("total_distinct", report.total_distinct)?;
    out.set_item("total_mass_q128", report.total_mass_q128)?;
    out.set_item("compressed_count", report.compressed_count)?;

    let mut entries = Vec::with_capacity(report.entries.len());
    for e in report.entries {
        let ratio = e.prior_ratio();
        let d = PyDict::new(py);
        d.set_item("nf_blc", e.nf_blc)?;
        d.set_item("nf_bits", e.nf_bits)?;
        d.set_item("k_bits", e.k_bits)?;
        d.set_item("min_program_blc", e.min_program_blc)?;
        d.set_item("count", e.count)?;
        d.set_item("prior_q128", e.prior_q128)?;
        d.set_item("prior_num", ratio.num)?;
        d.set_item("prior_den", ratio.den)?;
        d.set_item("speed_prior_lo_q128", e.speed_prior_lo_q128)?;
        d.set_item("speed_prior_hi_q128", e.speed_prior_hi_q128)?;
        d.set_item("min_levin_kt", e.min_levin_kt)?;
        entries.push(d);
    }
    out.set_item("entries", entries)?;
    Ok(out.unbind())
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(ait_census, m)?)?;
    m.add_function(wrap_pyfunction!(ait_bb, m)?)?;
    m.add_function(wrap_pyfunction!(ait_omega, m)?)?;
    m.add_function(wrap_pyfunction!(ait_solomonoff, m)?)?;
    Ok(())
}
