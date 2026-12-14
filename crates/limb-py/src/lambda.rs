//! Lambda parser, pure-β prelude codecs, pretty-printers, Tromp boxchar diagrams, and size metrics.

use crate::StrictBigUint;
use limb_codec::boxchar::{self as boxchar_mod, Charset, DiagramStyle, DEFAULT_MAX_CELLS};
use limb_codec::{blc, lambda, prelude, Node};
use num_bigint::BigUint;
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;

fn parse_blc_err(bits: &str) -> PyResult<Vec<Node>> {
    blc::parse_blc(bits).ok_or_else(|| PyValueError::new_err("invalid BLC bitstring"))
}

fn format_blc_err(tree: &[Node]) -> PyResult<String> {
    blc::format_blc(tree).ok_or_else(|| PyValueError::new_err("failed to format BLC"))
}

#[pyfunction]
fn parse_lam(py: Python<'_>, src: &str) -> PyResult<String> {
    let tree = py
        .allow_threads(|| lambda::parse_lam(src))
        .map_err(|e| PyValueError::new_err(e.to_string()))?;
    format_blc_err(&tree)
}

#[pyfunction]
fn parse_lam_prelude(py: Python<'_>, src: &str) -> PyResult<String> {
    let tree = py
        .allow_threads(|| lambda::parse_lam_with_prelude(src))
        .map_err(|e| PyValueError::new_err(e.to_string()))?;
    format_blc_err(&tree)
}

#[pyfunction]
fn format_lam(py: Python<'_>, bits: &str) -> PyResult<String> {
    let tree = parse_blc_err(bits)?;
    Ok(py.allow_threads(|| lambda::format_lam(&tree)))
}

#[pyfunction]
fn format_db(py: Python<'_>, bits: &str) -> PyResult<String> {
    let tree = parse_blc_err(bits)?;
    Ok(py.allow_threads(|| lambda::format_db(&tree)))
}

#[pyfunction]
#[pyo3(signature = (bits, style="standard", charset="unicode", max_cells=DEFAULT_MAX_CELLS))]
fn boxchar(
    py: Python<'_>,
    bits: &str,
    style: &str,
    charset: &str,
    max_cells: usize,
) -> PyResult<String> {
    let dstyle = match style {
        "standard" => DiagramStyle::Standard,
        "alt" => DiagramStyle::Alt,
        _ => return Err(PyValueError::new_err("style must be 'standard' or 'alt'")),
    };
    let cs = match charset {
        "unicode" => Charset::Unicode,
        "ascii" => Charset::Ascii,
        _ => {
            return Err(PyValueError::new_err(
                "charset must be 'unicode' or 'ascii'",
            ))
        }
    };
    let tree = parse_blc_err(bits)?;
    py.allow_threads(|| boxchar_mod::render_with_limit(&tree, dstyle, cs, max_cells))
        .ok_or_else(|| PyValueError::new_err("diagram canvas exceeds max_cells or invalid tree"))
}

#[pyfunction]
fn blc_bit_len(bits: &str) -> PyResult<usize> {
    let tree = parse_blc_err(bits)?;
    Ok(lambda::blc_bit_len(&tree))
}

#[pyfunction]
fn ast_nodes(bits: &str) -> PyResult<usize> {
    let tree = parse_blc_err(bits)?;
    Ok(lambda::ast_nodes(&tree))
}

#[pyfunction]
fn encode_church(py: Python<'_>, n: StrictBigUint) -> PyResult<String> {
    let tree = py
        .allow_threads(|| prelude::encode_church(&n.0))
        .ok_or_else(|| PyValueError::new_err("Church numeral exceeds MAX_PRELUDE_NODES"))?;
    format_blc_err(&tree)
}

#[pyfunction]
fn decode_church(py: Python<'_>, bits: &str) -> PyResult<Option<BigUint>> {
    let tree = parse_blc_err(bits)?;
    Ok(py.allow_threads(|| prelude::decode_church(&tree)))
}

#[pyfunction]
fn encode_bool(value: bool) -> PyResult<String> {
    format_blc_err(&prelude::encode_bool(value))
}

#[pyfunction]
fn decode_bool(bits: &str) -> PyResult<Option<bool>> {
    let tree = parse_blc_err(bits)?;
    Ok(prelude::decode_bool(&tree))
}

#[pyfunction]
fn encode_bin_nat(py: Python<'_>, n: StrictBigUint) -> PyResult<String> {
    let tree = py
        .allow_threads(|| prelude::encode_bin_nat(&n.0))
        .ok_or_else(|| PyValueError::new_err("BinNat exceeds MAX_PRELUDE_NODES"))?;
    format_blc_err(&tree)
}

#[pyfunction]
fn decode_bin_nat(py: Python<'_>, bits: &str) -> PyResult<Option<BigUint>> {
    let tree = parse_blc_err(bits)?;
    Ok(py.allow_threads(|| prelude::decode_bin_nat(&tree)))
}

#[pyfunction]
fn encode_pair(py: Python<'_>, first: &str, second: &str) -> PyResult<String> {
    let a = parse_blc_err(first)?;
    let b = parse_blc_err(second)?;
    let pair = py
        .allow_threads(|| prelude::encode_pair(&a, &b))
        .ok_or_else(|| PyValueError::new_err("pair exceeds MAX_PRELUDE_NODES or invalid tree"))?;
    format_blc_err(&pair)
}

#[pyfunction]
fn decode_pair(py: Python<'_>, bits: &str) -> PyResult<Option<(String, String)>> {
    let tree = parse_blc_err(bits)?;
    let Some((a, b)) = py.allow_threads(|| prelude::decode_pair(&tree)) else {
        return Ok(None);
    };
    Ok(Some((format_blc_err(&a)?, format_blc_err(&b)?)))
}

#[pyfunction]
fn encode_list(py: Python<'_>, items: Vec<String>) -> PyResult<String> {
    let parsed = py
        .allow_threads(|| -> Option<Vec<Node>> {
            let mut owned = Vec::with_capacity(items.len());
            for s in &items {
                owned.push(blc::parse_blc(s)?);
            }
            let refs: Vec<&[Node]> = owned.iter().map(Vec::as_slice).collect();
            prelude::encode_list(&refs)
        })
        .ok_or_else(|| {
            PyValueError::new_err("invalid BLC element or list exceeds MAX_PRELUDE_NODES")
        })?;
    format_blc_err(&parsed)
}

#[pyfunction]
fn decode_list(py: Python<'_>, bits: &str) -> PyResult<Option<Vec<String>>> {
    let tree = parse_blc_err(bits)?;
    let Some(items) = py.allow_threads(|| prelude::decode_list(&tree)) else {
        return Ok(None);
    };
    items
        .into_iter()
        .map(|elem| format_blc_err(&elem))
        .collect::<PyResult<Vec<_>>>()
        .map(Some)
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(parse_lam, m)?)?;
    m.add_function(wrap_pyfunction!(parse_lam_prelude, m)?)?;
    m.add_function(wrap_pyfunction!(format_lam, m)?)?;
    m.add_function(wrap_pyfunction!(format_db, m)?)?;
    m.add_function(wrap_pyfunction!(boxchar, m)?)?;
    m.add_function(wrap_pyfunction!(blc_bit_len, m)?)?;
    m.add_function(wrap_pyfunction!(ast_nodes, m)?)?;
    m.add_function(wrap_pyfunction!(encode_church, m)?)?;
    m.add_function(wrap_pyfunction!(decode_church, m)?)?;
    m.add_function(wrap_pyfunction!(encode_bool, m)?)?;
    m.add_function(wrap_pyfunction!(decode_bool, m)?)?;
    m.add_function(wrap_pyfunction!(encode_bin_nat, m)?)?;
    m.add_function(wrap_pyfunction!(decode_bin_nat, m)?)?;
    m.add_function(wrap_pyfunction!(encode_pair, m)?)?;
    m.add_function(wrap_pyfunction!(decode_pair, m)?)?;
    m.add_function(wrap_pyfunction!(encode_list, m)?)?;
    m.add_function(wrap_pyfunction!(decode_list, m)?)?;
    Ok(())
}
