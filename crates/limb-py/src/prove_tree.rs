//! Arbitrary-term tree prover and direct Stage-5/last-frontier provers (`prove_tree_blc`,
//! `prove_tree_lam`, `find_pattern`, `find_rate`, `find_unitary`, `synth_safe`, `demand_eval`).
//!
//! All five direct provers accept either a strict `u64` LID or a BLC bitstring `str` (with zero
//! `u64` LID ceiling on the BLC path).

use crate::prove::StrictU64;
use limb_codec::{blc, lambda, lid, Node};
use limb_prove::demand_pos::{demand_eval_nodes, prove_normal_demand_nodes, DemandStatus};
use limb_prove::patterns::{self, PatternKind};
use limb_prove::rates;
use limb_prove::synth_safe::{self as synth_mod, SynthCert};
use limb_prove::tables::format_lean_table;
use limb_prove::tree::{prove_tree, TreeCert, TreeProof, TreeProveOpts};
use limb_prove::unitaries::{self, UnitaryKind};
use pyo3::exceptions::PyValueError;
use pyo3::prelude::*;
use pyo3::types::{PyDict, PyString};

enum LidOrBlc {
    Lid(u64),
    Blc(String),
}

impl<'py> FromPyObject<'py> for LidOrBlc {
    fn extract_bound(v: &Bound<'py, PyAny>) -> PyResult<Self> {
        if v.is_instance_of::<PyString>() {
            return Ok(Self::Blc(v.extract::<String>()?));
        }
        Ok(Self::Lid(StrictU64::extract_bound(v)?.0))
    }
}

fn parse_blc_err(bits: &str) -> PyResult<Vec<Node>> {
    blc::parse_blc(bits).ok_or_else(|| PyValueError::new_err("invalid BLC bitstring"))
}

fn lid_blc(lid_rank: u64) -> Option<String> {
    let mut t = Vec::new();
    lid::decode(lid_rank, 0, &mut t)?;
    blc::format_blc(&t)
}

fn tree_proof_to_py(py: Python<'_>, input_blc: String, proof: TreeProof) -> PyResult<Py<PyDict>> {
    let d = PyDict::new(py);
    d.set_item("blc", &input_blc)?;
    match proof {
        TreeProof::Normal {
            steps,
            nf_tree,
            cert,
        } => {
            d.set_item("status", "normal")?;
            d.set_item("steps", steps)?;
            d.set_item("nf_blc", blc::format_blc(&nf_tree).unwrap_or_default())?;
            d.set_item("nf_lam", lambda::format_lam(&nf_tree))?;
            d.set_item("cert_kind", cert.as_ref().map(TreeCert::kind_name))?;
            d.set_item("cert", cert.as_ref().map(|c| c.format_blc(&input_blc)))?;
        }
        TreeProof::NormalSymbolic { symbol, work } => {
            d.set_item("status", "normal_symbolic")?;
            d.set_item("symbol", symbol.label())?;
            d.set_item("work", work)?;
        }
        TreeProof::NormalCompact {
            method,
            rules,
            nodes,
            binders,
            height,
            steps,
            work,
        } => {
            d.set_item("status", "normal_compact")?;
            d.set_item("method", method)?;
            d.set_item("rules", rules)?;
            d.set_item("nodes", nodes)?;
            d.set_item("binders", binders)?;
            d.set_item("height", height)?;
            d.set_item("steps", steps)?;
            d.set_item("work", work)?;
        }
        TreeProof::Divergent { cert } => {
            d.set_item("status", "divergent")?;
            d.set_item("cert_kind", cert.kind_name())?;
            d.set_item("cert", cert.format_blc(&input_blc))?;
        }
        TreeProof::Unknown => {
            d.set_item("status", "unknown")?;
        }
    }
    Ok(d.unbind())
}

#[pyfunction]
#[pyo3(signature = (bits, max_steps=4096, max_nodes=100_000, dev_rounds=3, grammar_work=320_000, deep=false))]
fn prove_tree_blc(
    py: Python<'_>,
    bits: &str,
    max_steps: u64,
    max_nodes: u64,
    dev_rounds: usize,
    grammar_work: usize,
    deep: bool,
) -> PyResult<Py<PyDict>> {
    let tree = parse_blc_err(bits)?;
    let opts = TreeProveOpts {
        max_steps,
        max_nodes,
        dev_rounds,
        grammar_work,
        deep,
        ..TreeProveOpts::default()
    };
    let proof = py.allow_threads(|| prove_tree(&tree, &opts));
    tree_proof_to_py(py, bits.to_owned(), proof)
}

#[pyfunction]
#[pyo3(signature = (src, max_steps=4096, max_nodes=100_000, dev_rounds=3, grammar_work=320_000, deep=false, prelude=false))]
#[allow(clippy::too_many_arguments)]
fn prove_tree_lam(
    py: Python<'_>,
    src: &str,
    max_steps: u64,
    max_nodes: u64,
    dev_rounds: usize,
    grammar_work: usize,
    deep: bool,
    prelude: bool,
) -> PyResult<Py<PyDict>> {
    let tree = py
        .allow_threads(|| {
            if prelude {
                lambda::parse_lam_with_prelude(src)
            } else {
                lambda::parse_lam(src)
            }
        })
        .map_err(|e| PyValueError::new_err(e.to_string()))?;
    let input_blc = blc::format_blc(&tree).unwrap_or_default();
    let opts = TreeProveOpts {
        max_steps,
        max_nodes,
        dev_rounds,
        grammar_work,
        deep,
        ..TreeProveOpts::default()
    };
    let proof = py.allow_threads(|| prove_tree(&tree, &opts));
    tree_proof_to_py(py, input_blc, proof)
}

#[pyfunction]
#[pyo3(signature = (target, deep=false))]
fn find_pattern(py: Python<'_>, target: LidOrBlc, deep: bool) -> PyResult<Option<Py<PyDict>>> {
    let (cert_opt, blc_str) = match target {
        LidOrBlc::Lid(n) => (
            py.allow_threads(|| patterns::find_pattern(n, deep)),
            lid_blc(n),
        ),
        LidOrBlc::Blc(bits) => {
            let tree = parse_blc_err(&bits)?;
            (
                py.allow_threads(|| patterns::find_pattern_nodes(&tree, deep)),
                Some(bits),
            )
        }
    };
    let Some(cert) = cert_opt else {
        return Ok(None);
    };
    let d = PyDict::new(py);
    let kind = match cert.kind {
        PatternKind::Head => "H",
        PatternKind::Recurrence => "R",
    };
    d.set_item("kind", kind)?;
    d.set_item("lid", cert.lid)?;
    d.set_item("before", &cert.before)?;
    d.set_item("stem", &cert.stem)?;
    d.set_item("cycle", &cert.cycle)?;
    d.set_item("rules", &cert.rules)?;
    d.set_item("lean", cert.format_lean())?;
    let blc_cert = blc_str.map(|b| TreeCert::Pattern(cert).format_blc(&b));
    d.set_item("blc_cert", blc_cert)?;
    Ok(Some(d.unbind()))
}

#[pyfunction]
#[pyo3(signature = (target, max_pre=6))]
fn find_rate(py: Python<'_>, target: LidOrBlc, max_pre: usize) -> PyResult<Option<Py<PyDict>>> {
    let (cert_opt, blc_str) = match target {
        LidOrBlc::Lid(n) => (
            py.allow_threads(|| rates::find_rate(n, max_pre)),
            lid_blc(n),
        ),
        LidOrBlc::Blc(bits) => {
            let tree = parse_blc_err(&bits)?;
            (
                py.allow_threads(|| rates::find_rate_nodes(&tree, max_pre)),
                Some(bits),
            )
        }
    };
    let Some(cert) = cert_opt else {
        return Ok(None);
    };
    let d = PyDict::new(py);
    d.set_item("lid", cert.lid)?;
    d.set_item("pre", &cert.pre)?;
    d.set_item("lams", cert.lams)?;
    d.set_item("extra", cert.extra)?;
    d.set_item("p", cert.p)?;
    d.set_item("a", cert.a)?;
    d.set_item("b", cert.b)?;
    d.set_item("lean", cert.format_lean())?;
    let blc_cert = blc_str.map(|b| TreeCert::Rate(cert).format_blc(&b));
    d.set_item("blc_cert", blc_cert)?;
    Ok(Some(d.unbind()))
}

#[pyfunction]
#[pyo3(signature = (target, max_pre=6))]
fn find_unitary(py: Python<'_>, target: LidOrBlc, max_pre: usize) -> PyResult<Option<Py<PyDict>>> {
    let cert_opt = match target {
        LidOrBlc::Lid(n) => py.allow_threads(|| unitaries::find_unitary(n, max_pre)),
        LidOrBlc::Blc(bits) => {
            let tree = parse_blc_err(&bits)?;
            py.allow_threads(|| unitaries::find_unitary_nodes(&tree, max_pre))
        }
    };
    let Some(cert) = cert_opt else {
        return Ok(None);
    };
    let d = PyDict::new(py);
    d.set_item("lid", cert.lid)?;
    d.set_item("pre", &cert.pre)?;
    d.set_item("lams", cert.lams)?;
    d.set_item("extra", cert.extra)?;
    match cert.kind {
        UnitaryKind::Unitary => d.set_item("kind", "U")?,
        UnitaryKind::NestedRate { p, a, b } => {
            d.set_item("kind", "N")?;
            d.set_item("p", p)?;
            d.set_item("a", a)?;
            d.set_item("b", b)?;
        }
    }
    d.set_item("lean", cert.format_lean())?;
    Ok(Some(d.unbind()))
}

#[pyfunction]
#[pyo3(signature = (target, max_pre=2))]
fn synth_safe(py: Python<'_>, target: LidOrBlc, max_pre: usize) -> PyResult<Option<Py<PyDict>>> {
    let (cert_opt, blc_opt) = match target {
        LidOrBlc::Lid(n) => (py.allow_threads(|| synth_mod::synth_safe(n, max_pre)), None),
        LidOrBlc::Blc(bits) => {
            let tree = parse_blc_err(&bits)?;
            (
                py.allow_threads(|| synth_mod::synth_safe_nodes(&tree, max_pre)),
                Some(bits),
            )
        }
    };
    let Some(cert) = cert_opt else {
        return Ok(None);
    };
    let d = PyDict::new(py);
    match cert {
        SynthCert::Safe { lid, paths, table } => {
            let tline = format_lean_table(&table);
            let tail = if paths.is_empty() {
                String::new()
            } else {
                format!(" {}", paths.join(" "))
            };
            let lean = match blc_opt {
                Some(ref bits) => format!("{tline}\nB {bits} 0 0{tail}"),
                None => format!("{tline}\nC {lid} 0 0{tail}"),
            };
            d.set_item("kind", "safe")?;
            d.set_item("lid", lid)?;
            d.set_item("paths", paths)?;
            d.set_item("table", tline)?;
            d.set_item("lean", lean)?;
        }
        SynthCert::Inter(ic) => {
            d.set_item("kind", "inter")?;
            d.set_item("lid", ic.lid)?;
            d.set_item("paths", &ic.paths)?;
            d.set_item("rows", &ic.rows)?;
            d.set_item("lean", ic.format_lean())?;
        }
    }
    Ok(Some(d.unbind()))
}

#[pyfunction]
#[pyo3(signature = (target, max_work=64_000, prove=false))]
fn demand_eval(
    py: Python<'_>,
    target: LidOrBlc,
    max_work: usize,
    prove: bool,
) -> PyResult<Py<PyDict>> {
    let tree = match target {
        LidOrBlc::Lid(n) => {
            let mut t = Vec::new();
            lid::decode(n, 0, &mut t)
                .ok_or_else(|| PyValueError::new_err("failed to decode LID"))?;
            t
        }
        LidOrBlc::Blc(bits) => parse_blc_err(&bits)?,
    };
    let (status, proven_normal) = py.allow_threads(|| {
        let st = demand_eval_nodes(&tree, max_work);
        let ok = matches!(st, DemandStatus::Normal(_))
            || (prove && prove_normal_demand_nodes(&tree, max_work));
        (st, ok)
    });
    let (label, work) = match status {
        DemandStatus::Normal(w) => ("normal", Some(w)),
        DemandStatus::HeadLoop(w) => ("head_loop", Some(w)),
        DemandStatus::NfLoop(w) => ("nf_loop", Some(w)),
        DemandStatus::BudgetExhausted => ("budget_exhausted", None),
    };
    let d = PyDict::new(py);
    d.set_item("status", label)?;
    d.set_item("work", work)?;
    d.set_item("proven_normal", proven_normal)?;
    Ok(d.unbind())
}

pub(crate) fn register(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(prove_tree_blc, m)?)?;
    m.add_function(wrap_pyfunction!(prove_tree_lam, m)?)?;
    m.add_function(wrap_pyfunction!(find_pattern, m)?)?;
    m.add_function(wrap_pyfunction!(find_rate, m)?)?;
    m.add_function(wrap_pyfunction!(find_unitary, m)?)?;
    m.add_function(wrap_pyfunction!(synth_safe, m)?)?;
    m.add_function(wrap_pyfunction!(demand_eval, m)?)?;
    Ok(())
}
