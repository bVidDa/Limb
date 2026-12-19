//! Stage-5 v1.1.0 closure cascade for `limb close`: applies Relay, LambdaI, CTL,
//! dead-outer-lambda / required-subterm `BW` peeling, IterateClasses, and SimpleTypes (`BT`)
//! to remaining open LIDs, writing Lean-verifiable certificate batches.

use limb_ait::certs::write_blc_pool;
use limb_codec::{blc, lid};
use limb_prove::ctl::{self, CtlCert};
use limb_prove::endo_classes;
use limb_prove::indexed_marks;
use limb_prove::lambda_i::{self, LambdaICert};
use limb_prove::peel;
use limb_prove::relay::{self, RelayCert};
use limb_prove::tree::{TreeCert, TreeProof, TreeProveOpts, TreeProver};
use limb_prove::typed::{self, SimpleTypeCert};
use rayon::prelude::*;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;

#[derive(Default)]
pub(crate) struct V11CloseOut {
    pub(crate) relay: usize,
    pub(crate) lambdai: usize,
    pub(crate) ctl: usize,
    pub(crate) bw: usize,
    pub(crate) iterate_classes: usize,
    pub(crate) typed: usize,
    pub(crate) remaining: Vec<u64>,
}

fn write_text(dir: &Path, name: &str, body: &str) -> Result<(), String> {
    let path = dir.join(name);
    fs::write(&path, body).map_err(|e| format!("write '{}' failed: {e}", path.display()))
}

fn write_blc_extra_file(dir: &Path, name: &str, lines: &[String]) -> Result<(), String> {
    let path = dir.join(name);
    if lines.is_empty() {
        return fs::write(&path, "").map_err(|e| format!("write '{}' failed: {e}", path.display()));
    }
    let f = File::create(&path).map_err(|e| format!("create '{}' failed: {e}", path.display()))?;
    let mut w = BufWriter::new(f);
    write_blc_pool(&mut w, &[], &[], lines)
        .map_err(|e| format!("write '{}' failed: {e}", path.display()))?;
    w.flush()
        .map_err(|e| format!("flush '{}' failed: {e}", path.display()))
}

enum PeelHit {
    Bw(String),
    Endo(String),
}

fn try_peel_lid(lid: u64, prover: &mut TreeProver) -> Option<PeelHit> {
    let mut tree = Vec::new();
    lid::decode(lid, 0, &mut tree)?;
    let orig_blc = blc::format_blc(&tree)?;
    // Keep `deep: false`, `dev_rounds: 3` (reusing `warm_plan`), and skip sterile CDCL SAT
    // inside subterm peeling so candidate subterms stay fast and never re-enter `depth == 0`.
    let opts = TreeProveOpts {
        max_steps: 4_096,
        max_nodes: 100_000,
        dev_rounds: 3,
        grammar_work: 16_384,
        grammar_bits: 65_536,
        deep: false,
    };

    let dead = peel::dead_outer_lams(&tree);
    if dead > 0 && dead <= 1024 {
        let peeled = peel::peel_dead_lams(&tree, dead);
        if let Some(ec) = endo_classes::prove_endo_fast_nodes(&tree) {
            return Some(PeelHit::Endo(ec.cert.wire));
        }
        if let TreeProof::Divergent { cert } = prover.prove_fast_peel(&peeled, &opts) {
            let peeled_blc = blc::format_blc(&peeled)?;
            let req = format!("r{}", "0".repeat(dead));
            if let Some(wrapped) = TreeCert::try_req_wrap(Vec::new(), req, peeled_blc, cert) {
                return Some(PeelHit::Bw(wrapped.format_blc(&orig_blc)));
            }
        }
    }

    for (pre_paths, req_path, sub) in peel::find_required_closed_subterms(&tree, 2)
        .into_iter()
        .take(16)
    {
        let cert = if req_path == "r" {
            // Skip redundant full-reduct re-proves; only check 2-step Tag-R/I indexed_marks.
            (pre_paths.len() == 2)
                .then(|| {
                    indexed_marks::find_indexed_mark_fast_nodes(&sub).map(TreeCert::IndexedMark)
                })
                .flatten()
        } else {
            match prover.prove_fast_peel(&sub, &opts) {
                TreeProof::Divergent { cert } => Some(cert),
                _ => None,
            }
        };
        if let Some(cert) = cert {
            let sub_blc = blc::format_blc(&sub)?;
            if let Some(wrapped) = TreeCert::try_req_wrap(pre_paths, req_path, sub_blc, cert) {
                return Some(PeelHit::Bw(wrapped.format_blc(&orig_blc)));
            }
        }
    }
    None
}

pub(crate) fn run_v11_closure(
    remaining: &[u64],
    out_dir: &Path,
    deep: bool,
) -> Result<V11CloseOut, String> {
    if remaining.is_empty() {
        for name in [
            "certs_relay.txt",
            "certs_lambdai.txt",
            "certs_ctl.txt",
            "certs_bw.txt",
            "certs_endo.txt",
            "certs_typed.txt",
        ] {
            write_text(out_dir, name, "")?;
        }
        return Ok(V11CloseOut::default());
    }

    // 1. Relay (`L` / `D` -> `limb_verify relay`).
    let relay_hits: Vec<(u64, Option<RelayCert>)> = remaining
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| relay::find_relay_nodes(&tree));
            (id, hit)
        })
        .collect();
    let (mut relay_certs, mut rem) = (Vec::new(), Vec::new());
    for (id, hit) in relay_hits {
        match hit {
            Some(c) => relay_certs.push((id, c)),
            None => rem.push(id),
        }
    }
    relay_certs.sort_by_key(|(id, _)| *id);

    // 2. Non-erasing Lambda-I (`R` / `W` / `C` / `T` -> `limb_verify lambdai`).
    let li_hits: Vec<(u64, Option<LambdaICert>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree)
                .and_then(|()| lambda_i::find_lambda_i_nodes(&tree, deep));
            (id, hit)
        })
        .collect();
    let (mut li_certs, mut rem) = (Vec::new(), Vec::new());
    for (id, hit) in li_hits {
        match hit {
            Some(c) => li_certs.push((id, c)),
            None => rem.push(id),
        }
    }
    li_certs.sort_by_key(|(id, _)| *id);

    // 3. CPS Krivine-Full CTL (`K` -> `limb_verify ctl`).
    let ctl_hits: Vec<(u64, Option<CtlCert>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| ctl::find_ctl_nodes(&tree, deep));
            (id, hit)
        })
        .collect();
    let (mut ctl_certs, mut rem) = (Vec::new(), Vec::new());
    for (id, hit) in ctl_hits {
        match hit {
            Some(c) => ctl_certs.push((id, c)),
            None => rem.push(id),
        }
    }
    ctl_certs.sort_by_key(|(id, _)| *id);

    // 4. Fast normalizers FIRST: Lean-certified EndoClasses (`BEndo`) + STLC simple typing (`BT`).
    let ic_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree)
                .and_then(|()| endo_classes::prove_endo_fast_nodes(&tree))
                .map(|p| p.cert.wire);
            (id, hit)
        })
        .collect();
    let (mut endo_lines, mut rem_after_ic) = (Vec::new(), Vec::new());
    for (id, hit) in ic_hits {
        match hit {
            Some(line) => endo_lines.push(line),
            None => rem_after_ic.push(id),
        }
    }

    let stlc_hits: Vec<(u64, Option<(String, SimpleTypeCert)>)> = rem_after_ic
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                let cert = typed::prove_simple_type_nodes(&tree, 4)?;
                let bits = blc::format_blc(&tree)?;
                Some((bits, cert))
            });
            (id, hit)
        })
        .collect();
    let (mut typed_lines, mut rem_after_stlc) = (Vec::new(), Vec::new());
    for (id, hit) in stlc_hits {
        match hit {
            Some((bits, cert)) => typed_lines.push(cert.format_blc(&bits)),
            None => rem_after_stlc.push(id),
        }
    }

    // 5. Dead-outer-lambda / required-subterm `BW` wrapper (`limb_verify blc`).
    let peel_hits: Vec<(u64, Option<PeelHit>)> = rem_after_stlc
        .par_iter()
        .map_init(TreeProver::new, |prover, &id| {
            (id, try_peel_lid(id, prover))
        })
        .collect();
    let (mut bw_lines, mut still_open) = (Vec::new(), Vec::new());
    for (id, hit) in peel_hits {
        match hit {
            Some(PeelHit::Bw(line)) => bw_lines.push(line),
            Some(PeelHit::Endo(line)) => endo_lines.push(line),
            None => still_open.push(id),
        }
    }
    still_open.sort_unstable();

    let relay_txt: String = relay_certs
        .iter()
        .map(|(id, c)| format!("{}\n", c.format_lean(*id)))
        .collect();
    let li_txt: String = li_certs
        .iter()
        .map(|(id, c)| format!("{}\n", c.format_lean(*id)))
        .collect();
    let ctl_txt: String = ctl_certs
        .iter()
        .map(|(id, c)| format!("{}\n", c.format_lean(*id)))
        .collect();
    typed_lines.sort();
    typed_lines.dedup();
    let typed_txt: String = typed_lines.iter().map(|l| format!("{l}\n")).collect();
    endo_lines.sort();
    endo_lines.dedup();

    write_text(out_dir, "certs_relay.txt", &relay_txt)?;
    write_text(out_dir, "certs_lambdai.txt", &li_txt)?;
    write_text(out_dir, "certs_ctl.txt", &ctl_txt)?;
    write_text(out_dir, "certs_typed.txt", &typed_txt)?;
    write_blc_extra_file(out_dir, "certs_endo.txt", &endo_lines)?;
    write_blc_extra_file(out_dir, "certs_bw.txt", &bw_lines)?;

    Ok(V11CloseOut {
        relay: relay_certs.len(),
        lambdai: li_certs.len(),
        ctl: ctl_certs.len(),
        bw: bw_lines.len(),
        iterate_classes: endo_lines.len(),
        typed: typed_lines.len(),
        remaining: still_open,
    })
}
