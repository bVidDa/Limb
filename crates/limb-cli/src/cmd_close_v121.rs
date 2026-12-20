//! Stage 6d/6e v1.2.1-rc2 fused closure pass for `limb close`.
//!
//! Runs a single per-term Rayon `par_iter()` over surviving hard terms, trying all fast
//! `< 50 ms` v1.2.1-rc2 engines FIRST before heavy `pretrap::find_pretrap_deep_only_nodes`:
//! 1. `KAlgebraNorm` (`BKAlg`, norm)
//! 2. `AppRepPeel` (`BAR`, div)
//! 3. `KrivinePds` (`BPDS`, div)
//! 4. `NonErasingPeel` (`BLIP`, div)
//! 5. `KConveyor` (`BKC`, div)
//! 6. `CounterLoopIndPeel` (`BCL S4C/S4D/S4E`, div)
//! 7. `KrivineParam` (`BKP`, div)
//! 8. `IndexedMarks` / `PeelGfp-256` (`BIx`, div)
//! 9. `PreTrap v2` deep-only (`BPT`, div — never re-runs FAST)
//! 10. `KrivineParamSteps` (`BKS`, div — heaviest on misses, so last)

use limb_codec::{blc, lid};
use limb_prove::app_rep_peel;
use limb_prove::counter_loop;
use limb_prove::indexed_marks;
use limb_prove::k_algebra;
use limb_prove::k_conveyor;
use limb_prove::krivine_param;
use limb_prove::krivine_pds;
use limb_prove::krivine_steps;
use limb_prove::non_erasing_peel;
use limb_prove::pretrap;
use rayon::prelude::*;

#[derive(Default)]
pub(crate) struct V121Hits {
    pub(crate) k_algebra: usize,
    pub(crate) app_rep_peel: usize,
    pub(crate) krivine_pds: usize,
    pub(crate) non_erasing_peel: usize,
    pub(crate) k_conveyor: usize,
    pub(crate) ind_peel: usize,
    pub(crate) krivine_param: usize,
    pub(crate) krivine_steps: usize,
    pub(crate) indexed_marks: usize,
    pub(crate) pretrap_deep: usize,
    pub(crate) lines: Vec<String>,
    pub(crate) remaining: Vec<u64>,
}

enum EngineHit {
    KAlgebra(String),
    AppRepPeel(String),
    KrivinePds(String),
    NonErasingPeel(String),
    KConveyor(String),
    IndPeel(String),
    KrivineParam(String),
    KrivineSteps(String),
    IndexedMark(String),
    PreTrapDeep(String),
}

fn try_v121_lid(id: u64) -> Option<EngineHit> {
    let mut tree = Vec::new();
    lid::decode(id, 0, &mut tree)?;
    if let Some(c) = k_algebra::prove_k_algebra_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::KAlgebra(c.format_blc(&bits)));
    }
    if let Some(c) = app_rep_peel::find_app_rep_peel_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::AppRepPeel(c.format_blc(&bits)));
    }
    if let Some(c) = krivine_pds::find_krivine_pds_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::KrivinePds(c.format_blc(&bits)));
    }
    if let Some(c) = non_erasing_peel::find_non_erasing_peel_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::NonErasingPeel(c.format_blc(&bits)));
    }
    if let Some(c) = k_conveyor::find_k_conveyor_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::KConveyor(c.format_blc(&bits)));
    }
    if let Some(c) = counter_loop::ind_peel::find_ind_peel_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::IndPeel(c.format_blc(&bits)));
    }
    if let Some(c) = krivine_param::find_krivine_param_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::KrivineParam(c.format_blc(&bits)));
    }
    if let Some(c) = indexed_marks::find_indexed_mark_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::IndexedMark(c.format_blc(&bits)));
    }
    if let Some(c) = pretrap::find_pretrap_deep_only_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::PreTrapDeep(c.format_blc(&bits)));
    }
    // `BKS` misses can cost seconds (up to ~31 s on `787128633`), so it runs last.
    if let Some(c) = krivine_steps::find_krivine_steps_nodes(&tree) {
        let bits = blc::format_blc(&tree)?;
        return Some(EngineHit::KrivineSteps(c.format_blc(&bits)));
    }
    None
}

pub(crate) fn run_stage_6d_6e(rem: &[u64]) -> V121Hits {
    let results: Vec<(u64, Option<EngineHit>)> =
        rem.par_iter().map(|&id| (id, try_v121_lid(id))).collect();
    let mut out = V121Hits::default();
    for (id, hit) in results {
        match hit {
            Some(EngineHit::KAlgebra(line)) => {
                out.k_algebra += 1;
                out.lines.push(line);
            }
            Some(EngineHit::AppRepPeel(line)) => {
                out.app_rep_peel += 1;
                out.lines.push(line);
            }
            Some(EngineHit::KrivinePds(line)) => {
                out.krivine_pds += 1;
                out.lines.push(line);
            }
            Some(EngineHit::NonErasingPeel(line)) => {
                out.non_erasing_peel += 1;
                out.lines.push(line);
            }
            Some(EngineHit::KConveyor(line)) => {
                out.k_conveyor += 1;
                out.lines.push(line);
            }
            Some(EngineHit::IndPeel(line)) => {
                out.ind_peel += 1;
                out.lines.push(line);
            }
            Some(EngineHit::KrivineParam(line)) => {
                out.krivine_param += 1;
                out.lines.push(line);
            }
            Some(EngineHit::KrivineSteps(line)) => {
                out.krivine_steps += 1;
                out.lines.push(line);
            }
            Some(EngineHit::IndexedMark(line)) => {
                out.indexed_marks += 1;
                out.lines.push(line);
            }
            Some(EngineHit::PreTrapDeep(line)) => {
                out.pretrap_deep += 1;
                out.lines.push(line);
            }
            None => out.remaining.push(id),
        }
    }
    out
}
