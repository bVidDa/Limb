//! Stage-5b v1.2.0 closure cascade for `limb close`: applies WordMachines (`BWM`),
//! BohmLoop (`BBL`: IF/IF2/RB1A/RB1B/PL/MPL), CounterLoop (`BCL`: S1/S2), PreTrap (`BPT`),
//! ExponentStack (`BExp`), TauMarks (`BTM`), IsolatedPump (`BIP`), HoleReturn (`BHR`),
//! Sink-Collapse / EndoClasses v3 + Wide (`BEndo`), Extended CTL (`BCTL`),
//! DemandNorm (`BDem`), SystemF / F_omega (`BSF`), and fast 1-step required-subterm `BW`
//! v1.2 peels, emitting a single Lean-verifiable `certs_v12.txt` batch audited by `limb_verify blc`.

use limb_ait::certs::write_blc_pool;
use limb_codec::{blc, lid, Node};
use limb_prove::bohm_loop;
use limb_prove::counter_loop;
use limb_prove::ctl;
use limb_prove::demand_norm;
use limb_prove::endo_classes::{self, FULL_CFGS};
use limb_prove::eta_postpone;
use limb_prove::exponent_stack;
use limb_prove::hole_return;
use limb_prove::indexed_marks;
use limb_prove::isolated_pump;
use limb_prove::krivine_param;
use limb_prove::peel;
use limb_prove::pretrap;
use limb_prove::system_f;
use limb_prove::tau_marks;
use limb_prove::tree::TreeCert;
use limb_prove::word_machines;
use rayon::prelude::*;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;

#[derive(Default)]
pub(crate) struct V12CloseOut {
    pub(crate) word_machines: usize,
    pub(crate) bohm_loop: usize,
    pub(crate) counter_loop: usize,
    pub(crate) pretrap: usize,
    pub(crate) exp_stack: usize,
    pub(crate) tau_marks: usize,
    pub(crate) iso_pump: usize,
    pub(crate) hole_return: usize,
    pub(crate) endo_classes: usize,
    pub(crate) ctl_ext: usize,
    pub(crate) demand_norm: usize,
    pub(crate) system_f: usize,
    pub(crate) bw_v12: usize,
    pub(crate) remaining: Vec<u64>,
}

fn write_blc_lines(dir: &Path, name: &str, lines: &[String]) -> Result<(), String> {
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

fn try_fast_v12_div_cert(sub: &[Node], deep: bool) -> Option<TreeCert> {
    if let Some(c) = word_machines::find_word_machine_nodes(sub) {
        return Some(TreeCert::WordMachine(c));
    }
    let bl = if deep {
        bohm_loop::find_bohm_loop_nodes(sub)
    } else {
        bohm_loop::find_bohm_loop_fast_nodes(sub)
    };
    if let Some(c) = bl {
        return Some(TreeCert::BohmLoop(c));
    }
    if deep {
        if let Some(c) = counter_loop::find_counter_loop_nodes(sub) {
            return Some(TreeCert::CounterLoop(c));
        }
        if let Some(c) = pretrap::find_pretrap_nodes(sub, false) {
            return Some(TreeCert::PreTrap(c));
        }
    }
    if let Some(c) = tau_marks::prove_tau_marks_nodes(sub) {
        return Some(TreeCert::TauMarks(c));
    }
    if let Some(c) = isolated_pump::prove_isolated_pump_fast(sub) {
        return Some(TreeCert::IsoPump(c));
    }
    if let Some(c) = hole_return::find_hole_return_nodes(sub) {
        return Some(TreeCert::HoleReturn(c));
    }
    None
}

fn try_bw_v12_lid(lid_val: u64, deep: bool) -> Option<String> {
    let mut tree = Vec::new();
    lid::decode(lid_val, 0, &mut tree)?;
    let orig_blc = blc::format_blc(&tree)?;

    let dead = peel::dead_outer_lams(&tree);
    if dead > 0 && dead <= 1024 {
        let peeled = peel::peel_dead_lams(&tree, dead);
        if let Some(cert) = try_fast_v12_div_cert(&peeled, deep) {
            let inner_blc = blc::format_blc(&peeled)?;
            let req = format!("r{}", "0".repeat(dead));
            if let Some(wrapped) = TreeCert::try_req_wrap(Vec::new(), req, inner_blc, cert) {
                return Some(wrapped.format_blc(&orig_blc));
            }
        }
    }

    let max_pre = if deep { 2 } else { 1 };
    for (pre_paths, req_path, sub) in peel::find_required_closed_subterms(&tree, max_pre)
        .into_iter()
        .take(8)
    {
        if pre_paths.is_empty() && req_path == "r" {
            continue;
        }
        if let Some(cert) = try_fast_v12_div_cert(&sub, deep) {
            let sub_blc = blc::format_blc(&sub)?;
            if let Some(wrapped) = TreeCert::try_req_wrap(pre_paths, req_path, sub_blc, cert) {
                return Some(wrapped.format_blc(&orig_blc));
            }
        }
    }
    None
}

fn prove_endo_tier(tree: &[Node], deep: bool) -> Option<String> {
    if deep {
        return endo_classes::prove_endo_nodes(tree)
            .or_else(|| endo_classes::prove_endo_wide_nodes(tree))
            .map(|p| p.cert.wire);
    }
    // In `--fast` mode, run Sink-Collapse & Endo/E2 tiers (`FULL_CFGS[3..8]`) since
    // fast tier (`FULL_CFGS[0..3]`) already ran in Stage-5a (`cmd_close_v11`).
    FULL_CFGS[3..8]
        .iter()
        .find_map(|&cfg| endo_classes::prove_endo_with_config(tree, cfg))
        .map(|p| p.cert.wire)
}

pub(crate) fn run_v12_closure(
    remaining: &[u64],
    out_dir: &Path,
    deep: bool,
) -> Result<V12CloseOut, String> {
    if remaining.is_empty() {
        write_blc_lines(out_dir, "certs_v12.txt", &[])?;
        return Ok(V12CloseOut::default());
    }

    let mut v12_lines: Vec<String> = Vec::new();
    let mut out = V12CloseOut::default();

    // 1. WordMachines (`BWM`: RB/FC/TL/RS/UP/DC).
    let wm_hits: Vec<(u64, Option<String>)> = remaining
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                let c = word_machines::find_word_machine_nodes(&tree)?;
                let bits = blc::format_blc(&tree)?;
                Some(c.format_blc(&bits))
            });
            (id, hit)
        })
        .collect();
    let mut rem = Vec::new();
    for (id, hit) in wm_hits {
        match hit {
            Some(line) => {
                out.word_machines += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 1b. BohmLoop (`BBL`: fast IF/IF2/RB1A/RB1B in `--fast`, + PL/MPL in default/deep).
    let bl_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                let c = if deep {
                    bohm_loop::find_bohm_loop_nodes(&tree)?
                } else {
                    bohm_loop::find_bohm_loop_fast_nodes(&tree)?
                };
                let bits = blc::format_blc(&tree)?;
                Some(c.format_blc(&bits))
            });
            (id, hit)
        })
        .collect();
    rem.clear();
    for (id, hit) in bl_hits {
        match hit {
            Some(line) => {
                out.bohm_loop += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 1c. CounterLoop (`BCL`: S1/S2 parametric unary counters, ~7.9ms/term).
    let cl_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                let c = counter_loop::find_counter_loop_nodes(&tree)?;
                let bits = blc::format_blc(&tree)?;
                Some(c.format_blc(&bits))
            });
            (id, hit)
        })
        .collect();
    rem.clear();
    for (id, hit) in cl_hits {
        match hit {
            Some(line) => {
                out.counter_loop += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 1d. Fast PreTrap v2 (`BPT`: lambda-I m<=5 + lambda-K erasing m<=4).
    let pt_fast_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                let c = pretrap::find_pretrap_nodes(&tree, false)?;
                let bits = blc::format_blc(&tree)?;
                Some(c.format_blc(&bits))
            });
            (id, hit)
        })
        .collect();
    rem.clear();
    for (id, hit) in pt_fast_hits {
        match hit {
            Some(line) => {
                out.pretrap += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 1e. Pure-beta Barendregt eta-postponement (`BEta`, fast < 1 ms check).
    let eta_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree)
                .and_then(|()| eta_postpone::find_eta_div_default_nodes(&tree, 4))
                .map(|c| c.format_wire());
            (id, hit)
        })
        .collect();
    rem.clear();
    for (id, hit) in eta_hits {
        match hit {
            Some(line) => {
                out.bw_v12 += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 2. ExponentStack (`BExp`).
    let exp_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree)
                .and_then(|()| exponent_stack::prove_exponent_stack_nodes(&tree))
                .map(|p| p.to_wire());
            (id, hit)
        })
        .collect();
    rem.clear();
    for (id, hit) in exp_hits {
        match hit {
            Some(line) => {
                out.exp_stack += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 3. TauMarks (`BTM C`).
    let tm_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                let c = tau_marks::prove_tau_marks_nodes(&tree)?;
                let bits = blc::format_blc(&tree)?;
                Some(c.format_blc(&bits))
            });
            (id, hit)
        })
        .collect();
    rem.clear();
    for (id, hit) in tm_hits {
        match hit {
            Some(line) => {
                out.tau_marks += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 4. IsolatedPump (`BIP`: fast tier in `--fast`, deep tier by default).
    let ip_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                let c = if deep {
                    isolated_pump::prove_isolated_pump_deep(&tree)?
                } else {
                    isolated_pump::prove_isolated_pump_fast(&tree)?
                };
                let bits = blc::format_blc(&tree)?;
                Some(c.format_blc(&bits))
            });
            (id, hit)
        })
        .collect();
    rem.clear();
    for (id, hit) in ip_hits {
        match hit {
            Some(line) => {
                out.iso_pump += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 5. HoleReturn (`BHR`: fast tier first, deep tier on default).
    let hr_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                let c = hole_return::find_hole_return_nodes(&tree)
                    .or_else(|| deep.then(|| hole_return::find_hole_return_nodes_deep(&tree))?)?;
                let bits = blc::format_blc(&tree)?;
                Some(c.format_blc(&bits))
            });
            (id, hit)
        })
        .collect();
    rem.clear();
    for (id, hit) in hr_hits {
        match hit {
            Some(line) => {
                out.hole_return += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 6. EndoClasses v3 (`BEndo`: Sink-Collapse + Endo/E2 + Deep 40k + Wide 150k).
    let endo_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| {
            let mut tree = Vec::new();
            let hit = lid::decode(id, 0, &mut tree).and_then(|()| prove_endo_tier(&tree, deep));
            (id, hit)
        })
        .collect();
    rem.clear();
    for (id, hit) in endo_hits {
        match hit {
            Some(line) => {
                out.endo_classes += 1;
                v12_lines.push(line);
            }
            None => rem.push(id),
        }
    }

    // 6b. Extended CTL (`BCTL`: d=7/8, limit=200k, pre 1..=2) & DemandNorm (`BDem`) in default/deep.
    if deep {
        let ctl_hits: Vec<(u64, Option<String>)> = rem
            .par_iter()
            .map(|&id| {
                let mut tree = Vec::new();
                let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                    let c = ctl::find_ctl_extended_nodes(&tree)?;
                    let bits = blc::format_blc(&tree)?;
                    Some(c.format_blc(&bits))
                });
                (id, hit)
            })
            .collect();
        rem.clear();
        for (id, hit) in ctl_hits {
            match hit {
                Some(line) => {
                    out.ctl_ext += 1;
                    v12_lines.push(line);
                }
                None => rem.push(id),
            }
        }

        let dem_hits: Vec<(u64, Option<String>)> = rem
            .par_iter()
            .map(|&id| {
                let mut tree = Vec::new();
                let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                    let c = demand_norm::prove_demand_norm_nodes(&tree, true)?;
                    let bits = blc::format_blc(&tree)?;
                    Some(c.format_blc(&bits))
                });
                (id, hit)
            })
            .collect();
        rem.clear();
        for (id, hit) in dem_hits {
            match hit {
                Some(line) => {
                    out.demand_norm += 1;
                    v12_lines.push(line);
                }
                None => rem.push(id),
            }
        }

        // 6c. System F / F_omega (`BSF`) normalization witnesses.
        let sf_hits: Vec<(u64, Option<String>)> = rem
            .par_iter()
            .map(|&id| {
                let mut tree = Vec::new();
                let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                    let c = system_f::prove_system_f_nodes(&tree)?;
                    let bits = blc::format_blc(&tree)?;
                    Some(c.format_blc(&bits))
                });
                (id, hit)
            })
            .collect();
        rem.clear();
        for (id, hit) in sf_hits {
            match hit {
                Some(line) => {
                    out.system_f += 1;
                    v12_lines.push(line);
                }
                None => rem.push(id),
            }
        }

        // 6d. v1.2.1 CounterLoopIndPeel (`BCL S4C/D/E`), KrivineParam (`BKP`), PeelGfp-256 (`BIx I`),
        // and deep PreTrap v2 (`BPT`: m<=9, erasing lambda-K, PO) on remaining hard survivors.
        let ip_peel_hits: Vec<(u64, Option<String>)> = rem
            .par_iter()
            .map(|&id| {
                let mut tree = Vec::new();
                let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                    let c = counter_loop::ind_peel::find_ind_peel_nodes(&tree)?;
                    let bits = blc::format_blc(&tree)?;
                    Some(c.format_blc(&bits))
                });
                (id, hit)
            })
            .collect();
        rem.clear();
        for (id, hit) in ip_peel_hits {
            match hit {
                Some(line) => {
                    out.counter_loop += 1;
                    v12_lines.push(line);
                }
                None => rem.push(id),
            }
        }

        let kp_hits: Vec<(u64, Option<String>)> = rem
            .par_iter()
            .map(|&id| {
                let mut tree = Vec::new();
                let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                    let c = krivine_param::find_krivine_param_nodes(&tree)?;
                    let bits = blc::format_blc(&tree)?;
                    Some(c.format_blc(&bits))
                });
                (id, hit)
            })
            .collect();
        rem.clear();
        for (id, hit) in kp_hits {
            match hit {
                Some(line) => {
                    out.counter_loop += 1;
                    v12_lines.push(line);
                }
                None => rem.push(id),
            }
        }

        let gfp_hits: Vec<(u64, Option<String>)> = rem
            .par_iter()
            .map(|&id| {
                let mut tree = Vec::new();
                let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                    let c = indexed_marks::find_indexed_mark_nodes(&tree)?;
                    let bits = blc::format_blc(&tree)?;
                    Some(c.format_blc(&bits))
                });
                (id, hit)
            })
            .collect();
        rem.clear();
        for (id, hit) in gfp_hits {
            match hit {
                Some(line) => {
                    out.tau_marks += 1;
                    v12_lines.push(line);
                }
                None => rem.push(id),
            }
        }

        let pt_deep_hits: Vec<(u64, Option<String>)> = rem
            .par_iter()
            .map(|&id| {
                let mut tree = Vec::new();
                let hit = lid::decode(id, 0, &mut tree).and_then(|()| {
                    let c = pretrap::find_pretrap_nodes(&tree, true)?;
                    let bits = blc::format_blc(&tree)?;
                    Some(c.format_blc(&bits))
                });
                (id, hit)
            })
            .collect();
        rem.clear();
        for (id, hit) in pt_deep_hits {
            match hit {
                Some(line) => {
                    out.pretrap += 1;
                    v12_lines.push(line);
                }
                None => rem.push(id),
            }
        }
    }

    // 7. Fast 1-step weak-head / dead-lambda `BW` wrap for v1.2 engines (`BW ... BWM/BBL/BCL/BPT/BTM/BIP/BHR`).
    let bw_hits: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&id| (id, try_bw_v12_lid(id, deep)))
        .collect();
    let mut still_open = Vec::new();
    for (id, hit) in bw_hits {
        match hit {
            Some(line) => {
                out.bw_v12 += 1;
                v12_lines.push(line);
            }
            None => still_open.push(id),
        }
    }
    still_open.sort_unstable();
    v12_lines.sort();
    v12_lines.dedup();
    write_blc_lines(out_dir, "certs_v12.txt", &v12_lines)?;
    out.remaining = still_open;
    Ok(out)
}
