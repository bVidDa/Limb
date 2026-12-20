//! `limb close` (and `limb prove --close-open`) — multi-stage automated closure cascade
//! for open census cases, emitting independently Lean-verifiable certificates at every stage.

use limb_codec::{edges, lid, Node, Rank};
use limb_prove::cert::{format_route_batch, DivergenceCert};
use limb_prove::counter_ir::{extract_counter_ir_lid, ExtractOpts, TraceProfile};
use limb_prove::counter_marks::{find_counter_mark, format_counter_mark_batch, CounterMarkCert};
use limb_prove::counter_marks_synth::{synth_counter_mark, synth_counter_mark_fast_nodes};
use limb_prove::demand_pos::{
    demand_eval_eager_nodes, demand_status, prove_normal_demand, DemandStatus,
};
use limb_prove::extended_tables::{
    extended_fast_catalog, extended_plan, extended_tables, format_lean_certs,
};
use limb_prove::fast::{fast_catalog, Scratch};
use limb_prove::ind_schemes::{find_ind_scheme, format_ind_scheme_batch, IndSchemeCert};
use limb_prove::indexed_marks::sat::{synth_tag_i, synth_tag_i_fast_nodes};
use limb_prove::indexed_marks::{
    find_indexed_mark_fast, format_indexed_mark_batch, IndexedMarkCert,
};
use limb_prove::memory::DivergenceMemory;
use limb_prove::patterns::{
    find_pattern, find_pattern_demand_guided, format_pattern_batch, PatternCert,
};
use limb_prove::rates::{find_rate, format_rate_batch, RateCert};
use limb_prove::routes::{find_fast_chain, search_route, RouteCert, RouteMode, RouteOutcome};
use limb_prove::schemes::{find_scheme_multiphase, format_scheme_batch, SchemeCert};
use limb_prove::synth_safe::{
    format_inter_batch, format_synth_safe_batch, synth_safe, InterCert, SynthCert,
};
use limb_prove::tables::{self, Table};
use limb_prove::towers2::{find_towers2, format_towers2_batch, Towers2Cert};
use limb_prove::tree::{wide_table_search, TableCatalog, TreeCert};
use limb_prove::unitaries::{find_unitary, format_unitary_batch, UnitaryCert};
use rayon::prelude::*;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fs;
use std::path::Path;
use std::time::Instant;

const DEMAND_TRIAGE_WORK: usize = 50_000;
const DEMAND_TRIAGE_WORK_FAST: usize = 10_000;
const DEMAND_VAR_WORK: usize = 3_000_000;
const BRIDGE_MAX_DEPTH: usize = 3;
const BRIDGE_MAX_STATES: usize = 48;
const BRIDGE_MAX_NODES: usize = 128;

#[derive(Clone, Copy, PartialEq, Eq)]
enum CloseMode {
    Fast,
    Default,
    Deep,
}

struct CloseOpts<'a> {
    input_path: &'a str,
    out_dir: &'a str,
    signs_path: Option<&'a str>,
    known_path: Option<&'a str>,
    limit: Option<u64>,
    mode: CloseMode,
}

#[derive(Default)]
struct StageCounts {
    input: usize,
    routes_s1: usize,
    certs_s1: usize,
    rates: usize,
    unitaries: usize,
    patterns: usize,
    certs_ext: usize,
    routes_ext: usize,
    certs_synth: usize,
    intersections: usize,
    schemes_ext: usize,
    counter_marks: usize,
    indexed_marks: usize,
    towers2: usize,
    ind_schemes: usize,
    memory_ext: usize,
    bridges_ext: usize,
    late_pos_ext: usize,
    relay: usize,
    lambdai: usize,
    ctl: usize,
    bw: usize,
    iterate_classes: usize,
    typed: usize,
    v12: crate::cmd_close_v12::V12CloseOut,
    remaining: usize,
}

fn parse_args(args: &[String]) -> Result<CloseOpts<'_>, String> {
    let mut input_path: Option<&str> = None;
    let mut out_dir: Option<&str> = None;
    let mut signs_path: Option<&str> = None;
    let mut known_path: Option<&str> = None;
    let mut limit: Option<u64> = None;
    let mut mode = CloseMode::Default;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--out-dir" | "--out" | "--dir" => {
                i += 1;
                out_dir = Some(args.get(i).ok_or("missing --out-dir")?.as_str());
            }
            "--signs" => {
                i += 1;
                signs_path = Some(args.get(i).ok_or("missing --signs")?.as_str());
            }
            "--known" => {
                i += 1;
                known_path = Some(args.get(i).ok_or("missing --known")?.as_str());
            }
            "--limit" => {
                i += 1;
                limit = Some(
                    args.get(i)
                        .ok_or("missing --limit")?
                        .parse()
                        .map_err(|_| "invalid --limit")?,
                );
            }
            "--fast" => mode = CloseMode::Fast,
            "--deep" => mode = CloseMode::Deep,
            flag if flag.starts_with('-') => return Err(format!("unknown close flag: {flag}")),
            pos => {
                if input_path.is_some() {
                    return Err(format!("unexpected positional argument: {pos}"));
                }
                input_path = Some(pos);
            }
        }
        i += 1;
    }

    Ok(CloseOpts {
        input_path: input_path.ok_or("close requires <open.txt>")?,
        out_dir: out_dir.ok_or("close requires --out-dir <dir>")?,
        signs_path,
        known_path,
        limit,
        mode,
    })
}

fn parse_lids(path: &str) -> Result<Vec<u64>, String> {
    let text = fs::read_to_string(path).map_err(|e| format!("read '{path}' failed: {e}"))?;
    let mut lids = Vec::new();
    for line in text.lines() {
        let s = line.trim();
        if s.is_empty() {
            continue;
        }
        let tok = s.split_whitespace().next().ok_or("empty line")?;
        lids.push(
            tok.parse::<u64>()
                .map_err(|_| format!("invalid lid: {tok}"))?,
        );
    }
    lids.sort_unstable();
    lids.dedup();
    Ok(lids)
}

fn write_text(dir: &Path, name: &str, body: &str) -> Result<(), String> {
    let path = dir.join(name);
    fs::write(&path, body).map_err(|e| format!("write '{}' failed: {e}", path.display()))
}

fn format_lids(lids: &[u64]) -> String {
    let mut out = String::with_capacity(lids.len() * 11);
    for &n in lids {
        out.push_str(&n.to_string());
        out.push('\n');
    }
    out
}

/// Stage 1: `HeadLinear(1500, 10000)` + `LightLinear(256, 2048)` against curated 461 tables
/// using a single shared `RouteArena` (`find_fast_chain`).
fn stage1_routes(lids: &[u64]) -> (Vec<RouteCert>, Vec<DivergenceCert>, Vec<u64>) {
    const CHAIN: &[(RouteMode, usize, usize)] = &[
        (RouteMode::HeadLinear, 1500, 10_000),
        (RouteMode::LightLinear, 256, 2048),
    ];
    let curated = tables::catalog();
    let results: Vec<(u64, Option<RouteOutcome>)> = lids
        .par_iter()
        .map(|&lid| (lid, find_fast_chain(lid, CHAIN, curated)))
        .collect();
    let (mut routes, mut certs, mut rem) = (Vec::new(), Vec::new(), Vec::new());
    for (lid, out) in results {
        match out {
            Some(RouteOutcome::Route(rc)) => routes.push(rc),
            Some(RouteOutcome::Table(dc)) => certs.push(dc),
            None => rem.push(lid),
        }
    }
    routes.sort_by_key(|c| c.lid);
    certs.sort_by_key(|c| c.lid);
    (routes, certs, rem)
}

/// Stage 2: affine rates (`rates`) + unitaries/nested-λ (`unitaries`) + deep `patterns`.
fn stage2_rates_unitaries_patterns(
    lids: &[u64],
    deep_patterns: bool,
) -> (Vec<RateCert>, Vec<UnitaryCert>, Vec<PatternCert>, Vec<u64>) {
    let rate_res: Vec<(u64, Option<RateCert>)> = lids
        .par_iter()
        .map(|&lid| (lid, find_rate(lid, 8)))
        .collect();
    let (mut rates, mut after_rates) = (Vec::new(), Vec::new());
    for (lid, hit) in rate_res {
        match hit {
            Some(c) => rates.push(c),
            None => after_rates.push(lid),
        }
    }
    rates.sort_by_key(|c| c.lid);

    let unit_res: Vec<(u64, Option<UnitaryCert>)> = after_rates
        .par_iter()
        .map(|&lid| (lid, find_unitary(lid, 6)))
        .collect();
    let (mut unitaries, mut after_unit) = (Vec::new(), Vec::new());
    for (lid, hit) in unit_res {
        match hit {
            Some(c) => unitaries.push(c),
            None => after_unit.push(lid),
        }
    }
    unitaries.sort_by_key(|c| c.lid);

    let pat_res: Vec<(u64, Option<PatternCert>)> = after_unit
        .par_iter()
        .map(|&lid| (lid, find_pattern(lid, deep_patterns)))
        .collect();
    let (mut patterns, mut rem) = (Vec::new(), Vec::new());
    for (lid, hit) in pat_res {
        match hit {
            Some(c) => patterns.push(c),
            None => rem.push(lid),
        }
    }
    patterns.sort_by_key(|c| c.lid);
    (rates, unitaries, patterns, rem)
}

struct Stage3Out {
    curated_certs: Vec<DivergenceCert>,
    ext_certs: Vec<DivergenceCert>,
    routes: Vec<RouteCert>,
    remaining: Vec<u64>,
}

/// Stage 3: ALL 2,000 extended tables (`Scratch::find_deep`) + wide-term table fallback +
/// curated `BestFirst`/`FullStrategies` (`find_fast_chain`) + extended `BestFirst`.
fn stage3_extended_and_curated(lids: &[u64], fast: bool) -> Stage3Out {
    const CUR_CHAIN: &[(RouteMode, usize, usize)] = &[
        (RouteMode::BestFirst, 256, 4096),
        (RouteMode::FullStrategies, 256, 4096),
    ];
    const CUR_CHAIN_FAST: &[(RouteMode, usize, usize)] = &[
        (RouteMode::BestFirst, 96, 1024),
        (RouteMode::FullStrategies, 96, 1024),
    ];
    let all_ext = extended_tables();
    let plan = extended_plan(4, all_ext.len());
    let ext_hits: Vec<(u64, Option<DivergenceCert>)> = lids
        .par_iter()
        .map_init(Scratch::default, |scratch, &lid| {
            let hit = scratch
                .find_deep(lid, &plan, 192, 4096)
                .map(|p| p.into_cert(lid));
            (lid, hit)
        })
        .collect();
    let (mut curated_certs, mut ext_certs, mut after_ext) = (Vec::new(), Vec::new(), Vec::new());
    for (lid, hit) in ext_hits {
        match hit {
            Some(c) => ext_certs.push(c),
            None => after_ext.push(lid),
        }
    }

    // Wide-term safe-table fallback (`96 < ops.len() <= 1024`) skipped by `Scratch::find_deep`.
    let curated_fast = fast_catalog();
    let ext_fast = extended_fast_catalog();
    let wide_hits: Vec<(u64, Option<(TableCatalog, DivergenceCert)>)> = after_ext
        .par_iter()
        .map(|&n| {
            let mut tree = Vec::new();
            if lid::decode(n, 0, &mut tree).is_none() {
                return (n, None);
            }
            let found = wide_table_search(&tree, curated_fast, TableCatalog::Curated, 4)
                .or_else(|| wide_table_search(&tree, ext_fast, TableCatalog::Extended, 4));
            let hit = match found {
                Some(TreeCert::TableOrPeriodic {
                    catalog,
                    rounds,
                    kind,
                    paths,
                }) => Some((
                    catalog,
                    DivergenceCert {
                        lid: n,
                        rounds,
                        kind,
                        paths,
                    },
                )),
                _ => None,
            };
            (n, hit)
        })
        .collect();
    let mut after_wide = Vec::new();
    for (lid, hit) in wide_hits {
        match hit {
            Some((TableCatalog::Curated, dc)) => curated_certs.push(dc),
            Some((TableCatalog::Extended, dc)) => ext_certs.push(dc),
            None => after_wide.push(lid),
        }
    }

    // Curated 461-table BestFirst + FullStrategies via shared RouteArena (`find_fast_chain`).
    let curated = tables::catalog();
    let cur_chain = if fast { CUR_CHAIN_FAST } else { CUR_CHAIN };
    let cur_hits: Vec<(u64, Option<RouteOutcome>)> = after_wide
        .par_iter()
        .map(|&lid| (lid, find_fast_chain(lid, cur_chain, curated)))
        .collect();
    let (mut routes, mut after_cur) = (Vec::new(), Vec::new());
    for (lid, out) in cur_hits {
        match out {
            Some(RouteOutcome::Table(dc)) => curated_certs.push(dc),
            Some(RouteOutcome::Route(rc)) => routes.push(rc),
            None => after_cur.push(lid),
        }
    }

    // Extended BestFirst against top 320 extended tables (FullStrategies already ran above).
    let ext_slice = &all_ext[..320.min(all_ext.len())];
    let bf_hits: Vec<(u64, Option<RouteOutcome>)> = after_cur
        .par_iter()
        .map(|&lid| {
            (
                lid,
                search_route(lid, RouteMode::BestFirst, 96, 2048, ext_slice),
            )
        })
        .collect();
    let mut rem = Vec::new();
    for (lid, out) in bf_hits {
        match out {
            Some(RouteOutcome::Table(dc)) => ext_certs.push(dc),
            Some(RouteOutcome::Route(rc)) => routes.push(rc),
            None => rem.push(lid),
        }
    }
    curated_certs.sort_by_key(|c| c.lid);
    ext_certs.sort_by_key(|c| c.lid);
    routes.sort_by_key(|c| c.lid);
    Stage3Out {
        curated_certs,
        ext_certs,
        routes,
        remaining: rem,
    }
}

#[inline]
fn bit_set(bits: &[u8], n: u64) -> bool {
    let idx = (n / 8) as usize;
    idx < bits.len() && (bits[idx] & (1u8 << (n % 8))) != 0
}

fn fmt_link_steps(steps: &[String]) -> String {
    if steps.is_empty() {
        "-".to_owned()
    } else {
        steps.join(",")
    }
}

/// Bounded BFS over compressed-binder beta steps from `lid_rank`, returning `(reduct, steps)`.
fn bfs_reducts(lid_rank: u64, max_depth: usize) -> Vec<(Vec<Node>, Vec<String>)> {
    let mut root = Vec::new();
    if lid::decode(lid_rank, 0, &mut root).is_none() {
        return Vec::new();
    }
    let mut visited: HashSet<Vec<Node>> = HashSet::with_capacity(BRIDGE_MAX_STATES);
    visited.insert(root.clone());
    let mut out = vec![(root.clone(), Vec::new())];
    let mut queue = VecDeque::from([(root, Vec::<String>::new())]);
    let mut next_buf = Vec::new();
    while let Some((cur, steps)) = queue.pop_front() {
        if steps.len() >= max_depth || visited.len() >= BRIDGE_MAX_STATES {
            continue;
        }
        for (path, idx) in edges::positions(&cur) {
            if edges::contract(&cur, 0, idx, &mut next_buf).is_none()
                || next_buf.len() > BRIDGE_MAX_NODES
            {
                continue;
            }
            let cand = next_buf.clone();
            if !visited.insert(cand.clone()) {
                continue;
            }
            let mut nsteps = steps.clone();
            nsteps.push(if path.is_empty() {
                "r".to_owned()
            } else {
                path
            });
            out.push((cand.clone(), nsteps.clone()));
            if nsteps.len() < max_depth && visited.len() < BRIDGE_MAX_STATES {
                queue.push_back((cand, nsteps));
            }
        }
    }
    out
}

/// Probe `known.bin` + `signs.bin` bitsets directly in O(1) for BOTH signs (plus newly closed LIDs)
/// without materializing giant target vectors; emits 4-field `Links.lean` lines.
fn probe_bitset_bridges(
    rem: &[u64],
    closed_now: &HashSet<u64>,
    known: &[u8],
    limit: u64,
) -> (Vec<String>, HashSet<u64>) {
    // 1. Direct O(1) bitset probe from each open LID (1..=3 steps -> any known LID of either sign).
    let direct: Vec<(u64, Option<String>)> = rem
        .par_iter()
        .map(|&n| {
            if n >= limit {
                return (n, None);
            }
            for (reduct, steps) in bfs_reducts(n, BRIDGE_MAX_DEPTH).into_iter().skip(1) {
                if let Some(Rank::Small(m)) = lid::encode(&reduct, 0) {
                    if m != n && m < limit && (bit_set(known, m) || closed_now.contains(&m)) {
                        return (n, Some(format!("{n} {m} {} -", fmt_link_steps(&steps))));
                    }
                }
            }
            (n, None)
        })
        .collect();

    let mut lines = Vec::new();
    let mut bridged = HashSet::new();
    let mut still = Vec::new();
    for (n, hit) in direct {
        if let Some(line) = hit {
            lines.push(line);
            bridged.insert(n);
        } else if n < limit {
            still.push(n);
        }
    }

    // 2. Two-sided meet against newly closed LIDs in this run (small bounded map).
    if !still.is_empty() && !closed_now.is_empty() && closed_now.len() <= 32_768 {
        let mut closed_map: HashMap<Vec<Node>, (u64, String)> = HashMap::new();
        for &m in closed_now {
            if m >= limit {
                continue;
            }
            for (reduct, steps) in bfs_reducts(m, 2) {
                closed_map
                    .entry(reduct)
                    .or_insert_with(|| (m, fmt_link_steps(&steps)));
            }
        }
        for &n in &still {
            for (reduct, steps) in bfs_reducts(n, 2) {
                if let Some((m, rsteps)) = closed_map.get(&reduct) {
                    if *m != n {
                        lines.push(format!("{n} {m} {} {rsteps}", fmt_link_steps(&steps)));
                        bridged.insert(n);
                        break;
                    }
                }
            }
        }
    }
    lines.sort();
    (lines, bridged)
}

struct Stage4Out {
    demand_patterns: Vec<PatternCert>,
    synth_safe: Vec<(u64, Vec<String>, Table)>,
    intersections: Vec<InterCert>,
    schemes: Vec<SchemeCert>,
    counter_marks: Vec<CounterMarkCert>,
    indexed_marks: Vec<IndexedMarkCert>,
    towers2: Vec<Towers2Cert>,
    ind_schemes: Vec<IndSchemeCert>,
    memory_text: String,
    memory_count: usize,
    bridges_text: String,
    bridges_count: usize,
    late_pos: Vec<u64>,
    remaining: Vec<u64>,
}

fn partition_hits<T>(
    hits: Vec<(u64, Option<T>)>,
    closed: &mut HashSet<u64>,
    out: &mut Vec<T>,
) -> Vec<u64> {
    let mut rem = Vec::new();
    for (lid, hit) in hits {
        match hit {
            Some(c) => {
                closed.insert(lid);
                out.push(c);
            }
            None => rem.push(lid),
        }
    }
    rem
}

fn with_lid_nodes<T>(lid: u64, f: impl FnOnce(&[Node]) -> Option<T>) -> Option<T> {
    let mut tree = Vec::new();
    lid::decode(lid, 0, &mut tree)?;
    f(&tree)
}

/// Stage 4: (a) cheap `demand_status` triage (`10k` in `--fast`, `50k` + eager in default),
/// `find_pattern_demand_guided`), (b) `find_counter_mark` + `find_ind_scheme` + `find_scheme_multiphase`,
/// (c) `synth_counter_mark` (merged into `countermarks.txt`), (d) trimmed `synth_safe_deep`,
/// (e) `DivergenceMemory` + bitset bridges, (f) `prove_normal_demand(3M)` on `TraceProfile::Variable`.
fn stage4_synth_schemes_bridges_demand(
    lids: &[u64],
    closed_so_far: &HashSet<u64>,
    opts: &CloseOpts<'_>,
) -> Result<Stage4Out, String> {
    let mode = opts.mode;
    let deep = mode == CloseMode::Deep;
    let fast = mode == CloseMode::Fast;
    let mut closed_now = closed_so_far.clone();

    // (a) Cheap demand_status triage (`10k` in `--fast`, `50k` + eager retry in default/deep).
    enum TriageHit {
        Normal,
        Pattern(PatternCert),
        Open,
    }
    let tri_work = if fast {
        DEMAND_TRIAGE_WORK_FAST
    } else {
        DEMAND_TRIAGE_WORK
    };
    let tri_hits: Vec<(u64, TriageHit)> = lids
        .par_iter()
        .map(|&lid| {
            let hit = match demand_status(lid, tri_work) {
                DemandStatus::Normal(_) => TriageHit::Normal,
                DemandStatus::HeadLoop(w) | DemandStatus::NfLoop(w) => {
                    match find_pattern_demand_guided(lid, w) {
                        Some(cert) => TriageHit::Pattern(cert),
                        None => TriageHit::Open,
                    }
                }
                DemandStatus::BudgetExhausted if !fast => {
                    let mut tree = Vec::new();
                    if lid::decode(lid, 0, &mut tree).is_some()
                        && matches!(
                            demand_eval_eager_nodes(&tree, DEMAND_TRIAGE_WORK),
                            DemandStatus::Normal(_)
                        )
                    {
                        TriageHit::Normal
                    } else {
                        TriageHit::Open
                    }
                }
                DemandStatus::BudgetExhausted => TriageHit::Open,
            };
            (lid, hit)
        })
        .collect();
    let (mut late_pos, mut demand_patterns, mut rem) = (Vec::new(), Vec::new(), Vec::new());
    for (lid, hit) in tri_hits {
        match hit {
            TriageHit::Normal => {
                closed_now.insert(lid);
                late_pos.push(lid);
            }
            TriageHit::Pattern(cert) => {
                closed_now.insert(cert.lid);
                demand_patterns.push(cert);
            }
            TriageHit::Open => rem.push(lid),
        }
    }

    // (b) Fast counter-mark automata (`Tag G`/`Tag P`), indexed marks, towers2, inductive & multi-phase schemes.
    let (mut counter_marks, mut indexed_marks, mut towers2, mut ind_schemes, mut schemes) =
        (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
    let cm_hits: Vec<_> = rem.par_iter().map(|&l| (l, find_counter_mark(l))).collect();
    let after_cm = partition_hits(cm_hits, &mut closed_now, &mut counter_marks);
    // Default/deep already ran full `indexed_marks` in Stage 6d/6e; only `--fast` needs it here.
    let im_hits: Vec<_> = after_cm
        .par_iter()
        .map(|&l| (l, fast.then(|| find_indexed_mark_fast(l)).flatten()))
        .collect();
    let after_im = partition_hits(im_hits, &mut closed_now, &mut indexed_marks);
    let t2_hits: Vec<_> = after_im.par_iter().map(|&l| (l, find_towers2(l))).collect();
    let after_t2 = partition_hits(t2_hits, &mut closed_now, &mut towers2);
    towers2.sort_by_key(|c| c.lid);
    let ind_hits: Vec<_> = after_t2
        .par_iter()
        .map(|&l| (l, find_ind_scheme(l)))
        .collect();
    let after_ind = partition_hits(ind_hits, &mut closed_now, &mut ind_schemes);
    ind_schemes.sort_by_key(|c| c.lid);

    let after_sc = match mode {
        CloseMode::Fast => after_ind,
        CloseMode::Default | CloseMode::Deep => {
            let (lim, cap) = if deep { (96, 2048) } else { (32, 1024) };
            let sc_hits: Vec<_> = after_ind
                .par_iter()
                .map(|&lid| (lid, find_scheme_multiphase(lid, lim, cap)))
                .collect();
            let rem_sc = partition_hits(sc_hits, &mut closed_now, &mut schemes);
            schemes.sort_by_key(|c| c.lid);
            rem_sc
        }
    };

    // (c) CDCL SAT `Tag P` counter-mark & `Tag I` synthesizers (fast tiers unless `--deep`).
    let cms_hits: Vec<_> = after_sc
        .par_iter()
        .map(|&lid| {
            let hit = if deep {
                synth_counter_mark(lid)
            } else {
                with_lid_nodes(lid, synth_counter_mark_fast_nodes).map(|mut c| {
                    c.lid = lid;
                    c
                })
            };
            (lid, hit)
        })
        .collect();
    let after_cms = partition_hits(cms_hits, &mut closed_now, &mut counter_marks);
    counter_marks.sort_by_key(|c| c.lid);

    let ims_hits: Vec<_> = after_cms
        .par_iter()
        .map(|&lid| {
            let hit = if deep {
                synth_tag_i(lid)
            } else {
                with_lid_nodes(lid, synth_tag_i_fast_nodes).map(|mut c| {
                    c.lid = lid;
                    c
                })
            };
            (lid, hit)
        })
        .collect();
    let after_ims = partition_hits(ims_hits, &mut closed_now, &mut indexed_marks);
    indexed_marks.sort_by_key(|c| c.lid);

    // (d) Tier-1 `synth_safe` (`Verify.lean` + `Intersections.lean`, skipped in `--fast`).
    let (mut synth_safe_vec, mut intersections, mut rem) = (Vec::new(), Vec::new(), Vec::new());
    if fast {
        rem = after_ims;
    } else {
        let synth_pre = if deep { 3 } else { 1 };
        let synth_hits: Vec<(u64, Option<SynthCert>)> = after_ims
            .par_iter()
            .map(|&lid| (lid, synth_safe(lid, synth_pre)))
            .collect();
        for (lid, hit) in synth_hits {
            match hit {
                Some(SynthCert::Safe { lid, paths, table }) => {
                    closed_now.insert(lid);
                    synth_safe_vec.push((lid, paths, table));
                }
                Some(SynthCert::Inter(ic)) => {
                    closed_now.insert(ic.lid);
                    intersections.push(ic);
                }
                None => rem.push(lid),
            }
        }
        synth_safe_vec.sort_by_key(|c| c.0);
        intersections.sort_by_key(|c| c.lid);
    }

    // (e) Closed-subtree WHNF / non-normalization divergence memory (`memory.txt`) + bitset bridges.
    let (mut memory_count, mut memory_text) = (0usize, String::new());
    if !fast {
        let mut mem = DivergenceMemory::new();
        mem.seed_canonical();
        for sc in &schemes {
            mem.seed_scheme(sc);
        }
        let mut mem_closed: HashSet<u64> = HashSet::new();
        for &lid in &rem {
            if mem.propose(lid, 32, 2048, true).is_some() {
                mem_closed.insert(lid);
                closed_now.insert(lid);
            }
        }
        memory_count = mem_closed.len();
        if memory_count > 0 {
            memory_text = mem.format_lean_for(&mem_closed);
        }
        rem.retain(|n| !mem_closed.contains(n));
    }

    let mut bridges_text = String::new();
    let mut bridges_count = 0usize;
    if let (Some(known_p), Some(limit)) = (opts.known_path, opts.limit) {
        if !rem.is_empty() {
            let known = fs::read(known_p).map_err(|e| format!("read known failed: {e}"))?;
            if let Some(signs_p) = opts.signs_path {
                let signs = fs::read(signs_p).map_err(|e| format!("read signs failed: {e}"))?;
                if signs.len() != known.len() {
                    return Err("signs.bin and known.bin byte lengths differ".to_owned());
                }
            }
            let (lines, bridged) = probe_bitset_bridges(&rem, &closed_now, &known, limit);
            bridges_count = lines.len();
            for line in lines {
                bridges_text.push_str(&line);
                bridges_text.push('\n');
            }
            rem.retain(|n| !bridged.contains(n));
        }
    }

    // (f) Late high-work demand normalizer (`3_000_000`) targeted ONLY at `TraceProfile::Variable`.
    let mut still_open = Vec::new();
    if deep {
        let ir_opts = ExtractOpts {
            max_events: 1_024,
            ..ExtractOpts::default()
        };
        let pos_hits: Vec<(u64, bool)> = rem
            .par_iter()
            .map(|&lid| {
                let is_var = extract_counter_ir_lid(lid, &ir_opts).is_some_and(|ir| {
                    matches!(ir.profile, TraceProfile::Variable | TraceProfile::Normal)
                });
                (lid, is_var && prove_normal_demand(lid, DEMAND_VAR_WORK))
            })
            .collect();
        for (lid, ok) in pos_hits {
            if ok {
                late_pos.push(lid);
            } else {
                still_open.push(lid);
            }
        }
    } else {
        still_open = rem;
    }
    late_pos.sort_unstable();
    Ok(Stage4Out {
        demand_patterns,
        synth_safe: synth_safe_vec,
        intersections,
        schemes,
        counter_marks,
        indexed_marks,
        towers2,
        ind_schemes,
        memory_text,
        memory_count,
        bridges_text,
        bridges_count,
        late_pos,
        remaining: still_open,
    })
}

fn format_summary(c: &StageCounts, elapsed: f64) -> String {
    let closed = c.input.saturating_sub(c.remaining);
    let pct = if c.input == 0 {
        100.0
    } else {
        100.0 * closed as f64 / c.input as f64
    };
    format!(
        "{{\n  \"input\": {},\n  \"closed\": {closed},\n  \"remaining\": {},\n  \"closure_pct\": {pct:.2},\n  \"elapsed_secs\": {elapsed:.3},\n  \"stages\": {{\n    \"routes_s1\": {},\n    \"certs_s1\": {},\n    \"rates\": {},\n    \"unitaries\": {},\n    \"patterns\": {},\n    \"certs_ext\": {},\n    \"routes_ext\": {},\n    \"counter_marks\": {},\n    \"indexed_marks\": {},\n    \"towers2\": {},\n    \"certs_synth\": {},\n    \"intersections\": {},\n    \"schemes_ext\": {},\n    \"ind_schemes\": {},\n    \"memory_ext\": {},\n    \"bridges_ext\": {},\n    \"late_pos_ext\": {},\n    \"relay\": {},\n    \"lambdai\": {},\n    \"ctl\": {},\n    \"bw\": {},\n    \"endo_fast\": {},\n    \"typed\": {},\n    \"word_machines\": {},\n    \"bohm_loop\": {},\n    \"counter_loop\": {},\n    \"pretrap\": {},\n    \"exp_stack\": {},\n    \"tau_marks\": {},\n    \"iso_pump\": {},\n    \"hole_return\": {},\n    \"endo_deep\": {},\n    \"ctl_ext\": {},\n    \"demand_norm\": {},\n    \"system_f\": {},\n    \"bw_v12\": {},\n    \"k_algebra\": {},\n    \"app_rep_peel\": {},\n    \"krivine_pds\": {},\n    \"non_erasing_peel\": {},\n    \"k_conveyor\": {},\n    \"krivine_param\": {},\n    \"krivine_steps\": {}\n  }}\n}}\n",
        c.input, c.remaining, c.routes_s1, c.certs_s1, c.rates, c.unitaries, c.patterns,
        c.certs_ext, c.routes_ext, c.counter_marks, c.indexed_marks, c.towers2, c.certs_synth,
        c.intersections, c.schemes_ext, c.ind_schemes, c.memory_ext, c.bridges_ext,
        c.late_pos_ext, c.relay, c.lambdai, c.ctl, c.bw, c.iterate_classes, c.typed,
        c.v12.word_machines, c.v12.bohm_loop, c.v12.counter_loop, c.v12.pretrap, c.v12.exp_stack,
        c.v12.tau_marks, c.v12.iso_pump, c.v12.hole_return, c.v12.endo_classes, c.v12.ctl_ext,
        c.v12.demand_norm, c.v12.system_f, c.v12.bw_v12, c.v12.k_algebra, c.v12.app_rep_peel,
        c.v12.krivine_pds, c.v12.non_erasing_peel, c.v12.k_conveyor, c.v12.krivine_param, c.v12.krivine_steps
    )
}

pub fn cmd_close(args: &[String]) -> Result<(), String> {
    let opts = parse_args(args)?;
    let t0 = Instant::now();
    let lids = parse_lids(opts.input_path)?;
    let out_dir = Path::new(opts.out_dir);
    fs::create_dir_all(out_dir).map_err(|e| format!("mkdir failed: {e}"))?;

    let mut counts = StageCounts {
        input: lids.len(),
        ..Default::default()
    };
    let mut closed_so_far: HashSet<u64> = HashSet::new();

    let (routes_s1, mut certs_s1, rem) = stage1_routes(&lids);
    closed_so_far.extend(routes_s1.iter().map(|c| c.lid));
    closed_so_far.extend(certs_s1.iter().map(|c| c.lid));
    counts.routes_s1 = routes_s1.len();
    write_text(
        out_dir,
        "routes_s1.txt",
        &format_route_batch(&routes_s1).ok_or("duplicate LID in routes_s1")?,
    )?;

    let (rates, unitaries, mut patterns, rem) =
        stage2_rates_unitaries_patterns(&rem, opts.mode == CloseMode::Deep);
    closed_so_far.extend(rates.iter().map(|c| c.lid));
    closed_so_far.extend(unitaries.iter().map(|c| c.lid));
    closed_so_far.extend(patterns.iter().map(|c| c.lid));
    counts.rates = rates.len();
    counts.unitaries = unitaries.len();
    write_text(out_dir, "rates.txt", &format_rate_batch(&rates))?;
    write_text(out_dir, "unitaries.txt", &format_unitary_batch(&unitaries))?;

    let s3 = stage3_extended_and_curated(&rem, opts.mode == CloseMode::Fast);
    closed_so_far.extend(s3.curated_certs.iter().map(|c| c.lid));
    closed_so_far.extend(s3.ext_certs.iter().map(|c| c.lid));
    closed_so_far.extend(s3.routes.iter().map(|c| c.lid));
    certs_s1.extend(s3.curated_certs);
    certs_s1.sort_by_key(|c| c.lid);
    counts.certs_s1 = certs_s1.len();
    counts.certs_ext = s3.ext_certs.len();
    counts.routes_ext = s3.routes.len();
    write_text(
        out_dir,
        "certs_s1.txt",
        &format_lean_certs(&certs_s1, tables::catalog()).ok_or("duplicate LID in certs_s1")?,
    )?;
    write_text(
        out_dir,
        "certs_ext.txt",
        &format_lean_certs(&s3.ext_certs, extended_tables()).ok_or("duplicate LID in certs_ext")?,
    )?;
    write_text(
        out_dir,
        "routes_ext.txt",
        &format_route_batch(&s3.routes).ok_or("duplicate LID in routes_ext")?,
    )?;

    // Run fast v1.1.0 + v1.2.0 provers BEFORE heavy Stage-4 CDCL/SAT synthesis so
    // already-closed LIDs skip expensive synthesis and seed `closed_so_far`.
    let v11_v12_deep = opts.mode != CloseMode::Fast;
    let s5 = crate::cmd_close_v11::run_v11_closure(&s3.remaining, out_dir, v11_v12_deep)?;
    let s6 = crate::cmd_close_v12::run_v12_closure(&s5.remaining, out_dir, v11_v12_deep)?;
    for &lid in &s3.remaining {
        if s6.remaining.binary_search(&lid).is_err() {
            closed_so_far.insert(lid);
        }
    }
    (
        counts.relay,
        counts.lambdai,
        counts.ctl,
        counts.bw,
        counts.iterate_classes,
        counts.typed,
    ) = (
        s5.relay,
        s5.lambdai,
        s5.ctl,
        s5.bw,
        s5.iterate_classes,
        s5.typed,
    );
    let s4 = stage4_synth_schemes_bridges_demand(&s6.remaining, &closed_so_far, &opts)?;
    counts.v12 = s6;
    patterns.extend(s4.demand_patterns);
    patterns.sort_by_key(|c| c.lid);
    counts.patterns = patterns.len();
    counts.counter_marks = s4.counter_marks.len();
    counts.indexed_marks = s4.indexed_marks.len();
    counts.towers2 = s4.towers2.len();
    counts.certs_synth = s4.synth_safe.len();
    counts.intersections = s4.intersections.len();
    counts.schemes_ext = s4.schemes.len();
    counts.ind_schemes = s4.ind_schemes.len();
    counts.memory_ext = s4.memory_count;
    counts.bridges_ext = s4.bridges_count;
    counts.late_pos_ext = s4.late_pos.len();
    counts.remaining = s4.remaining.len();

    write_text(out_dir, "patterns.txt", &format_pattern_batch(&patterns))?;
    write_text(
        out_dir,
        "certs_synth.txt",
        &format_synth_safe_batch(&s4.synth_safe).ok_or("duplicate LID in certs_synth")?,
    )?;
    write_text(
        out_dir,
        "intersections.txt",
        &format_inter_batch(&s4.intersections),
    )?;
    write_text(
        out_dir,
        "schemes_ext.txt",
        &format_scheme_batch(&s4.schemes),
    )?;
    write_text(
        out_dir,
        "countermarks.txt",
        &format_counter_mark_batch(&s4.counter_marks),
    )?;
    write_text(
        out_dir,
        "indexedmarks.txt",
        &format_indexed_mark_batch(&s4.indexed_marks),
    )?;
    write_text(out_dir, "towers2.txt", &format_towers2_batch(&s4.towers2))?;
    write_text(
        out_dir,
        "indschemes.txt",
        &format_ind_scheme_batch(&s4.ind_schemes),
    )?;
    if !s4.memory_text.is_empty() {
        write_text(out_dir, "memory.txt", &s4.memory_text)?;
    }
    if !s4.bridges_text.is_empty() {
        write_text(out_dir, "bridges_ext.txt", &s4.bridges_text)?;
    }
    write_text(out_dir, "late_pos_ext.txt", &format_lids(&s4.late_pos))?;
    write_text(out_dir, "remaining_open.txt", &format_lids(&s4.remaining))?;

    let elapsed = t0.elapsed().as_secs_f64();
    let summary = format_summary(&counts, elapsed);
    write_text(out_dir, "summary.json", &summary)?;

    let closed = counts.input.saturating_sub(counts.remaining);
    let pct = if counts.input == 0 {
        100.0
    } else {
        100.0 * closed as f64 / counts.input as f64
    };
    println!(
        "CLOSED {closed}/{} ({pct:.2}%) routes_s1={} certs_s1={} rates={} unitaries={} patterns={} certs_ext={} routes_ext={} counter_marks={} indexed_marks={} towers2={} certs_synth={} inter={} schemes={} ind_schemes={} memory={} bridges={} late_pos={} relay={} lambdai={} ctl={} bw={} endo_fast={} typed={} wm={} bl={} cl={} pt={} exp={} tm={} ip={} hr={} endo_deep={} ctl_ext={} dem={} sf={} bw_v12={} bkalg={} bar={} bpds={} blip={} bkc={} bkp={} bks={} remaining={} time={elapsed:.2}s out={}",
        counts.input, counts.routes_s1, counts.certs_s1, counts.rates, counts.unitaries,
        counts.patterns, counts.certs_ext, counts.routes_ext, counts.counter_marks,
        counts.indexed_marks, counts.towers2, counts.certs_synth, counts.intersections,
        counts.schemes_ext, counts.ind_schemes, counts.memory_ext, counts.bridges_ext,
        counts.late_pos_ext, counts.relay, counts.lambdai, counts.ctl, counts.bw,
        counts.iterate_classes, counts.typed, counts.v12.word_machines, counts.v12.bohm_loop,
        counts.v12.counter_loop, counts.v12.pretrap, counts.v12.exp_stack, counts.v12.tau_marks,
        counts.v12.iso_pump, counts.v12.hole_return, counts.v12.endo_classes, counts.v12.ctl_ext,
        counts.v12.demand_norm, counts.v12.system_f, counts.v12.bw_v12, counts.v12.k_algebra,
        counts.v12.app_rep_peel, counts.v12.krivine_pds, counts.v12.non_erasing_peel, counts.v12.k_conveyor,
        counts.v12.krivine_param, counts.v12.krivine_steps, counts.remaining, opts.out_dir
    );
    Ok(())
}
