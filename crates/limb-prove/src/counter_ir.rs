//! Bounded head-event tracer and exact `i128` piecewise-linear counter skeleton extractor.
//!
//! Pure Rust, `wasm32`-clean, zero floats, zero external dependencies. Every extracted law is
//! explicitly tagged `"proof_status": "empirical_fit"` (never claims a formal Lean proof).

use limb_codec::{lid, Node, APP};
use std::cmp::Reverse;
use std::collections::HashMap;
use std::fmt::{Display, Write as _};

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TraceMode {
    #[default]
    Strong,
    Whnf,
}
impl TraceMode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Strong => "strong",
            Self::Whnf => "whnf",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExtractOpts {
    pub max_events: usize,
    pub mode: TraceMode,
    pub source: String,
}
impl Default for ExtractOpts {
    fn default() -> Self {
        Self {
            max_events: 32_768,
            mode: TraceMode::Strong,
            source: String::new(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceEvent {
    pub step_idx: u64,
    pub head_symbol: u32,
    pub exposed_lams: u64,
    pub stack_depth: u64,
    pub branch_depth: u64,
    pub term_size: u64,
    pub arg_sizes: [u64; 2],
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TraceProfile {
    #[default]
    Normal,
    NoLambda,
    LambdaOnly,
    Variable,
}
impl TraceProfile {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Normal => "normal",
            Self::NoLambda => "no_lambda",
            Self::LambdaOnly => "lambda_only",
            Self::Variable => "variable",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ModelKind {
    Linear,
    Quadratic,
    Cubic,
    Double,
    Fibonacci,
    CoupledAffine,
}
impl ModelKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Linear => "linear",
            Self::Quadratic => "quadratic",
            Self::Cubic => "cubic",
            Self::Double => "double",
            Self::Fibonacci => "fibonacci",
            Self::CoupledAffine => "coupled_affine",
        }
    }
    pub const fn degree(self) -> u8 {
        match self {
            Self::Linear => 1,
            Self::Quadratic => 2,
            Self::Cubic => 3,
            _ => 0,
        }
    }
    const fn blind_class(self) -> &'static str {
        match self {
            Self::Linear => "affine_counter_deg1",
            Self::Quadratic => "polynomial_counter_deg2",
            Self::Cubic => "polynomial_counter_deg3",
            Self::Double => "exponential_doubling_counter",
            Self::Fibonacci => "fibonacci_linear_recurrence_counter",
            Self::CoupledAffine => "coupled_piecewise_affine_counter",
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Differences {
    pub d1_step: Option<i128>,
    pub d2_step: Option<i128>,
    pub d3_step: Option<i128>,
    pub d1_lams: Option<i128>,
    pub d2_lams: Option<i128>,
    pub d3_lams: Option<i128>,
    pub d1_stack: Option<i128>,
    pub d2_stack: Option<i128>,
    pub d3_stack: Option<i128>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transition {
    pub from_phase: usize,
    pub to_phase: usize,
    pub guard: String,
    pub matrix_a: Vec<Vec<i128>>,
    pub offset_b: Vec<i128>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BlindHint {
    pub counter_machine_class: String,
    pub pure_affine_registers: bool,
    pub multi_location_phases: usize,
    pub monotone_unbounded_registers: Vec<String>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CounterIr {
    pub schema: &'static str,
    pub proof_status: &'static str,
    pub source: String,
    pub trace_mode: TraceMode,
    pub total_events: usize,
    pub train_events: usize,
    pub profile: TraceProfile,
    pub found: bool,
    pub marker: String,
    pub marker_width: usize,
    pub start_step: u64,
    pub fit_visits: usize,
    pub verified_visits: usize,
    pub mismatches: usize,
    pub degree: u8,
    pub model_kind: Option<ModelKind>,
    pub phases: usize,
    pub registers: Vec<String>,
    pub initial_state: Vec<i128>,
    pub differences: Differences,
    pub transitions: Vec<Transition>,
    pub blind_hint: BlindHint,
}

#[derive(Default)]
struct Scope {
    parent: usize,
    start: u64,
    split: u64,
    depth: u64,
    end: usize,
}

/// Render packed head symbol `(site_id << 1) | stack_empty` as `A..Z`/`a..z` or `[L26]`/`[l26]`.
pub fn format_head_symbol(sym: u32, out: &mut String) {
    let (site, empty) = (sym >> 1, (sym & 1) != 0);
    if site < 26 {
        out.push(((if empty { b'a' } else { b'A' }) + site as u8) as char);
    } else {
        let _ = write!(out, "[{}{site}]", if empty { 'l' } else { 'L' });
    }
}

#[inline]
fn locate(scopes: &[Scope], mut env: usize, level: u64) -> &Scope {
    while level < scopes[env].start {
        env = scopes[env].parent;
    }
    &scopes[env]
}

/// Trace up to `max_events` head-lambda visits directly over a preorder `Node` slice.
pub fn trace_head_events(
    tree: &[Node],
    max_events: usize,
    mode: TraceMode,
) -> (Vec<TraceEvent>, TraceProfile) {
    if tree.is_empty() || max_events == 0 {
        return (Vec::new(), TraceProfile::Normal);
    }
    let mut sizes = vec![0u64; tree.len()];
    for i in (0..tree.len()).rev() {
        let n = tree[i];
        let mut s = n.k.saturating_add(1);
        if n.v == APP && n.right > i + 1 && n.right < tree.len() {
            s = s
                .saturating_add(sizes[i + 1])
                .saturating_add(sizes[n.right]);
        }
        sizes[i] = s;
    }
    let mut events = Vec::with_capacity(max_events.min(4096));
    let mut args: Vec<(usize, usize)> = Vec::new();
    let (mut branches, mut cap) = (Vec::new(), Vec::new());
    let mut scopes = vec![Scope::default()];
    let mut sites: HashMap<(usize, u64), u16> = HashMap::new();
    let (mut next_site, mut cur, mut exposed) = (0u16, (0usize, 0usize), 0u64);
    let (mut hit_neutral, mut normal) = (false, false);

    while let Some(&node) = tree.get(cur.0) {
        let mut neutral = false;
        if node.k != 0 {
            let start = scopes[cur.1].depth;
            let Some(inner) = start.checked_add(node.k) else {
                break;
            };
            let (count, used) = (args.len(), node.k.min(args.len() as u64));
            let keep = count - used as usize;
            let limit = node.k.min((max_events - events.len()) as u64);
            for j in 0..limit {
                let sd = if j < used { count as u64 - j } else { 0 };
                let empty = sd == 0;
                let site = *sites.entry((cur.0, node.k - j)).or_insert_with(|| {
                    let id = next_site;
                    next_site = next_site.saturating_add(1);
                    id
                });
                let rem = count.saturating_sub(j as usize);
                let a0 = if j < used { sizes[args[rem - 1].0] } else { 0 };
                let a1 = if j < used && rem >= 2 {
                    sizes[args[rem - 2].0]
                } else {
                    0
                };
                events.push(TraceEvent {
                    step_idx: events.len() as u64,
                    head_symbol: (u32::from(site) << 1) | u32::from(empty),
                    exposed_lams: exposed,
                    stack_depth: sd,
                    branch_depth: branches.len() as u64,
                    term_size: sizes[cur.0].saturating_sub(j),
                    arg_sizes: [a0, a1],
                });
                exposed = exposed.saturating_add(u64::from(empty));
            }
            if limit < node.k {
                break;
            }
            let split = start + used;
            if node.v != APP {
                if node.v >= inner {
                    break;
                }
                if node.v >= start && node.v < split {
                    cur = args[count - 1 - (node.v - start) as usize];
                    args.truncate(keep);
                    continue;
                }
                neutral = node.v >= start;
                args.truncate(keep);
            } else {
                if used != 0 {
                    cap.extend_from_slice(&args[keep..]);
                    args.truncate(keep);
                }
                let parent = cur.1;
                cur.1 = scopes.len();
                scopes.push(Scope {
                    parent,
                    start,
                    split,
                    depth: inner,
                    end: cap.len(),
                });
            }
        }
        if node.v == APP {
            let arg = match tree.get(node.right) {
                Some(&a) if node.right > cur.0 + 1 => a,
                _ => break,
            };
            let mut cl = (node.right, cur.1);
            if arg.k == 0 && arg.v != APP && cur.1 != 0 {
                let sc = locate(&scopes, cur.1, arg.v);
                if arg.v < sc.split {
                    cl = cap[sc.end - 1 - (arg.v - sc.start) as usize];
                }
            }
            args.push(cl);
            cur.0 += 1;
            continue;
        }
        if !neutral {
            let sc = locate(&scopes, cur.1, node.v);
            if node.v < sc.split {
                cur = cap[sc.end - 1 - (node.v - sc.start) as usize];
                continue;
            }
            if node.v >= sc.depth {
                break;
            }
        }
        hit_neutral = true;
        if mode == TraceMode::Whnf {
            break;
        }
        branches.append(&mut args);
        match branches.pop() {
            Some(br) => cur = br,
            None => {
                normal = true;
                break;
            }
        }
    }
    let prof = match (normal, hit_neutral, exposed > 0) {
        (true, _, _) => TraceProfile::Normal,
        (false, true, _) => TraceProfile::Variable,
        (false, false, true) => TraceProfile::LambdaOnly,
        (false, false, false) => TraceProfile::NoLambda,
    };
    (events, prof)
}

type Row3 = [i128; 3];
type Mat3 = [[i128; 3]; 3];
type CoupledData = (Vec<i128>, Vec<Mat3>, Vec<Row3>);
type Score = (
    u8,
    usize,
    usize,
    Reverse<usize>,
    Reverse<usize>,
    Reverse<u64>,
    Reverse<usize>,
);
const IND: [(ModelKind, u8, &[i128]); 5] = [
    (ModelKind::Linear, 5, &[2, -1]),
    (ModelKind::Quadratic, 4, &[3, -3, 1]),
    (ModelKind::Double, 3, &[3, -2]),
    (ModelKind::Fibonacci, 2, &[2, 0, -1]),
    (ModelKind::Cubic, 1, &[4, -6, 4, -1]),
];
const PERIODS: &[usize] = &[1, 2, 3, 4, 6, 8];

#[inline]
fn ev_row(e: &TraceEvent) -> Row3 {
    [
        e.step_idx.into(),
        e.exposed_lams.into(),
        e.stack_depth.into(),
    ]
}

#[inline]
fn next_ind(rows: &[Row3], idx: usize, p: usize, coeffs: &[i128]) -> Option<Row3> {
    let mut out = [0i128; 3];
    for (j, &c) in coeffs.iter().enumerate() {
        let prev = rows[idx - p * (j + 1)];
        for k in 0..3 {
            out[k] = out[k].checked_add(c.checked_mul(prev[k])?)?;
        }
    }
    Some(out)
}

#[inline]
fn step_c(mat: &Mat3, off: &Row3, s: Row3) -> Option<Row3> {
    let mut o = *off;
    for i in 0..3 {
        for j in 0..3 {
            o[i] = o[i].checked_add(mat[i][j].checked_mul(s[j])?)?;
        }
    }
    Some(o)
}

fn verify_tail(
    ev: &[TraceEvent],
    syms: &[u32],
    m: &[u32],
    hold: &[usize],
    buf: &mut Vec<Row3>,
    mut pred: impl FnMut(&[Row3], usize) -> Option<Row3>,
) -> bool {
    for (o, &hi) in hold.iter().enumerate() {
        let Some(pr) = pred(buf, o) else { return false };
        if pr != ev_row(&ev[hi]) {
            return false;
        }
        buf.push(pr);
    }
    let Some(ne) = pred(buf, hold.len()) else {
        return false;
    };
    let tot = ev.len();
    ne[0] + m.len() as i128 > tot as i128
        && (ne[0] >= tot as i128 || syms[ne[0] as usize..tot] == m[..tot - ne[0] as usize])
}

struct Cand {
    score: Score,
    model: ModelKind,
    meta: [usize; 5], // [p, w, cut, fit, ver]
    marker: Vec<u32>,
    rows: Vec<Row3>,
    coupled: Option<CoupledData>,
}

fn group_width(syms: &[u32], w: usize) -> HashMap<&[u32], Vec<usize>> {
    let mut g: HashMap<&[u32], Vec<usize>> = HashMap::new();
    for i in 0..=syms.len() - w {
        g.entry(&syms[i..i + w]).or_default().push(i);
    }
    g
}

fn mk_score(prio: u8, cyc: usize, ver: usize, p: usize, w: usize, st: i128, i0: usize) -> Score {
    (
        prio,
        cyc,
        ver,
        Reverse(p),
        Reverse(w),
        Reverse(st as u64),
        Reverse(i0),
    )
}

fn search_ind(ev: &[TraceEvent], syms: &[u32], widths: &[usize]) -> Option<Cand> {
    let (tot, mut best, mut buf, mut tr) = (ev.len(), None::<Cand>, Vec::new(), Vec::new());
    for &w in widths.iter().filter(|&&w| w < tot) {
        for (m, idx) in group_width(syms, w)
            .into_iter()
            .filter(|(_, v)| v.len() >= 10)
        {
            for &(model, prio, c) in &IND {
                let cuts: &[usize] = match model {
                    ModelKind::Linear | ModelKind::Quadratic => &[tot / 4],
                    ModelKind::Cubic | ModelKind::Fibonacci => &[tot / 4, tot / 8],
                    _ => &[tot / 4, tot / 8, tot / 16],
                };
                for &cut in cuts.iter().filter(|&&x| x >= 16) {
                    let sp = idx.partition_point(|&i| i + w <= cut);
                    let hold = &idx[sp..];
                    if hold.len() < 4 {
                        continue;
                    }
                    tr.clear();
                    tr.extend(idx[..sp].iter().map(|&i| ev_row(&ev[i])));
                    let n = tr.len();
                    for &p in PERIODS {
                        let k = c.len() * p;
                        if n < k + 4 * p {
                            break;
                        }
                        let (l, pr) = (
                            tr[n - 1][0] - tr[n - 1 - p][0],
                            tr[n - 1 - p][0] - tr[n - 1 - 2 * p][0],
                        );
                        let ok = match model {
                            ModelKind::Linear => l > 0 && l == pr,
                            ModelKind::Cubic => {
                                let d3 = tr[n - 1][0] - 3 * tr[n - 1 - p][0]
                                    + 3 * tr[n - 1 - 2 * p][0]
                                    - tr[n - 1 - 3 * p][0];
                                pr > 0 && l > pr && d3 > 0
                            }
                            _ => pr > 0 && l > pr,
                        };
                        if !ok || next_ind(&tr, n - 1, p, c) != Some(tr[n - 1]) {
                            continue;
                        }
                        let mut st = n - 1;
                        while st > k && next_ind(&tr, st - 1, p, c) == Some(tr[st - 1]) {
                            st -= 1;
                        }
                        if n - st < 4 * p
                            || next_ind(&tr, n, p, c)
                                .is_none_or(|r| r[0] + w as i128 <= cut as i128)
                        {
                            continue;
                        }
                        buf.clear();
                        buf.extend_from_slice(&tr[st - k..n]);
                        if !verify_tail(ev, syms, m, hold, &mut buf, |b, _| {
                            next_ind(b, b.len(), p, c)
                        }) {
                            continue;
                        }
                        let sc = mk_score(prio, (n - st) / p, hold.len(), p, w, buf[0][0], idx[0]);
                        if best.as_ref().is_none_or(|b| sc > b.score) {
                            let meta = [p, w, cut, n - (st - k), hold.len()];
                            best = Some(Cand {
                                score: sc,
                                model,
                                meta,
                                marker: m.to_vec(),
                                rows: buf.clone(),
                                coupled: None,
                            });
                        }
                    }
                }
            }
        }
    }
    best
}

/// Fraction-free Bareiss integer solver (`rem == 0`) for `s' = M * s + b`.
fn solve_phase(pairs: &[(Row3, Row3)]) -> Option<(Mat3, Row3)> {
    let mut rows: Vec<[i128; 7]> = pairs
        .iter()
        .map(|&(s, t)| [s[0], s[1], s[2], 1, t[0], t[1], t[2]])
        .collect();
    let (m, mut pcols, mut r, mut prev) = (rows.len(), Vec::with_capacity(4), 0usize, 1i128);
    for col in [3, 0, 1, 2] {
        let Some(pr) = (r..m).find(|&i| rows[i][col] != 0) else {
            continue;
        };
        rows.swap(r, pr);
        let piv = rows[r][col];
        for i in (r + 1)..m {
            let f = rows[i][col];
            for j in 0..7 {
                let num = rows[i][j]
                    .checked_mul(piv)?
                    .checked_sub(f.checked_mul(rows[r][j])?)?;
                if num % prev != 0 {
                    return None;
                }
                rows[i][j] = num / prev;
            }
        }
        pcols.push(col);
        prev = piv;
        r += 1;
        if r == 4 {
            break;
        }
    }
    let (mut mat, mut off) = ([[0i128; 3]; 3], [0i128; 3]);
    for tgt in 0..3 {
        let mut w = [0i128; 4];
        for k in (0..r).rev() {
            let (col, piv) = (pcols[k], rows[k][pcols[k]]);
            let mut rhs = rows[k][4 + tgt];
            for &c2 in &pcols[k + 1..] {
                rhs = rhs.checked_sub(rows[k][c2].checked_mul(w[c2])?)?;
            }
            if piv == 0 || rhs % piv != 0 {
                return None;
            }
            w[col] = rhs / piv;
        }
        mat[tgt] = [w[0], w[1], w[2]];
        off[tgt] = w[3];
    }
    pairs
        .iter()
        .all(|&(s, t)| step_c(&mat, &off, s) == Some(t))
        .then_some((mat, off))
}

fn search_coupled(ev: &[TraceEvent], syms: &[u32], widths: &[usize]) -> Option<Cand> {
    let (tot, cut, mut best, mut tr) = (ev.len(), ev.len() / 4, None::<Cand>, Vec::new());
    if cut < 16 {
        return None;
    }
    for &w in widths.iter().filter(|&&w| w < tot) {
        for (m, idx) in group_width(syms, w) {
            let sp = idx.partition_point(|&i| i + w <= cut);
            let hold = &idx[sp..];
            if hold.len() < 4 || sp < 10 {
                continue;
            }
            tr.clear();
            tr.extend(idx[..sp].iter().map(|&i| ev_row(&ev[i])));
            let n = tr.len();
            for &p in PERIODS {
                if n < 6 * p {
                    break;
                }
                let (mut mats, mut offs, mut min_m) = (Vec::new(), Vec::new(), usize::MAX);
                for ph in 0..p {
                    let pv: Vec<Row3> = (ph..n).step_by(p).map(|i| tr[i]).collect();
                    if pv.len() < 6 {
                        break;
                    }
                    let ps: Vec<(Row3, Row3)> = (1..pv.len() - 1)
                        .map(|j| {
                            let s0 = [pv[j][0] - pv[j - 1][0], pv[j][1], pv[j][2]];
                            let s1 = [pv[j + 1][0] - pv[j][0], pv[j + 1][1], pv[j + 1][2]];
                            (s0, s1)
                        })
                        .collect();
                    let Some((mat, off)) = solve_phase(&ps[ps.len().saturating_sub(6)..]) else {
                        break;
                    };
                    let mc = ps
                        .iter()
                        .rev()
                        .take_while(|&&(a, b)| b[0] > 0 && step_c(&mat, &off, a) == Some(b))
                        .count();
                    if mc < 4 {
                        break;
                    }
                    min_m = min_m.min(mc);
                    mats.push(mat);
                    offs.push(off);
                }
                if mats.len() != p {
                    continue;
                }
                let min_m = min_m.min(n / p - 2);
                let mut cur = tr[n - 2 * p..n].to_vec();
                let pred = |h: &[Row3], o: usize| -> Option<Row3> {
                    let (a, b) = (h[h.len() - p], h[h.len() - 2 * p]);
                    let ns = step_c(
                        &mats[(n + o) % p],
                        &offs[(n + o) % p],
                        [a[0] - b[0], a[1], a[2]],
                    )?;
                    (ns[0] > 0)
                        .then(|| a[0].checked_add(ns[0]).map(|s| [s, ns[1], ns[2]]))
                        .flatten()
                };
                if pred(&cur, 0).is_none_or(|r| r[0] + w as i128 <= cut as i128)
                    || !verify_tail(ev, syms, m, hold, &mut cur, pred)
                {
                    continue;
                }
                let base = n - (min_m + 1) * p;
                let deltas: Vec<i128> = (0..p)
                    .map(|r| tr[base + r][0] - tr[base + r - p][0])
                    .collect();
                mats.rotate_left(base % p);
                offs.rotate_left(base % p);
                let mut rows = tr[base..n].to_vec();
                rows.extend_from_slice(&cur[2 * p..]);
                let sc = mk_score(0, min_m, hold.len(), p, w, rows[0][0], idx[0]);
                if best.as_ref().is_none_or(|b| sc > b.score) {
                    let meta = [p, w, cut, n - base, hold.len()];
                    best = Some(Cand {
                        score: sc,
                        model: ModelKind::CoupledAffine,
                        meta,
                        marker: m.to_vec(),
                        rows,
                        coupled: Some((deltas, mats, offs)),
                    });
                }
            }
        }
    }
    best
}

fn cdiff(seq: &[i128], ord: usize) -> Option<i128> {
    if seq.len() <= ord {
        return None;
    }
    let mut cur = seq.to_vec();
    for _ in 0..ord {
        cur = cur
            .windows(2)
            .map(|w| w[1].checked_sub(w[0]))
            .collect::<Option<Vec<_>>>()?;
    }
    let f = *cur.first()?;
    cur.iter().all(|&v| v == f).then_some(f)
}

fn lift_cand(c: &Cand) -> (Vec<String>, Vec<i128>, Vec<Transition>) {
    const BASE: [&str; 3] = ["step", "exposed_lams", "stack_depth"];
    let p = c.meta[0];
    let (names, si, sm, so) = if let Some((ref deltas, ref mats, ref offs)) = c.coupled {
        let names = ["step", "exposed_lams", "stack_depth", "delta_step"]
            .map(str::to_owned)
            .into();
        let (mut si, mut sm, mut so) = (Vec::new(), Vec::new(), Vec::new());
        for r in 0..p {
            let (v, m, o) = (c.rows[r], mats[r], offs[r]);
            si.push(vec![v[0], v[1], v[2], deltas[r]]);
            sm.push(vec![
                vec![1, m[0][1], m[0][2], m[0][0]],
                vec![0, m[1][1], m[1][2], m[1][0]],
                vec![0, m[2][1], m[2][2], m[2][0]],
                vec![0, m[0][1], m[0][2], m[0][0]],
            ]);
            so.push(vec![o[0], o[1], o[2], o[0]]);
        }
        (names, si, sm, so)
    } else {
        let pfxs: &[&str] = match c.model {
            ModelKind::Linear => &[""],
            ModelKind::Quadratic | ModelKind::Double => &["", "d1_"],
            ModelKind::Cubic => &["", "d1_", "d2_"],
            _ => &["", "d1_", "d1_next_"],
        };
        let names: Vec<String> = pfxs
            .iter()
            .flat_map(|px| BASE.iter().map(move |b| format!("{px}{b}")))
            .collect();
        let m = names.len();
        let (mut si, mut sm, mut so) = (Vec::new(), Vec::new(), Vec::new());
        for r in 0..p {
            let (v0, v1) = (c.rows[r], c.rows[r + p]);
            let (mut a, mut b, mut init) = (vec![vec![0; m]; m], vec![0; m], vec![0; m]);
            for k in 0..3 {
                init[k] = v0[k];
                a[k][k] = 1;
                if c.model == ModelKind::Linear {
                    b[k] = v1[k] - v0[k];
                    continue;
                }
                init[3 + k] = v1[k] - v0[k];
                a[k][3 + k] = 1;
                match c.model {
                    ModelKind::Quadratic => {
                        a[3 + k][3 + k] = 1;
                        b[3 + k] = c.rows[r + 2 * p][k] - 2 * v1[k] + v0[k];
                    }
                    ModelKind::Cubic => {
                        let (v2, v3) = (c.rows[r + 2 * p], c.rows[r + 3 * p]);
                        init[6 + k] = v2[k] - 2 * v1[k] + v0[k];
                        a[3 + k][3 + k] = 1;
                        a[3 + k][6 + k] = 1;
                        a[6 + k][6 + k] = 1;
                        b[6 + k] = v3[k] - 3 * v2[k] + 3 * v1[k] - v0[k];
                    }
                    ModelKind::Double => a[3 + k][3 + k] = 2,
                    _ => {
                        init[6 + k] = c.rows[r + 2 * p][k] - v1[k];
                        a[3 + k][6 + k] = 1;
                        a[6 + k][3 + k] = 1;
                        a[6 + k][6 + k] = 1;
                    }
                }
            }
            si.push(init);
            sm.push(a);
            so.push(b);
        }
        (names, si, sm, so)
    };
    let (m, dim) = (names.len(), p * names.len());
    let mut regs = Vec::with_capacity(dim);
    for s in 0..p {
        for n in &names {
            regs.push(if s == 0 {
                n.clone()
            } else {
                format!("{n}_q{s}")
            });
        }
    }
    let init = si.into_iter().flatten().collect();
    let trs = (0..p)
        .map(|r| {
            let (mut a, mut b) = (vec![vec![0; dim]; dim], vec![0; dim]);
            for s in 0..p - 1 {
                for j in 0..m {
                    a[s * m + j][(s + 1) * m + j] = 1;
                }
            }
            let dst = (p - 1) * m;
            for i in 0..m {
                a[dst + i][..m].copy_from_slice(&sm[r][i]);
                b[dst + i] = so[r][i];
            }
            Transition {
                from_phase: r,
                to_phase: (r + 1) % p,
                guard: format!("phase == {r}"),
                matrix_a: a,
                offset_b: b,
            }
        })
        .collect();
    (regs, init, trs)
}

/// Extract an empirical piecewise-linear counter-machine skeleton from a preorder `Node` slice.
pub fn extract_counter_ir_nodes(tree: &[Node], opts: &ExtractOpts) -> CounterIr {
    let (events, profile) = trace_head_events(tree, opts.max_events, opts.mode);
    let total = events.len();
    let mut ir = CounterIr {
        schema: "limb-counter-ir-1",
        proof_status: "no_law_found",
        source: opts.source.clone(),
        trace_mode: opts.mode,
        total_events: total,
        train_events: total / 4,
        profile,
        blind_hint: BlindHint {
            counter_machine_class: "none".to_owned(),
            ..Default::default()
        },
        ..Default::default()
    };
    if profile == TraceProfile::Normal || total < 32 {
        return ir;
    }
    let syms: Vec<u32> = events.iter().map(|e| e.head_symbol).collect();
    let widths: &[usize] = if opts.max_events >= 16_384 {
        &[1, 2, 3, 4, 6, 8, 12, 16, 24, 32]
    } else {
        &[1, 2, 3, 4, 6, 8, 12, 16]
    };
    let Some(c) =
        search_ind(&events, &syms, widths).or_else(|| search_coupled(&events, &syms, widths))
    else {
        return ir;
    };
    let (registers, initial_state, transitions) = lift_cand(&c);
    let [p, w, cut, fit, ver] = c.meta;
    let cols: [Vec<i128>; 3] =
        std::array::from_fn(|k| c.rows.iter().step_by(p).map(|r| r[k]).collect());
    for &sym in &c.marker {
        format_head_symbol(sym, &mut ir.marker);
    }
    let mono = ["step", "exposed_lams", "stack_depth"]
        .into_iter()
        .enumerate()
        .filter(|&(k, _)| {
            c.rows.len() > p && (p..c.rows.len()).all(|i| c.rows[i][k] > c.rows[i - p][k])
        })
        .map(|(_, n)| n.to_owned())
        .collect();
    CounterIr {
        proof_status: "empirical_fit",
        train_events: cut,
        found: true,
        marker_width: w,
        start_step: c.rows[0][0] as u64,
        fit_visits: fit,
        verified_visits: ver,
        degree: c.model.degree(),
        model_kind: Some(c.model),
        phases: p,
        registers,
        initial_state,
        differences: Differences {
            d1_step: cdiff(&cols[0], 1),
            d2_step: cdiff(&cols[0], 2),
            d3_step: cdiff(&cols[0], 3),
            d1_lams: cdiff(&cols[1], 1),
            d2_lams: cdiff(&cols[1], 2),
            d3_lams: cdiff(&cols[1], 3),
            d1_stack: cdiff(&cols[2], 1),
            d2_stack: cdiff(&cols[2], 2),
            d3_stack: cdiff(&cols[2], 3),
        },
        transitions,
        blind_hint: BlindHint {
            counter_machine_class: c.model.blind_class().to_owned(),
            pure_affine_registers: true,
            multi_location_phases: p,
            monotone_unbounded_registers: mono,
        },
        ..ir
    }
}

/// Decode a 64-bit LID and extract its empirical counter-machine skeleton.
pub fn extract_counter_ir_lid(lid_val: u64, opts: &ExtractOpts) -> Option<CounterIr> {
    let mut tree = Vec::new();
    lid::decode(lid_val, 0, &mut tree)?;
    let mut local = opts.clone();
    if local.source.is_empty() {
        local.source = format!("lid:{lid_val}");
    }
    Some(extract_counter_ir_nodes(&tree, &local))
}

fn jstr(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn push_arr<T: Display>(out: &mut String, xs: &[T], quoted: bool) {
    out.push('[');
    for (i, x) in xs.iter().enumerate() {
        let sep = if i != 0 { "," } else { "" };
        let _ = if quoted {
            write!(out, "{sep}\"{x}\"")
        } else {
            write!(out, "{sep}{x}")
        };
    }
    out.push(']');
}

impl CounterIr {
    /// Format this `CounterIr` as deterministic JSON (`schema: "limb-counter-ir-1"`).
    pub fn to_json(&self) -> String {
        let mut s = String::with_capacity(512);
        let mk = self
            .model_kind
            .map_or_else(|| "null".to_owned(), |m| format!("\"{}\"", m.as_str()));
        let (src, mrk) = (jstr(&self.source), jstr(&self.marker));
        let _ = write!(
            s,
            "{{\"schema\":\"{}\",\"proof_status\":\"{}\",\"source\":{src},\"trace_mode\":\"{}\",\
             \"total_events\":{},\"train_events\":{},\"profile\":\"{}\",\"found\":{},\"marker\":{mrk},\
             \"marker_width\":{},\"start_step\":{},\"fit_visits\":{},\"verified_visits\":{},\
             \"mismatches\":{},\"degree\":{},\"model_kind\":{mk},\"phases\":{},\"registers\":",
            self.schema, self.proof_status, self.trace_mode.as_str(), self.total_events,
            self.train_events, self.profile.as_str(), self.found, self.marker_width,
            self.start_step, self.fit_visits, self.verified_visits, self.mismatches,
            self.degree, self.phases
        );
        push_arr(&mut s, &self.registers, true);
        s.push_str(",\"initial_state\":");
        push_arr(&mut s, &self.initial_state, false);
        let d = &self.differences;
        let opt = |v: Option<i128>| v.map_or_else(|| "null".to_owned(), |n| n.to_string());
        let _ = write!(
            s,
            ",\"differences\":{{\"d1_step\":{},\"d2_step\":{},\"d3_step\":{},\
             \"d1_lams\":{},\"d2_lams\":{},\"d3_lams\":{},\"d1_stack\":{},\"d2_stack\":{},\
             \"d3_stack\":{}}},\"transitions\":[",
            opt(d.d1_step),
            opt(d.d2_step),
            opt(d.d3_step),
            opt(d.d1_lams),
            opt(d.d2_lams),
            opt(d.d3_lams),
            opt(d.d1_stack),
            opt(d.d2_stack),
            opt(d.d3_stack),
        );
        for (i, tr) in self.transitions.iter().enumerate() {
            let sep = if i != 0 { "," } else { "" };
            let _ = write!(
                s,
                "{sep}{{\"from_phase\":{},\"to_phase\":{},\"guard\":\"{}\",\"matrix_a\":[",
                tr.from_phase, tr.to_phase, tr.guard
            );
            for (ri, row) in tr.matrix_a.iter().enumerate() {
                if ri != 0 {
                    s.push(',');
                }
                push_arr(&mut s, row, false);
            }
            s.push_str("],\"offset_b\":");
            push_arr(&mut s, &tr.offset_b, false);
            s.push('}');
        }
        let bh = &self.blind_hint;
        let _ = write!(
            s,
            "],\"blind_hint\":{{\"counter_machine_class\":\"{}\",\"pure_affine_registers\":{},\
             \"multi_location_phases\":{},\"monotone_unbounded_registers\":",
            bh.counter_machine_class, bh.pure_affine_registers, bh.multi_location_phases
        );
        push_arr(&mut s, &bh.monotone_unbounded_registers, true);
        s.push_str("}}");
        s
    }
}
