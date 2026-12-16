//! Certified pure-β compressor (`limb golf`) minimizing BLC bits, LID rank, or AST nodes.
//!
//! SACRED INVARIANT: Pure β-reduction only (zero η-conversions). Every compression emitted
//! carries an independently verified 4-field `Links.lean` certificate (`<n> <m> <p> <q>`).
//! Pure Rust, `wasm32-unknown-unknown` compatible.

use crate::{extract, synthesis};
use limb_codec::lambda::{ast_nodes, blc_bit_len};
use limb_codec::{edges, lid, Node, Rank, APP};
use limb_eval::Engine;
use limb_prove::meet::{self, Link};
use num_bigint::BigUint;
use std::collections::{HashMap, HashSet, VecDeque};

/// Optimization objective for [`golf_tree`] and [`golf_rank`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Metric {
    #[default]
    Blc,
    Lid,
    Nodes,
}

impl Metric {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Blc => "blc",
            Self::Lid => "lid",
            Self::Nodes => "nodes",
        }
    }
}

/// Configuration knobs for all four pure-β compression strategies.
#[derive(Clone, Debug)]
pub struct GolfConfig {
    pub metric: Metric,
    pub max_steps: usize,
    pub max_nodes: usize,
    pub bfs_states: usize,
    pub bfs_depth: usize,
    pub extract_work: usize,
    pub let_rounds: usize,
    pub enable_au: bool,
    pub synth_stop: u64,
    pub synth_steps: usize,
    pub synth_nodes: usize,
}

impl Default for GolfConfig {
    fn default() -> Self {
        Self {
            metric: Metric::Blc,
            max_steps: 256,
            max_nodes: 4096,
            bfs_states: 256,
            bfs_depth: 6,
            extract_work: 500_000,
            let_rounds: 12,
            enable_au: false,
            synth_stop: 8192,
            synth_steps: 64,
            synth_nodes: 256,
        }
    }
}

/// Certified compression result produced by [`golf_tree`] or [`golf_rank`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GolfResult {
    pub input_rank: Rank,
    pub best_rank: Rank,
    pub best_tree: Vec<Node>,
    pub metric: Metric,
    pub metric_before: BigUint,
    pub metric_after: BigUint,
    pub blc_before: usize,
    pub blc_after: usize,
    pub nodes_before: usize,
    pub nodes_after: usize,
    pub strategy: &'static str,
    /// Verified 4-field `Links.lean` certificate (`<input_rank> <best_rank> <path_in> <path_best>`),
    /// present whenever `best_rank != input_rank`.
    pub link: Option<String>,
}

impl GolfResult {
    /// Exact total count of β-reduction steps across both branches of `self.link`
    /// (`<src> <dst> <lhs_steps> <rhs_steps>`, where `-` or empty contributes 0 steps and
    /// comma-separated paths count non-empty segments).
    pub fn link_steps(&self) -> u64 {
        let Some(cert) = self.link.as_deref() else {
            return 0;
        };
        let mut parts = cert.split_whitespace();
        let _ = (parts.next(), parts.next());
        let count_side = |side: Option<&str>| match side {
            None | Some("-") | Some("") => 0,
            Some(s) => s.split(',').filter(|seg| !seg.is_empty()).count() as u64,
        };
        count_side(parts.next()) + count_side(parts.next())
    }
}

fn score(tree: &[Node], rank: &Rank, metric: Metric) -> BigUint {
    match metric {
        Metric::Blc => BigUint::from(blc_bit_len(tree)),
        Metric::Lid => rank.to_biguint(),
        Metric::Nodes => BigUint::from(ast_nodes(tree)),
    }
}

fn step_join(a: &str, b: &str) -> String {
    match (a, b) {
        ("-", x) | (x, "-") => x.to_owned(),
        _ => format!("{a},{b}"),
    }
}

fn redex_path(tree: &[Node], target: usize) -> String {
    let (mut path, mut i) = (String::new(), 0);
    while i < target {
        let r = tree[i].right;
        path.push(if target < r { '0' } else { '1' });
        i = if target < r { i + 1 } else { r };
    }
    if path.is_empty() {
        "r".to_owned()
    } else {
        path
    }
}

fn join_bit_path(p: &str, s: &str) -> String {
    match (p == "r" || p.is_empty(), s == "r" || s.is_empty()) {
        (true, true) => "r".to_owned(),
        (true, false) => s.to_owned(),
        (false, true) => p.to_owned(),
        (false, false) => format!("{p}{s}"),
    }
}

fn follow_rank(engine: &mut Engine, rank: &Rank, paths: &str) -> Option<Rank> {
    if let Rank::Small(n) = *rank {
        return meet::follow(engine, n, paths);
    }
    let mut cur = rank.clone();
    if paths != "-" {
        for p in paths.split(',') {
            if p.is_empty() {
                return None;
            }
            cur = engine.at(&cur, 0, if p == "r" { "" } else { p })??;
        }
    }
    Some(cur)
}

/// Independently verify both β-reduction branches meet at the exact same term and format
/// the 4-field `Links.lean` line `<left> <right> <path_left> <path_right>`.
pub fn verify_link(
    engine: &mut Engine,
    left: &Rank,
    right: &Rank,
    path_left: &str,
    path_right: &str,
) -> Option<String> {
    if left == right
        || follow_rank(engine, left, path_left)? != follow_rank(engine, right, path_right)?
    {
        return None;
    }
    match (left, right) {
        (&Rank::Small(l), &Rank::Small(r)) => Some(limb_prove::format_link(&Link {
            left: l,
            right: r,
            path: path_left.to_owned(),
            other: path_right.to_owned(),
        })),
        _ => Some(format!(
            "{} {} {} {}",
            left.to_biguint(),
            right.to_biguint(),
            path_left,
            path_right
        )),
    }
}

fn tree_meta_at(tree: &[Node], base_depth: u64) -> Option<(Vec<u64>, Vec<usize>)> {
    let n = tree.len();
    if n == 0 {
        return None;
    }
    let (mut depth, mut end) = (vec![0u64; n], vec![0usize; n]);
    depth[0] = base_depth;
    for i in 0..n {
        let inner = depth[i].checked_add(tree[i].k)?;
        if tree[i].v == APP {
            let r = tree[i].right;
            if r <= i + 1 || r >= n {
                return None;
            }
            depth[i + 1] = inner;
            depth[r] = inner;
        }
    }
    for i in (0..n).rev() {
        end[i] = if tree[i].v == APP {
            end[tree[i].right]
        } else {
            i + 1
        };
    }
    Some((depth, end))
}

fn hoist_subterm(
    tree: &[Node],
    depth: &[u64],
    end: &[usize],
    i: usize,
    t: u64,
    d: u64,
) -> Option<Vec<Node>> {
    let h = depth[i].checked_add(t)?;
    let delta = h.checked_sub(d)?;
    let mut sub = Vec::with_capacity(end[i] - i);
    for (off, &node) in tree[i..end[i]].iter().enumerate() {
        let k = if off == 0 {
            node.k.checked_sub(t)?
        } else {
            node.k
        };
        let v = match node.v {
            APP => APP,
            v if v < d => v,
            v if v < h => return None,
            v => v - delta,
        };
        let right = if node.v == APP { node.right - i } else { 0 };
        sub.push(Node { k, v, right });
    }
    Some(sub)
}

fn push_shifted(out: &mut Vec<Node>, slice: &[Node], base: usize, sub_offset: usize) {
    for &n in slice {
        let right = if n.v == APP {
            base + (n.right - sub_offset)
        } else {
            0
        };
        out.push(Node {
            k: n.k,
            v: n.v,
            right,
        });
    }
}

fn collect_sites(tree: &[Node], end: &[usize], min_span: usize, limit: usize) -> Vec<(usize, u64)> {
    let mut sites = Vec::new();
    for j in 0..tree.len().min(limit) {
        if j == 0 || end[j] - j >= min_span {
            sites.push((j, 0));
            if tree[j].k > 0 {
                sites.push((j, tree[j].k));
            }
        }
    }
    sites.truncate(limit);
    sites
}

/// Splice `(λx. body) rhs` at site `(j, s)` (depth `d`), replacing each disjoint occurrence
/// `(occ_idx, replacement_tree)` inside `j..end[j]` and recording each replacement's bit-path.
fn splice_site(
    tree: &[Node],
    end: &[usize],
    j: usize,
    s: u64,
    d: u64,
    replacements: &[(usize, Vec<Node>)],
    rhs: &[Node],
) -> Option<(Vec<Node>, Vec<String>)> {
    let stop = end[j];
    let mut out = Vec::with_capacity(tree.len() + rhs.len() + 4);
    let mut crossing = Vec::new();
    for (p, &n) in tree[..j].iter().enumerate() {
        if n.v == APP && n.right > j {
            crossing.push(p);
        }
        out.push(n);
    }
    out.push(Node::app(s, 0));
    let (mut pending, mut path_stack): (Vec<(usize, usize)>, Vec<usize>) = (Vec::new(), Vec::new());
    let (mut cur_path, mut rel_paths) = (String::new(), Vec::with_capacity(replacements.len()));
    let (mut l, mut ri) = (j, 0usize);

    while l < stop {
        while pending.last().is_some_and(|&(_, r)| r == l) {
            let (app_out, _) = pending.pop().unwrap();
            out[app_out].right = out.len();
            if let Some(plen) = path_stack.pop() {
                cur_path.truncate(plen);
                cur_path.push('1');
            }
        }
        if ri < replacements.len() && l == replacements[ri].0 {
            rel_paths.push(cur_path.clone());
            let base = out.len();
            push_shifted(&mut out, &replacements[ri].1, base, 0);
            l = end[l];
            ri += 1;
        } else {
            let node = tree[l];
            let k = if l == j {
                node.k.checked_sub(s)?.checked_add(1)?
            } else {
                node.k
            };
            if node.v == APP {
                pending.push((out.len(), node.right));
                path_stack.push(cur_path.len());
                cur_path.push('0');
                out.push(Node::app(k, 0));
            } else {
                let v = if node.v >= d {
                    node.v.checked_add(1)?
                } else {
                    node.v
                };
                out.push(Node::var(k, v));
            }
            l += 1;
        }
    }
    let rhs_start = out.len();
    out[j].right = rhs_start;
    push_shifted(&mut out, rhs, rhs_start, 0);
    let tail_start = out.len();
    for p in crossing {
        out[p].right = tail_start + (tree[p].right - stop);
    }
    push_shifted(&mut out, &tree[stop..], tail_start, stop);
    Some((out, rel_paths))
}

fn score_tree_metric(tree: &[Node], metric: Metric) -> Option<BigUint> {
    match metric {
        Metric::Blc => Some(BigUint::from(blc_bit_len(tree))),
        Metric::Nodes => Some(BigUint::from(ast_nodes(tree))),
        Metric::Lid => lid::encode(tree, 0).map(|r| r.to_biguint()),
    }
}

fn expand_let_step(tree: &[Node], metric: Metric) -> Option<(Vec<Node>, String)> {
    let (depth, end) = tree_meta_at(tree, 0)?;
    let (mut best_score, mut best) = (score_tree_metric(tree, metric)?, None);
    for (j, s) in collect_sites(tree, &end, 3, 64) {
        let d = depth[j] + s;
        let mut groups: HashMap<Vec<Node>, Vec<(usize, u64)>> = HashMap::new();
        for i in (j + 1)..end[j] {
            if end[i] - i >= 2 {
                for t in 0..=tree[i].k.min(2) {
                    if let Some(sub) =
                        hoist_subterm(tree, &depth, &end, i, t, d).filter(|s| blc_bit_len(s) >= 10)
                    {
                        groups.entry(sub).or_default().push((i, t));
                    }
                }
            }
        }
        for (sub, mut raw) in groups {
            if raw.len() < 2 {
                continue;
            }
            raw.sort_unstable();
            let (mut repls, mut cursor) = (Vec::new(), 0usize);
            for (i, t) in raw {
                if i >= cursor {
                    repls.push((i, vec![Node::var(t, d)]));
                    cursor = end[i];
                }
            }
            if repls.len() < 2 {
                continue;
            }
            if let Some((cand, _)) = splice_site(tree, &end, j, s, d, &repls, &sub) {
                let Some(score) = score_tree_metric(&cand, metric) else {
                    continue;
                };
                let mut check = Vec::new();
                if score < best_score
                    && edges::contract(&cand, 0, j, &mut check).is_some()
                    && check == tree
                {
                    best_score = score;
                    best = Some((cand, redex_path(tree, j)));
                }
            }
        }
    }
    best
}

fn expand_let_metric(
    tree: &[Node],
    max_rounds: usize,
    metric: Metric,
) -> Option<(Vec<Node>, String)> {
    let (mut cur, mut rev_path, mut improved) = (tree.to_vec(), "-".to_owned(), false);
    for _ in 0..max_rounds {
        let Some((next, step)) = expand_let_step(&cur, metric) else {
            break;
        };
        rev_path = step_join(if step.is_empty() { "r" } else { &step }, &rev_path);
        cur = next;
        improved = true;
    }
    improved.then_some((cur, rev_path))
}

/// Iteratively hoist repeated closed/open subterms via pure-β `let`-sharing (`(λx. M) S`).
/// Returns `(expanded_tree, compressed_beta_path_to_input)` if BLC bit length decreased.
pub fn expand_blc_let(tree: &[Node], max_rounds: usize) -> Option<(Vec<Node>, String)> {
    expand_let_metric(tree, max_rounds, Metric::Blc)
}

struct AuState<'a> {
    a: &'a [Node],
    b: &'a [Node],
    da: Vec<u64>,
    db: Vec<u64>,
    ea: Vec<usize>,
    eb: Vec<usize>,
    d: u64,
    tmpl: Vec<Node>,
    hole: Option<(Vec<Node>, Vec<Node>)>,
}

impl AuState<'_> {
    fn walk(&mut self, ia: usize, ib: usize) -> Option<()> {
        let (na, nb) = (self.a[ia], self.b[ib]);
        if na.k == nb.k && na.v == APP && nb.v == APP {
            let idx = self.tmpl.len();
            self.tmpl.push(Node::app(na.k, 0));
            self.walk(ia + 1, ib + 1)?;
            self.tmpl[idx].right = self.tmpl.len();
            return self.walk(na.right, nb.right);
        }
        if na.k == nb.k && na.v != APP && na.v == nb.v {
            let v = if na.v >= self.d {
                na.v.checked_add(1)?
            } else {
                na.v
            };
            self.tmpl.push(Node::var(na.k, v));
            return Some(());
        }
        let sub_a = hoist_subterm(self.a, &self.da, &self.ea, ia, 0, self.d)?;
        let sub_b = hoist_subterm(self.b, &self.db, &self.eb, ib, 0, self.d)?;
        match &self.hole {
            None => self.hole = Some((sub_a, sub_b)),
            Some((ha, hb)) if *ha == sub_a && *hb == sub_b => {}
            Some(_) => return None,
        }
        self.tmpl.push(Node::var(0, self.d));
        Some(())
    }
}

fn anti_unify_one(a: &[Node], b: &[Node], d: u64) -> Option<(Vec<Node>, Vec<Node>, Vec<Node>)> {
    let ((da, ea), (db, eb)) = (tree_meta_at(a, d)?, tree_meta_at(b, d)?);
    let mut st = AuState {
        a,
        b,
        da,
        db,
        ea,
        eb,
        d,
        tmpl: Vec::new(),
        hole: None,
    };
    st.walk(0, 0)?;
    let (arg_a, arg_b) = st.hole?;
    (arg_a != arg_b && st.tmpl.len() >= 3).then_some((st.tmpl, arg_a, arg_b))
}

fn make_au_call(d: u64, delta: u64, arg: &[Node]) -> Option<Vec<Node>> {
    let mut v = Vec::with_capacity(arg.len() + 2);
    v.extend([Node::app(0, 2), Node::var(0, d)]);
    for &n in arg {
        let nv = if n.v == APP || n.v < d {
            n.v
        } else {
            n.v.checked_add(delta)?
        };
        v.push(Node {
            k: n.k,
            v: nv,
            right: if n.v == APP { n.right + 2 } else { 0 },
        });
    }
    Some(v)
}

fn replay_steps(start: &[Node], steps: &[&str]) -> Option<Vec<Node>> {
    let (mut cur, mut tmp) = (start.to_vec(), Vec::new());
    for &step in steps {
        let idx = edges::find(&cur, if step == "r" { "" } else { step })?;
        edges::contract(&cur, 0, idx, &mut tmp)?;
        std::mem::swap(&mut cur, &mut tmp);
    }
    Some(cur)
}

fn expand_au_metric(tree: &[Node], metric: Metric) -> Option<(Vec<Node>, String)> {
    let (depth, end) = tree_meta_at(tree, 0)?;
    let (mut best_score, mut best) = (score_tree_metric(tree, metric)?, None);
    for (j, s) in collect_sites(tree, &end, 6, 32) {
        let d = depth[j] + s;
        let cands: Vec<(usize, Vec<Node>)> = ((j + 1)..end[j])
            .filter(|&i| end[i] - i >= 3)
            .filter_map(|i| {
                hoist_subterm(tree, &depth, &end, i, 0, d)
                    .filter(|sub| blc_bit_len(sub) >= 14)
                    .map(|sub| (i, sub))
            })
            .take(48)
            .collect();
        for (a_idx, &(i1, ref sub1)) in cands.iter().enumerate() {
            for &(i2, ref sub2) in &cands[(a_idx + 1)..] {
                if i2 < end[i1] || sub1 == sub2 {
                    continue;
                }
                let Some((mut tmpl, arg1, arg2)) = anti_unify_one(sub1, sub2, d) else {
                    continue;
                };
                let (Some(k1), Some(d1), Some(d2)) = (
                    tmpl[0].k.checked_add(1),
                    depth[i1].checked_sub(d).and_then(|x| x.checked_add(1)),
                    depth[i2].checked_sub(d).and_then(|x| x.checked_add(1)),
                ) else {
                    continue;
                };
                tmpl[0].k = k1;
                let (Some(c1), Some(c2)) = (make_au_call(d, d1, &arg1), make_au_call(d, d2, &arg2))
                else {
                    continue;
                };
                let Some((cand, rels)) =
                    splice_site(tree, &end, j, s, d, &[(i1, c1), (i2, c2)], &tmpl)
                else {
                    continue;
                };
                let Some(score) = score_tree_metric(&cand, metric) else {
                    continue;
                };
                let q_j = redex_path(tree, j);
                let (p1, p2) = (join_bit_path(&q_j, &rels[0]), join_bit_path(&q_j, &rels[1]));
                if score < best_score
                    && replay_steps(&cand, &[&q_j, &p1, &p2]).as_deref() == Some(tree)
                {
                    best_score = score;
                    best = Some((cand, format!("{q_j},{p1},{p2}")));
                }
            }
        }
    }
    best
}

/// Pure-β 1-hole anti-unification sharing (`(λf. ... (f a) ... (f b) ...) (λh. G[h])`).
pub fn expand_au(tree: &[Node]) -> Option<(Vec<Node>, String)> {
    expand_au_metric(tree, Metric::Blc)
}

struct Searcher<'a> {
    engine: Engine,
    input_rank: Rank,
    config: &'a GolfConfig,
    tree: Vec<Node>,
    rank: Rank,
    score: BigUint,
    blc: usize,
    nodes: usize,
    strategy: &'static str,
    link: Option<String>,
    path_in: String,
    path_best: String,
}

impl<'a> Searcher<'a> {
    fn consider(&mut self, cand_tree: Vec<Node>, p_in: &str, p_cand: &str, strat: &'static str) {
        let Some(cand_rank) = lid::encode(&cand_tree, 0) else {
            return;
        };
        let (sc, blc, nodes) = (
            score(&cand_tree, &cand_rank, self.config.metric),
            blc_bit_len(&cand_tree),
            ast_nodes(&cand_tree),
        );
        let better = sc < self.score
            || (sc == self.score
                && self.link.is_some()
                && (blc, nodes, cand_rank.to_biguint())
                    < (self.blc, self.nodes, self.rank.to_biguint()));
        if !better {
            return;
        }
        let Some(cert) = verify_link(&mut self.engine, &self.input_rank, &cand_rank, p_in, p_cand)
        else {
            return;
        };
        (self.tree, self.rank, self.score, self.blc, self.nodes) =
            (cand_tree, cand_rank, sc, blc, nodes);
        (self.strategy, self.link) = (strat, Some(cert));
        (self.path_in, self.path_best) = (p_in.to_owned(), p_cand.to_owned());
    }

    fn run_forward(&mut self, input_tree: &[Node]) -> Option<(Vec<Node>, Rank, String)> {
        let (mut cur, mut next, mut path, mut nf) =
            (input_tree.to_vec(), Vec::new(), "-".to_owned(), None);
        for _ in 0..self.config.max_steps {
            let Some(idx) = edges::first_redex(&cur) else {
                nf = lid::encode(&cur, 0).map(|rk| (cur.clone(), rk, path.clone()));
                break;
            };
            if cur.len() > self.config.max_nodes {
                break;
            }
            let step = redex_path(&cur, idx);
            if edges::contract(&cur, 0, idx, &mut next).is_none()
                || next.len() > self.config.max_nodes
            {
                break;
            }
            path = step_join(&path, &step);
            std::mem::swap(&mut cur, &mut next);
            self.consider(cur.clone(), &path, "-", "forward-normal");
        }
        if nf.is_none() && edges::first_redex(&cur).is_none() {
            nf = lid::encode(&cur, 0).map(|rk| (cur, rk, path));
        }

        let mut visited: HashSet<Vec<Node>> = HashSet::from([input_tree.to_vec()]);
        let mut queue = VecDeque::from([(input_tree.to_vec(), "-".to_owned(), 0usize)]);
        let mut explored = 0usize;
        while let Some((state, spath, depth)) = queue.pop_front() {
            if explored >= self.config.bfs_states || depth >= self.config.bfs_depth {
                continue;
            }
            explored += 1;
            for (p, idx) in edges::positions(&state) {
                if edges::contract(&state, 0, idx, &mut next).is_some()
                    && next.len() <= self.config.max_nodes
                    && visited.insert(next.clone())
                {
                    let npath = step_join(&spath, if p.is_empty() { "r" } else { &p });
                    self.consider(next.clone(), &npath, "-", "forward-bfs");
                    if depth + 1 < self.config.bfs_depth
                        && visited.len() < self.config.bfs_states * 4
                    {
                        queue.push_back((next.clone(), npath, depth + 1));
                    }
                }
            }
        }
        nf
    }

    fn run_extract(&mut self, anchor: &Rank, anchor_path_in: &str) {
        let (mut cur, mut rev, mut buf) = (anchor.clone(), "-".to_owned(), Vec::new());
        for _ in 0..4 {
            let Ok(Some((orig_u128, step))) =
                extract::best_expansion(&cur, self.config.extract_work)
            else {
                break;
            };
            let origin = Rank::from(BigUint::from(orig_u128));
            if origin.decode(0, &mut buf).is_none() {
                break;
            }
            rev = step_join(if step.is_empty() { "r" } else { &step }, &rev);
            self.consider(buf.clone(), anchor_path_in, &rev, "reverse-extract");
            cur = origin;
        }
    }

    fn run_synth(&mut self, nf_rank: &Rank, nf_path: &str) -> Option<()> {
        let cfg = self.config;
        let (found, _) = synthesis::search(
            std::slice::from_ref(nf_rank),
            cfg.synth_stop,
            cfg.synth_steps,
            cfg.synth_nodes,
        )?;
        let w = found[0]?;
        let routes = synthesis::routes(&[(w, nf_rank.clone())], cfg.synth_steps, cfg.synth_nodes)?;
        let mut w_tree = Vec::new();
        lid::decode(w, 0, &mut w_tree)?;
        self.consider(w_tree, nf_path, &routes[0], "meet-in-the-middle");
        Some(())
    }
}

/// Compress a closed preorder `&[Node]` tape using certified pure-β strategies.
pub fn golf_tree(tree: &[Node], config: &GolfConfig) -> Option<GolfResult> {
    let input_rank = lid::encode(tree, 0)?;
    let (blc_before, nodes_before) = (blc_bit_len(tree), ast_nodes(tree));
    let metric_before = score(tree, &input_rank, config.metric);
    let mut s = Searcher {
        engine: Engine::default(),
        input_rank: input_rank.clone(),
        config,
        tree: tree.to_vec(),
        rank: input_rank.clone(),
        score: metric_before.clone(),
        blc: blc_before,
        nodes: nodes_before,
        strategy: "identity",
        link: None,
        path_in: "-".to_owned(),
        path_best: "-".to_owned(),
    };

    // Strategy 1..4: forward, reverse-extract, let/AU sharing, meet-in-the-middle synthesis.
    let normal_form = s.run_forward(tree);
    s.run_extract(&input_rank, "-");
    if let Some((_, ref nf_rank, ref nf_path)) = normal_form {
        if *nf_rank != input_rank {
            s.run_extract(nf_rank, nf_path);
        }
    }
    let mut anchors = vec![(tree.to_vec(), "-".to_owned())];
    if let Some((ref nf_tree, _, ref nf_path)) = normal_form {
        if nf_tree != tree {
            anchors.push((nf_tree.clone(), nf_path.clone()));
        }
    }
    for (atree, apath) in &anchors {
        if config.let_rounds > 0 {
            if let Some((exp, rev)) = expand_let_metric(atree, config.let_rounds, config.metric) {
                s.consider(exp, apath, &rev, "let-sharing");
            }
        }
        if config.enable_au {
            if let Some((exp, rev)) = expand_au_metric(atree, config.metric) {
                s.consider(exp, apath, &rev, "anti-unify");
            }
        }
    }
    if config.enable_au && s.path_best != "-" {
        let (ct, ci, cr) = (s.tree.clone(), s.path_in.clone(), s.path_best.clone());
        if let Some((exp, extra)) = expand_au_metric(&ct, config.metric) {
            s.consider(exp, &ci, &format!("{extra},{cr}"), "let+anti-unify");
        }
    }
    if config.synth_stop > 0 {
        if let Some((_, ref nf_rank, ref nf_path)) = normal_form {
            let _ = s.run_synth(nf_rank, nf_path);
        }
    }

    Some(GolfResult {
        input_rank,
        best_rank: s.rank,
        best_tree: s.tree,
        metric: config.metric,
        metric_before,
        metric_after: s.score,
        blc_before,
        blc_after: s.blc,
        nodes_before,
        nodes_after: s.nodes,
        strategy: s.strategy,
        link: s.link,
    })
}

/// Compress a closed [`Rank`] using certified pure-β strategies.
pub fn golf_rank(rank: &Rank, config: &GolfConfig) -> Option<GolfResult> {
    let mut tree = Vec::new();
    rank.decode(0, &mut tree)?;
    golf_tree(&tree, config)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dummy_result(link: Option<&str>) -> GolfResult {
        GolfResult {
            input_rank: Rank::Small(0),
            best_rank: Rank::Small(0),
            best_tree: vec![Node::var(1, 0)],
            metric: Metric::Blc,
            metric_before: BigUint::from(4u8),
            metric_after: BigUint::from(4u8),
            blc_before: 4,
            blc_after: 4,
            nodes_before: 2,
            nodes_after: 2,
            strategy: "identity",
            link: link.map(str::to_owned),
        }
    }

    #[test]
    fn link_steps_counts_both_sides_of_links_lean_format() {
        assert_eq!(dummy_result(None).link_steps(), 0);
        assert_eq!(dummy_result(Some("10 0 - -")).link_steps(), 0);
        assert_eq!(dummy_result(Some("10 0 r -")).link_steps(), 1);
        assert_eq!(dummy_result(Some("10 0 - r")).link_steps(), 1);
        assert_eq!(dummy_result(Some("10 0 r,0,10 1,r")).link_steps(), 5);
        assert_eq!(
            dummy_result(Some("123456789012345678901234567890 42 01,r 0")).link_steps(),
            3
        );
        assert_eq!(dummy_result(Some("")).link_steps(), 0);

        let id = limb_codec::parse_lam("\\x. x").unwrap();
        let id_res = golf_tree(&id, &GolfConfig::default()).unwrap();
        assert!(id_res.link.is_none());
        assert_eq!(id_res.link_steps(), 0);

        let redex = limb_codec::parse_lam("(\\x. x) (\\y. y)").unwrap();
        let redex_res = golf_tree(&redex, &GolfConfig::default()).unwrap();
        assert!(redex_res.link.is_some());
        assert_eq!(redex_res.link_steps(), 1);
    }
}
