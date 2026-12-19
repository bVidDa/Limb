//! Sound Lambda-I Tau-Marks Cut-Loop Prover (`BTM`).
//!
//! Fast `isLambdaI` gate followed by a composition-word law probe (`BTM C`) that detects
//! closed self-applications `F F` (at root or any subterm of a short leftmost reduct)
//! satisfying the reverse (`rev`) or forward (`fwd`) composition box law, finds a verified
//! strictly-decreasing tau-mark cut-loop, and emits
//! `BTM C <bits> <pre> <site> <rev|fwd> <law> <depth> <start> <path>`
//! independently verified by `lean/Theory/TauMarks.lean`.
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, deterministic, zero per-LID/BLC
//! hardcoding.

use crate::lambda_i::is_lambda_i_nodes;
use crate::schemes::{nodes_to_scheme_term, SchemeTerm};
use limb_codec::{parse_blc, Node};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;
use SchemeTerm::{App, Lam, Var};

const MAX_PRE_STEPS: usize = 16;
const MAX_PRE_SIZE: usize = 1_500;
const MAX_LAW_STEPS: usize = 10;
const MAX_LAW_SIZE: usize = 600;
const COMP_DEPTH_MIN: usize = 4;
const COMP_DEPTH_MAX: usize = 9;
const COMP_DFS_BUDGET: usize = 2_500;
const PIECES_FUEL: usize = 16;

const A_TOK: i32 = -1;
const B_TOK: i32 = -2;
const HOLE_TOK: i32 = -3;

type Word = Vec<i32>;

/// Composition box direction matching `TauMarks.lean` (`rev` vs `fwd`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompDir {
    /// Reverse composition box: `[U]<V> = V U` (`B = λa b c. b (a c)`).
    Rev,
    /// Forward composition box: `[U]<V> = U V` (`B = λa b c. a (b c)`).
    Fwd,
}

impl CompDir {
    pub fn as_str(self) -> &'static str {
        if matches!(self, CompDir::Rev) {
            "rev"
        } else {
            "fwd"
        }
    }
    fn is_rev(self) -> bool {
        matches!(self, CompDir::Rev)
    }
}

/// Verified lambda-I tau-marks composition-word cut-loop certificate (`BTM C`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TauMarksCert {
    pub pre: Vec<String>,
    pub site: String,
    pub dir: CompDir,
    pub law: Vec<String>,
    pub depth: usize,
    pub start: usize,
    pub path: Vec<usize>,
}

fn join_steps(steps: &[String]) -> String {
    if steps.is_empty() {
        "-".into()
    } else {
        steps.join(",")
    }
}

fn join_nats(xs: &[usize]) -> String {
    if xs.is_empty() {
        "-".into()
    } else {
        xs.iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
}

impl TauMarksCert {
    /// Format into the canonical ASCII wire line for `lean/Theory/TauMarks.lean`:
    /// `BTM C <bits> <pre> <site> <rev|fwd> <law> <depth> <start> <path>`.
    pub fn format_blc(&self, bits: &str) -> String {
        format!(
            "BTM C {bits} {} {} {} {} {} {} {}",
            join_steps(&self.pre),
            self.site,
            self.dir.as_str(),
            join_steps(&self.law),
            self.depth,
            self.start,
            join_nats(&self.path),
        )
    }
}

fn in_scope(depth: usize, t: &SchemeTerm) -> bool {
    match t {
        Var(i) => *i < depth,
        Lam(b) => in_scope(depth + 1, b),
        App(f, a) => in_scope(depth, f) && in_scope(depth, a),
    }
}

fn leftmost_step(t: &SchemeTerm, path: &mut String) -> Option<SchemeTerm> {
    match t {
        Var(_) => None,
        Lam(b) => {
            path.push('0');
            if let Some(b2) = leftmost_step(b, path) {
                Some(Lam(Arc::new(b2)))
            } else {
                path.pop();
                None
            }
        }
        App(f, a) => {
            if let Lam(body) = f.as_ref() {
                return Some(body.subst(a, 0));
            }
            path.push('0');
            if let Some(f2) = leftmost_step(f, path) {
                return Some(App(Arc::new(f2), Arc::clone(a)));
            }
            path.pop();
            path.push('1');
            if let Some(a2) = leftmost_step(a, path) {
                return Some(App(Arc::clone(f), Arc::new(a2)));
            }
            path.pop();
            None
        }
    }
}

fn leftmost_step_with_path(t: &SchemeTerm) -> Option<(SchemeTerm, String)> {
    let mut path = String::from("r");
    let next = leftmost_step(t, &mut path)?;
    Some((next, path))
}

fn law_target(rev: bool) -> SchemeTerm {
    let v = |i| Arc::new(Var(i));
    let app = |f, a| Arc::new(App(f, a));
    let lam = |b| Arc::new(Lam(b));
    let b_body = if rev {
        lam(lam(app(v(1), app(v(2), v(0)))))
    } else {
        lam(lam(app(v(2), app(v(1), v(0)))))
    };
    App(v(0), app(v(0), lam(app(v(1), b_body))))
}

struct CompProj {
    rev: bool,
    words: Vec<Word>,
    table: HashMap<Word, i32>,
    mass: Vec<usize>,
    cuts: HashMap<(i32, usize), i32>,
}

impl CompProj {
    fn new(rev: bool) -> Self {
        Self {
            rev,
            words: Vec::new(),
            table: HashMap::new(),
            mass: Vec::new(),
            cuts: HashMap::new(),
        }
    }
    fn atom_mass(&self, a: i32) -> usize {
        if a == A_TOK {
            1
        } else if a < 0 {
            0
        } else {
            self.mass[a as usize]
        }
    }
    fn weight(&self, w: &[i32]) -> usize {
        w.iter().map(|&a| self.atom_mass(a)).sum()
    }
    fn box_word(&mut self, w: Word) -> i32 {
        if let Some(&id) = self.table.get(&w) {
            return id;
        }
        let id = self.words.len() as i32;
        let m = self.weight(&w);
        self.table.insert(w.clone(), id);
        self.words.push(w);
        self.mass.push(m);
        id
    }
    fn double(&mut self, w: &[i32]) -> Word {
        let bw = self.box_word(w.to_vec());
        let mut out = Vec::with_capacity(w.len() * 2 + 2);
        if self.rev {
            out.extend_from_slice(&[bw, B_TOK]);
            out.extend_from_slice(w);
            out.extend_from_slice(w);
        } else {
            out.extend_from_slice(w);
            out.extend_from_slice(w);
            out.extend_from_slice(&[bw, B_TOK]);
        }
        out
    }
    fn act(&mut self, w: &[i32], mut x: Word) -> Option<Word> {
        for &a in w.iter().rev() {
            if a == A_TOK {
                let j = self.box_word(x);
                let k = self.box_word(vec![j]);
                x = if self.rev {
                    vec![k, B_TOK, j, j]
                } else {
                    vec![j, j, k, B_TOK]
                };
            } else if a == B_TOK {
                x = vec![self.box_word(x)];
            } else if a >= 0 {
                let u = &self.words[a as usize];
                let mut nxt = Vec::with_capacity(x.len() + u.len());
                if self.rev {
                    nxt.extend_from_slice(&x);
                    nxt.extend_from_slice(u);
                } else {
                    nxt.extend_from_slice(u);
                    nxt.extend_from_slice(&x);
                }
                x = nxt;
            } else {
                return None;
            }
        }
        Some(x)
    }
    fn example(&mut self) -> Option<Word> {
        let d = self.double(&[A_TOK]);
        let e = self.double(&d);
        let mut eb = e.clone();
        eb.push(B_TOK);
        let e1 = self.act(&e, eb)?;
        self.act(&e, e1)
    }
    fn cut_atom(&mut self, a: i32, depth: usize) -> i32 {
        if a < 0 {
            return a;
        }
        if depth == 0 {
            return HOLE_TOK;
        }
        if let Some(&res) = self.cuts.get(&(a, depth)) {
            return res;
        }
        let src = self.words[a as usize].clone();
        let mut w: Word = src
            .into_iter()
            .map(|b| self.cut_atom(b, depth - 1))
            .collect();
        if let (Some(i1), Some(i2)) = (
            w.iter().position(|&t| t == HOLE_TOK),
            w.iter().rposition(|&t| t == HOLE_TOK),
        ) {
            if i1 < i2 {
                let mut collapsed = Vec::with_capacity(w.len() - (i2 - i1));
                collapsed.extend_from_slice(&w[..=i1]);
                collapsed.extend_from_slice(&w[i2 + 1..]);
                w = collapsed;
            }
        }
        let id = self.box_word(w);
        self.cuts.insert((a, depth), id);
        id
    }
    fn pieces_into(&self, fuel: usize, w: &[i32], out: &mut Vec<Word>) {
        if fuel == 0 {
            return;
        }
        let mut cur: Word = Vec::new();
        let emit = |v: &mut Word, out: &mut Vec<Word>| {
            if v.len() > 1 {
                out.push(v.clone());
            } else if v.len() == 1 && v[0] >= 0 {
                self.pieces_into(fuel - 1, &self.words[v[0] as usize], out);
            }
            v.clear();
        };
        for &tok in w {
            if tok == HOLE_TOK {
                emit(&mut cur, out);
            } else if tok != B_TOK || !cur.is_empty() {
                cur.push(tok);
            }
        }
        emit(&mut cur, out);
    }
    fn successors(&mut self, w: &[i32], depth: usize) -> Option<Vec<Word>> {
        let raw = self.act(w, vec![HOLE_TOK])?;
        let mut parts = Vec::new();
        self.pieces_into(PIECES_FUEL, &raw, &mut parts);
        Some(
            parts
                .into_iter()
                .map(|p| p.into_iter().map(|a| self.cut_atom(a, depth)).collect())
                .collect(),
        )
    }
}

fn count_a(w: &[i32]) -> usize {
    w.iter().filter(|&&tok| tok == A_TOK).count()
}

/// Independent composition-word loop replay verifier matching `TauMarks.lean::checkCompLoop`.
pub fn verify_comp_loop(rev: bool, depth: usize, start: usize, path: &[usize]) -> bool {
    let mut proj = CompProj::new(rev);
    let Some(mut cur) = proj.example() else {
        return false;
    };
    let mut target: Option<Word> = None;
    let mut marks = 0usize;
    for (idx, &ch) in path.iter().enumerate() {
        if idx == start {
            target = Some(cur.clone());
            marks = 0;
        }
        let Some(choices) = proj.successors(&cur, depth) else {
            return false;
        };
        let Some(next) = choices.get(ch) else {
            return false;
        };
        marks += count_a(&cur);
        cur = next.clone();
    }
    path.len() != start && marks > 0 && target.as_deref() == Some(cur.as_slice())
}

fn find_comp_cycle(rev: bool) -> Option<(usize, usize, Vec<usize>)> {
    for depth in COMP_DEPTH_MIN..=COMP_DEPTH_MAX {
        let mut proj = CompProj::new(rev);
        let seed = proj.example()?;
        let mut todo: Vec<(Word, usize, Option<usize>)> = vec![(seed, 0, None)];
        let mut active: HashMap<Word, usize> = HashMap::new();
        let mut visited: HashSet<Word> = HashSet::new();
        let mut stack: Vec<Word> = Vec::new();
        let mut path: Vec<Option<usize>> = Vec::new();

        while let Some((w, d, edge)) = todo.pop() {
            while stack.len() > d {
                if let Some(old) = stack.pop() {
                    active.remove(&old);
                }
                path.pop();
            }
            if let Some(&start) = active.get(&w) {
                let marks: usize = stack[start..].iter().map(|v| count_a(v)).sum();
                if marks > 0 {
                    let mut full_path: Vec<usize> =
                        path.iter().skip(1).filter_map(|&e| e).collect();
                    if let Some(e) = edge {
                        full_path.push(e);
                    }
                    if verify_comp_loop(rev, depth, start, &full_path) {
                        return Some((depth, start, full_path));
                    }
                }
                continue;
            }
            if visited.contains(&w) {
                continue;
            }
            if visited.len() >= COMP_DFS_BUDGET {
                break;
            }
            visited.insert(w.clone());
            active.insert(w.clone(), d);
            stack.push(w.clone());
            path.push(edge);

            let Some(succs) = proj.successors(&w, depth) else {
                continue;
            };
            let mut choices: Vec<(usize, Word, usize)> = succs
                .into_iter()
                .enumerate()
                .filter_map(|(j, v)| {
                    let wt = proj.weight(&v);
                    (wt >= 2).then_some((j, v, wt))
                })
                .collect();
            choices.sort_by_key(|&(_, _, wt)| wt);
            for (j, v, _) in choices {
                todo.push((v, d + 1, Some(j)));
            }
        }
    }
    None
}

fn match_law(
    body: &SchemeTerm,
    rev_target: &SchemeTerm,
    fwd_target: &SchemeTerm,
) -> Option<(CompDir, Vec<String>)> {
    let mut cur = body.clone();
    let mut law_steps = Vec::new();
    for _ in 0..=MAX_LAW_STEPS {
        if &cur == rev_target {
            return Some((CompDir::Rev, law_steps));
        }
        if &cur == fwd_target {
            return Some((CompDir::Fwd, law_steps));
        }
        if law_steps.len() == MAX_LAW_STEPS {
            break;
        }
        let (next, step_path) = leftmost_step_with_path(&cur)?;
        if !next.fits_budget(MAX_LAW_SIZE) {
            break;
        }
        law_steps.push(step_path);
        cur = next;
    }
    None
}

/// Probe a closed term for a lambda-I tau-marks composition-word cut-loop (`BTM C`).
///
/// Fast-rejects non-lambda-I terms in `< 1 us` via [`is_lambda_i_nodes`].
pub fn prove_tau_marks_nodes(nodes: &[Node]) -> Option<TauMarksCert> {
    if !is_lambda_i_nodes(nodes) {
        return None;
    }
    let root = nodes_to_scheme_term(nodes)?;
    let rev_target = law_target(true);
    let fwd_target = law_target(false);

    let mut cur = root;
    let mut pre: Vec<String> = Vec::new();
    let mut seen_subs: HashSet<SchemeTerm> = HashSet::new();

    for step in 0..=MAX_PRE_STEPS {
        let mut sub_stack: Vec<(String, &SchemeTerm)> = vec![(String::from("r"), &cur)];
        while let Some((site, sub)) = sub_stack.pop() {
            match sub {
                App(f, a) => {
                    if f == a {
                        if let Lam(body) = f.as_ref() {
                            if seen_subs.insert(sub.clone()) && in_scope(0, f) {
                                if let Some((dir, law)) = match_law(body, &rev_target, &fwd_target)
                                {
                                    if let Some((depth, start, path)) =
                                        find_comp_cycle(dir.is_rev())
                                    {
                                        return Some(TauMarksCert {
                                            pre,
                                            site,
                                            dir,
                                            law,
                                            depth,
                                            start,
                                            path,
                                        });
                                    }
                                }
                            }
                        }
                    }
                    let mut p0 = site.clone();
                    p0.push('0');
                    let mut p1 = site;
                    p1.push('1');
                    sub_stack.push((p1, a));
                    sub_stack.push((p0, f));
                }
                Lam(b) => {
                    let mut p0 = site;
                    p0.push('0');
                    sub_stack.push((p0, b));
                }
                Var(_) => {}
            }
        }
        if step == MAX_PRE_STEPS {
            break;
        }
        let Some((next, step_path)) = leftmost_step_with_path(&cur) else {
            break;
        };
        if !next.fits_budget(MAX_PRE_SIZE) {
            break;
        }
        pre.push(step_path);
        cur = next;
    }
    None
}

/// Parse a BLC bitstring and run the lambda-I tau-marks prover, returning `(cert, wire_line)`.
pub fn prove_tau_marks_blc(bits: &str) -> Option<(TauMarksCert, String)> {
    let nodes = parse_blc(bits)?;
    let cert = prove_tau_marks_nodes(&nodes)?;
    let wire = cert.format_blc(bits);
    Some((cert, wire))
}
