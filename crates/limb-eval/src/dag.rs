//! Hash-consed DAG strong normal-order beta evaluator with 0-based De Bruijn indices.
//!
//! Memoizes `Head`, `Normal`, `Sub`, and `Lift` while preserving exact logical beta step
//! counts and exact node-limit prefix cutoffs across shared subtrees.

use crate::{stop, Limits, Node, ResultRow, Status, APP};
use limb_codec::{lid, DagTerm};
use std::collections::{hash_map::Entry, HashMap};

pub type Id = u32;
pub use limb_codec::DagTerm as Term;
use DagTerm::*;

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
enum Op {
    Head(Id),
    Normal(Id),
    Sub(Id, Id, u32),
    Lift(Id, u32, u32),
}
use Op::*;

type Answer = (Id, u64);

enum Task {
    Ask(Op),
    Save(usize),
    Apply(Id),
    HeadOfResult,
    Strong,
    Add(u64),
    Abstract,
    Pair(Op),
    Join(Answer),
}

#[derive(Clone, Copy)]
struct Info {
    free: u32,
    normal: bool,
    overflow: bool,
    nodes: u64,
}

/// Topologically ordered normal-form DAG whose last element is the root.
#[derive(Debug, PartialEq, Eq)]
pub struct NormalForm {
    pub terms: Vec<Term>,
    pub steps: u64,
    pub nodes: u64,
    pub work: usize,
    pub hits: usize,
}

#[derive(Default)]
enum Halt {
    Paused(Answer),
    Reentry,
    #[default]
    Invalid,
}

#[derive(Default)]
pub struct Graph {
    terms: Vec<Term>,
    meta: Vec<Info>,
    ids: HashMap<Term, Id>,
    cache: HashMap<Op, usize>,
    answers: Vec<(Option<Id>, u64)>,
    tasks: Vec<Task>,
    halt: Halt,
    work: usize,
    hits: usize,
}

impl Graph {
    fn intern(&mut self, term: Term) -> Option<Id> {
        let vacant = match self.ids.entry(term) {
            Entry::Occupied(e) => return Some(*e.get()),
            Entry::Vacant(e) => e,
        };
        let info = match term {
            Var(v) => Info {
                free: v.checked_add(1)?,
                normal: true,
                overflow: false,
                nodes: 1,
            },
            Lam(b) => {
                let x = self.meta[b as usize];
                Info {
                    free: x.free.saturating_sub(1),
                    ..x
                }
            }
            App(f, a) => {
                let x = self.meta[f as usize];
                let y = self.meta[a as usize];
                let (nodes, overflow) = if x.overflow || y.overflow {
                    (u64::MAX, true)
                } else {
                    match x.nodes.checked_add(y.nodes).and_then(|s| s.checked_add(1)) {
                        Some(n) => (n, false),
                        None => (u64::MAX, true),
                    }
                };
                Info {
                    free: x.free.max(y.free),
                    normal: x.normal && y.normal && !matches!(self.terms[f as usize], Lam(_)),
                    overflow,
                    nodes,
                }
            }
        };
        let id = Id::try_from(self.terms.len()).ok()?;
        self.terms.push(term);
        self.meta.push(info);
        vacant.insert(id);
        Some(id)
    }

    fn read(&mut self, tree: &[Node], context: u64, limit: usize) -> Option<Id> {
        let mut frames = Vec::new();
        let mut d = context;
        for (i, node) in tree.iter().enumerate() {
            self.work = self
                .work
                .checked_add(usize::try_from(node.k).ok()?)?
                .checked_add(1)?;
            if self.work > limit {
                return None;
            }
            d = d.checked_add(node.k)?;
            if node.v == APP {
                frames.push((d, node.k, None));
                continue;
            }
            let mut cur = self
                .intern(Var(
                    u32::try_from(d.checked_sub(node.v)?.checked_sub(1)?).ok()?
                ))?;
            let mut binders = node.k;
            loop {
                for _ in 0..binders {
                    cur = self.intern(Lam(cur))?;
                }
                match frames.last_mut() {
                    None => return (i + 1 == tree.len()).then_some(cur),
                    Some((depth, k, slot)) => match *slot {
                        None => {
                            *slot = Some(cur);
                            d = *depth;
                            break;
                        }
                        Some(f) => {
                            binders = *k;
                            frames.pop();
                            cur = self.intern(App(f, cur))?;
                        }
                    },
                }
            }
        }
        None
    }

    fn push_transform(&mut self, term: Term, arg: Id, cut: u32, sub: bool) -> Option<()> {
        let map = |t, i| if sub { Sub(t, arg, i) } else { Lift(t, arg, i) };
        match term {
            Var(_) => return None,
            Lam(b) => {
                self.tasks.push(Task::Abstract);
                self.tasks.push(Task::Ask(map(b, cut.checked_add(1)?)));
            }
            App(l, r) => {
                self.tasks.push(Task::Pair(map(r, cut)));
                self.tasks.push(Task::Ask(map(l, cut)));
            }
        }
        Some(())
    }

    fn eval<const EXACT: bool>(&mut self, root: Id, limit: usize) -> Option<Answer> {
        self.tasks.push(Task::Ask(Normal(root)));
        self.drive::<EXACT>((root, 0), limit)
    }

    fn drive<const EXACT: bool>(&mut self, mut ans: Answer, limit: usize) -> Option<Answer> {
        use Task::*;
        while let Some(task) = self.tasks.pop() {
            match task {
                Ask(op) => {
                    if self.work >= limit {
                        self.tasks.push(Ask(op));
                        self.halt = Halt::Paused(ans);
                        return None;
                    }
                    self.work += 1;
                    let t = match op {
                        Head(t) | Normal(t) | Sub(t, _, _) | Lift(t, _, _) => t,
                    };
                    let term = self.terms[t as usize];
                    let info = self.meta[t as usize];
                    let trivial = match op {
                        Head(_) => info.normal || !matches!(term, App(..)),
                        Normal(_) => info.normal,
                        Lift(_, 0, _) => true,
                        Sub(_, _, i) | Lift(_, _, i) => info.free <= i,
                    };
                    if trivial {
                        ans = (t, 0);
                        continue;
                    }
                    match self.cache.entry(op) {
                        Entry::Occupied(e) => {
                            let (Some(saved), cost) = self.answers[*e.get()] else {
                                self.halt = Halt::Reentry;
                                return None;
                            };
                            ans = (saved, cost);
                            self.hits += 1;
                            continue;
                        }
                        Entry::Vacant(e) => {
                            let index = self.answers.len();
                            e.insert(index);
                            self.answers.push((None, 0));
                            self.tasks.push(Save(index));
                        }
                    }
                    match op {
                        Head(_) => {
                            let App(l, r) = term else { return None };
                            self.tasks.push(Apply(r));
                            self.tasks.push(Ask(Head(l)));
                        }
                        Normal(_) => {
                            self.tasks.push(Strong);
                            self.tasks.push(Ask(Head(t)));
                        }
                        Sub(_, a, i) | Lift(_, a, i) => {
                            let sub = matches!(op, Sub(..));
                            if let Var(v) = term {
                                if sub && v == i {
                                    self.tasks.push(Ask(Lift(a, i, 0)));
                                } else {
                                    let w = if sub { v - 1 } else { v.checked_add(a)? };
                                    ans = (self.intern(Var(w))?, 0);
                                }
                            } else {
                                self.push_transform(term, a, i, sub)?;
                            }
                        }
                    }
                }
                Save(index) => {
                    self.answers[index] = (Some(ans.0), ans.1);
                }
                Apply(a) => {
                    if let Lam(b) = self.terms[ans.0 as usize] {
                        let next = if EXACT {
                            ans.1.checked_add(1)?
                        } else {
                            ans.1.saturating_add(1)
                        };
                        self.tasks.push(Add(next));
                        self.tasks.push(HeadOfResult);
                        self.tasks.push(Ask(Sub(b, a, 0)));
                    } else {
                        ans.0 = self.intern(App(ans.0, a))?;
                    }
                }
                HeadOfResult => self.tasks.push(Ask(Head(ans.0))),
                Strong => {
                    if self.meta[ans.0 as usize].normal {
                        continue;
                    }
                    self.tasks.push(Add(ans.1));
                    match self.terms[ans.0 as usize] {
                        Lam(b) => {
                            self.tasks.push(Abstract);
                            self.tasks.push(Ask(Normal(b)));
                        }
                        App(l, r) => {
                            self.tasks.push(Pair(Normal(r)));
                            self.tasks.push(Ask(Normal(l)));
                        }
                        Var(_) => return None,
                    }
                }
                Abstract => ans.0 = self.intern(Lam(ans.0))?,
                Pair(op) => {
                    self.tasks.push(Join(ans));
                    self.tasks.push(Ask(op));
                }
                Join((left, k)) => {
                    let total = if EXACT {
                        k.checked_add(ans.1)?
                    } else {
                        k.saturating_add(ans.1)
                    };
                    ans = (self.intern(App(left, ans.0))?, total);
                }
                Add(n) => {
                    ans.1 = if EXACT {
                        ans.1.checked_add(n)?
                    } else {
                        ans.1.saturating_add(n)
                    };
                }
            }
        }
        Some(ans)
    }

    pub(crate) fn prepare(&mut self, tree: &[Node], context: u64, max_work: usize) -> Option<Id> {
        self.halt = Halt::Invalid;
        self.cache.clear();
        self.answers.clear();
        self.ids.clear();
        self.terms.clear();
        self.meta.clear();
        self.tasks.clear();
        self.work = 0;
        self.hits = 0;
        self.read(tree, context, max_work)
    }

    pub(crate) fn terms(&self) -> &[Term] {
        &self.terms
    }

    pub(crate) fn spent(&self) -> usize {
        self.work
    }

    fn start(&mut self, tree: &[Node], context: u64, max_work: usize) -> Option<(Id, Answer)> {
        let input = self.prepare(tree, context, max_work)?;
        Some((input, self.eval::<true>(input, max_work)?))
    }

    pub(crate) fn large(&self) -> bool {
        self.cache.len() > 8192 || self.terms.len() > 8192
    }

    fn saved(&self, op: Op) -> Option<Answer> {
        let (id, cost) = self.answers[*self.cache.get(&op)?];
        Some((id?, cost))
    }

    fn prefix(&self, mut t: Id, mut remaining: u64) -> Option<u64> {
        let mut steps = 0u64;
        loop {
            if self.meta[t as usize].normal {
                return Some(steps);
            }
            if let App(..) = self.terms[t as usize] {
                let (head, k) = self.saved(Head(t))?;
                steps = steps.checked_add(k)?;
                t = head;
            }
            match self.terms[t as usize] {
                Lam(b) => t = b,
                App(l, r) if remaining > 0 => {
                    remaining -= 1;
                    let (left, k) = if self.meta[l as usize].normal {
                        (l, 0)
                    } else {
                        self.saved(Normal(l))?
                    };
                    let left_info = self.meta[left as usize];
                    if left_info.overflow || left_info.nodes > remaining {
                        t = l;
                    } else {
                        remaining -= left_info.nodes;
                        steps = steps.checked_add(k)?;
                        t = r;
                    }
                }
                _ => return Some(steps),
            }
        }
    }

    pub(crate) fn limited<const ENCODE: bool>(
        &mut self,
        tree: &[Node],
        limits: Limits,
        max_work: usize,
    ) -> Option<ResultRow> {
        let (input, (root, steps)) = self.start(tree, limits.context, max_work)?;
        let root_info = self.meta[root as usize];
        if root_info.overflow || root_info.nodes > limits.nodes {
            let before = self.prefix(input, limits.nodes)?;
            return Some(if before > limits.steps {
                stop(Status::Steps, limits.steps)
            } else {
                stop(Status::Nodes, before)
            });
        }
        if steps > limits.steps {
            return Some(stop(Status::Steps, limits.steps));
        }
        let rank = if ENCODE {
            Some(lid::encode_dag(&self.terms, root, limits.context)?)
        } else {
            None
        };
        Some(ResultRow {
            status: Status::Normal,
            rank,
            steps,
        })
    }

    /// Normalize to a shared DAG. Returns `None` on budget exhaustion, reentry, or overflow.
    /// Never interprets search failure as a divergence proof.
    pub fn run(&mut self, tree: &[Node], context: u64, max_work: usize) -> Option<NormalForm> {
        let input = self.prepare(tree, context, max_work)?;
        self.prepared(input, max_work)
    }

    /// Proof-only shared DAG normalization that saturates unfolded `nodes` and `steps` at
    /// `u64::MAX` on astronomical DAGs instead of failing on `u64` overflow.
    pub fn run_proof(
        &mut self,
        tree: &[Node],
        context: u64,
        max_work: usize,
    ) -> Option<NormalForm> {
        let input = self.prepare(tree, context, max_work)?;
        let answer = self.eval::<false>(input, max_work)?;
        self.finish(answer, false)
    }

    pub(crate) fn prepared(&mut self, input: Id, max_work: usize) -> Option<NormalForm> {
        let answer = self.eval::<true>(input, max_work)?;
        self.finish(answer, true)
    }

    pub(crate) fn paused(&self) -> bool {
        matches!(self.halt, Halt::Paused(_))
    }

    pub(crate) fn resume(&mut self, limit: usize) -> Option<NormalForm> {
        if limit <= self.work {
            return None;
        }
        let Halt::Paused(ans) = self.halt else {
            return None;
        };
        self.halt = Halt::Invalid;
        let answer = self.drive::<true>(ans, limit)?;
        self.finish(answer, true)
    }

    fn finish(&self, (root, steps): Answer, exact: bool) -> Option<NormalForm> {
        let root_info = self.meta[root as usize];
        if exact && root_info.overflow {
            return None;
        }
        let nodes = root_info.nodes;
        let mut ids = vec![Id::MAX; root as usize + 1];
        ids[root as usize] = 0;
        for i in (0..ids.len()).rev() {
            if ids[i] == Id::MAX {
                continue;
            }
            match self.terms[i] {
                Var(_) => (),
                Lam(b) => ids[b as usize] = 0,
                App(l, r) => {
                    ids[l as usize] = 0;
                    ids[r as usize] = 0;
                }
            }
        }
        let mut terms = Vec::new();
        for i in 0..ids.len() {
            if ids[i] == Id::MAX {
                continue;
            }
            ids[i] = terms.len() as Id;
            terms.push(match self.terms[i] {
                Var(v) => Var(v),
                Lam(b) => Lam(ids[b as usize]),
                App(l, r) => App(ids[l as usize], ids[r as usize]),
            });
        }
        Some(NormalForm {
            terms,
            steps,
            nodes,
            work: self.work,
            hits: self.hits,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Engine, Rank};

    #[test]
    fn resume_after_each_query() {
        let mut graph = Graph::default();
        let mut tree = Vec::new();
        for n in [0, 21, 441, 21185, 951705, 1351113, 36060092] {
            for context in [0, 1] {
                Rank::Small(n).decode(context, &mut tree).unwrap();
                let expected = graph.run(&tree, context, 5_000);
                let total = graph.spent();
                let initial = graph.prepare(&tree, context, 5_000).unwrap();
                let mut limit = graph.spent();
                assert!(graph.prepared(initial, limit).is_none());
                let mut result = None;
                while limit < total {
                    assert!(graph.paused());
                    assert!(graph.resume(limit).is_none());
                    assert_eq!(graph.spent(), limit);
                    limit += 1;
                    result = graph.resume(limit);
                }
                assert_eq!(graph.spent(), total);
                assert_eq!(result, expected, "n={n} ctx={context}");
                if n == 441 && context == 0 {
                    assert!(matches!(graph.halt, Halt::Reentry));
                    assert!(graph.resume(10_000).is_none());
                }
            }
        }
        Rank::Small(21).decode(0, &mut tree).unwrap();
        let initial = graph.prepare(&tree, 0, 500).unwrap();
        assert!(graph.prepared(initial, graph.spent()).is_none());
        assert!(graph.paused());
        assert!(graph.prepare(&tree, 0, 1).is_none());
        assert!(!graph.paused());
        assert!(graph.resume(500).is_none());
    }

    #[test]
    fn exact_order_and_cutoffs() {
        let mut machine = Engine::default();
        let mut graph = Graph::default();
        let mut tree = Vec::new();
        for n in (0..2000).chain([1432508, 36060092, 21185, 951705, 3052961, 8863785]) {
            for context in 0..=1 {
                let rank = Rank::Small(n);
                rank.decode(context, &mut tree).unwrap();
                let Some(form) = graph.run(&tree, context, 2000) else {
                    continue;
                };
                for (steps, nodes) in [
                    (0, 0),
                    (3, 1),
                    (2, 4),
                    (1, 5),
                    (1, 6),
                    (50, 8),
                    (form.steps, form.nodes - 1),
                    (form.steps.saturating_sub(1), form.nodes),
                    (form.steps, form.nodes),
                ] {
                    let limits = Limits {
                        context,
                        steps,
                        nodes,
                    };
                    let row = graph.limited::<true>(&tree, limits, 2000).unwrap();
                    assert_eq!(
                        row,
                        machine.plain(&rank, limits).unwrap(),
                        "n={n} ctx={context} s={steps} m={nodes}"
                    );
                }
            }
        }
    }

    #[test]
    fn crossing_the_node_budget() {
        let mut engine = Engine::default();
        for (nodes, steps) in [(131072, 10196), (32000, 2524)] {
            for bound in [steps - 1, steps, steps + 1, 113299034] {
                let got = engine
                    .normalize(
                        &Rank::Small(1351113),
                        Limits {
                            context: 0,
                            steps: bound,
                            nodes,
                        },
                    )
                    .unwrap();
                assert_eq!(
                    got,
                    if bound < steps {
                        stop(Status::Steps, bound)
                    } else {
                        stop(Status::Nodes, steps)
                    }
                );
            }
        }
    }

    #[test]
    fn no_expansion_of_huge_outputs() {
        let mut engine = Engine::default();
        let rank = Rank::Small(1351113);
        let form = engine.normalize_dag(&rank, 0, 5000).unwrap();
        assert_eq!(
            (form.steps, form.nodes, form.terms.len()),
            (113_299_034, 1_463_011_221, 296)
        );
        assert!(form.hits > 0);
        assert!(engine.normalize_dag(&rank, 0, form.work - 1).is_none());
        assert_eq!(
            engine.normalize_dag(&rank, 0, form.work).unwrap().terms,
            form.terms
        );
        assert_eq!(
            engine.classify(
                1351113,
                Limits {
                    context: 0,
                    steps: form.steps,
                    nodes: form.nodes
                }
            ),
            Some((Status::Normal, form.steps))
        );
    }

    #[test]
    fn iterative_and_bounded() {
        let mut graph = Graph::default();
        let deep = [Node::var(50_000, 0)];
        assert_eq!(graph.run(&deep, 0, 60_000).unwrap().terms.len(), 50_001);
        assert!(graph.run(&[Node::var(u64::MAX, 0)], 0, 5000).is_none());
        let mut engine = Engine::default();
        assert!(engine.normalize_dag(&Rank::Small(441), 0, 1000).is_none());
        assert_eq!(
            engine
                .normalize_dag(&Rank::Small(21185), 0, 1000)
                .unwrap()
                .steps,
            1
        );
    }
}
