//! Strong normal-order beta evaluators, symbolic tree grammars, and batch census engine.
//!
//! Unifies four cooperating evaluation engines (`Machine`, `Need`, `Dag`, and symbolic
//! `Grammar`) over both bijective LIDs (`Rank`) and first-class direct BLC/tree inputs.
//! Pure core; compiles cleanly on `wasm32-unknown-unknown` (with sequential batch fallback).

pub mod batch;
pub mod compiled;
pub mod dag;
pub mod grammar;
pub mod machine;
pub mod need;

pub use limb_codec::{Limits, Node, Rank, ResultRow, Status, APP};

use limb_codec::{blc, edges, lid, partial};
use machine::Machine;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use std::sync::OnceLock;

/// Immutable pre-decoded term for repeated queries under varying budgets.
pub struct Prepared {
    rank: Rank,
    context: u64,
    tree: Vec<Node>,
    residue: OnceLock<Residue>,
}

enum Residue {
    Original,
    Program {
        cost: u64,
        rank: Rank,
        tree: Box<[Node]>,
    },
    Normal {
        cost: u64,
        rank: Rank,
        nodes: u64,
    },
}

impl Prepared {
    pub fn new(rank: Rank, context: u64) -> Option<Self> {
        let mut tree = Vec::new();
        rank.decode(context, &mut tree)?;
        Some(Self {
            rank,
            context,
            tree,
            residue: OnceLock::new(),
        })
    }

    pub fn nodes(&self) -> &[Node] {
        &self.tree
    }

    pub fn normalize(&self, engine: &mut Engine, steps: u64, nodes: u64) -> Option<ResultRow> {
        let limits = Limits {
            context: self.context,
            steps,
            nodes,
        };
        match self.residue.get() {
            Some(Residue::Original) => {
                engine.plain_inner::<true>(&self.rank, limits, Some(&self.tree))
            }
            Some(Residue::Normal {
                cost,
                rank,
                nodes: len,
            }) if steps >= *cost => Some(if nodes < *len {
                stop(Status::Nodes, *cost)
            } else {
                ResultRow {
                    status: Status::Normal,
                    rank: Some(rank.clone()),
                    steps: *cost,
                }
            }),
            Some(Residue::Program { cost, rank, tree }) if steps >= *cost => {
                let mut row = engine.plain_inner::<true>(
                    rank,
                    Limits {
                        steps: steps - cost,
                        ..limits
                    },
                    Some(tree),
                )?;
                row.steps += cost;
                Some(row)
            }
            _ => engine.normalize_inner::<true>(&self.rank, limits, false, Some(self)),
        }
    }

    pub fn step(&self, engine: &mut Engine) -> Option<Option<Rank>> {
        if let Some(
            Residue::Normal { cost: 1, rank, .. } | Residue::Program { cost: 1, rank, .. },
        ) = self.residue.get()
        {
            return Some(Some(rank.clone()));
        }
        if let (0, Rank::Big(n)) = (self.context, &self.rank) {
            if let Some((rank, _)) = limb_arith::big_shortcut(n, false) {
                return Some(Some(rank));
            }
        }
        let Some(i) = edges::first_redex(&self.tree) else {
            return Some(None);
        };
        edges::contract(&self.tree, self.context, i, &mut engine.output)?;
        lid::encode(&engine.output, self.context).map(Some)
    }

    fn residual_tree(&self, rank: &Rank, cost: u64) -> Option<Vec<Node>> {
        // `(λx.x) Q` opens two nodes at depth 0; stripping `k` identities preserves Q's levels
        // while rebasing absolute right-child indices.
        if let Some(prefix) = usize::try_from(cost)
            .ok()
            .and_then(|k| k.checked_mul(2))
            .and_then(|end| self.tree.get(..end))
        {
            if prefix
                .as_chunks::<2>()
                .0
                .iter()
                .all(|pair| pair[0].k == 0 && pair[0].v == APP && pair[1].k == 1 && pair[1].v == 0)
            {
                let mut tree = self.tree[prefix.len()..].to_vec();
                for node in &mut tree {
                    if node.v == APP {
                        node.right -= prefix.len();
                    }
                }
                return Some(tree);
            }
        }
        let mut tree = Vec::new();
        rank.decode(0, &mut tree)?;
        Some(tree)
    }
}

/// Reusable thread-local evaluation engine combining Machine, Need, DAG, and Grammar engines.
#[derive(Default)]
pub struct Engine {
    machine: Machine,
    graph: Option<Box<dag::Graph>>,
    tree: Vec<Node>,
    output: Vec<Node>,
    pending: Vec<(usize, u64)>,
}

pub(crate) fn stop(status: Status, steps: u64) -> ResultRow {
    ResultRow {
        status,
        rank: None,
        steps,
    }
}

/// Fast closed-term prefix over 64-bit natural ranks.
#[inline]
fn small_prefix(mut n: u64, budget: u64) -> Result<(u64, u64), (Status, u64)> {
    let mut skipped = 0;
    while skipped < budget && n != 0 {
        if n == 441 || n % 11664 == 883 {
            return Err((Status::Cycle, skipped + 1));
        }
        if n & n.wrapping_add(1) == 0 {
            let k = u64::from(n.trailing_ones());
            if k > budget - skipped {
                return Err((Status::Steps, budget));
            }
            return Ok((0, skipped + k));
        }
        let Some(y) = limb_arith::shortcut(n) else {
            break;
        };
        n = y;
        skipped += 1;
    }
    Ok((n, skipped))
}

impl Engine {
    /// First-class direct tree strong normal-order beta normalization (zero BigUint LID overhead).
    pub fn normalize_tree(
        &mut self,
        tree: &[Node],
        limits: Limits,
        out: &mut Vec<Node>,
    ) -> Option<(Status, u64)> {
        self.machine
            .run(tree, limits.context, limits.steps, limits.nodes, out)
    }

    /// First-class direct BLC-to-BLC strong normal-order beta normalization.
    pub fn normalize_blc(&mut self, bits: &str, limits: Limits) -> Option<(Status, u64, String)> {
        blc::parse_into(bits.as_bytes(), &mut self.tree, &mut self.pending)?;
        let (status, steps) = self.machine.run(
            &self.tree,
            limits.context,
            limits.steps,
            limits.nodes,
            &mut self.output,
        )?;
        let mut text = String::new();
        if status == Status::Normal {
            blc::format_into(&self.output, &mut text)?;
        }
        Some((status, steps, text))
    }

    /// Shared DAG normalization. `max_work` bounds physical graph work.
    pub fn normalize_dag(
        &mut self,
        n: &Rank,
        context: u64,
        max_work: usize,
    ) -> Option<dag::NormalForm> {
        n.decode(context, &mut self.tree)?;
        let graph = self.graph.get_or_insert_with(Box::default);
        let form = graph.run(&self.tree, context, max_work);
        if graph.large() {
            self.graph = None;
        }
        form
    }

    /// Shared DAG normalization directly on a preorder `Node` slice (zero LID encoding).
    pub fn normalize_dag_tree(
        &mut self,
        tree: &[Node],
        context: u64,
        max_work: usize,
    ) -> Option<dag::NormalForm> {
        let graph = self.graph.get_or_insert_with(Box::default);
        let form = graph.run(tree, context, max_work);
        if graph.large() {
            self.graph = None;
        }
        form
    }

    /// Single leftmost-outermost beta contraction.
    /// `None` means depth overflow; `Some(None)` means `n` is already in beta-normal form.
    pub fn step(&mut self, n: &Rank, ctx: u64) -> Option<Option<Rank>> {
        self.step_inner(n, ctx, false)
    }

    fn step_inner(&mut self, n: &Rank, ctx: u64, naturals: bool) -> Option<Option<Rank>> {
        if ctx == 0 {
            match n {
                Rank::Small(x) => {
                    if let Some(y) = limb_arith::shortcut(*x) {
                        return Some(Some(Rank::Small(y)));
                    }
                    if (*x % 108 == 9 || *x % 36 == 33) && *x > u32::MAX as u64 {
                        if let Some(y) = limb_arith::repeat(&BigUint::from(*x), &mut self.tree) {
                            return Some(Some(y));
                        }
                    }
                }
                Rank::Big(x) => {
                    if let Some((y, _)) = limb_arith::big_shortcut(x, false) {
                        return Some(Some(y));
                    }
                    if let Some(y) = limb_arith::repeat(x, &mut self.tree) {
                        return Some(Some(y));
                    }
                    if let Some(y) = partial::root(x, &mut self.tree, naturals, false) {
                        return Some(Some(y));
                    }
                }
            }
        }
        n.decode(ctx, &mut self.tree)?;
        let Some(i) = edges::first_redex(&self.tree) else {
            return Some(None);
        };
        self.contract(i, ctx).map(Some)
    }

    fn contract(&mut self, i: usize, ctx: u64) -> Option<Rank> {
        edges::contract(&self.tree, ctx, i, &mut self.output)?;
        lid::encode(&self.output, ctx)
    }

    /// Contract the beta-redex at binary `path` (`'0'` = left, `'1'` = right).
    pub fn at(&mut self, n: &Rank, ctx: u64, path: &str) -> Option<Option<Rank>> {
        n.decode(ctx, &mut self.tree)?;
        let Some(i) = edges::find(&self.tree, path) else {
            return Some(None);
        };
        self.contract(i, ctx).map(Some)
    }

    /// All 1-step beta contracta in preorder.
    pub fn successors(&mut self, n: &Rank, ctx: u64) -> Option<Vec<(String, Rank)>> {
        n.decode(ctx, &mut self.tree)?;
        edges::positions(&self.tree)
            .into_iter()
            .map(|(p, i)| Some((p, self.contract(i, ctx)?)))
            .collect()
    }

    /// Control path bypassing arithmetic prefix shortcuts.
    pub fn plain(&mut self, n: &Rank, limits: Limits) -> Option<ResultRow> {
        self.plain_inner::<true>(n, limits, None)
    }

    fn plain_inner<const ENCODE: bool>(
        &mut self,
        n: &Rank,
        limits: Limits,
        prepared: Option<&[Node]>,
    ) -> Option<ResultRow> {
        let tree = if let Some(tree) = prepared {
            tree
        } else {
            n.decode(limits.context, &mut self.tree)?;
            &self.tree[..]
        };
        if tree.len() >= 32 && edges::first_redex(tree).is_none() {
            return Some(if tree.len() as u64 > limits.nodes {
                stop(Status::Nodes, 0)
            } else {
                ResultRow {
                    status: Status::Normal,
                    rank: ENCODE.then(|| n.clone()),
                    steps: 0,
                }
            });
        }
        let (status, steps) =
            match self
                .machine
                .attempt::<ENCODE, true>(tree, limits, &mut self.output)?
            {
                machine::Attempt::Done(answer) => answer,
                machine::Attempt::Retry(reason) => {
                    if let Some(result) =
                        Self::shared::<ENCODE>(&mut self.graph, tree, limits, reason)
                    {
                        return Some(result);
                    }
                    self.machine.evaluate::<ENCODE>(
                        tree,
                        limits.context,
                        limits.steps,
                        limits.nodes,
                        &mut self.output,
                    )?
                }
            };
        let rank = if !ENCODE || status != Status::Normal {
            None
        } else if steps == 0 {
            Some(n.clone())
        } else {
            Some(lid::encode(&self.output, limits.context)?)
        };
        Some(ResultRow {
            status,
            rank,
            steps,
        })
    }

    #[cold]
    fn shared<const ENCODE: bool>(
        cache: &mut Option<Box<dag::Graph>>,
        tree: &[Node],
        limits: Limits,
        reason: Status,
    ) -> Option<ResultRow> {
        let budget = if reason == Status::Nodes {
            limits.nodes / 4
        } else {
            limits.steps / 12
        };
        let graph = cache.get_or_insert_with(Box::default);
        let row = graph.limited::<ENCODE>(tree, limits, budget.min(100_000) as usize);
        if graph.large() {
            *cache = None;
        }
        row
    }

    /// Full bounded normal-order beta normalization returning the encoded LID on `Status::Normal`.
    pub fn normalize(&mut self, n: &Rank, limits: Limits) -> Option<ResultRow> {
        self.normalize_inner::<true>(n, limits, false, None)
    }

    /// Same status and exact logical step count as `normalize`, without encoding the normal LID.
    #[inline]
    pub fn classify(&mut self, n: u64, limits: Limits) -> Option<(Status, u64)> {
        if limits.context == 0
            && machine::probe_limit(limits.steps) == limits.steps
            && limits.nodes < 16_384
        {
            let (rank, skipped) = match small_prefix(n, limits.steps) {
                Ok(pair) => pair,
                Err(stop) => return Some(stop),
            };
            if rank == 0 {
                return Some((
                    if limits.nodes == 0 {
                        Status::Nodes
                    } else {
                        Status::Normal
                    },
                    skipped,
                ));
            }
            lid::decode(rank, 0, &mut self.tree)?;
            let (status, steps) = self.machine.evaluate::<false>(
                &self.tree,
                0,
                limits.steps - skipped,
                limits.nodes,
                &mut self.output,
            )?;
            return Some((status, skipped + steps));
        }
        let r = self.normalize_inner::<false>(&Rank::Small(n), limits, false, None)?;
        Some((r.status, r.steps))
    }

    fn normalize_inner<const ENCODE: bool>(
        &mut self,
        n: &Rank,
        limits: Limits,
        naturals: bool,
        prepared: Option<&Prepared>,
    ) -> Option<ResultRow> {
        if limits.context != 0 {
            return self.plain_inner::<ENCODE>(n, limits, prepared.map(Prepared::nodes));
        }
        let large = prepared.filter(|p| matches!(p.rank, Rank::Big(_)));
        let mut skipped = 0;
        let mut current = n;
        let mut next;
        while skipped < limits.steps {
            match current {
                Rank::Small(x) => {
                    let (y, k) = match small_prefix(*x, limits.steps - skipped) {
                        Ok(pair) => pair,
                        Err((status, cost)) => return Some(stop(status, skipped + cost)),
                    };
                    skipped += k;
                    next = Rank::Small(y);
                    current = &next;
                    break;
                }
                Rank::Big(x) => {
                    if (x % 11664u32).to_u32() == Some(883) {
                        return Some(stop(Status::Cycle, skipped + 1));
                    }
                    let Some((y, k)) = limb_arith::big_shortcut(x, true) else {
                        let validated = skipped == 0 && large.is_some();
                        if let Some(y) =
                            partial::root(x, &mut self.tree, naturals || validated, true)
                        {
                            let cost = skipped + 1;
                            if let Some(p) = large {
                                p.residue.get_or_init(|| Residue::Normal {
                                    rank: y.clone(),
                                    cost,
                                    nodes: self.tree.len() as u64,
                                });
                            }
                            return Some(if self.tree.len() as u64 > limits.nodes {
                                stop(Status::Nodes, cost)
                            } else {
                                ResultRow {
                                    status: Status::Normal,
                                    rank: ENCODE.then_some(y),
                                    steps: cost,
                                }
                            });
                        }
                        break;
                    };
                    if k > limits.steps - skipped {
                        return Some(stop(Status::Steps, limits.steps));
                    }
                    next = y;
                    skipped += k;
                }
            }
            current = &next;
        }
        if *current == Rank::Small(0) {
            if let Some(p) = large {
                p.residue.get_or_init(|| Residue::Normal {
                    rank: Rank::Small(0),
                    cost: skipped,
                    nodes: 1,
                });
            }
            return Some(if limits.nodes == 0 {
                stop(Status::Nodes, skipped)
            } else {
                ResultRow {
                    status: Status::Normal,
                    rank: Some(Rank::Small(0)),
                    steps: skipped,
                }
            });
        }
        let temporary;
        let tree = if skipped == 0 {
            if let Some(p) = large.filter(|_| limits.steps > 0) {
                p.residue.get_or_init(|| Residue::Original);
            }
            prepared.map(Prepared::nodes)
        } else if let Some(p) = large {
            let tree = p.residual_tree(current, skipped)?;
            if skipped == limits.steps {
                temporary = tree;
                Some(temporary.as_slice())
            } else {
                let residue = p.residue.get_or_init(|| Residue::Program {
                    cost: skipped,
                    rank: current.clone(),
                    tree: tree.into_boxed_slice(),
                });
                let Residue::Program { tree, .. } = residue else {
                    return None;
                };
                Some(tree.as_ref())
            }
        } else {
            None
        };
        let mut row = self.plain_inner::<ENCODE>(
            current,
            Limits {
                steps: limits.steps - skipped,
                ..limits
            },
            tree,
        )?;
        row.steps += skipped;
        Some(row)
    }
}

#[cfg(test)]
mod prepared_tests {
    use super::*;

    fn wrapped(mut q: BigUint, k: usize) -> Rank {
        for _ in 0..k {
            q = q * 12u32 + 1u32;
        }
        Rank::from(q)
    }

    fn verify(p: &Prepared, steps: u64, nodes: u64) {
        let mut engine = Engine::default();
        let limits = Limits {
            context: p.context,
            steps,
            nodes,
        };
        let expected = engine.normalize(&p.rank, limits);
        assert_eq!(p.normalize(&mut engine, steps, nodes), expected);
    }

    #[test]
    fn identity_suffix_is_rebased_and_budget_independent() {
        let q = BigUint::from(1u8) << 2080usize;
        let p = Prepared::new(wrapped(q.clone(), 5), 0).unwrap();
        let mut engine = Engine::default();
        let step = Some(Some(wrapped(q.clone(), 4)));
        assert_eq!(p.step(&mut engine), step);
        for k in [0, 1, 4, 5] {
            verify(&p, k, 0);
            assert!(p.residue.get().is_none());
        }
        verify(&p, 6, 0);
        let Some(Residue::Program {
            cost: 5,
            tree,
            rank,
        }) = p.residue.get()
        else {
            panic!("missing residue");
        };
        assert_eq!(*rank, Rank::Big(q));
        let mut expected = Vec::new();
        rank.decode(0, &mut expected).unwrap();
        assert!(expected.iter().any(|n| n.v == APP));
        assert_eq!(tree.as_ref(), expected);
        assert_eq!(tree.len() + 10, p.nodes().len());
        for k in [6, 0, 5, 1, 50] {
            for m in [0, 1, 32, 4096] {
                verify(&p, k, m);
            }
        }
        assert_eq!(p.step(&mut engine), step);
    }

    #[test]
    fn erased_tail_still_validated_and_costed() {
        let q = (BigUint::from(1u8) << 2080usize) + 32u32;
        let p = Prepared::new(Rank::Big(q * 240u32 + 77u32), 0).unwrap();
        for (k, m) in [(1, 0), (0, 0), (0, 20), (1, 1), (12, 0)] {
            verify(&p, k, m);
        }
        assert!(matches!(
            p.residue.get(),
            Some(Residue::Normal {
                cost: 1,
                rank: Rank::Small(2),
                ..
            })
        ));
        assert_eq!(p.step(&mut Engine::default()), Some(Some(Rank::Small(2))));
        let invalid = ((BigUint::from(1u8) << 64usize) - 1u8) * 256u32 + 1538u32;
        assert!(Prepared::new(Rank::Big(invalid * 240u32 + 77u32), 0).is_none());
    }

    #[test]
    fn concurrent_quotas_and_distinct_contexts() {
        let base = BigUint::from(1u8) << 117usize;
        let roots = [
            wrapped(base.clone(), 1),
            wrapped(441u32.into(), 25),
            wrapped(0u32.into(), 33),
            Rank::Big(&base * 576u32 + 11u32),
            Rank::Big(&base * 48u32 + 8u32),
            Rank::Big(base - 1u32),
        ];
        for n in roots {
            for context in [0, 2] {
                let p = Prepared::new(n.clone(), context).unwrap();
                std::thread::scope(|scope| {
                    for nodes in [0, 1, 12, 1000] {
                        let code = &p;
                        scope.spawn(move || {
                            for k in [117, 0, 1, 2, 25, 33, 116, 255] {
                                verify(code, k, nodes);
                            }
                        });
                    }
                });
                assert_eq!(
                    p.step(&mut Engine::default()),
                    Engine::default().step(&n, context)
                );
                if context != 0 {
                    assert!(p.residue.get().is_none());
                }
            }
        }
    }

    #[test]
    fn direct_blc_matches_lid() {
        let mut engine = Engine::default();
        let limits = Limits {
            context: 0,
            steps: 1000,
            nodes: 512,
        };
        let mut tree = Vec::new();
        let mut text = String::new();
        for n in 0..1024u64 {
            lid::decode(n, 0, &mut tree).unwrap();
            blc::format_into(&tree, &mut text).unwrap();
            let (status, steps, nf_blc) = engine.normalize_blc(&text, limits).unwrap();
            let lid_row = engine.normalize(&Rank::Small(n), limits).unwrap();
            assert_eq!((status, steps), (lid_row.status, lid_row.steps), "LID {n}");
            if status == Status::Normal {
                let nf_tree = blc::parse_blc(&nf_blc).unwrap();
                assert_eq!(lid::encode(&nf_tree, 0), lid_row.rank, "LID {n}");
            }
        }
    }
}
