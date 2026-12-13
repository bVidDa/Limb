//! Native Rust divergence prover over hash-consed De Bruijn terms.
//!
//! Combines three sound non-termination strategies matching `lean/Verify.lean`:
//! 1. Safe marking tables (`Trap.Safe` / `Marked R initial t 1`) after `k` complete developments.
//! 2. Periodic complete developments (`iterDev p u = u` with `reducible u`).
//! 3. Rigid `Ω`-only destinations (`rigid_unitary_paths` followed by `period = 1` check).

use crate::cert::DivergenceCert;
use crate::fast::{Plan, Scratch};
use crate::rigid::rigid_unitary_paths;
use crate::tables::Table;
use limb_codec::{lid, DagTerm, Node, Rank, APP};
use std::collections::{hash_map::Entry, HashMap};

type Id = u32;
use DagTerm::*;

/// Classification of a verified non-termination proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProofKind {
    Table(usize),
    Periodic(usize),
}

#[derive(Default)]
struct Arena {
    terms: Vec<DagTerm>,
    ids: HashMap<DagTerm, Id>,
    reducible: Vec<bool>,
    max_nodes: usize,
}

impl Arena {
    fn new(max_nodes: usize) -> Self {
        Self {
            max_nodes,
            ..Self::default()
        }
    }

    fn intern(&mut self, term: DagTerm) -> Option<Id> {
        match self.ids.entry(term) {
            Entry::Occupied(e) => Some(*e.get()),
            Entry::Vacant(e) => {
                if self.terms.len() >= self.max_nodes {
                    return None;
                }
                let red = match term {
                    Var(_) => false,
                    Lam(b) => self.reducible[b as usize],
                    App(f, a) => {
                        matches!(self.terms[f as usize], Lam(_))
                            || self.reducible[f as usize]
                            || self.reducible[a as usize]
                    }
                };
                let id = Id::try_from(self.terms.len()).ok()?;
                self.terms.push(term);
                self.reducible.push(red);
                e.insert(id);
                Some(id)
            }
        }
    }

    fn load_nodes(&mut self, tree: &[Node]) -> Option<Id> {
        let mut frames: Vec<(u64, u64, Option<Id>)> = Vec::new();
        let mut d = 0u64;
        for (i, node) in tree.iter().enumerate() {
            d = d.checked_add(node.k)?;
            if node.v == APP {
                frames.push((d, node.k, None));
                continue;
            }
            let idx = u32::try_from(d.checked_sub(node.v)?.checked_sub(1)?).ok()?;
            let mut cur = self.intern(Var(idx))?;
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

    fn lift(&mut self, id: Id, cut: u32, memo: &mut HashMap<(Id, u32), Id>) -> Option<Id> {
        if let Some(&res) = memo.get(&(id, cut)) {
            return Some(res);
        }
        let res = match self.terms[id as usize] {
            Var(i) => {
                if i < cut {
                    id
                } else {
                    self.intern(Var(i.checked_add(1)?))?
                }
            }
            Lam(b) => {
                let b2 = self.lift(b, cut.checked_add(1)?, memo)?;
                self.intern(Lam(b2))?
            }
            App(f, a) => {
                let f2 = self.lift(f, cut, memo)?;
                let a2 = self.lift(a, cut, memo)?;
                self.intern(App(f2, a2))?
            }
        };
        memo.insert((id, cut), res);
        Some(res)
    }

    fn subst(
        &mut self,
        k: u32,
        arg: Id,
        target: Id,
        lift_memo: &mut HashMap<(Id, u32), Id>,
        sub_memo: &mut HashMap<(Id, Id, u32), Id>,
    ) -> Option<Id> {
        if let Some(&res) = sub_memo.get(&(target, arg, k)) {
            return Some(res);
        }
        let res = match self.terms[target as usize] {
            Var(i) => {
                if i < k {
                    target
                } else if i == k {
                    arg
                } else {
                    self.intern(Var(i - 1))?
                }
            }
            Lam(b) => {
                let lifted = self.lift(arg, 0, lift_memo)?;
                let b2 = self.subst(k.checked_add(1)?, lifted, b, lift_memo, sub_memo)?;
                self.intern(Lam(b2))?
            }
            App(f, a) => {
                let f2 = self.subst(k, arg, f, lift_memo, sub_memo)?;
                let a2 = self.subst(k, arg, a, lift_memo, sub_memo)?;
                self.intern(App(f2, a2))?
            }
        };
        sub_memo.insert((target, arg, k), res);
        Some(res)
    }

    /// Complete development `dev(t)` matching `Confluence.lean` exactly.
    fn dev(&mut self, root: Id) -> Option<Id> {
        let mut dev_memo = HashMap::new();
        let mut lift_memo = HashMap::new();
        let mut sub_memo = HashMap::new();
        self.dev_rec(root, &mut dev_memo, &mut lift_memo, &mut sub_memo)
    }

    fn dev_rec(
        &mut self,
        id: Id,
        dev_memo: &mut HashMap<Id, Id>,
        lift_memo: &mut HashMap<(Id, u32), Id>,
        sub_memo: &mut HashMap<(Id, Id, u32), Id>,
    ) -> Option<Id> {
        if !self.reducible[id as usize] {
            return Some(id);
        }
        if let Some(&res) = dev_memo.get(&id) {
            return Some(res);
        }
        let res = match self.terms[id as usize] {
            Var(_) => id,
            Lam(b) => {
                let b2 = self.dev_rec(b, dev_memo, lift_memo, sub_memo)?;
                self.intern(Lam(b2))?
            }
            App(f, a) => {
                if let Lam(b) = self.terms[f as usize] {
                    let db = self.dev_rec(b, dev_memo, lift_memo, sub_memo)?;
                    let da = self.dev_rec(a, dev_memo, lift_memo, sub_memo)?;
                    self.subst(0, da, db, lift_memo, sub_memo)?
                } else {
                    let df = self.dev_rec(f, dev_memo, lift_memo, sub_memo)?;
                    let da = self.dev_rec(a, dev_memo, lift_memo, sub_memo)?;
                    self.intern(App(df, da))?
                }
            }
        };
        dev_memo.insert(id, res);
        Some(res)
    }
}

struct MarkChecker<'a> {
    arena: &'a Arena,
    table: &'a Table,
    envs: Vec<(u32, Option<u32>)>,
    env_ids: HashMap<(u32, Option<u32>), u32>,
    memo: HashMap<(Id, u32, u32), bool>,
}

impl<'a> MarkChecker<'a> {
    fn new(arena: &'a Arena, table: &'a Table) -> Self {
        Self {
            arena,
            table,
            envs: vec![(0, None)], // env 0 = initial (every var -> Some(0))
            env_ids: HashMap::new(),
            memo: HashMap::new(),
        }
    }

    fn push_env(&mut self, parent: u32, val: Option<u32>) -> u32 {
        if let Some(&id) = self.env_ids.get(&(parent, val)) {
            return id;
        }
        let id = self.envs.len() as u32;
        self.envs.push((parent, val));
        self.env_ids.insert((parent, val), id);
        id
    }

    fn lookup_var(&self, mut env: u32, mut idx: u32) -> Option<u32> {
        while env != 0 {
            let (parent, val) = self.envs[env as usize];
            if idx == 0 {
                return val;
            }
            idx -= 1;
            env = parent;
        }
        Some(0)
    }

    fn check(&mut self, id: Id, env: u32, mark: u32) -> bool {
        if mark > self.table.max_mark {
            return false;
        }
        if let Some(&cached) = self.memo.get(&(id, env, mark)) {
            return cached;
        }
        let ok = match self.arena.terms[id as usize] {
            Var(i) => self.lookup_var(env, i) == Some(mark),
            Lam(b) => {
                if mark == 0 {
                    false
                } else {
                    let rules = &self.table.by_fun[mark as usize];
                    let mut all_ok = true;
                    for &(arg, res) in rules {
                        let next_env = self.push_env(env, arg);
                        if !self.check(b, next_env, res) {
                            all_ok = false;
                            break;
                        }
                    }
                    all_ok
                }
            }
            App(f, a) => {
                let rules = &self.table.by_res[mark as usize];
                let mut any_ok = false;
                for &(f_mark, a_mark) in rules {
                    if self.check(f, env, f_mark)
                        && match a_mark {
                            None => true,
                            Some(am) => self.check(a, env, am),
                        }
                    {
                        any_ok = true;
                        break;
                    }
                }
                any_ok
            }
        };
        self.memo.insert((id, env, mark), ok);
        ok
    }
}

/// Check whether closed rank `n` is directly certified as non-normalizing by `table`.
pub fn check_table_on_rank(n: u64, table: &Table, max_nodes: usize) -> bool {
    let mut tree = Vec::new();
    if lid::decode(n, 0, &mut tree).is_none() {
        return false;
    }
    let mut arena = Arena::new(max_nodes);
    let Some(root) = arena.load_nodes(&tree) else {
        return false;
    };
    MarkChecker::new(&arena, table).check(root, 0, 1)
}

/// Fast rigid-`Ω` divergence proof without running safe-table search.
///
/// Finds a short beta route (`<= max_steps`, `<= max_nodes`) to a destination whose only
/// redexes are `Ω`, verifies `dev(u) == u` with `reducible(u)`, and emits a `period = 1`
/// [`DivergenceCert`].
pub fn prove_rigid_divergence(
    lid: u64,
    max_steps: usize,
    max_nodes: usize,
) -> Option<DivergenceCert> {
    let mut tree = Vec::new();
    let (dest, paths, _) = rigid_unitary_paths(&Rank::Small(lid), max_steps, max_nodes.min(64))?;
    dest.decode(0, &mut tree)?;
    let mut arena = Arena::new(max_nodes);
    let root = arena.load_nodes(&tree)?;
    if arena.reducible[root as usize] && arena.dev(root) == Some(root) {
        return Some(DivergenceCert {
            lid,
            rounds: 0,
            kind: ProofKind::Periodic(1),
            paths,
        });
    }
    None
}

/// Search for a Lean-verifiable divergence certificate for closed rank `lid`.
///
/// Delegates the fast path to [`Scratch::find`] over all 461 curated safe marking tables
/// (using [`crate::tables::DEFAULT_TABLE_ORDER`]) and periodic complete developments, then
/// falls back to rigid `Ω`-only beta destinations (`period = 1`).
pub fn prove_divergence(
    lid: u64,
    max_rounds: usize,
    max_period: usize,
    max_nodes: usize,
) -> Option<DivergenceCert> {
    let plan = Plan::catalog_default(max_rounds, 32);
    let mut scratch = Scratch::default();
    if let Some(proof) = scratch.find(lid, &plan, false) {
        let within_budget = match proof.kind {
            ProofKind::Table(_) => proof.rounds <= max_rounds,
            ProofKind::Periodic(period) => proof.rounds <= max_rounds && period <= max_period,
        };
        if within_budget {
            return Some(proof.into_cert(lid));
        }
    }

    // Fallback: short beta route to a destination whose only redexes are Ω -> dev(u) == u.
    if max_period >= 1 {
        return prove_rigid_divergence(lid, 6, max_nodes);
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_omega_variants_and_rejects_normals() {
        // 441 = Omega, 1521 = delta (λxy.x x), 3033 = delta (λx. x (x x)), 735273 = periodic dev
        for lid in [441, 1521, 3033, 735_273] {
            assert!(
                prove_divergence(lid, 4, 8, 8192).is_some(),
                "expected divergence proof for LID {lid}"
            );
        }
        // Normalizing terms (including K_I Omega = 21185 and 951705) must NEVER be proved divergent.
        for lid in [0, 1, 2, 13, 17, 21185, 951_705] {
            assert!(
                prove_divergence(lid, 4, 8, 8192).is_none(),
                "soundness bug: proved normalizing LID {lid} divergent!"
            );
        }
    }
}
