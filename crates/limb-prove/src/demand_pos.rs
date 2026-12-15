//! Closure-interned demand normalizer (`positivos501`) plus symbolic partial evaluator and
//! short external-reduct BFS into `Engine::normalize_compact_tree` (`5.12M` quota) and
//! `Machine::run(1_000_000, 512_000)`.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible. Returns [`DemandStatus::Normal`] only when
//! every demanded branch under every lambda reaches beta normal form (sound via neutral-atom
//! collapse of already-normalized neutral terms and Church-Rosser confluence).

use limb_codec::{blc, edges, lid, Node, Status, APP};
use limb_eval::grammar::Budget;
use limb_eval::machine::Machine;
use limb_eval::Engine;
use num_bigint::BigUint;
use smallvec::SmallVec;
use std::collections::HashMap;

type Id = u32;
const MAX_ENV: usize = 64;
type Env = SmallVec<[Id; 8]>;

const COMPACT_WORK: usize = 5_120_000;
const COMPACT_BITS: u64 = 65_536;
const MACHINE_STEPS: u64 = 1_000_000;
const MACHINE_NODES: u64 = 512_000;
const MAX_EXT_REDUCTS: usize = 6;
const MAX_EXT_NODES: usize = 256;

/// Outcome of the closure-interned demand probe (`positivos501`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DemandStatus {
    Normal(usize),
    HeadLoop(usize),
    NfLoop(usize),
    BudgetExhausted,
}

#[derive(Clone, Hash, PartialEq, Eq)]
enum Code {
    Lam(usize, Env),
    App(Id, Id),
    Atom,
}

struct State {
    code: Code,
    head: Option<Id>,
    done: bool,
    working: u8,
}

struct Eval {
    nodes: Vec<State>,
    ids: HashMap<Code, Id>,
    nums: Vec<i32>,
    right: Vec<usize>,
    masks: Vec<u64>,
}

impl Eval {
    fn parse(&mut self, i: usize) -> Option<usize> {
        match *self.nums.get(i)? {
            -1 => {
                let j = self.parse(i + 1)?;
                self.masks[i] = self.masks[i + 1] >> 1;
                Some(j)
            }
            -2 => {
                let j = self.parse(i + 1)?;
                self.right[i] = j;
                let end = self.parse(j)?;
                self.masks[i] = self.masks[i + 1] | self.masks[j];
                Some(end)
            }
            v if (0..MAX_ENV as i32).contains(&v) => {
                self.masks[i] = 1u64 << (v as u32);
                Some(i + 1)
            }
            _ => None,
        }
    }

    fn intern(&mut self, c: Code) -> Id {
        if let Some(&id) = self.ids.get(&c) {
            return id;
        }
        let id = self.nodes.len() as u32;
        let head = match c {
            Code::App(_, _) => None,
            _ => Some(id),
        };
        let done = c == Code::Atom;
        self.nodes.push(State {
            code: c.clone(),
            head,
            done,
            working: 0,
        });
        self.ids.insert(c, id);
        id
    }

    // An already-normalized neutral argument can safely collapse to the neutral atom;
    // a lambda always retains its closure environment even after normalization.
    fn rep(&self, i: Id) -> Id {
        let n = &self.nodes[i as usize];
        if let Some(j) = n.head {
            if self.nodes[j as usize].done
                && !matches!(self.nodes[j as usize].code, Code::Lam(_, _))
            {
                0
            } else {
                j
            }
        } else {
            i
        }
    }

    fn make(&mut self, pc: usize, env: &[Id]) -> Id {
        match self.nums[pc] {
            -1 => {
                let mask = self.masks[pc];
                let len = (64 - mask.leading_zeros()) as usize;
                let mut trimmed = Env::with_capacity(len);
                for i in 0..len {
                    let v = if ((mask >> i) & 1) != 0 {
                        env.get(i).copied().map_or(0, |x| self.rep(x))
                    } else {
                        0
                    };
                    trimmed.push(v);
                }
                self.intern(Code::Lam(pc + 1, trimmed))
            }
            -2 => {
                let l = self.make(pc + 1, env);
                let r = self.make(self.right[pc], env);
                self.intern(Code::App(l, r))
            }
            k => self.rep(env.get(k as usize).copied().unwrap_or(0)),
        }
    }

    fn apply(&mut self, b: usize, env: &[Id], arg: Id) -> Id {
        let keep = env.len().min(MAX_ENV - 1);
        let mut next = Env::with_capacity(keep + 1);
        next.push(arg);
        next.extend_from_slice(&env[..keep]);
        self.make(b, &next)
    }

    fn run(&mut self, max_work: usize) -> DemandStatus {
        enum Frame {
            Head(Id),
            Beta(Id, Id, Id),
            Copy(Id, Id),
            Nf(Id),
            Enter(Id),
            Done(Id),
        }
        use Frame::*;
        let Some(end) = self.parse(0) else {
            return DemandStatus::BudgetExhausted;
        };
        if end != self.nums.len() || self.masks[0] != 0 {
            return DemandStatus::BudgetExhausted;
        }
        self.intern(Code::Atom);
        let root = self.make(0, &[]);
        let mut stack = vec![Nf(root)];
        let node_cap = (max_work / 3).max(256);
        for count in 0..max_work {
            if self.nodes.len() >= node_cap {
                return DemandStatus::BudgetExhausted;
            }
            let Some(frame) = stack.pop() else {
                return DemandStatus::Normal(count);
            };
            match frame {
                Head(x) => {
                    let s = &mut self.nodes[x as usize];
                    if s.head.is_some() {
                        continue;
                    }
                    if s.working & 1 != 0 {
                        return DemandStatus::HeadLoop(count);
                    }
                    s.working |= 1;
                    let Code::App(f, a) = s.code else {
                        return DemandStatus::BudgetExhausted;
                    };
                    stack.push(Beta(x, f, a));
                    stack.push(Head(f));
                }
                Beta(x, f, a) => {
                    let Some(h) = self.nodes[f as usize].head else {
                        return DemandStatus::BudgetExhausted;
                    };
                    let lam = match &self.nodes[h as usize].code {
                        Code::Lam(b, env) => Some((*b, env.clone())),
                        _ => None,
                    };
                    if let Some((b, env)) = lam {
                        let v = self.apply(b, &env, a);
                        stack.push(Copy(x, v));
                        stack.push(Head(v));
                    } else {
                        self.nodes[x as usize].head = Some(x);
                    }
                }
                Copy(x, v) => self.nodes[x as usize].head = self.nodes[v as usize].head,
                Nf(x) => {
                    let s = &mut self.nodes[x as usize];
                    if s.done {
                        continue;
                    }
                    if s.working & 2 != 0 {
                        return DemandStatus::NfLoop(count);
                    }
                    s.working |= 2;
                    stack.push(Done(x));
                    stack.push(Enter(x));
                    stack.push(Head(x));
                }
                Enter(x) => {
                    let Some(h) = self.nodes[x as usize].head else {
                        return DemandStatus::BudgetExhausted;
                    };
                    if h != x {
                        stack.push(Nf(h));
                        continue;
                    }
                    match &self.nodes[h as usize].code {
                        Code::Atom => {}
                        Code::App(f, a) => {
                            let (f, a) = (*f, *a);
                            stack.push(Nf(a));
                            stack.push(Nf(f));
                        }
                        Code::Lam(b, env) => {
                            let (b, env) = (*b, env.clone());
                            let body = self.apply(b, &env, 0);
                            stack.push(Nf(body));
                        }
                    }
                }
                Done(x) => self.nodes[x as usize].done = true,
            }
        }
        DemandStatus::BudgetExhausted
    }
}

fn nodes_to_prefix(tree: &[Node]) -> Option<Vec<i32>> {
    let mut nums = Vec::with_capacity(tree.len() * 2);
    let mut pending: Vec<u64> = Vec::new();
    let mut depth = 0u64;
    for node in tree {
        if node.k > 128 {
            return None;
        }
        depth = depth.checked_add(node.k)?;
        for _ in 0..node.k {
            nums.push(-1);
        }
        if node.v == APP {
            nums.push(-2);
            pending.push(depth);
        } else {
            let idx = depth.checked_sub(node.v)?.checked_sub(1)?;
            if idx >= MAX_ENV as u64 {
                return None;
            }
            nums.push(idx as i32);
            if let Some(d) = pending.pop() {
                depth = d;
            }
        }
    }
    pending.is_empty().then_some(nums)
}

/// Run the closure-interned demand normalizer (`positivos501`) directly on a closed `&[Node]`.
pub fn demand_eval_nodes(tree: &[Node], max_work: usize) -> DemandStatus {
    let Some(nums) = nodes_to_prefix(tree) else {
        return DemandStatus::BudgetExhausted;
    };
    let n = nums.len();
    let mut eval = Eval {
        nodes: Vec::new(),
        ids: HashMap::new(),
        nums,
        right: vec![0; n],
        masks: vec![0; n],
    };
    eval.run(max_work)
}

/// Alias for [`demand_eval_nodes`] returning `Normal` / `HeadLoop` / `NfLoop` / `BudgetExhausted`.
pub fn demand_status_nodes(tree: &[Node], max_work: usize) -> DemandStatus {
    demand_eval_nodes(tree, max_work)
}

/// Run the closure-interned demand probe on closed natural rank `lid` with budget `max_work`.
pub fn demand_status(lid_rank: u64, max_work: usize) -> DemandStatus {
    let mut tree = Vec::new();
    if lid::decode(lid_rank, 0, &mut tree).is_none() {
        return DemandStatus::BudgetExhausted;
    }
    demand_eval_nodes(&tree, max_work)
}

fn probe_once(
    tree: &[Node],
    max_work: usize,
    engine: &mut Engine,
    machine: &mut Machine,
    out: &mut Vec<Node>,
    budget: Budget,
) -> Option<Option<BigUint>> {
    if let Some((sym, _)) = engine.symbolic_tree(tree, budget) {
        return Some(sym.blc_bits());
    }
    if matches!(demand_eval_nodes(tree, max_work), DemandStatus::Normal(_)) {
        return Some(None);
    }
    if let Some(form) = engine.normalize_compact_tree(tree, 0, budget) {
        return Some(form.blc_bits());
    }
    if matches!(
        machine.run(tree, 0, MACHINE_STEPS, MACHINE_NODES, out),
        Some((Status::Normal, _))
    ) {
        return Some(blc::format_blc(out).map(|s| BigUint::from(s.len())));
    }
    None
}

/// Prove existence of beta normal form on a closed `&[Node]`, returning `Some(Some(blc_bits))`
/// when exact unfolded BLC bit-length is available (via symbolic, compact grammar, or machine),
/// `Some(None)` when proved via closure-interned demand evaluation alone, or `None` if open.
pub fn prove_normal_demand_nodes_with_bits(
    tree: &[Node],
    max_work: usize,
) -> Option<Option<BigUint>> {
    let mut engine = Engine::default();
    let mut machine = Machine::default();
    let mut out = Vec::new();
    let budget = Budget {
        work: COMPACT_WORK,
        bits: COMPACT_BITS,
    };
    if let Some(bits) = probe_once(tree, max_work, &mut engine, &mut machine, &mut out, budget) {
        return Some(bits);
    }
    // Short external-reduct BFS (1-step contractions across distinct redexes).
    let mut reduct = Vec::new();
    let sub_work = (max_work / 2).max(16_384);
    for (_, idx) in edges::positions(tree).into_iter().take(MAX_EXT_REDUCTS) {
        if edges::contract(tree, 0, idx, &mut reduct).is_none() || reduct.len() > MAX_EXT_NODES {
            continue;
        }
        if let Some(bits) = probe_once(
            &reduct,
            sub_work,
            &mut engine,
            &mut machine,
            &mut out,
            budget,
        ) {
            return Some(bits);
        }
    }
    None
}

/// Prove existence of beta normal form on a closed `&[Node]` via symbolic partial evaluation,
/// closure-interned demand normalization, compact grammar (`5.12M`), `Machine::run`, and 1-step BFS.
pub fn prove_normal_demand_nodes(tree: &[Node], max_work: usize) -> bool {
    prove_normal_demand_nodes_with_bits(tree, max_work).is_some()
}

/// Prove existence of beta normal form for closed natural rank `lid`.
pub fn prove_normal_demand(lid_rank: u64, max_work: usize) -> bool {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree).is_some() && prove_normal_demand_nodes(&tree, max_work)
}

#[cfg(test)]
mod tests {
    use super::*;
    use limb_codec::lambda::parse_lam;

    #[test]
    fn proves_normals_deep_binders_and_rejects_divergents() {
        for n in [0u64, 1, 2, 13, 17, 21_185, 951_705] {
            assert!(prove_normal_demand(n, 64_000), "must prove normal LID {n}");
        }
        // >16-binder depth term (24 nested lambdas referencing outermost binder).
        let mut deep_src = String::new();
        for i in 0..24 {
            deep_src.push_str(&format!(r"\x{i}. "));
        }
        deep_src.push_str(r"(\y. y) x0");
        let deep_tree = parse_lam(&deep_src).expect("parse deep term");
        assert!(matches!(
            demand_eval_nodes(&deep_tree, 32_000),
            DemandStatus::Normal(_)
        ));

        // Symbolic Church tower (3^27) returns exact BLC bits via symbolic_tree.
        let bb35 = parse_lam(r"((\x. x x) (\f x. f (f (f x)))) (\f x. f (f (f x)))").unwrap();
        let bits = prove_normal_demand_nodes_with_bits(&bb35, 32_000).expect("must prove 3^27");
        assert_eq!(bits, Some(BigUint::from(7_625_597_484_987u64 * 5 + 6)));

        for n in [441u64, 5_877_801, 31_818_537, 154_798_569] {
            assert!(
                !matches!(
                    demand_eval_nodes(
                        &{
                            let mut t = Vec::new();
                            lid::decode(n, 0, &mut t).unwrap();
                            t
                        },
                        32_000
                    ),
                    DemandStatus::Normal(_)
                ),
                "must not prove divergent LID {n}"
            );
        }
    }
}
