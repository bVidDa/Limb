//! Closure-interned demand normalizer (`positivos501`) plus short external-reduct BFS
//! into `Engine::normalize_compact_tree` (`5.12M` quota) and `Machine::run(1_000_000, 512_000)`.
//!
//! Pure Rust, `wasm32-unknown-unknown` compatible. Returns [`DemandStatus::Normal`] only when
//! every demanded branch under every lambda reaches beta normal form (sound via neutral-atom
//! collapse of already-normalized neutral terms and Church-Rosser confluence).

use limb_codec::{edges, lid, Node, Status, APP};
use limb_eval::grammar::Budget;
use limb_eval::machine::Machine;
use limb_eval::Engine;
use std::collections::HashMap;

type Id = u32;
const MAX_ENV: usize = 16;
type Env = [Id; MAX_ENV];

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

#[derive(Clone, Copy, Hash, PartialEq, Eq)]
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
    masks: Vec<u16>,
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
                self.masks[i] = 1u16 << (v as u32);
                Some(i + 1)
            }
            _ => None,
        }
    }

    fn intern(&mut self, c: Code) -> Id {
        let id = self.nodes.len() as u32;
        *self.ids.entry(c).or_insert_with(|| {
            self.nodes.push(State {
                code: c,
                head: match c {
                    Code::App(_, _) => None,
                    _ => Some(id),
                },
                done: c == Code::Atom,
                working: 0,
            });
            id
        })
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

    fn make(&mut self, pc: usize, mut env: Env) -> Id {
        match self.nums[pc] {
            -1 => {
                let mask = self.masks[pc];
                for (i, slot) in env.iter_mut().enumerate() {
                    *slot = if ((mask >> i) & 1) != 0 {
                        self.rep(*slot)
                    } else {
                        0
                    };
                }
                self.intern(Code::Lam(pc + 1, env))
            }
            -2 => {
                let l = self.make(pc + 1, env);
                let r = self.make(self.right[pc], env);
                self.intern(Code::App(l, r))
            }
            k => self.rep(env[k as usize]),
        }
    }

    fn apply(&mut self, b: usize, mut env: Env, arg: Id) -> Id {
        env.copy_within(0..MAX_ENV - 1, 1);
        env[0] = arg;
        self.make(b, env)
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
        let root = self.make(0, [0; MAX_ENV]);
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
                    if let Code::Lam(b, env) = self.nodes[h as usize].code {
                        let v = self.apply(b, env, a);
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
                    match self.nodes[h as usize].code {
                        Code::Atom => {}
                        Code::App(f, a) => {
                            stack.push(Nf(a));
                            stack.push(Nf(f));
                        }
                        Code::Lam(b, env) => stack.push(Nf(self.apply(b, env, 0))),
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

/// Prove existence of beta normal form on a closed `&[Node]` via closure-interned demand
/// normalization plus short external-reduct BFS into compact grammar (`5.12M`) and `Machine::run`.
pub fn prove_normal_demand_nodes(tree: &[Node], max_work: usize) -> bool {
    if matches!(demand_eval_nodes(tree, max_work), DemandStatus::Normal(_)) {
        return true;
    }
    let mut engine = Engine::default();
    let mut machine = Machine::default();
    let mut out = Vec::new();
    let budget = Budget {
        work: COMPACT_WORK,
        bits: COMPACT_BITS,
    };
    if engine.normalize_compact_tree(tree, 0, budget).is_some()
        || matches!(
            machine.run(tree, 0, MACHINE_STEPS, MACHINE_NODES, &mut out),
            Some((Status::Normal, _))
        )
    {
        return true;
    }
    // Short external-reduct BFS (1-step contractions across distinct redexes).
    let mut reduct = Vec::new();
    for (_, idx) in edges::positions(tree).into_iter().take(MAX_EXT_REDUCTS) {
        if edges::contract(tree, 0, idx, &mut reduct).is_none() || reduct.len() > MAX_EXT_NODES {
            continue;
        }
        if matches!(
            demand_eval_nodes(&reduct, (max_work / 2).max(16_384)),
            DemandStatus::Normal(_)
        ) || engine.normalize_compact_tree(&reduct, 0, budget).is_some()
            || matches!(
                machine.run(&reduct, 0, MACHINE_STEPS, MACHINE_NODES, &mut out),
                Some((Status::Normal, _))
            )
        {
            return true;
        }
    }
    false
}

/// Prove existence of beta normal form for closed natural rank `lid`.
pub fn prove_normal_demand(lid_rank: u64, max_work: usize) -> bool {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree).is_some() && prove_normal_demand_nodes(&tree, max_work)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_normals_and_rejects_divergents() {
        for n in [0u64, 1, 2, 13, 17, 21_185, 951_705] {
            assert!(prove_normal_demand(n, 64_000), "must prove normal LID {n}");
        }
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
