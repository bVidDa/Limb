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
    Id,
    Const(Id),
    ApplyHead(SmallVec<[Id; 4]>),
}

struct State {
    code: Code,
    head: Option<Id>,
    canon: Id,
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
        let head = (!matches!(c, Code::App(_, _))).then_some(id);
        let done = matches!(
            c,
            Code::Atom | Code::Id | Code::Const(_) | Code::ApplyHead(_)
        );
        self.nodes.push(State {
            code: c.clone(),
            head,
            canon: id,
            done,
            working: 0,
        });
        self.ids.insert(c, id);
        id
    }

    fn is_done(&self, i: Id) -> bool {
        let n = &self.nodes[i as usize];
        n.done || n.head.is_some_and(|h| self.nodes[h as usize].done)
    }

    // Already-normalized neutral terms collapse to Atom; normalized lambdas collapse to canon.
    fn rep(&self, i: Id) -> Id {
        let Some(j) = self.nodes[i as usize].head else {
            return i;
        };
        let m = &self.nodes[j as usize];
        if !m.done {
            j
        } else if matches!(m.code, Code::Atom | Code::App(_, _)) {
            0
        } else {
            m.canon
        }
    }

    fn intern_app<const EAGER: bool>(&mut self, mut f: Id, mut a: Id) -> Id {
        if EAGER {
            f = self.rep(f);
            a = self.rep(a);
            match self.nodes[f as usize].code {
                Code::Atom if a == 0 || self.is_done(a) => return 0,
                Code::Const(y) => return y,
                Code::Id => return a,
                _ => {}
            }
        }
        self.intern(Code::App(f, a))
    }

    fn head_app_args(&self, b: usize) -> Option<SmallVec<[usize; 4]>> {
        let mut cur = b;
        let mut pcs = SmallVec::<[usize; 4]>::new();
        while self.nums[cur] == -2 {
            let r = self.right[cur];
            if (self.masks[r] & 1) != 0 {
                return None;
            }
            pcs.push(r);
            cur += 1;
        }
        if self.nums[cur] == 0 && !pcs.is_empty() {
            pcs.reverse();
            Some(pcs)
        } else {
            None
        }
    }

    fn make<const EAGER: bool>(&mut self, pc: usize, env: &[Id]) -> Id {
        match self.nums[pc] {
            -1 => {
                if EAGER {
                    let b_op = self.nums[pc + 1];
                    if b_op == 0 {
                        return self.intern(Code::Id);
                    }
                    if b_op > 0 {
                        let v = env
                            .get((b_op - 1) as usize)
                            .copied()
                            .map_or(0, |x| self.rep(x));
                        if self.is_done(v) {
                            let rv = self.rep(v);
                            return self.intern(Code::Const(rv));
                        }
                    }
                }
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
                let l = self.make::<EAGER>(pc + 1, env);
                let r = self.make::<EAGER>(self.right[pc], env);
                self.intern_app::<EAGER>(l, r)
            }
            k => self.rep(env.get(k as usize).copied().unwrap_or(0)),
        }
    }

    fn apply<const EAGER: bool>(&mut self, b: usize, env: &[Id], arg: Id) -> Id {
        let keep = env.len().min(MAX_ENV - 1);
        let mut next = Env::with_capacity(keep + 1);
        next.push(arg);
        next.extend_from_slice(&env[..keep]);
        self.make::<EAGER>(b, &next)
    }

    fn run<const EAGER: bool>(&mut self, max_work: usize) -> DemandStatus {
        enum Frame {
            Head(Id),
            Beta(Id, Id, Id),
            BetaPost(Id, Id, Id),
            Copy(Id, Id),
            Nf(Id),
            Enter(Id),
            CollapseConst(Id, Id),
            CollapseApplyHead(Id, SmallVec<[Id; 4]>),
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
        let root = self.make::<EAGER>(0, &[]);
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
                    if !EAGER {
                        if let Code::Lam(b, env) = self.nodes[h as usize].code.clone() {
                            let v = self.apply::<false>(b, &env, a);
                            stack.push(Copy(x, v));
                            stack.push(Head(v));
                        } else {
                            self.nodes[x as usize].head = Some(x);
                        }
                        continue;
                    }
                    let hc = self.rep(h);
                    match self.nodes[hc as usize].code.clone() {
                        Code::Const(y) => self.nodes[x as usize].head = self.nodes[y as usize].head,
                        Code::Id => {
                            stack.push(Copy(x, a));
                            stack.push(Head(a));
                        }
                        Code::ApplyHead(_) => {
                            stack.push(BetaPost(x, hc, a));
                            stack.push(Nf(a));
                        }
                        Code::Lam(b, env) if (self.masks[b] & 1) == 0 => {
                            let v = self.apply::<true>(b, &env, 0);
                            stack.push(Copy(x, v));
                            stack.push(Head(v));
                        }
                        Code::Lam(_, _) => {
                            stack.push(BetaPost(x, hc, a));
                            stack.push(Nf(a));
                        }
                        Code::Atom | Code::App(_, _) => self.nodes[x as usize].head = Some(x),
                    }
                }
                BetaPost(x, hc, a) => {
                    let ra = self.rep(a);
                    let fc = self.rep(hc);
                    let v = match self.nodes[fc as usize].code.clone() {
                        Code::Const(y) => {
                            self.nodes[x as usize].head = self.nodes[y as usize].head;
                            continue;
                        }
                        Code::Id => ra,
                        Code::ApplyHead(rs) => {
                            let mut acc = ra;
                            for r in rs {
                                acc = self.intern_app::<true>(acc, r);
                            }
                            acc
                        }
                        Code::Lam(b, env) => self.apply::<true>(b, &env, ra),
                        _ => return DemandStatus::BudgetExhausted,
                    };
                    stack.push(Copy(x, v));
                    stack.push(Head(v));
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
                    match self.nodes[h as usize].code.clone() {
                        Code::Atom | Code::Id | Code::Const(_) | Code::ApplyHead(_) => {}
                        Code::App(f, a) => {
                            stack.push(Nf(a));
                            stack.push(Nf(f));
                        }
                        Code::Lam(b, env) => {
                            if EAGER {
                                if (self.masks[b] & 1) == 0 {
                                    let body = self.apply::<true>(b, &env, 0);
                                    stack.push(CollapseConst(x, body));
                                    stack.push(Nf(body));
                                    continue;
                                }
                                if let Some(pcs) = self.head_app_args(b) {
                                    let keep = env.len().min(MAX_ENV - 1);
                                    let mut next = Env::with_capacity(keep + 1);
                                    next.push(0);
                                    next.extend_from_slice(&env[..keep]);
                                    let mut e_ids = SmallVec::<[Id; 4]>::with_capacity(pcs.len());
                                    for epc in pcs {
                                        e_ids.push(self.make::<true>(epc, &next));
                                    }
                                    stack.push(CollapseApplyHead(x, e_ids.clone()));
                                    for &e in e_ids.iter().rev() {
                                        stack.push(Nf(e));
                                    }
                                    continue;
                                }
                            }
                            let body = self.apply::<EAGER>(b, &env, 0);
                            stack.push(Nf(body));
                        }
                    }
                }
                CollapseConst(x, body) => {
                    if self.is_done(body) {
                        let rb = self.rep(body);
                        let c = self.intern(Code::Const(rb));
                        self.nodes[x as usize].canon = c;
                    }
                }
                CollapseApplyHead(x, e_ids) => {
                    if e_ids.iter().all(|&e| self.is_done(e)) {
                        let rs = e_ids.into_iter().map(|e| self.rep(e)).collect();
                        let c = self.intern(Code::ApplyHead(rs));
                        self.nodes[x as usize].canon = c;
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

fn run_eval<const EAGER: bool>(tree: &[Node], max_work: usize) -> DemandStatus {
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
    eval.run::<EAGER>(max_work)
}

/// Run the closure-interned CBN demand normalizer (`positivos501`) directly on a closed `&[Node]`.
pub fn demand_eval_nodes(tree: &[Node], max_work: usize) -> DemandStatus {
    run_eval::<false>(tree, max_work)
}

/// Run the closure-interned eager CBV + canonical combinator normalizer (`EagerSmartDemand`)
/// directly on a closed `&[Node]`. Sound by Church-Rosser.
pub fn demand_eval_eager_nodes(tree: &[Node], max_work: usize) -> DemandStatus {
    run_eval::<true>(tree, max_work)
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
    if matches!(
        demand_eval_eager_nodes(tree, max_work),
        DemandStatus::Normal(_)
    ) {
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
