//! CPS Krivine-Full CTL abstract-machine divergence prover matching `lean/Theory/Ctl.lean`.
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floating-point arithmetic.
//! Implements the deterministic `stack = 1` finite-state CPS abstract interpretation of the
//! full-normalization (and WHNF) Krivine machine with optional variable forwarding and
//! depth-bounded environment projection. Every emitted [`CtlCert`] is independently
//! verifiable by `Limb.Theory.Ctl.verifyCtlTerm` / `verifyBlcCtlLine` / `checkLine`.

use crate::cert::unitary_path;
use crate::rates::nodes_to_term;
use crate::schemes::{decode_term, SchemeTerm};
use limb_codec::{edges, lid, Node};
use std::collections::{HashMap, HashSet, VecDeque};
use std::hash::{BuildHasherDefault, Hasher};

const MAX_LIMIT: usize = 200_000;
const WORK_MULT: usize = 40;

#[derive(Default)]
struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }
    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(i)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

type FxHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FxHasher>>;
type FxHashSet<K> = HashSet<K, BuildHasherDefault<FxHasher>>;

/// Divergence certificate checkable by `lean/Theory/Ctl.lean`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CtlCert {
    pub pre: Vec<String>,
    pub req: String,
    pub full: bool,
    pub stack: usize,
    pub depth: usize,
    pub forward: bool,
    pub limit: usize,
}

impl CtlCert {
    fn pre_str(&self) -> String {
        if self.pre.is_empty() {
            "-".to_string()
        } else {
            self.pre
                .iter()
                .map(|p| if p.is_empty() { "r" } else { p.as_str() })
                .collect::<Vec<_>>()
                .join(",")
        }
    }

    fn req_str(&self) -> &str {
        if self.req.is_empty() {
            "-"
        } else {
            &self.req
        }
    }

    /// Format as `K <lid> <pre|-> <req|-> <0|1> <stack> <depth> <0|1> <limit>`.
    pub fn format_lean(&self, lid: u64) -> String {
        format!(
            "K {} {} {} {} {} {} {} {}",
            lid,
            self.pre_str(),
            self.req_str(),
            usize::from(self.full),
            self.stack,
            self.depth,
            usize::from(self.forward),
            self.limit
        )
    }

    /// Format as `BCTL <bits> <pre|-> <req|-> <0|1> <stack> <depth> <0|1> <limit>`.
    pub fn format_blc(&self, blc: &str) -> String {
        format!(
            "BCTL {} {} {} {} {} {} {} {}",
            blc,
            self.pre_str(),
            self.req_str(),
            usize::from(self.full),
            self.stack,
            self.depth,
            usize::from(self.forward),
            self.limit
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Instr {
    Var(u32),
    Lam(u32),
    App(u32, u32),
}

type Bind = Option<(u32, Option<u32>)>;
type Frame = (u32, u32, bool);
type Stack1 = Option<Frame>;
type RetVal = Option<(u32, u32)>;
type StateKey = (u32, u32, bool, Stack1);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RunOutcome {
    Proved { needed_limit: usize },
    Halted,
    Budget,
}

fn compile_term(t: &SchemeTerm, code: &mut Vec<Instr>) -> u32 {
    let idx = code.len() as u32;
    match t {
        SchemeTerm::Var(i) => {
            code.push(Instr::Var(*i as u32));
            idx
        }
        SchemeTerm::Lam(b) => {
            code.push(Instr::Var(0));
            let bi = compile_term(b, code);
            code[idx as usize] = Instr::Lam(bi);
            idx
        }
        SchemeTerm::App(f, a) => {
            code.push(Instr::Var(0));
            let fi = compile_term(f, code);
            let ai = compile_term(a, code);
            code[idx as usize] = Instr::App(fi, ai);
            idx
        }
    }
}

struct Machine<'a> {
    code: &'a [Instr],
    depth: usize,
    forward: bool,
    limit: usize,
    work_limit: usize,
    envs: Vec<Vec<Bind>>,
    env_map: FxHashMap<Vec<Bind>, u32>,
    proj_cache: FxHashMap<(u32, usize), Option<u32>>,
    states: FxHashSet<StateKey>,
    queue: VecDeque<StateKey>,
    lifts: FxHashSet<(Bind, u32)>,
    reads: FxHashSet<(Bind, bool, Stack1)>,
    pops: FxHashSet<(Stack1, Stack1)>,
    returns: FxHashSet<(Stack1, RetVal)>,
    lifts_by_bind: FxHashMap<Bind, Vec<u32>>,
    reads_by_bind: FxHashMap<Bind, Vec<(bool, Stack1)>>,
    pops_by_stack: FxHashMap<Stack1, Vec<Stack1>>,
    rets_by_stack: FxHashMap<Stack1, Vec<RetVal>>,
    work: usize,
    halted: bool,
    budget: bool,
}

impl<'a> Machine<'a> {
    fn new(code: &'a [Instr], depth: usize, forward: bool, limit: usize) -> Self {
        let mut env_map = FxHashMap::default();
        env_map.insert(Vec::new(), 0);
        Self {
            code,
            depth,
            forward,
            limit,
            work_limit: WORK_MULT.saturating_mul(limit),
            envs: vec![Vec::new()],
            env_map,
            proj_cache: FxHashMap::default(),
            states: FxHashSet::default(),
            queue: VecDeque::new(),
            lifts: FxHashSet::default(),
            reads: FxHashSet::default(),
            pops: FxHashSet::default(),
            returns: FxHashSet::default(),
            lifts_by_bind: FxHashMap::default(),
            reads_by_bind: FxHashMap::default(),
            pops_by_stack: FxHashMap::default(),
            rets_by_stack: FxHashMap::default(),
            work: 0,
            halted: false,
            budget: false,
        }
    }

    #[inline]
    fn stopped(&self) -> bool {
        self.halted || self.budget
    }

    fn intern(&mut self, row: Vec<Bind>) -> u32 {
        if let Some(&id) = self.env_map.get(&row) {
            return id;
        }
        if self.envs.len() >= self.limit {
            self.budget = true;
            return 0;
        }
        let id = self.envs.len() as u32;
        self.envs.push(row.clone());
        self.env_map.insert(row, id);
        id
    }

    fn project(&mut self, d: usize, env_id: Option<u32>) -> Option<u32> {
        let id = env_id?;
        if id == 0 {
            return Some(0);
        }
        if d == 0 {
            return None;
        }
        if let Some(&cached) = self.proj_cache.get(&(id, d)) {
            return cached;
        }
        let src = self.envs[id as usize].clone();
        let mut projected = Vec::with_capacity(src.len());
        for b in src {
            match b {
                None => projected.push(None),
                Some((x, a)) => {
                    let pa = self.project(d - 1, a);
                    if self.stopped() {
                        return None;
                    }
                    projected.push(Some((x, pa)));
                }
            }
        }
        let pid = self.intern(projected);
        if self.stopped() {
            return None;
        }
        self.proj_cache.insert((id, d), Some(pid));
        Some(pid)
    }

    fn reach(&mut self, key: StateKey) {
        if self.stopped() {
            return;
        }
        self.work += 1;
        if self.work > self.work_limit {
            self.budget = true;
            return;
        }
        if self.states.contains(&key) {
            return;
        }
        if self.states.len() >= self.limit {
            self.budget = true;
            return;
        }
        self.states.insert(key);
        self.queue.push_back(key);
    }

    fn resume(&mut self, val: RetVal, frame: Frame, parent: Stack1) {
        if self.stopped() {
            return;
        }
        let (x, a, q) = frame;
        match val {
            None => self.reach((x, a, true, parent)),
            Some((body, e)) => {
                if self.forward {
                    if let Some(&Instr::Var(i)) = self.code.get(x as usize) {
                        let forwarded = self
                            .envs
                            .get(a as usize)
                            .and_then(|r| r.get(i as usize).copied())
                            .flatten();
                        let mut new_row = Vec::with_capacity(self.envs[e as usize].len() + 1);
                        new_row.push(forwarded);
                        new_row.extend_from_slice(&self.envs[e as usize]);
                        let e_next = self.intern(new_row);
                        self.reach((body, e_next, q, parent));
                        return;
                    }
                }
                let pa = self.project(self.depth - 1, Some(a));
                if self.stopped() {
                    return;
                }
                let binding: Bind = Some((x, pa));
                if self.lifts.insert((binding, a)) {
                    self.lifts_by_bind.entry(binding).or_default().push(a);
                    if let Some(readers) = self.reads_by_bind.get(&binding).cloned() {
                        for (mode, tail) in readers {
                            self.reach((x, a, mode, tail));
                            if self.stopped() {
                                return;
                            }
                        }
                    }
                }
                let mut new_row = Vec::with_capacity(self.envs[e as usize].len() + 1);
                new_row.push(binding);
                new_row.extend_from_slice(&self.envs[e as usize]);
                let e_next = self.intern(new_row);
                self.reach((body, e_next, q, parent));
            }
        }
    }

    fn finish(&mut self, val: RetVal, s: Stack1) {
        if self.stopped() {
            return;
        }
        let Some(frame) = s else {
            self.halted = true;
            return;
        };
        if self.returns.insert((s, val)) {
            self.rets_by_stack.entry(s).or_default().push(val);
            if let Some(parents) = self.pops_by_stack.get(&s).cloned() {
                for parent in parents {
                    self.resume(val, frame, parent);
                    if self.stopped() {
                        return;
                    }
                }
            }
        }
    }

    fn run(mut self, root: u32, full: bool) -> RunOutcome {
        self.reach((root, 0, full, None));
        while let Some((x, e, q, s)) = self.queue.pop_front() {
            if self.stopped() {
                break;
            }
            match self.code[x as usize] {
                Instr::Var(i) => {
                    let b = self
                        .envs
                        .get(e as usize)
                        .and_then(|r| r.get(i as usize).copied())
                        .flatten();
                    match b {
                        None => self.finish(None, s),
                        Some((bx, pa)) => {
                            let bind: Bind = Some((bx, pa));
                            if self.reads.insert((bind, q, s)) {
                                self.reads_by_bind.entry(bind).or_default().push((q, s));
                                if let Some(actuals) = self.lifts_by_bind.get(&bind).cloned() {
                                    for actual in actuals {
                                        self.reach((bx, actual, q, s));
                                        if self.stopped() {
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Instr::Lam(bx) => {
                    if q {
                        let mut new_row = Vec::with_capacity(self.envs[e as usize].len() + 1);
                        new_row.push(None);
                        new_row.extend_from_slice(&self.envs[e as usize]);
                        let e_next = self.intern(new_row);
                        self.reach((bx, e_next, true, s));
                    } else {
                        self.finish(Some((bx, e)), s);
                    }
                }
                Instr::App(fx, ax) => {
                    let frame = (ax, e, q);
                    let s_new: Stack1 = Some(frame);
                    if self.pops.insert((s_new, s)) {
                        self.pops_by_stack.entry(s_new).or_default().push(s);
                        if let Some(vals) = self.rets_by_stack.get(&s_new).cloned() {
                            for v in vals {
                                self.resume(v, frame, s);
                                if self.stopped() {
                                    break;
                                }
                            }
                        }
                    }
                    self.reach((fx, e, false, s_new));
                }
            }
        }
        if self.halted {
            RunOutcome::Halted
        } else if self.budget {
            RunOutcome::Budget
        } else {
            let needed = self
                .states
                .len()
                .max(self.envs.len())
                .max(self.work / WORK_MULT + 1)
                .saturating_add(64)
                .min(MAX_LIMIT);
            RunOutcome::Proved {
                needed_limit: needed,
            }
        }
    }
}

const FAST_TIERS: &[(bool, bool, usize, usize)] = &[
    (true, true, 3, 4_000),
    (false, true, 3, 4_000),
    (true, true, 4, 8_000),
];

const DEEP_TIERS: &[(bool, bool, usize, usize)] = &[
    (true, true, 6, 8_000),
    (false, true, 4, 8_000),
    (false, true, 6, 8_000),
    (true, false, 3, 8_000),
    (true, true, 3, 100_000),
    (true, true, 4, 100_000),
    (true, true, 6, 100_000),
    (true, false, 3, 100_000),
    (false, true, 4, 100_000),
];

const EXT_ROOT_TIERS: &[(bool, bool, usize, usize)] = &[
    (true, true, 7, MAX_LIMIT),
    (true, true, 8, MAX_LIMIT),
    (true, true, 4, MAX_LIMIT),
    (true, true, 6, MAX_LIMIT),
    (true, false, 4, MAX_LIMIT),
    (true, false, 6, MAX_LIMIT),
    (true, false, 8, MAX_LIMIT),
    (false, true, 7, MAX_LIMIT),
    (false, true, 8, MAX_LIMIT),
    // Intermediate precision can exclude spurious returns and still fit the cap.
    (true, true, 5, MAX_LIMIT),
];

const EXT_PRE_TIERS: &[(bool, bool, usize, usize)] = &[
    (true, true, 3, 50_000),
    (true, true, 4, 150_000),
    (true, true, 6, MAX_LIMIT),
    (true, true, 7, MAX_LIMIT),
    (true, true, 8, MAX_LIMIT),
    (false, true, 4, 120_000),
    // A reduct can benefit from keeping variable suspensions distinct.
    (true, false, 3, 50_000),
];

fn try_ctl_tiers(
    t: &SchemeTerm,
    tiers: &[(bool, bool, usize, usize)],
    halted_cfg: &mut Vec<(bool, bool, usize)>,
) -> Option<CtlCert> {
    let mut code = Vec::new();
    let root = compile_term(t, &mut code);
    for &(full, forward, depth, limit) in tiers {
        let cfg = (full, forward, depth);
        if halted_cfg.contains(&cfg) {
            continue;
        }
        match Machine::new(&code, depth, forward, limit).run(root, full) {
            RunOutcome::Proved { needed_limit } => {
                return Some(CtlCert {
                    pre: Vec::new(),
                    req: String::new(),
                    full,
                    stack: 1,
                    depth,
                    forward,
                    limit: needed_limit,
                });
            }
            RunOutcome::Halted => halted_cfg.push(cfg),
            RunOutcome::Budget => {}
        }
    }
    None
}

fn try_ctl_term(t: &SchemeTerm, deep: bool) -> Option<CtlCert> {
    let mut halted_cfg = Vec::new();
    if let Some(cert) = try_ctl_tiers(t, FAST_TIERS, &mut halted_cfg) {
        return Some(cert);
    }
    if deep {
        return try_ctl_tiers(t, DEEP_TIERS, &mut halted_cfg);
    }
    None
}

fn bfs_pre_reducts(
    tree: &[Node],
    max_depth: usize,
    max_states: usize,
    max_nodes: usize,
) -> Vec<(Vec<String>, Vec<Node>)> {
    let mut vis = HashSet::new();
    vis.insert(tree.to_vec());
    let mut out = Vec::new();
    let mut q = VecDeque::from([(tree.to_vec(), Vec::<String>::new())]);
    let mut nxt = Vec::new();
    while let Some((cur, steps)) = q.pop_front() {
        if steps.len() >= max_depth || vis.len() >= max_states {
            continue;
        }
        for (_, idx) in edges::positions(&cur) {
            let Some(path) = unitary_path(&cur, idx) else {
                continue;
            };
            if edges::contract(&cur, 0, idx, &mut nxt).is_none() || nxt.len() > max_nodes {
                continue;
            }
            let cand = nxt.clone();
            if !vis.insert(cand.clone()) {
                continue;
            }
            let mut ns = steps.clone();
            ns.push(path);
            out.push((ns.clone(), cand.clone()));
            if ns.len() < max_depth && vis.len() < max_states {
                q.push_back((cand, ns));
            }
        }
    }
    out
}

/// Attempt to prove a closed preorder `Node` term diverges via the CPS Krivine-Full CTL engine.
///
/// With `deep = false`, runs the fast schedule (`d <= 4, limit <= 8_000`, `< 1.5 ms` typical).
/// With `deep = true`, extends through `d <= 6, limit <= 100_000` (`< 25 ms` typical).
pub fn find_ctl_nodes(tree: &[Node], deep: bool) -> Option<CtlCert> {
    let term = nodes_to_term(tree)?;
    try_ctl_term(&term, deep)
}

/// Extended `Stack1` deep CTL prover (`d = 7, 8`, `limit = 200_000`, `fwd = false` at `d = 4, 6, 8`,
/// plus `1..=2`-step BFS `pre` reducts), emitting `BCTL` / `K` certs verified directly by
/// `lean/Theory/Ctl.lean` with zero new Lean code.
pub fn find_ctl_extended_nodes(tree: &[Node]) -> Option<CtlCert> {
    let term = nodes_to_term(tree)?;
    let mut halted_cfg = Vec::new();
    if let Some(cert) = try_ctl_tiers(&term, FAST_TIERS, &mut halted_cfg) {
        return Some(cert);
    }
    if let Some(cert) = try_ctl_tiers(&term, DEEP_TIERS, &mut halted_cfg) {
        return Some(cert);
    }
    if let Some(cert) = try_ctl_tiers(&term, EXT_ROOT_TIERS, &mut halted_cfg) {
        return Some(cert);
    }
    for (pre_steps, cand) in bfs_pre_reducts(tree, 2, 24, 160) {
        let Some(cand_term) = nodes_to_term(&cand) else {
            continue;
        };
        let mut pre_halted = Vec::new();
        if let Some(mut cert) = try_ctl_tiers(&cand_term, EXT_PRE_TIERS, &mut pre_halted) {
            cert.pre = pre_steps;
            return Some(cert);
        }
    }
    None
}

/// Decode a Limb LID and attempt to prove divergence via the CPS Krivine-Full CTL engine.
pub fn find_ctl(lid_rank: u64, deep: bool) -> Option<CtlCert> {
    let term = decode_term(lid_rank)?;
    try_ctl_term(&term, deep)
}

/// Decode a Limb LID and run the extended `Stack1` deep CTL prover (`d <= 8`, `limit <= 200k`,
/// `fwd = false`, and `1..=2`-step `pre` reducts).
pub fn find_ctl_extended(lid_rank: u64) -> Option<CtlCert> {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree)?;
    find_ctl_extended_nodes(&tree)
}
