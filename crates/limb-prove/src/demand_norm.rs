//! Pure-beta closure-interned eager demand normalization prover emitting compact `BDem`
//! certificates (`BDem <bits> <fuel>`, ~60 bytes) verified 1:1 by `lean/Theory/DemandNorm.lean`.
//!
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floating-point arithmetic, zero extra deps.

use limb_codec::{lid, Node, APP};
use smallvec::SmallVec;
use std::collections::HashMap;

/// Default fast-tier `buildLoop` fuel budget (`500k` tasks).
pub const FAST_FUEL: usize = 500_000;
/// Default deep-tier `buildLoop` fuel budget (`2M` tasks).
pub const DEEP_FUEL: usize = 2_000_000;

/// Normalization certificate checkable 1:1 by `Limb.Theory.DemandNorm.verifyBlcDemand`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DemandNormCert {
    pub fuel: usize,
}

impl DemandNormCert {
    /// Format as `BDem <bits> <fuel>`.
    pub fn format_blc(&self, blc: &str) -> String {
        format!("BDem {blc} {}", self.fuel)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Expr {
    Var(u32),
    Lam(u32),
    App(u32, u32),
}

#[derive(Default)]
struct Arena {
    exprs: Vec<Expr>,
    ids: HashMap<Expr, u32>,
}

impl Arena {
    fn intern(&mut self, e: Expr) -> u32 {
        if let Some(&id) = self.ids.get(&e) {
            return id;
        }
        let id = self.exprs.len() as u32;
        self.exprs.push(e);
        self.ids.insert(e, id);
        id
    }

    fn compile(&mut self, tree: &[Node], idx: usize, depth: u64) -> Option<u32> {
        let node = *tree.get(idx)?;
        let d2 = depth.checked_add(node.k)?;
        let mut cur = if node.v == APP {
            let (fi, ai) = (
                self.compile(tree, idx + 1, d2)?,
                self.compile(tree, node.right, d2)?,
            );
            self.intern(Expr::App(fi, ai))
        } else {
            let db = u32::try_from(d2.checked_sub(node.v)?.checked_sub(1)?).ok()?;
            self.intern(Expr::Var(db))
        };
        for _ in 0..node.k {
            cur = self.intern(Expr::Lam(cur));
        }
        Some(cur)
    }

    fn has_free(&self, target: u32, e: u32) -> bool {
        match self.exprs[e as usize] {
            Expr::Var(i) => i == target,
            Expr::Lam(b) => self.has_free(target + 1, b),
            Expr::App(f, a) => self.has_free(target, f) || self.has_free(target, a),
        }
    }

    fn drop_var(&mut self, k: u32, e: u32) -> u32 {
        match self.exprs[e as usize] {
            Expr::Var(i) => self.intern(Expr::Var(if i < k { i } else { i.saturating_sub(1) })),
            Expr::Lam(b) => {
                let b2 = self.drop_var(k + 1, b);
                self.intern(Expr::Lam(b2))
            }
            Expr::App(f, a) => {
                let (f2, a2) = (self.drop_var(k, f), self.drop_var(k, a));
                self.intern(Expr::App(f2, a2))
            }
        }
    }

    fn head_app_args(&self, mut e: u32) -> Option<SmallVec<[u32; 4]>> {
        let mut rev = SmallVec::<[u32; 4]>::new();
        loop {
            match self.exprs[e as usize] {
                Expr::Var(0) => {
                    rev.reverse();
                    return Some(rev);
                }
                Expr::App(f, a) if !self.has_free(0, a) => {
                    rev.push(a);
                    e = f;
                }
                _ => return None,
            }
        }
    }
}

#[derive(Clone, Hash, PartialEq, Eq)]
enum DCode {
    Atom,
    Id,
    Const(u32),
    AppH(SmallVec<[u32; 4]>),
    Lam(u32, SmallVec<[u32; 8]>),
    App(u32, u32),
}

struct DNode {
    code: DCode,
    head: Option<u32>,
    canon: u32,
    done: bool,
    working: u8,
}

enum Task {
    Head(u32),
    Beta(u32),
    BetaPost(u32, u32, u32),
    Copy(u32, u32),
    Nf(u32),
    Enter(u32),
    CConst(u32, u32),
    CAppH(u32, SmallVec<[u32; 4]>),
    Done(u32),
}

struct Builder {
    arena: Arena,
    var0: u32,
    nodes: Vec<DNode>,
    ids: HashMap<DCode, u32>,
}

impl Builder {
    fn new(mut arena: Arena) -> Self {
        let var0 = arena.intern(Expr::Var(0));
        let mut b = Self {
            arena,
            var0,
            nodes: Vec::new(),
            ids: HashMap::new(),
        };
        b.intern(DCode::Atom);
        b.intern(DCode::Id);
        b
    }

    fn intern(&mut self, code: DCode) -> u32 {
        if let Some(&id) = self.ids.get(&code) {
            return id;
        }
        let id = self.nodes.len() as u32;
        let head = (!matches!(code, DCode::App(_, _))).then_some(id);
        let done = matches!(
            code,
            DCode::Atom | DCode::Id | DCode::Const(_) | DCode::AppH(_)
        );
        self.ids.insert(code.clone(), id);
        self.nodes.push(DNode {
            code,
            head,
            canon: id,
            done,
            working: 0,
        });
        id
    }

    fn rep(&self, i: u32) -> u32 {
        let Some(j) = self.nodes[i as usize].head else {
            return i;
        };
        let n = &self.nodes[j as usize];
        if !n.done {
            j
        } else if matches!(n.code, DCode::Atom | DCode::App(_, _)) {
            0
        } else {
            n.canon
        }
    }

    fn make(&mut self, env: &[u32], t: u32) -> u32 {
        match self.arena.exprs[t as usize] {
            Expr::Var(k) => self.rep(env.get(k as usize).copied().unwrap_or(0)),
            Expr::Lam(b) if b == self.var0 => 1,
            Expr::Lam(b) => {
                let env_new = env
                    .iter()
                    .enumerate()
                    .map(|(k, &v)| {
                        if self.arena.has_free((k + 1) as u32, b) {
                            self.rep(v)
                        } else {
                            0
                        }
                    })
                    .collect();
                self.intern(DCode::Lam(b, env_new))
            }
            Expr::App(f, a) => {
                let (fi, ai) = (self.make(env, f), self.make(env, a));
                self.intern(DCode::App(fi, ai))
            }
        }
    }

    fn make_cons(&mut self, head: u32, env: &[u32], b: u32) -> u32 {
        let mut next = SmallVec::<[u32; 8]>::with_capacity(env.len() + 1);
        next.push(head);
        next.extend_from_slice(env);
        self.make(&next, b)
    }

    fn run(mut self, root_expr: u32, max_fuel: usize) -> Option<usize> {
        use Task::*;
        let root_id = self.make(&[], root_expr);
        let mut stack = vec![Nf(root_id)];
        let node_cap = max_fuel.max(4096);
        let mut steps = 0usize;
        while let Some(task) = stack.pop() {
            if steps >= max_fuel || self.nodes.len() > node_cap {
                return None;
            }
            steps += 1;
            match task {
                Head(x) => {
                    let n = &mut self.nodes[x as usize];
                    if n.head.is_some() {
                        continue;
                    }
                    if n.working & 1 != 0 {
                        return None;
                    }
                    n.working |= 1;
                    if let DCode::App(f, _) = n.code {
                        stack.extend([Beta(x), Head(f)]);
                    }
                }
                Beta(x) => {
                    let DCode::App(f, a) = self.nodes[x as usize].code else {
                        continue;
                    };
                    self.nodes[f as usize].head?;
                    let hc = self.rep(f);
                    match self.nodes[hc as usize].code.clone() {
                        DCode::Const(y) => {
                            self.nodes[x as usize].head = self.nodes[y as usize].head
                        }
                        DCode::Id => stack.extend([Copy(x, a), Head(a)]),
                        DCode::AppH(_) => stack.extend([BetaPost(x, hc, a), Nf(a)]),
                        DCode::Lam(b, env) if !self.arena.has_free(0, b) => {
                            let db = self.arena.drop_var(0, b);
                            let v = self.make(&env, db);
                            stack.extend([Copy(x, v), Head(v)]);
                        }
                        DCode::Lam(_, _) => stack.extend([BetaPost(x, hc, a), Nf(a)]),
                        DCode::Atom | DCode::App(_, _) => self.nodes[x as usize].head = Some(x),
                    }
                }
                BetaPost(x, hc, a) => {
                    let (ra, fc) = (self.rep(a), self.rep(hc));
                    let v = match self.nodes[fc as usize].code.clone() {
                        DCode::Const(y) => {
                            self.nodes[x as usize].head = self.nodes[y as usize].head;
                            continue;
                        }
                        DCode::Id => ra,
                        DCode::AppH(rs) => rs
                            .into_iter()
                            .fold(ra, |acc, r| self.intern(DCode::App(acc, r))),
                        DCode::Lam(b, env) => self.make_cons(ra, &env, b),
                        _ => return None,
                    };
                    stack.extend([Copy(x, v), Head(v)]);
                }
                Copy(x, v) => self.nodes[x as usize].head = self.nodes[v as usize].head,
                Nf(x) => {
                    let n = &mut self.nodes[x as usize];
                    if n.done {
                        continue;
                    }
                    if n.working & 2 != 0 {
                        return None;
                    }
                    n.working |= 2;
                    stack.extend([Done(x), Enter(x), Head(x)]);
                }
                Enter(x) => {
                    let h = self.nodes[x as usize].head?;
                    if h != x {
                        stack.push(Nf(h));
                        continue;
                    }
                    match self.nodes[h as usize].code.clone() {
                        DCode::Atom | DCode::Id | DCode::Const(_) | DCode::AppH(_) => {}
                        DCode::App(f, a) => stack.extend([Nf(a), Nf(f)]),
                        DCode::Lam(b, env) if !self.arena.has_free(0, b) => {
                            let db = self.arena.drop_var(0, b);
                            let body = self.make(&env, db);
                            stack.extend([CConst(x, body), Nf(body)]);
                        }
                        DCode::Lam(b, env) => {
                            if let Some(es) = self.arena.head_app_args(b) {
                                let e_ids: SmallVec<[u32; 4]> = es
                                    .into_iter()
                                    .map(|e| {
                                        let de = self.arena.drop_var(0, e);
                                        self.make(&env, de)
                                    })
                                    .collect();
                                stack.push(CAppH(x, e_ids.clone()));
                                stack.extend(e_ids.into_iter().rev().map(Nf));
                            } else {
                                let body = self.make_cons(0, &env, b);
                                stack.push(Nf(body));
                            }
                        }
                    }
                }
                CConst(x, body) => {
                    let rb = self.rep(body);
                    self.nodes[x as usize].canon = self.intern(DCode::Const(rb));
                }
                CAppH(x, e_ids) => {
                    let rs = e_ids.into_iter().map(|e| self.rep(e)).collect();
                    self.nodes[x as usize].canon = self.intern(DCode::AppH(rs));
                }
                Done(x) => self.nodes[x as usize].done = true,
            }
        }
        Some(steps)
    }
}

/// Prove normalization of a closed preorder `Node` term with explicit `buildLoop` fuel cap.
pub fn prove_demand_norm_nodes_with_fuel(tree: &[Node], max_fuel: usize) -> Option<DemandNormCert> {
    let mut arena = Arena::default();
    let root = arena.compile(tree, 0, 0)?;
    let used = Builder::new(arena).run(root, max_fuel)?;
    Some(DemandNormCert { fuel: used.max(1) })
}

/// Prove normalization of a closed `&[Node]` using `FAST_FUEL` (`500k`) or `DEEP_FUEL` (`2M`).
pub fn prove_demand_norm_nodes(tree: &[Node], deep: bool) -> Option<DemandNormCert> {
    prove_demand_norm_nodes_with_fuel(tree, if deep { DEEP_FUEL } else { FAST_FUEL })
}

/// Decode a Limb LID and prove normalization via `BDem`.
pub fn prove_demand_norm(lid_rank: u64, deep: bool) -> Option<DemandNormCert> {
    let mut tree = Vec::new();
    lid::decode(lid_rank, 0, &mut tree)?;
    prove_demand_norm_nodes(&tree, deep)
}
