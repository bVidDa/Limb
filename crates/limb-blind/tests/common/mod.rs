//! Shared canonical `pid_compile` mirror helpers for integration tests.

use blind_bigint::Nat as BlindNat;
use blind_codec::{decode as blind_decode, Limits as BlindLimits, Node as BlindNode, Row};
use limb_blind::Node;
use limb_codec::prelude::{encode_church, is_valid_closed};
use num_bigint::BigUint;

#[derive(Clone)]
enum LTerm {
    Var(u64),
    Lam(Box<LTerm>),
    App(Box<LTerm>, Box<LTerm>),
}

const HELPER_BASE: u64 = u64::MAX - 16;

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(usize)]
enum Helper {
    Succ = 0,
    Add = 1,
    IsPos = 2,
    And = 3,
    Pred = 4,
    Sub = 5,
}

const HELPER_ORDER: [Helper; 6] = [
    Helper::Succ,
    Helper::Add,
    Helper::IsPos,
    Helper::And,
    Helper::Pred,
    Helper::Sub,
];

fn var(v: u64) -> LTerm {
    LTerm::Var(v)
}
fn lam(b: LTerm) -> LTerm {
    LTerm::Lam(Box::new(b))
}
fn app(f: LTerm, a: LTerm) -> LTerm {
    LTerm::App(Box::new(f), Box::new(a))
}
fn app2(f: LTerm, a: LTerm, b: LTerm) -> LTerm {
    app(app(f, a), b)
}
fn zero_t(d: u64) -> LTerm {
    lam(lam(var(d + 1)))
}
fn lams(n: usize, mut b: LTerm) -> LTerm {
    for _ in 0..n {
        b = lam(b);
    }
    b
}
fn apps(mut f: LTerm, args: impl IntoIterator<Item = LTerm>) -> LTerm {
    for a in args {
        f = app(f, a);
    }
    f
}

fn build_helper(h: Helper, d: u64, lvls: &[Option<u64>; 6]) -> LTerm {
    match h {
        Helper::Succ => lams(3, app(var(d + 1), app2(var(d), var(d + 1), var(d + 2)))),
        Helper::Add => lams(
            4,
            app(
                app(var(d), var(d + 2)),
                app2(var(d + 1), var(d + 2), var(d + 3)),
            ),
        ),
        Helper::IsPos => lam(app2(var(d), lams(3, var(d + 2)), lams(2, var(d + 2)))),
        Helper::And => lams(2, app2(var(d), var(d + 1), lams(2, var(d + 3)))),
        Helper::Pred => lams(
            3,
            apps(
                var(d),
                [
                    lams(2, app(var(d + 4), app(var(d + 3), var(d + 1)))),
                    lam(var(d + 2)),
                    lam(var(d + 3)),
                ],
            ),
        ),
        Helper::Sub => lams(
            2,
            app2(
                var(d + 1),
                var(lvls[Helper::Pred as usize].unwrap()),
                var(d),
            ),
        ),
    }
}

fn emit_lterm(root: &LTerm) -> Vec<Node> {
    enum Task<'a> {
        Term(&'a LTerm, u64),
        PatchRight(usize),
    }
    let mut out: Vec<Node> = Vec::new();
    let mut stack = vec![Task::Term(root, 0)];
    while let Some(task) = stack.pop() {
        match task {
            Task::PatchRight(i) => out[i].right = out.len(),
            Task::Term(mut cur, mut d) => {
                let mut k = 0u64;
                while let LTerm::Lam(b) = cur {
                    (k, d, cur) = (k + 1, d + 1, b);
                }
                match cur {
                    LTerm::Var(lvl) => out.push(Node::var(k, *lvl)),
                    LTerm::App(l, r) => {
                        let i = out.len();
                        out.push(Node::app(k, 0));
                        stack.extend([Task::Term(r, d), Task::PatchRight(i), Task::Term(l, d)]);
                    }
                    LTerm::Lam(_) => unreachable!(),
                }
            }
        }
    }
    out
}

fn resolve_and_shift(root: &mut LTerm, shift: u64, lvls: &[Option<u64>; 6]) {
    let mut stack = vec![root];
    while let Some(node) = stack.pop() {
        match node {
            LTerm::Var(v) if *v >= HELPER_BASE => *v = lvls[(*v - HELPER_BASE) as usize].unwrap(),
            LTerm::Var(v) => *v += shift,
            LTerm::Lam(b) => stack.push(b),
            LTerm::App(f, a) => {
                stack.push(a);
                stack.push(f);
            }
        }
    }
}

#[derive(Clone)]
enum RegVal {
    Zero,
    Var(u64),
    Sum(Vec<u64>),
}
enum Frame {
    Let(LTerm),
    CallCont { call_expr: LTerm, arity: usize },
}
struct Compiler {
    width: usize,
    used: [bool; 6],
}

impl Compiler {
    fn use_h(&mut self, h: Helper) -> LTerm {
        self.used[h as usize] = true;
        if h == Helper::Sub {
            self.used[Helper::Pred as usize] = true;
        }
        var(HELPER_BASE + h as u64)
    }
    fn mat(rv: &RegVal, d: u64) -> LTerm {
        match rv {
            RegVal::Zero => zero_t(d),
            RegVal::Var(v) => var(*v),
            RegVal::Sum(ts) => {
                let mut acc = var(d + 1);
                for &v in ts.iter().rev() {
                    acc = app(app(var(v), var(d)), acc);
                }
                lam(lam(acc))
            }
        }
    }
    fn let_v(val: LTerm, d: &mut u64, fr: &mut Vec<Frame>) -> u64 {
        let lvl = *d;
        *d += 1;
        fr.push(Frame::Let(val));
        lvl
    }
    fn as_var(rv: &RegVal, d: &mut u64, fr: &mut Vec<Frame>) -> u64 {
        match rv {
            RegVal::Var(v) => *v,
            _ => Self::let_v(Self::mat(rv, *d), d, fr),
        }
    }
    fn add_into(dst: &mut RegVal, src: RegVal) {
        match (dst, src) {
            (_, RegVal::Zero) => {}
            (d @ RegVal::Zero, s) => *d = s,
            (d @ RegVal::Var(_), RegVal::Var(b)) => {
                if let RegVal::Var(a) = *d {
                    *d = RegVal::Sum(vec![a, b]);
                }
            }
            (d @ RegVal::Var(_), RegVal::Sum(mut bs)) => {
                if let RegVal::Var(a) = *d {
                    bs.insert(0, a);
                    *d = RegVal::Sum(bs);
                }
            }
            (RegVal::Sum(as_), RegVal::Var(b)) => as_.push(b),
            (RegVal::Sum(as_), RegVal::Sum(bs)) => as_.extend(bs),
        }
    }
    fn compile_seq(
        &mut self,
        nodes: &[BlindNode],
        env: &mut [RegVal],
        mut d: u64,
        finish: impl FnOnce(&mut Self, &[RegVal], u64) -> LTerm,
    ) -> LTerm {
        let mut fr = Vec::new();
        for node in nodes {
            match node {
                BlindNode::Ordinary(r) => self.compile_ord(r, env, &mut d, &mut fr),
                BlindNode::Call { header, body } => {
                    self.compile_call(header, body, env, &mut d, &mut fr);
                }
            }
        }
        let mut body = finish(self, env, d);
        while let Some(frame) = fr.pop() {
            body = match frame {
                Frame::Let(v) => app(lam(body), v),
                Frame::CallCont { call_expr, arity } => app(call_expr, lams(arity, body)),
            };
        }
        body
    }
    fn guarded_add(
        &mut self,
        c: u64,
        cur: &RegVal,
        dv: u64,
        d: &mut u64,
        fr: &mut Vec<Frame>,
    ) -> u64 {
        if matches!(cur, RegVal::Zero) {
            return Self::let_v(app2(var(c), var(dv), zero_t(*d)), d, fr);
        }
        let (vt, add_h) = (Self::as_var(cur, d, fr), self.use_h(Helper::Add));
        Self::let_v(app2(var(c), app2(add_h, var(vt), var(dv)), var(vt)), d, fr)
    }
    fn compile_ord(&mut self, row: &Row, env: &mut [RegVal], d: &mut u64, fr: &mut Vec<Frame>) {
        if row
            .guards
            .iter()
            .chain(&row.sources)
            .any(|&r| matches!(env[r as usize], RegVal::Zero))
        {
            return;
        }
        if row.guards.is_empty() && row.sources.len() == 1 {
            let old = std::mem::replace(&mut env[row.sources[0] as usize], RegVal::Zero);
            match row.targets.as_slice() {
                [] => {}
                [t] => Self::add_into(&mut env[*t as usize], old),
                [t0, t1] => {
                    let v = Self::as_var(&old, d, fr);
                    Self::add_into(&mut env[*t0 as usize], RegVal::Var(v));
                    Self::add_into(&mut env[*t1 as usize], RegVal::Var(v));
                }
                _ => unreachable!(),
            }
            return;
        }
        let c_opt = if row.guards.is_empty() {
            None
        } else {
            let ip = self.use_h(Helper::IsPos);
            let g0 = app(ip.clone(), Self::mat(&env[row.guards[0] as usize], *d));
            let ce = if row.guards.len() == 1 {
                g0
            } else {
                let ah = self.use_h(Helper::And);
                app2(ah, g0, app(ip, Self::mat(&env[row.guards[1] as usize], *d)))
            };
            Some(Self::let_v(ce, d, fr))
        };
        if row.sources.len() == 1 {
            let (c, s) = (c_opt.unwrap(), row.sources[0] as usize);
            let vs = Self::as_var(&env[s], d, fr);
            let sn = Self::let_v(app2(var(c), zero_t(*d), var(vs)), d, fr);
            for &t in &row.targets {
                env[t as usize] = RegVal::Var(self.guarded_add(c, &env[t as usize], vs, d, fr));
            }
            env[s] = RegVal::Var(sn);
        } else {
            let (s0, s1) = (row.sources[0] as usize, row.sources[1] as usize);
            let (v0, v1) = (Self::as_var(&env[s0], d, fr), Self::as_var(&env[s1], d, fr));
            let sh = self.use_h(Helper::Sub);
            let a_p = Self::let_v(app2(sh.clone(), var(v0), var(v1)), d, fr);
            let b_p = Self::let_v(app2(sh.clone(), var(v1), var(v0)), d, fr);
            if !row.targets.is_empty() {
                let m = Self::let_v(app2(sh, var(v0), var(a_p)), d, fr);
                for &t in &row.targets {
                    let ti = t as usize;
                    if let Some(c) = c_opt {
                        env[ti] = RegVal::Var(self.guarded_add(c, &env[ti], m, d, fr));
                    } else {
                        Self::add_into(&mut env[ti], RegVal::Var(m));
                    }
                }
            }
            for (s, act, old) in [(s0, a_p, v0), (s1, b_p, v1)] {
                env[s] = RegVal::Var(match c_opt {
                    Some(c) => Self::let_v(app2(var(c), var(act), var(old)), d, fr),
                    None => act,
                });
            }
        }
    }
    fn compile_call(
        &mut self,
        hdr: &Row,
        body: &[BlindNode],
        env: &mut [RegVal],
        depth: &mut u64,
        fr: &mut Vec<Frame>,
    ) {
        let t = hdr.sources[0] as usize;
        let g_opt = hdr.guards.first().map(|&x| x as usize);
        let c_opt = hdr.targets.first().map(|&x| x as usize);
        if matches!(env[t], RegVal::Zero) || g_opt.is_some_and(|g| matches!(env[g], RegVal::Zero)) {
            return;
        }
        let mut active = Vec::new();
        collect_vars(body, &mut active);
        if let Some(g) = g_opt {
            active.push(g);
        }
        active.sort_unstable();
        active.dedup();
        let k_len = active.len();
        let arity = k_len
            + if g_opt.is_some() {
                1 + usize::from(c_opt.is_some())
            } else {
                0
            };
        let (t_var, d) = (Self::as_var(&env[t], depth, fr), *depth);
        let base = d + 1;
        let mut body_env = vec![RegVal::Zero; self.width];
        for (i, &b) in active.iter().enumerate() {
            body_env[b] = RegVal::Var(base + i as u64);
        }
        let (pred_h, succ_h, ip_h) = if g_opt.is_some() {
            (
                Some(self.use_h(Helper::Pred)),
                c_opt.map(|_| self.use_h(Helper::Succ)),
                Some(self.use_h(Helper::IsPos)),
            )
        } else {
            (None, None, None)
        };
        let (rem_lvl, cnt_lvl) = (base + k_len as u64, base + k_len as u64 + 1);
        let cbody = self.compile_seq(body, &mut body_env, base + arity as u64, |_, fin, fd| {
            let mut args: Vec<LTerm> = active.iter().map(|&b| Self::mat(&fin[b], fd + 1)).collect();
            if let Some(ph) = &pred_h {
                args.push(app(ph.clone(), var(rem_lvl)));
            }
            if let Some(sh) = &succ_h {
                args.push(app(sh.clone(), var(cnt_lvl)));
            }
            lam(apps(var(fd), args))
        });
        let step_body = match (g_opt, ip_h) {
            (Some(g), Some(ip)) => app2(
                app(
                    ip,
                    var(base + active.iter().position(|&b| b == g).unwrap() as u64),
                ),
                cbody,
                var(d),
            ),
            _ => cbody,
        };
        let mut init: Vec<LTerm> = active.iter().map(|&b| Self::mat(&env[b], base)).collect();
        if g_opt.is_some() {
            init.push(var(t_var));
            if let Some(c) = c_opt {
                init.push(Self::mat(&env[c], base));
            }
        }
        let step = lam(app(var(d), lams(arity, step_body)));
        fr.push(Frame::CallCont {
            call_expr: app2(var(t_var), step, lam(apps(var(d), init))),
            arity,
        });
        *depth = d + arity as u64;
        for (i, &b) in active.iter().enumerate() {
            env[b] = RegVal::Var(d + i as u64);
        }
        if g_opt.is_some() {
            env[t] = RegVal::Var(d + k_len as u64);
            if let Some(c) = c_opt {
                env[c] = RegVal::Var(d + k_len as u64 + 1);
            }
        } else {
            env[t] = RegVal::Zero;
            if let Some(c) = c_opt {
                Self::add_into(&mut env[c], RegVal::Var(t_var));
            }
        }
    }
}

fn collect_vars(nodes: &[BlindNode], out: &mut Vec<usize>) {
    for node in nodes {
        let r = match node {
            BlindNode::Ordinary(r) => r,
            BlindNode::Call { header, .. } => header,
        };
        out.extend(
            r.sources
                .iter()
                .chain(&r.guards)
                .chain(&r.targets)
                .map(|&v| v as usize),
        );
        if let BlindNode::Call { body, .. } = node {
            collect_vars(body, out);
        }
    }
}

pub fn compile_blind_nodes(nodes: &[BlindNode]) -> (Vec<Node>, usize) {
    let mut vars = Vec::new();
    collect_vars(nodes, &mut vars);
    let width = vars.into_iter().max().unwrap() + 1;
    let (mut comp, k_lvl) = (
        Compiler {
            width,
            used: [false; 6],
        },
        width as u64,
    );
    let mut env: Vec<RegVal> = (0..width).map(|i| RegVal::Var(i as u64)).collect();
    let inner = comp.compile_seq(nodes, &mut env, k_lvl + 1, |_, fin, fd| {
        apps(var(k_lvl), fin.iter().map(|rv| Compiler::mat(rv, fd)))
    });
    let mut term = lams(width + 1, inner);
    let used: Vec<Helper> = HELPER_ORDER
        .into_iter()
        .filter(|&h| comp.used[h as usize])
        .collect();
    if !used.is_empty() {
        let mut lvls = [None; 6];
        for (i, &h) in used.iter().enumerate() {
            lvls[h as usize] = Some(i as u64);
        }
        resolve_and_shift(&mut term, used.len() as u64, &lvls);
        for (i, &h) in used.iter().enumerate().rev() {
            term = app(lam(term), build_helper(h, i as u64, &lvls));
        }
    }
    let out = emit_lterm(&term);
    assert!(is_valid_closed(&out));
    (out, width)
}

pub fn compile_pid(pid: u64) -> (Vec<Node>, usize) {
    let bnodes = blind_decode(&BlindNat::from_u64(pid), &BlindLimits::default(), None).unwrap();
    compile_blind_nodes(&bnodes)
}

pub fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BlindNode {
    BlindNode::Ordinary(Row::new(s, g, t))
}

pub fn call_n(t: u32, g: &[u32], c: &[u32], body: Vec<BlindNode>) -> BlindNode {
    BlindNode::Call {
        header: Row::new(&[t][..], g, c),
        body,
    }
}

pub fn church(n: u64) -> Vec<Node> {
    encode_church(&BigUint::from(n)).unwrap()
}

pub fn proj(w: usize, j: usize) -> Vec<Node> {
    vec![Node::var(w as u64, j as u64)]
}

pub fn app_closed(f: &[Node], a: &[Node]) -> Vec<Node> {
    let off = 1 + f.len();
    let mut out = Vec::with_capacity(off + a.len());
    out.push(Node::app(0, off));
    for &n in f {
        out.push(if n.is_app() {
            Node::app(n.k, n.right + 1)
        } else {
            n
        });
    }
    for &n in a {
        out.push(if n.is_app() {
            Node::app(n.k, n.right + off)
        } else {
            n
        });
    }
    out
}

pub fn shift_closed(sub: &[Node], lvl_shift: u64, base_idx: usize, out: &mut Vec<Node>) {
    for &n in sub {
        if n.is_app() {
            out.push(Node::app(n.k, n.right + base_idx));
        } else {
            out.push(Node::var(n.k, n.v + lvl_shift));
        }
    }
}

pub fn build_single_tick(pid_term: &[Node], inputs: &[u64], cont: Option<&[Node]>) -> Vec<Node> {
    let mut cur = pid_term.to_vec();
    for &v in inputs {
        cur = app_closed(&cur, &church(v));
    }
    if let Some(k) = cont {
        cur = app_closed(&cur, k);
    }
    cur
}

pub fn build_multi_tick(
    pid_term: &[Node],
    inputs: &[u64],
    ticks: u64,
    cont: Option<&[Node]>,
) -> Vec<Node> {
    let mut step = vec![Node::app(1, 2), Node::var(0, 0)];
    shift_closed(pid_term, 1, 2, &mut step);
    let w = inputs.len();
    let mut init = Vec::new();
    for i in 0..w {
        init.push(Node::app(u64::from(i == 0), 0));
    }
    init.push(Node::var(0, 0));
    for (j, &v) in inputs.iter().enumerate() {
        let off = init.len();
        init[w - 1 - j].right = off;
        shift_closed(&church(v), 1, off, &mut init);
    }
    let mut cur = app_closed(&app_closed(&church(ticks), &step), &init);
    if let Some(k) = cont {
        cur = app_closed(&cur, k);
    }
    assert!(is_valid_closed(&cur));
    cur
}

pub fn wrap_bridged_terms(pids: &[Vec<Node>], mut body_at_p: Vec<Node>) -> Vec<Node> {
    let p = pids.len();
    let mut out = vec![Node::app(0, 0); p];
    body_at_p[0].k += p as u64;
    for mut n in body_at_p {
        if n.is_app() {
            n.right += p;
        }
        out.push(n);
    }
    for (i, pid_nodes) in pids.iter().enumerate() {
        let off = out.len();
        out[p - 1 - i].right = off;
        shift_closed(pid_nodes, 0, off, &mut out);
    }
    assert!(is_valid_closed(&out));
    out
}
