//! Reproducible benchmark comparing pure-β `limb-eval` vs `limb-blind::BlindSession` on
//! `$fib(T=20..30)`, `$counter(T=500)`, `$mul(50, 50)`, and a `peid-to-lid` wrapped term.

use blind_codec::{Node as BlindNode, Row};
use limb_blind::{BlindSession, Limits, Node, Status};
use limb_codec::prelude::{decode_church, encode_church, is_valid_closed};
use limb_eval::Engine;
use num_bigint::BigUint;
use std::time::Instant;

// Minimal canonical compiler for benchmark terms (matches `pimp-codec::pid_compile`).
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
    let (mut out, mut stack) = (Vec::<Node>::new(), vec![Task::Term(root, 0)]);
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
                    self.compile_call(header, body, env, &mut d, &mut fr)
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
        let ip = self.use_h(Helper::IsPos);
        let c = Self::let_v(app(ip, Self::mat(&env[row.guards[0] as usize], *d)), d, fr);
        let s = row.sources[0] as usize;
        let vs = Self::as_var(&env[s], d, fr);
        let sn = Self::let_v(app2(var(c), zero_t(*d), var(vs)), d, fr);
        for &t in &row.targets {
            env[t as usize] = RegVal::Var(self.guarded_add(c, &env[t as usize], vs, d, fr));
        }
        env[s] = RegVal::Var(sn);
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
        let mut active = Vec::new();
        collect_vars(body, &mut active);
        active.sort_unstable();
        active.dedup();
        let arity = active.len();
        let (t_var, d) = (Self::as_var(&env[t], depth, fr), *depth);
        let base = d + 1;
        let mut body_env = vec![RegVal::Zero; self.width];
        for (i, &b) in active.iter().enumerate() {
            body_env[b] = RegVal::Var(base + i as u64);
        }
        let cbody = self.compile_seq(body, &mut body_env, base + arity as u64, |_, fin, fd| {
            lam(apps(
                var(fd),
                active.iter().map(|&b| Self::mat(&fin[b], fd + 1)),
            ))
        });
        let init: Vec<LTerm> = active.iter().map(|&b| Self::mat(&env[b], base)).collect();
        let step = lam(app(var(d), lams(arity, cbody)));
        fr.push(Frame::CallCont {
            call_expr: app2(var(t_var), step, lam(apps(var(d), init))),
            arity,
        });
        *depth = d + arity as u64;
        for (i, &b) in active.iter().enumerate() {
            env[b] = RegVal::Var(d + i as u64);
        }
        env[t] = RegVal::Zero;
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

fn compile_ast(nodes: &[BlindNode]) -> Vec<Node> {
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
    emit_lterm(&term)
}

fn ord(s: &[u32], g: &[u32], t: &[u32]) -> BlindNode {
    BlindNode::Ordinary(Row::new(s, g, t))
}
fn church(n: u64) -> Vec<Node> {
    encode_church(&BigUint::from(n)).unwrap()
}
fn proj(w: usize, j: usize) -> Vec<Node> {
    vec![Node::var(w as u64, j as u64)]
}
fn app_closed(f: &[Node], a: &[Node]) -> Vec<Node> {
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
fn shift_closed(sub: &[Node], lvl_shift: u64, base_idx: usize, out: &mut Vec<Node>) {
    for &n in sub {
        if n.is_app() {
            out.push(Node::app(n.k, n.right + base_idx));
        } else {
            out.push(Node::var(n.k, n.v + lvl_shift));
        }
    }
}
fn build_single(pid_t: &[Node], inputs: &[u64], k: &[Node]) -> Vec<Node> {
    let mut cur = pid_t.to_vec();
    for &v in inputs {
        cur = app_closed(&cur, &church(v));
    }
    app_closed(&cur, k)
}
fn build_multi(pid_t: &[Node], inputs: &[u64], ticks: u64, k: &[Node]) -> Vec<Node> {
    let mut step = vec![Node::app(1, 2), Node::var(0, 0)];
    shift_closed(pid_t, 1, 2, &mut step);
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
    app_closed(&app_closed(&app_closed(&church(ticks), &step), &init), k)
}

fn fmt_us(ns: u128) -> String {
    format!("{}.{:02} ms", ns / 1_000_000, (ns % 1_000_000) / 10_000)
}

fn run_case(
    label: &str,
    term: &[Node],
    limits: Limits,
    session: &mut BlindSession,
    raw: &mut Engine,
) {
    assert!(is_valid_closed(term), "{label}: invalid term");
    let t0 = Instant::now();
    let mut raw_out = Vec::new();
    let raw_res = raw
        .normalize_tree(term, limits, &mut raw_out)
        .expect("raw eval");
    let raw_ns = t0.elapsed().as_nanos().max(1);

    let t1 = Instant::now();
    let got = session.normalize_tree(term, limits).expect("blind eval");
    let blind_ns = t1.elapsed().as_nanos().max(1);

    assert!(
        got.accelerated && got.status == Status::Normal,
        "{label}: Blind must accelerate"
    );
    let val = decode_church(&got.nodes).expect("Church output");
    if raw_res.0 == Status::Normal {
        assert_eq!(got.nodes, raw_out, "{label}: pure-beta parity mismatch");
        let x100 = raw_ns.saturating_mul(100) / blind_ns;
        println!(
            "{label:<28} | val={val:<9} | limb-eval: {:>10} ({:>9} steps) | limb-blind: {:>10} | speedup: {}.{:02}x",
            fmt_us(raw_ns), raw_res.1, fmt_us(blind_ns), x100 / 100, x100 % 100
        );
    } else {
        let x100 = raw_ns.saturating_mul(100) / blind_ns;
        println!(
            "{label:<28} | val={val:<9} | limb-eval: {:>10} ({:?} @ {}) | limb-blind: {:>10} | speedup: >{}.{:02}x",
            fmt_us(raw_ns), raw_res.0, raw_res.1, fmt_us(blind_ns), x100 / 100, x100 % 100
        );
    }
}

fn main() {
    let mut session = BlindSession::new();
    let mut raw = Engine::default();
    let limits = Limits {
        context: 0,
        steps: 20_000_000,
        nodes: 5_000_000,
    };

    let fib_p = compile_ast(&[
        ord(&[0], &[], &[1]),
        ord(&[2], &[], &[0, 1]),
        ord(&[1], &[], &[2]),
    ]);
    let cnt_p = compile_ast(&[ord(&[0], &[1], &[2, 3]), ord(&[3], &[1], &[0])]);
    let mul_p = compile_ast(&[BlindNode::Call {
        header: Row::new(&[0u32][..], &[][..], &[][..]),
        body: vec![ord(&[1], &[], &[2, 3]), ord(&[3], &[], &[1])],
    }]);
    let add_p = compile_ast(&[ord(&[0], &[], &[1]), ord(&[2], &[], &[1])]);

    println!("limb-blind v1.1.0 benchmark (pure-beta limb-eval vs BlindSession)");
    println!("{}", "-".repeat(108));

    for t in [20u64, 24, 28, 30] {
        let term = build_multi(&fib_p, &[0, 0, 1], t, &proj(3, 0));
        run_case(
            &format!("$fib(T={t})"),
            &term,
            limits,
            &mut session,
            &mut raw,
        );
    }

    let cnt_term = build_multi(&cnt_p, &[1, 1, 0, 0], 500, &proj(4, 2));
    run_case("$counter(T=500)", &cnt_term, limits, &mut session, &mut raw);

    let mul_term = build_single(&mul_p, &[50, 50, 0, 0], &proj(4, 2));
    run_case("$mul(50, 50)", &mul_term, limits, &mut session, &mut raw);

    // peid-to-lid wrapped expression: ((λP_0 P_1. P_0 (P_1 50 50 0 0 proj_2) 0 123 proj_1) L_add) L_mul => 2623
    let shifted_c = |n: u64| {
        let mut o = Vec::new();
        shift_closed(&church(n), 2, 0, &mut o);
        o
    };
    let mk_app = |f: Vec<Node>, a: Vec<Node>| {
        let off = 1 + f.len();
        let mut o = Vec::with_capacity(off + a.len());
        o.push(Node::app(0, off));
        for n in f {
            o.push(if n.is_app() {
                Node::app(n.k, n.right + 1)
            } else {
                n
            });
        }
        for n in a {
            o.push(if n.is_app() {
                Node::app(n.k, n.right + off)
            } else {
                n
            });
        }
        o
    };
    let mut inner = vec![Node::var(0, 1)];
    for v in [50u64, 50, 0, 0] {
        inner = mk_app(inner, shifted_c(v));
    }
    inner = mk_app(inner, vec![Node::var(4, 4)]);
    let mut body = vec![Node::var(0, 0)];
    body = mk_app(body, inner);
    body = mk_app(body, shifted_c(0));
    body = mk_app(body, shifted_c(123));
    body = mk_app(body, vec![Node::var(3, 3)]);
    let mut peid = vec![Node::app(0, 0), Node::app(0, 0)];
    body[0].k += 2;
    for mut n in body {
        if n.is_app() {
            n.right += 2;
        }
        peid.push(n);
    }
    for (i, pid_n) in [&add_p, &mul_p].into_iter().enumerate() {
        let off = peid.len();
        peid[1 - i].right = off;
        shift_closed(pid_n, 0, off, &mut peid);
    }
    run_case(
        "peid: add(mul(50,50), 123)",
        &peid,
        limits,
        &mut session,
        &mut raw,
    );
}
