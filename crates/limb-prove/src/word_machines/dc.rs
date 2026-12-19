//! Mode DC — DemandCycle (Note 49; exact match with WordMachinesDC*.lean).

use super::{app, closed, lam, split_apps, walk_head_trace, WordMachineCert};
use crate::schemes::SchemeTerm;
use std::collections::HashMap;
use SchemeTerm::{App, Var};

#[derive(Clone, PartialEq, Eq, Hash)]
enum DAct {
    F,
    Q,
    H(Vec<DAct>),
    K(Vec<DAct>),
    B(Vec<DAct>),
}
#[derive(Clone, PartialEq, Eq, Hash)]
struct DFrame {
    pref: Vec<DAct>,
    act: DAct,
    arg: Vec<DAct>,
}
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum DNode {
    X,
    Q,
    F,
    H(usize),
    H1(usize, usize),
    K(usize),
    App(usize, usize),
}

fn dc_is_delayed(w: &[DAct]) -> bool {
    matches!(w.first(), Some(DAct::H(u)) if u.as_slice() == [DAct::F])
        && w.len() > 1
        && w[1..].iter().all(|c| matches!(c, DAct::B(_)))
}
fn dc_peel_k2(c: &DAct) -> Option<&[DAct]> {
    if let DAct::B(w1) = c {
        if let [DAct::K(w2)] = w1.as_slice() {
            if let [DAct::K(t)] = w2.as_slice() {
                return Some(t.as_slice());
            }
        }
    }
    None
}

fn dc_spine(init_w: &[DAct], init_x: &[DAct]) -> Option<Vec<DFrame>> {
    enum Cont {
        Next(Vec<DAct>, Vec<DAct>, DFrame),
        BSecond(Vec<DAct>, Vec<DAct>, Vec<DAct>, DFrame),
    }
    let (mut stk, mut outside, mut rem) = (Vec::new(), Vec::new(), init_w.to_vec());
    let (mut x, mut ret, mut budget) = (init_x.to_vec(), false, 320usize);
    for _ in 0..4000 {
        if ret {
            match stk.pop()? {
                Cont::Next(o, rw, _) => {
                    outside = o;
                    rem = rw;
                    ret = false;
                }
                Cont::BSecond(o, rw, bx, fr) => {
                    rem = bx;
                    outside = Vec::new();
                    stk.push(Cont::Next(o, rw, fr));
                    ret = false;
                }
            }
        } else if let Some(mut c) = rem.pop() {
            if matches!(c, DAct::B(_)) && dc_is_delayed(&x) {
                if let Some(t) = rem.last().and_then(dc_peel_k2).map(|s| s.to_vec()) {
                    x = t;
                    rem.pop();
                    c = DAct::F;
                }
            }
            let mut pref = outside.clone();
            pref.extend(rem.iter().cloned());
            let fr = DFrame {
                pref,
                act: c.clone(),
                arg: x.clone(),
            };
            if budget == 0 || x.len() > 100 || matches!(c, DAct::Q) {
                let mut path: Vec<DFrame> = stk
                    .into_iter()
                    .map(|k| match k {
                        Cont::Next(_, _, f) | Cont::BSecond(_, _, _, f) => f,
                    })
                    .collect();
                path.push(fr);
                return Some(path);
            }
            budget -= 1;
            match c {
                DAct::F => {
                    let hx = vec![DAct::H(x.clone())];
                    stk.push(Cont::Next(outside, rem, fr));
                    outside = Vec::new();
                    rem = x;
                    x = hx;
                }
                DAct::H(mut u) => {
                    u.push(DAct::B(x));
                    x = u;
                }
                DAct::K(u) => {
                    x = u;
                }
                DAct::B(y) => {
                    if let [DAct::K(u)] = x.as_slice() {
                        x = u.clone();
                    } else {
                        let bx = x.clone();
                        stk.push(Cont::BSecond(outside, rem, bx.clone(), fr));
                        outside = bx.clone();
                        rem = bx;
                        x = vec![DAct::K(y)];
                    }
                }
                DAct::Q => unreachable!(),
            }
        } else {
            ret = true;
        }
    }
    None
}

struct DcDag {
    nodes: Vec<DNode>,
    intern: HashMap<DNode, usize>,
    done: HashMap<usize, usize>,
}

impl DcDag {
    fn new() -> Self {
        Self {
            nodes: Vec::new(),
            intern: HashMap::new(),
            done: HashMap::new(),
        }
    }
    fn mk(&mut self, nd: DNode) -> usize {
        if let Some(&id) = self.intern.get(&nd) {
            return id;
        }
        let id = self.nodes.len();
        self.nodes.push(nd);
        self.intern.insert(nd, id);
        id
    }
    fn read_val(&mut self, w: &[DAct]) -> Option<usize> {
        let mut acc = match w.first()? {
            DAct::F => self.mk(DNode::F),
            DAct::Q => self.mk(DNode::Q),
            DAct::H(u) => {
                let id = self.read_val(u)?;
                self.mk(DNode::H(id))
            }
            DAct::K(u) => {
                let id = self.read_val(u)?;
                self.mk(DNode::K(id))
            }
            DAct::B(_) => return None,
        };
        for c in &w[1..] {
            let DAct::B(y) = c else { return None };
            let yid = self.read_val(y)?;
            acc = self.mk(DNode::H1(acc, yid));
        }
        Some(acc)
    }
    fn read_ctx(&mut self, w: &[DAct], mut arg: usize) -> Option<usize> {
        for c in w.iter().rev() {
            arg = match c {
                DAct::F => {
                    let f = self.mk(DNode::F);
                    self.mk(DNode::App(f, arg))
                }
                DAct::Q => {
                    let q = self.mk(DNode::Q);
                    self.mk(DNode::App(q, arg))
                }
                DAct::H(u) => {
                    let id = self.read_val(u)?;
                    let h = self.mk(DNode::H(id));
                    self.mk(DNode::App(h, arg))
                }
                DAct::K(u) => {
                    let id = self.read_val(u)?;
                    let k = self.mk(DNode::K(id));
                    self.mk(DNode::App(k, arg))
                }
                DAct::B(y) => {
                    let yid = self.read_val(y)?;
                    let k = self.mk(DNode::K(yid));
                    let a1 = self.mk(DNode::App(arg, k));
                    self.mk(DNode::App(arg, a1))
                }
            };
        }
        Some(arg)
    }
    fn probe_loop(&mut self, mut t: usize, fuel: usize) -> bool {
        let mut stk: Vec<(usize, Option<usize>)> = Vec::new();
        for _ in 0..fuel {
            match self.nodes[t] {
                DNode::X => return true,
                DNode::Q => return false,
                DNode::App(a, b) => {
                    if let Some(&r) = self.done.get(&t) {
                        t = r;
                    } else {
                        stk.push((t, Some(b)));
                        t = a;
                    }
                }
                nd => {
                    let Some((src, arg_opt)) = stk.pop() else {
                        return false;
                    };
                    let Some(y) = arg_opt else {
                        self.done.insert(src, t);
                        continue;
                    };
                    stk.push((src, None));
                    t = match nd {
                        DNode::F => {
                            let hy = self.mk(DNode::H(y));
                            self.mk(DNode::App(y, hy))
                        }
                        DNode::H(a) => self.mk(DNode::H1(a, y)),
                        DNode::H1(a, b) => {
                            let kb = self.mk(DNode::K(b));
                            let yk = self.mk(DNode::App(y, kb));
                            let yyk = self.mk(DNode::App(y, yk));
                            self.mk(DNode::App(a, yyk))
                        }
                        DNode::K(a) => a,
                        _ => return false,
                    };
                }
            }
        }
        false
    }
}

fn dc_probe(w: &[DAct], strict: bool, fuel: usize) -> bool {
    let mut dag = DcDag::new();
    let xid = dag.mk(DNode::X);
    let start = if strict {
        let Some((DAct::F, rest)) = w.split_first() else {
            return false;
        };
        let Some(rid) = dag.read_ctx(rest, xid) else {
            return false;
        };
        let hrid = dag.mk(DNode::H(rid));
        dag.mk(DNode::App(rid, hrid))
    } else {
        let Some(root) = dag.read_ctx(w, xid) else {
            return false;
        };
        root
    };
    dag.probe_loop(start, fuel)
}

fn dc_prefs(path: &[DFrame]) -> Vec<DAct> {
    path.iter().flat_map(|fr| fr.pref.iter().cloned()).collect()
}

pub(super) fn find_dc(t: &SchemeTerm) -> Option<WordMachineCert> {
    let rhs = app(Var(0), app(Var(2), app(Var(2), lam(Var(2)))));
    for (cut, u) in walk_head_trace(t, 8) {
        let (f, args) = split_apps(&u);
        if !closed(0, f)
            || !matches!(args.first(), Some(App(a, b)) if a.as_ref() == f && b.as_ref() == f)
        {
            continue;
        }
        for (outer, v) in walk_head_trace(&app(f.clone(), Var(0)), 8)
            .into_iter()
            .skip(1)
        {
            let App(x0, h0) = &v else { continue };
            if x0.as_ref() != &Var(0) || !closed(1, h0) {
                continue;
            }
            let lhs = app(app(h0.as_ref().clone(), Var(1)), Var(2));
            if let Some((inner, _)) = walk_head_trace(&lhs, 8)
                .into_iter()
                .skip(1)
                .find(|(_, w)| w == &rhs)
            {
                let cw = dc_prefs(&dc_spine(&[DAct::F, DAct::F], &[DAct::F])?);
                for pref_n in 1..cw.len().saturating_sub(2) {
                    let seg = &cw[pref_n..pref_n + 3];
                    if !matches!(seg, [DAct::B(_), DAct::H(_), DAct::H(_)]) {
                        continue;
                    }
                    let Some(path2) = dc_spine(seg, &[DAct::Q]) else {
                        continue;
                    };
                    let mut seen: HashMap<DFrame, usize> = HashMap::new();
                    for (end_j, fr) in path2.iter().enumerate() {
                        if let Some(&start_i) = seen.get(fr) {
                            let loop_w = dc_prefs(&path2[start_i..end_j]);
                            if !matches!(loop_w.first(), Some(DAct::F)) {
                                continue;
                            }
                            if !dc_probe(&loop_w, true, 50_000) {
                                break;
                            }
                            if !dc_probe(&dc_prefs(&path2[..start_i]), false, 50_000) {
                                break;
                            }
                            if dc_probe(&cw[..pref_n], false, 250_000) {
                                return Some(WordMachineCert::DC {
                                    cut,
                                    outer,
                                    inner,
                                    pref_n,
                                    start_i,
                                    end_j,
                                });
                            }
                            break;
                        }
                        seen.insert(fr.clone(), end_j);
                    }
                }
            }
        }
    }
    None
}
