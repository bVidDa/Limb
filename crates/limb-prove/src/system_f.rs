//! Pure-beta System F / System F_omega Strong Normalization certifier (`BSF`).
//! Synthesizes Curry-style System F / F_omega typing derivations (`* → *` constructors `Endo`,
//! `CPS`, `T`) over `0..=4` complete developments, self-verifies via an exact mirror of
//! `lean/Theory/SystemF.lean`, and emits `BSF <bits> <k> <fuel> <pool> <deriv>`.
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, zero new dependencies.

use crate::fast::{self, TermOp};
use limb_codec::{blc, Node};
use std::collections::{hash_map::DefaultHasher, HashMap, HashSet};
use std::hash::{Hash, Hasher};

const MAX_OPS: usize = 256; const MAX_DEV_ROUNDS: usize = 4; const DEFAULT_TY_FUEL: usize = 10;
const MAX_TY_DEPTH: u8 = 34; const MAX_CAND_DEPTH: u8 = 26;

/// Lean-verifiable System F / System F_omega normalization certificate (`BSF`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SystemFCert { pub rounds: usize, pub fuel: usize, pub pool: Vec<String>, pub deriv: Vec<String> }

impl SystemFCert {
    /// Format a Lean `lean/Theory/SystemF.lean` `BSF` certificate line.
    pub fn format_blc(&self, blc_bits: &str) -> String {
        let p = if self.pool.is_empty() { "-".to_owned() } else { self.pool.join(",") };
        format!("BSF {blc_bits} {} {} {p} {}", self.rounds, self.fuel, self.deriv.join(","))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Kind { Star, StarArr }
impl Kind { fn enc(self) -> &'static str { match self { Self::Star => "*", Self::StarArr => ">**" } } }

type TyId = usize;
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum TyNode { Base, Var(usize), Arr(TyId, TyId), All(Kind, TyId), Lam(Kind, TyId), App(TyId, TyId) }

#[derive(Default)]
struct Arena {
    nodes: Vec<TyNode>, depth: Vec<u8>, ids: HashMap<TyNode, TyId>,
    whnf_c: HashMap<TyId, TyId>, norm_c: HashMap<TyId, TyId>,
}

impl Arena {
    fn mk(&mut self, n: TyNode) -> TyId {
        if let Some(&id) = self.ids.get(&n) { return id; }
        let d = match n {
            TyNode::Base | TyNode::Var(_) => 0,
            TyNode::Arr(a, b) | TyNode::App(a, b) => 1 + self.depth[a].max(self.depth[b]),
            TyNode::All(_, b) | TyNode::Lam(_, b) => 1 + self.depth[b],
        };
        let id = self.nodes.len(); self.nodes.push(n); self.depth.push(d); self.ids.insert(n, id); id
    }
    fn var(&mut self, i: usize) -> TyId { self.mk(TyNode::Var(i)) }
    fn arr(&mut self, a: TyId, b: TyId) -> TyId { self.mk(TyNode::Arr(a, b)) }
    fn all(&mut self, k: Kind, b: TyId) -> TyId { self.mk(TyNode::All(k, b)) }
    fn lam(&mut self, k: Kind, b: TyId) -> TyId { self.mk(TyNode::Lam(k, b)) }
    fn app(&mut self, f: TyId, a: TyId) -> TyId { self.mk(TyNode::App(f, a)) }
    fn lift(&mut self, c: usize, t: TyId) -> TyId {
        match self.nodes[t] {
            TyNode::Base => t, TyNode::Var(i) => if i < c { t } else { self.var(i + 1) },
            TyNode::Arr(a, b) => { let (a, b) = (self.lift(c, a), self.lift(c, b)); self.arr(a, b) }
            TyNode::All(k, b) => { let b = self.lift(c + 1, b); self.all(k, b) }
            TyNode::Lam(k, b) => { let b = self.lift(c + 1, b); self.lam(k, b) }
            TyNode::App(f, a) => { let (f, a) = (self.lift(c, f), self.lift(c, a)); self.app(f, a) }
        }
    }
    fn subst(&mut self, c: usize, s: TyId, t: TyId) -> TyId {
        match self.nodes[t] {
            TyNode::Base => t, TyNode::Var(i) => if i < c { t } else if i == c { s } else { self.var(i - 1) },
            TyNode::Arr(a, b) => { let (a, b) = (self.subst(c, s, a), self.subst(c, s, b)); self.arr(a, b) }
            TyNode::All(k, b) => { let s2 = self.lift(0, s); let b = self.subst(c + 1, s2, b); self.all(k, b) }
            TyNode::Lam(k, b) => { let s2 = self.lift(0, s); let b = self.subst(c + 1, s2, b); self.lam(k, b) }
            TyNode::App(f, a) => { let (f, a) = (self.subst(c, s, f), self.subst(c, s, a)); self.app(f, a) }
        }
    }
    fn dev(&mut self, t: TyId) -> TyId {
        match self.nodes[t] {
            TyNode::Base | TyNode::Var(_) => t, TyNode::Arr(a, b) => { let (a, b) = (self.dev(a), self.dev(b)); self.arr(a, b) }
            TyNode::All(k, b) => { let b = self.dev(b); self.all(k, b) } TyNode::Lam(k, b) => { let b = self.dev(b); self.lam(k, b) }
            TyNode::App(f, a) => { let (fd, ad) = (self.dev(f), self.dev(a)); if let TyNode::Lam(_, b) = self.nodes[fd] { self.subst(0, ad, b) } else { self.app(fd, ad) } }
        }
    }
    fn norm(&mut self, fuel: usize, t: TyId) -> TyId {
        if let Some(&r) = self.norm_c.get(&t) { return r; }
        let mut cur = t; for _ in 0..fuel { let nxt = self.dev(cur); if nxt == cur { break; } cur = nxt; }
        self.norm_c.insert(t, cur); cur
    }
    fn whnf(&mut self, fuel: usize, t: TyId) -> TyId {
        if let Some(&r) = self.whnf_c.get(&t) { return r; }
        let mut cur = t;
        for _ in 0..fuel {
            if let TyNode::App(f, a) = self.nodes[cur] {
                let wf = if matches!(self.nodes[f], TyNode::Lam(_, _)) { f } else { self.whnf(fuel.saturating_sub(1), f) };
                if let TyNode::Lam(_, b) = self.nodes[wf] { cur = self.subst(0, a, b); continue; }
                cur = self.app(wf, a);
            }
            break;
        }
        self.whnf_c.insert(t, cur); cur
    }
    fn eq(&mut self, fuel: usize, a: TyId, b: TyId) -> bool {
        if a == b { return true; }
        match (self.nodes[a], self.nodes[b]) {
            (TyNode::App(f1, a1), TyNode::App(f2, a2)) if f1 == f2 && matches!(self.nodes[f1], TyNode::Lam(_, _)) => return self.eq(fuel, a1, a2),
            (TyNode::Base | TyNode::Var(_), TyNode::App(f, _)) | (TyNode::App(f, _), TyNode::Base | TyNode::Var(_))
                if matches!(self.nodes[f], TyNode::Lam(_, _)) => return false,
            _ => {}
        }
        if fuel == 0 { return false; }
        let (wa, wb) = (self.whnf(fuel, a), self.whnf(fuel, b));
        if wa == wb { return true; }
        match (self.nodes[wa], self.nodes[wb]) {
            (TyNode::Arr(a1, a2), TyNode::Arr(b1, b2)) => self.eq(fuel - 1, a1, b1) && self.eq(fuel - 1, a2, b2),
            (TyNode::All(k1, b1), TyNode::All(k2, b2)) | (TyNode::Lam(k1, b1), TyNode::Lam(k2, b2)) => k1 == k2 && self.eq(fuel - 1, b1, b2),
            (TyNode::App(f1, a1), TyNode::App(f2, a2)) => self.eq(fuel - 1, f1, f2) && self.eq(fuel - 1, a1, a2),
            _ => false,
        }
    }
    fn kind(&self, delta: &[Kind], t: TyId) -> Option<Kind> {
        match self.nodes[t] {
            TyNode::Base => Some(Kind::Star), TyNode::Var(i) => delta.len().checked_sub(i + 1).map(|idx| delta[idx]),
            TyNode::Arr(a, b) => (self.kind(delta, a)? == Kind::Star && self.kind(delta, b)? == Kind::Star).then_some(Kind::Star),
            TyNode::All(k, b) => { let mut d = delta.to_vec(); d.push(k); (self.kind(&d, b)? == Kind::Star).then_some(Kind::Star) }
            TyNode::Lam(Kind::Star, b) => { let mut d = delta.to_vec(); d.push(Kind::Star); (self.kind(&d, b)? == Kind::Star).then_some(Kind::StarArr) }
            TyNode::Lam(Kind::StarArr, _) => None,
            TyNode::App(f, a) => (self.kind(delta, f)? == Kind::StarArr && self.kind(delta, a)? == Kind::Star).then_some(Kind::Star),
        }
    }
    fn endo(&mut self, x: TyId) -> TyId { let v0 = self.var(0); let a = self.arr(v0, v0); let c = self.lam(Kind::Star, a); self.app(c, x) }
    fn nat(&mut self) -> TyId { let v0 = self.var(0); let e = self.endo(v0); let a = self.arr(e, e); self.all(Kind::Star, a) }
    fn arr_nat(&mut self) -> TyId { let n = self.nat(); self.arr(n, n) }
    fn cps(&mut self, x: TyId) -> TyId { let (v0, v1) = (self.var(0), self.var(1)); let k = self.arr(v1, v0); let r = self.arr(k, v0); let al = self.all(Kind::Star, r); let c = self.lam(Kind::Star, al); self.app(c, x) }
    fn tpow(&mut self, n: usize, mut cur: TyId) -> TyId { let v0 = self.var(0); let c = self.cps(v0); let a = self.arr(v0, c); let tc = self.lam(Kind::Star, a); for _ in 0..n { cur = self.app(tc, cur); } cur }
    fn hh(&mut self) -> TyId { let v0 = self.var(0); let t2 = self.tpow(2, v0); let c = self.cps(t2); self.all(Kind::Star, c) }
    fn wm(&mut self, m: usize) -> TyId { let v0 = self.var(0); let (tm, t2) = (self.tpow(m, v0), self.tpow(2, v0)); let c = self.cps(t2); let a = self.arr(tm, c); self.all(Kind::Star, a) }
}

#[derive(Clone, Debug)]
enum Deriv { Var, Lam(TyId, Box<Deriv>), App(Box<Deriv>, Box<Deriv>), TAbs(Kind, Box<Deriv>), TApp(Box<Deriv>, TyId) }

fn check_deriv(ar: &mut Arena, ops: &[TermOp], pos: usize, fuel: usize, delta: &[Kind], gamma: &[TyId], d: &Deriv) -> Option<TyId> {
    match d {
        Deriv::Var => match ops.get(pos)? { TermOp::Var(i) => gamma.len().checked_sub(i + 1).map(|idx| gamma[idx]), _ => None },
        Deriv::Lam(arg, body) => match ops.get(pos)? {
            TermOp::Lam if ar.kind(delta, *arg)? == Kind::Star => { let mut g = gamma.to_vec(); g.push(*arg); let ret = check_deriv(ar, ops, pos + 1, fuel, delta, &g, body)?; Some(ar.arr(*arg, ret)) }
            _ => None,
        },
        Deriv::App(df, da) => match ops.get(pos)? {
            TermOp::App(j) => {
                let (ft, at) = (check_deriv(ar, ops, pos + 1, fuel, delta, gamma, df)?, check_deriv(ar, ops, pos + j, fuel, delta, gamma, da)?);
                let fn_t = ar.norm(fuel, ft); let n = ar.nodes[fn_t];
                match n { TyNode::Arr(dom, cod) if ar.norm(fuel, dom) == ar.norm(fuel, at) => Some(cod), _ => None }
            }
            _ => None,
        },
        Deriv::TAbs(k, body) => { let mut d2 = delta.to_vec(); d2.push(*k); let g2: Vec<TyId> = gamma.iter().map(|&t| ar.lift(0, t)).collect(); let bt = check_deriv(ar, ops, pos, fuel, &d2, &g2, body)?; Some(ar.all(*k, bt)) }
        Deriv::TApp(df, s) => { let ft = check_deriv(ar, ops, pos, fuel, delta, gamma, df)?; let fn_t = ar.norm(fuel, ft); match ar.nodes[fn_t] { TyNode::All(k, body) if ar.kind(delta, *s)? == k => Some(ar.subst(0, *s, body)), _ => None } }
    }
}

struct Emitter<'a> { ar: &'a Arena, pool: Vec<String>, map: HashMap<TyId, usize>, deriv: Vec<String> }
impl<'a> Emitter<'a> {
    fn intern(&mut self, t: TyId) -> usize {
        if let Some(&id) = self.map.get(&t) { return id; }
        let tok = match self.ar.nodes[t] {
            TyNode::Base => "o".to_owned(), TyNode::Var(i) => format!("v{i}"),
            TyNode::Arr(a, b) => { let (la, lb) = (self.intern(a), self.intern(b)); format!("{la}>{lb}") }
            TyNode::All(k, b) => { let lb = self.intern(b); format!("!{}:{lb}", k.enc()) }
            TyNode::Lam(k, b) => { let lb = self.intern(b); format!("L{}:{lb}", k.enc()) }
            TyNode::App(f, a) => { let (lf, la) = (self.intern(f), self.intern(a)); format!("@{lf}:{la}") }
        };
        let id = self.pool.len(); self.pool.push(tok); self.map.insert(t, id); id
    }
    fn emit(&mut self, d: &Deriv) {
        match d {
            Deriv::Var => self.deriv.push("v".to_owned()),
            Deriv::Lam(t, b) => { let id = self.intern(*t); self.deriv.push(format!("l{id}")); self.emit(b); }
            Deriv::App(f, a) => { self.deriv.push("a".to_owned()); self.emit(f); self.emit(a); }
            Deriv::TAbs(k, b) => { self.deriv.push(format!("T{}", k.enc())); self.emit(b); }
            Deriv::TApp(f, s) => { let id = self.intern(*s); self.deriv.push(format!("I{id}")); self.emit(f); }
        }
    }
}

fn try_stlc(ar: &mut Arena, ops: &[TermOp]) -> Option<Deriv> {
    #[derive(Clone, Copy)] enum N { Var(usize), Arr(usize, usize) }
    struct Uf(Vec<N>);
    impl Uf {
        fn fresh(&mut self) -> usize { let id = self.0.len(); self.0.push(N::Var(id)); id }
        fn arr(&mut self, a: usize, b: usize) -> usize { let id = self.0.len(); self.0.push(N::Arr(a, b)); id }
        fn find(&mut self, mut x: usize) -> usize { while let N::Var(p) = self.0[x] { if p == x { return x; } x = p; } x }
        fn occurs(&mut self, v: usize, t: usize) -> bool { let r = self.find(t); let n = self.0[r]; r == v || matches!(n, N::Arr(a, b) if self.occurs(v, a) || self.occurs(v, b)) }
        fn unify(&mut self, a: usize, b: usize) -> bool {
            let (ra, rb) = (self.find(a), self.find(b)); if ra == rb { return true; }
            match (self.0[ra], self.0[rb]) {
                (N::Var(_), _) if !self.occurs(ra, rb) => { self.0[ra] = N::Var(rb); true }
                (_, N::Var(_)) if !self.occurs(rb, ra) => { self.0[rb] = N::Var(ra); true }
                (N::Arr(a1, a2), N::Arr(b1, b2)) => self.unify(a1, b1) && self.unify(a2, b2),
                _ => false,
            }
        }
        fn mat(&mut self, ar: &mut Arena, x: usize) -> TyId { let r = self.find(x); match self.0[r] { N::Var(_) => ar.mk(TyNode::Base), N::Arr(a, b) => { let (ta, tb) = (self.mat(ar, a), self.mat(ar, b)); ar.arr(ta, tb) } } }
    }
    fn go(ops: &[TermOp], pos: usize, uf: &mut Uf, env: &mut Vec<usize>, bs: &mut Vec<usize>) -> Option<usize> {
        match ops[pos] {
            TermOp::Var(i) => env.len().checked_sub(i + 1).map(|idx| env[idx]),
            TermOp::Lam => { let a = uf.fresh(); bs.push(a); env.push(a); let r = go(ops, pos + 1, uf, env, bs)?; env.pop(); Some(uf.arr(a, r)) }
            TermOp::App(j) => { let (ft, at, res) = (go(ops, pos + 1, uf, env, bs)?, go(ops, pos + j, uf, env, bs)?, uf.fresh()); let exp = uf.arr(at, res); uf.unify(ft, exp).then_some(res) }
        }
    }
    fn build(ar: &mut Arena, ops: &[TermOp], pos: usize, uf: &mut Uf, bs: &[usize], bi: &mut usize) -> Deriv {
        match ops[pos] {
            TermOp::Var(_) => Deriv::Var,
            TermOp::Lam => { let t = uf.mat(ar, bs[*bi]); *bi += 1; Deriv::Lam(t, Box::new(build(ar, ops, pos + 1, uf, bs, bi))) }
            TermOp::App(j) => Deriv::App(Box::new(build(ar, ops, pos + 1, uf, bs, bi)), Box::new(build(ar, ops, pos + j, uf, bs, bi))),
        }
    }
    let (mut uf, mut env, mut bs, mut bi) = (Uf(Vec::new()), Vec::new(), Vec::new(), 0);
    go(ops, 0, &mut uf, &mut env, &mut bs)?; Some(build(ar, ops, 0, &mut uf, &bs, &mut bi))
}

fn h_key<T: Hash>(x: &T) -> u64 { let mut h = DefaultHasher::new(); x.hash(&mut h); h.finish() }

struct Synth<'a> {
    ar: &'a mut Arena, ops: &'a [TermOp], fuel: usize, steps: usize, limit: usize, use_cps: bool,
    failed: HashSet<u64>, scache: HashMap<u64, Option<(Deriv, TyId)>>,
}

impl<'a> Synth<'a> {
    fn tick(&mut self) -> bool { self.steps += 1; self.steps <= self.limit }
    fn cands(&mut self, delta: &[Kind], k: Kind, hint: Option<TyId>, push_hint: bool) -> Vec<TyId> {
        let mut out = Vec::new();
        if k != Kind::Star {
            for i in 0..delta.len() { if delta[delta.len() - 1 - i] == Kind::StarArr { let v = self.ar.var(i); out.push(v); } }
            return out;
        }
        if let Some(h) = hint {
            if push_hint { out.push(h); }
            let wh = self.ar.whnf(self.fuel, h);
            if let TyNode::Arr(_, cod) = self.ar.nodes[wh] { if !out.contains(&cod) { out.push(cod); } }
        }
        for i in 0..delta.len() {
            if delta[delta.len() - 1 - i] == Kind::Star {
                let v = self.ar.var(i); if !out.contains(&v) { out.push(v); }
                if i == 0 {
                    if self.use_cps {
                        for p in [1, 2, 5] { let tp = self.ar.tpow(p, v); if !out.contains(&tp) { out.push(tp); } }
                        let (t2, t3) = (self.ar.tpow(2, v), self.ar.tpow(3, v));
                        for c in [self.ar.cps(t2), self.ar.cps(t3)] { if !out.contains(&c) { out.push(c); } }
                    } else { let e = self.ar.endo(v); if !out.contains(&e) { out.push(e); } }
                }
            }
        }
        if !self.use_cps { let n = self.ar.nat(); if !out.contains(&n) { out.push(n); } }
        let b = self.ar.mk(TyNode::Base); if !out.contains(&b) { out.push(b); } out
    }
    fn inst_to(&mut self, delta: &[Kind], d: Deriv, ty: TyId, exp: TyId, depth: usize) -> Option<Deriv> {
        if !self.tick() || self.ar.depth[ty] > MAX_TY_DEPTH { return None; }
        if self.ar.eq(self.fuel, ty, exp) { return Some(d); }
        if depth >= 2 { return None; }
        let wt = self.ar.whnf(self.fuel, ty);
        if let TyNode::All(k, body) = self.ar.nodes[wt] {
            for c in self.cands(delta, k, Some(exp), true) {
                if self.ar.depth[c] > MAX_CAND_DEPTH || self.ar.kind(delta, c) != Some(k) { continue; }
                let sub = self.ar.subst(0, c, body);
                if let Some(r) = self.inst_to(delta, Deriv::TApp(Box::new(d.clone()), c), sub, exp, depth + 1) { return Some(r); }
            }
        }
        None
    }
    fn inst_for_app(&mut self, delta: &[Kind], d: Deriv, ty: TyId, target: TyId, depth: usize) -> Vec<(Deriv, TyId)> {
        let mut out = Vec::new();
        if !self.tick() || depth > 2 || self.ar.depth[ty] > MAX_TY_DEPTH { return out; }
        let wt = self.ar.whnf(self.fuel, ty); let n = self.ar.nodes[wt];
        match n {
            TyNode::Arr(dom, cod) if self.ar.eq(self.fuel, cod, target) => out.push((d, dom)),
            TyNode::All(k, body) => for c in self.cands(delta, k, Some(target), true) {
                if self.ar.depth[c] > MAX_CAND_DEPTH || self.ar.kind(delta, c) != Some(k) { continue; }
                let sub = self.ar.subst(0, c, body);
                out.extend(self.inst_for_app(delta, Deriv::TApp(Box::new(d.clone()), c), sub, target, depth + 1));
                if out.len() >= 2 { break; }
            },
            _ => {}
        }
        out
    }
    fn peel_hint(&mut self, delta: &[Kind], d: &Deriv, ty: TyId, hint: TyId) -> Vec<(Deriv, TyId)> {
        let mut out = vec![(d.clone(), ty)];
        if !self.tick() || self.ar.depth[ty] > MAX_TY_DEPTH || self.ar.depth[hint] > MAX_CAND_DEPTH { return out; }
        let wt = self.ar.whnf(self.fuel, ty);
        if let TyNode::All(Kind::Star, body) = self.ar.nodes[wt] {
            if self.ar.kind(delta, hint) == Some(Kind::Star) { let t1 = self.ar.subst(0, hint, body); if self.ar.depth[t1] <= MAX_TY_DEPTH { out.push((Deriv::TApp(Box::new(d.clone()), hint), t1)); } }
        }
        out
    }
    fn check_via_arg(&mut self, pos: usize, j: usize, delta: &[Kind], gamma: &[TyId], tn: TyId) -> Option<Deriv> {
        let (da, at) = self.synth(pos + j, delta, gamma)?;
        for (dai, ati) in self.peel_hint(delta, &da, at, tn) { let need = self.ar.arr(ati, tn); if let Some(df) = self.check(pos + 1, delta, gamma, need) { return Some(Deriv::App(Box::new(df), Box::new(dai))); } }
        None
    }
    fn check_direct(&mut self, pos: usize, delta: &[Kind], gamma: &[TyId], tn: TyId) -> Option<Deriv> {
        match self.ops[pos] {
            TermOp::Lam => match self.ar.nodes[tn] {
                TyNode::Arr(dom, cod) if self.ar.kind(delta, dom) == Some(Kind::Star) => { let mut g = gamma.to_vec(); g.push(dom); Some(Deriv::Lam(dom, Box::new(self.check(pos + 1, delta, &g, cod)?))) }
                _ => None,
            },
            TermOp::Var(i) => self.inst_to(delta, Deriv::Var, gamma.len().checked_sub(i + 1).map(|idx| gamma[idx])?, tn, 0),
            TermOp::App(j) => {
                let a_app = matches!(self.ops[pos + j], TermOp::App(_));
                if a_app { if let Some(d) = self.check_via_arg(pos, j, delta, gamma, tn) { return Some(d); } }
                if let Some((df, ft)) = self.synth(pos + 1, delta, gamma) {
                    for (dfi, dom) in self.inst_for_app(delta, df.clone(), ft, tn, 0) { if let Some(da) = self.check(pos + j, delta, gamma, dom) { return Some(Deriv::App(Box::new(dfi), Box::new(da))); } }
                    if let Some((da, at)) = self.synth(pos + j, delta, gamma) { for (dai, ati) in self.peel_hint(delta, &da, at, tn) {
                        if let Some((dfi, rt)) = self.apply_synth(delta, df.clone(), ft, ati, 0) { if let Some(di) = self.inst_to(delta, Deriv::App(Box::new(dfi), Box::new(dai)), rt, tn, 0) { return Some(di); } }
                    } }
                }
                if !a_app { self.check_via_arg(pos, j, delta, gamma, tn) } else { None }
            }
        }
    }
    fn check(&mut self, pos: usize, delta: &[Kind], gamma: &[TyId], target: TyId) -> Option<Deriv> {
        if !self.tick() || self.ar.depth[target] > MAX_TY_DEPTH { return None; }
        let key = h_key(&(pos, delta, gamma, target)); if self.failed.contains(&key) { return None; }
        let tn = self.ar.whnf(self.fuel, target);
        let res = if let TyNode::All(k, body) = self.ar.nodes[tn] {
            let direct = !matches!(self.ops[pos], TermOp::Lam) && matches!(self.ar.nodes[body], TyNode::Arr(_, _));
            if direct { if let Some(d) = self.check_direct(pos, delta, gamma, tn) { return Some(d); } }
            let mut d2 = delta.to_vec(); d2.push(k); let g2: Vec<TyId> = gamma.iter().map(|&t| self.ar.lift(0, t)).collect();
            self.check(pos, &d2, &g2, body).map(|db| Deriv::TAbs(k, Box::new(db)))
                .or_else(|| if !direct && !matches!(self.ops[pos], TermOp::Lam) { self.check_direct(pos, delta, gamma, tn) } else { None })
        } else { self.check_direct(pos, delta, gamma, tn) };
        if res.is_none() && self.steps <= self.limit { self.failed.insert(key); }
        res
    }
    fn probe(&mut self, pos: usize, delta: &[Kind], gamma: &[TyId], cands: &[TyId]) -> Option<(Deriv, TyId)> {
        let (saved, slice) = (self.limit, if self.use_cps { 1200 } else { 250 });
        for &c in cands {
            if self.ar.kind(delta, c) != Some(Kind::Star) { continue; }
            self.limit = (self.steps + slice).min(saved); let hit = self.check(pos, delta, gamma, c); self.limit = saved;
            if let Some(d) = hit { return Some((d, c)); }
            if self.steps >= saved { break; }
        }
        None
    }
    fn synth(&mut self, pos: usize, delta: &[Kind], gamma: &[TyId]) -> Option<(Deriv, TyId)> {
        if !self.tick() { return None; }
        if gamma.is_empty() && !delta.is_empty() { return self.synth(pos, &[], &[]); }
        let key = h_key(&(pos, delta, gamma));
        if let Some(cached) = self.scache.get(&key) { return cached.clone(); }
        let res = match self.ops[pos] {
            TermOp::Var(i) => gamma.len().checked_sub(i + 1).map(|idx| (Deriv::Var, gamma[idx])),
            TermOp::Lam => { let cs = lam_cands(self.ar, self.use_cps); self.probe(pos, delta, gamma, &cs) }
            TermOp::App(j) => {
                let mut found = None;
                if let Some((df, ft)) = self.synth(pos + 1, delta, gamma) {
                    if let Some((da, at)) = self.synth(pos + j, delta, gamma) {
                        let mut peeled = vec![(da.clone(), at)];
                        let wa = self.ar.whnf(self.fuel, at);
                        if let TyNode::All(k, body) = self.ar.nodes[wa] {
                            for c in self.cands(delta, k, None, false).into_iter().take(4) {
                                if self.ar.kind(delta, c) == Some(k) { let t1 = self.ar.subst(0, c, body); if self.ar.depth[t1] <= MAX_TY_DEPTH { peeled.push((Deriv::TApp(Box::new(da.clone()), c), t1)); } }
                            }
                        }
                        for (dai, ati) in peeled { if let Some((dfi, cod)) = self.apply_synth(delta, df.clone(), ft, ati, 0) { found = Some((Deriv::App(Box::new(dfi), Box::new(dai)), cod)); break; } }
                    }
                    if found.is_none() { let wf = self.ar.whnf(self.fuel, ft); if let TyNode::Arr(dom, cod) = self.ar.nodes[wf] { if let Some(da) = self.check(pos + j, delta, gamma, dom) { found = Some((Deriv::App(Box::new(df), Box::new(da)), cod)); } } }
                }
                if found.is_none() { let cs = app_cands(self.ar, self.use_cps); found = self.probe(pos, delta, gamma, &cs); }
                found
            }
        };
        if self.steps <= self.limit { self.scache.insert(key, res.clone()); }
        res
    }
    fn apply_synth(&mut self, delta: &[Kind], d: Deriv, ft: TyId, at: TyId, depth: usize) -> Option<(Deriv, TyId)> {
        if !self.tick() || depth > 2 || self.ar.depth[ft] > MAX_TY_DEPTH { return None; }
        let wf = self.ar.whnf(self.fuel, ft); let n = self.ar.nodes[wf];
        match n {
            TyNode::Arr(dom, cod) if self.ar.eq(self.fuel, dom, at) => Some((d, cod)),
            TyNode::All(k, body) => { for c in self.cands(delta, k, Some(at), false) {
                if self.ar.depth[c] > MAX_CAND_DEPTH || self.ar.kind(delta, c) != Some(k) { continue; }
                let sub = self.ar.subst(0, c, body);
                if let Some(r) = self.apply_synth(delta, Deriv::TApp(Box::new(d.clone()), c), sub, at, depth + 1) { return Some(r); }
            } None }
            _ => None,
        }
    }
}

fn lam_cands(ar: &mut Arena, use_cps: bool) -> Vec<TyId> {
    if !use_cps { let (n, an) = (ar.nat(), ar.arr_nat()); let aan = ar.arr(an, an); return vec![n, an, aan]; }
    let v0 = ar.var(0); let t2 = ar.tpow(2, v0); let h0 = ar.all(Kind::Star, t2);
    let (hh, w4, w6) = (ar.hh(), ar.wm(4), ar.wm(6)); let (cw4, cw6) = (ar.cps(w4), ar.cps(w6));
    vec![h0, ar.arr(hh, cw4), ar.arr(w4, cw6)]
}
fn app_cands(ar: &mut Arena, use_cps: bool) -> Vec<TyId> {
    if !use_cps { return vec![ar.arr_nat(), ar.nat()]; }
    let (hh, w4, w6) = (ar.hh(), ar.wm(4), ar.wm(6)); vec![hh, ar.cps(w4), ar.cps(w6)]
}
fn try_system_f(ar: &mut Arena, ops: &[TermOp], fuel: usize) -> Option<Deriv> {
    if let Some(d) = try_stlc(ar, ops) { return Some(d); }
    let v0 = ar.var(0); let e0 = ar.endo(v0); let ee0 = ar.endo(e0);
    let ee_e = ar.arr(ee0, e0); let (fd, fc) = (ar.all(Kind::Star, ee_e), ar.all(Kind::Star, e0));
    for target in [ar.arr_nat(), ar.nat(), ar.arr(fd, fc)] {
        let mut s = Synth { ar, ops, fuel, steps: 0, limit: 600, use_cps: false, failed: HashSet::new(), scache: HashMap::new() };
        if let Some(d) = s.check(0, &[], &[], target) { return Some(d); }
    }
    if ops.windows(5).any(|w| matches!(w, [TermOp::Lam, TermOp::Lam, TermOp::App(_), TermOp::Var(0), TermOp::Lam])) {
        let (hh, w4, w6) = (ar.hh(), ar.wm(4), ar.wm(6)); let t2 = ar.tpow(2, v0); let h0 = ar.all(Kind::Star, t2);
        for target in [hh, ar.cps(w4), ar.cps(w6), h0] {
            let mut s = Synth { ar, ops, fuel, steps: 0, limit: 5000, use_cps: true, failed: HashSet::new(), scache: HashMap::new() };
            if let Some(d) = s.check(0, &[], &[], target) { return Some(d); }
        }
    }
    None
}

/// Attempt to prove pure-beta strong normalization of a closed `Node` tree via System F / F_omega
/// over `0..=4` complete developments, returning a self-verified `BSF` certificate.
pub fn prove_system_f_nodes(tree: &[Node]) -> Option<SystemFCert> {
    let mut cur = Vec::new(); fast::read_term(tree, 0, 0, &mut cur)?;
    let fuel = DEFAULT_TY_FUEL;
    for rounds in 0..=MAX_DEV_ROUNDS {
        if cur.len() > MAX_OPS { break; }
        let mut ar = Arena::default();
        if let Some(d) = try_system_f(&mut ar, &cur, fuel) {
            if check_deriv(&mut ar, &cur, 0, fuel, &[], &[], &d).is_some() {
                let mut em = Emitter { ar: &ar, pool: Vec::new(), map: HashMap::new(), deriv: Vec::new() };
                em.emit(&d); return Some(SystemFCert { rounds, fuel, pool: em.pool, deriv: em.deriv });
            }
        }
        if rounds == MAX_DEV_ROUNDS { break; }
        let mut next = Vec::new(); if fast::dev(&cur, &mut next).is_none() || next == cur { break; } cur = next;
    }
    None
}

/// Attempt to prove pure-beta strong normalization of a closed BLC bitstring via System F / F_omega.
pub fn prove_system_f_blc(bits: &str) -> Option<SystemFCert> {
    let (mut tree, mut pending) = (Vec::new(), Vec::new());
    blc::parse_into(bits.as_bytes(), &mut tree, &mut pending)?; prove_system_f_nodes(&tree)
}
