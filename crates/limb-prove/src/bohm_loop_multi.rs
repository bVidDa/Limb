//! Fast hash-consed `MultiHolePairLoop(K)` searcher (`BBL MPL`) for `Limb.Theory.BohmLoopMulti`.
//! Pure Rust, `wasm32-unknown-unknown` clean, zero floats, deterministic, strict node/step caps.

use crate::bohm_loop::BohmLoopCert;
use crate::schemes::SchemeTerm;
use std::collections::{HashMap, HashSet};

const MAX_ARENA_NODES: usize = 60_000;
const MAX_LAW_STEPS_LO: usize = 52;
const MAX_LAW_SZ: u32 = 4_000;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ANode {
    Var(u32),
    Lam(u32),
    App(u32, u32),
}

struct SearchCfg {
    pre_in: bool,
    pre_steps: usize,
    max_cands: usize,
    max_skip: usize,
    max_skip_sz: u32,
}

struct Arena {
    nodes: Vec<ANode>,
    sizes: Vec<u32>,
    fv_mask: Vec<u64>,
    max_fv: Vec<u32>,
    has_redex: Vec<bool>,
    intern: HashMap<ANode, u32>,
}

impl Arena {
    fn new() -> Self {
        Self {
            nodes: Vec::with_capacity(4096),
            sizes: Vec::with_capacity(4096),
            fv_mask: Vec::with_capacity(4096),
            max_fv: Vec::with_capacity(4096),
            has_redex: Vec::with_capacity(4096),
            intern: HashMap::with_capacity(4096),
        }
    }

    fn over_cap(&self) -> bool {
        self.nodes.len() >= MAX_ARENA_NODES
    }
    fn var(&mut self, i: u32) -> u32 {
        self.mk(ANode::Var(i))
    }
    fn lam(&mut self, b: u32) -> u32 {
        self.mk(ANode::Lam(b))
    }
    fn app(&mut self, f: u32, a: u32) -> u32 {
        self.mk(ANode::App(f, a))
    }
    fn sz(&self, id: u32) -> u32 {
        self.sizes[id as usize]
    }
    fn node(&self, id: u32) -> ANode {
        self.nodes[id as usize]
    }
    fn red(&self, id: u32) -> bool {
        self.has_redex[id as usize]
    }

    fn mk(&mut self, n: ANode) -> u32 {
        if let Some(&id) = self.intern.get(&n) {
            return id;
        }
        let (sz, mask, mfv, red) = match n {
            ANode::Var(i) => (1, if i < 64 { 1u64 << i } else { 0 }, i + 1, false),
            ANode::Lam(b) => (
                1u32.saturating_add(self.sizes[b as usize]),
                self.fv_mask[b as usize] >> 1,
                self.max_fv[b as usize].saturating_sub(1),
                self.has_redex[b as usize],
            ),
            ANode::App(f, a) => (
                1u32.saturating_add(self.sizes[f as usize])
                    .saturating_add(self.sizes[a as usize]),
                self.fv_mask[f as usize] | self.fv_mask[a as usize],
                self.max_fv[f as usize].max(self.max_fv[a as usize]),
                matches!(self.nodes[f as usize], ANode::Lam(_))
                    || self.has_redex[f as usize]
                    || self.has_redex[a as usize],
            ),
        };
        let id = self.nodes.len() as u32;
        self.nodes.push(n);
        self.sizes.push(sz);
        self.fv_mask.push(mask);
        self.max_fv.push(mfv);
        self.has_redex.push(red);
        self.intern.insert(n, id);
        id
    }

    fn intern_scheme(&mut self, t: &SchemeTerm) -> u32 {
        match t {
            SchemeTerm::Var(i) => self.var(*i as u32),
            SchemeTerm::Lam(b) => {
                let bi = self.intern_scheme(b);
                self.lam(bi)
            }
            SchemeTerm::App(f, a) => {
                let fi = self.intern_scheme(f);
                let ai = self.intern_scheme(a);
                self.app(fi, ai)
            }
        }
    }

    fn has_var(&self, t: u32, k: u32) -> bool {
        let mfv = self.max_fv[t as usize];
        if k >= mfv {
            return false;
        }
        if mfv <= 64 {
            return (self.fv_mask[t as usize] & (1u64 << k)) != 0;
        }
        match self.node(t) {
            ANode::Var(i) => i == k,
            ANode::Lam(b) => self.has_var(b, k + 1),
            ANode::App(f, a) => self.has_var(f, k) || self.has_var(a, k),
        }
    }

    fn is_lambda_i(&self, t: u32) -> bool {
        match self.node(t) {
            ANode::Var(_) => true,
            ANode::Lam(b) => self.has_var(b, 0) && self.is_lambda_i(b),
            ANode::App(f, a) => self.is_lambda_i(f) && self.is_lambda_i(a),
        }
    }

    fn lift_at(&mut self, t: u32, c: u32, d: u32) -> u32 {
        if d == 0 || self.max_fv[t as usize] <= c {
            return t;
        }
        match self.node(t) {
            ANode::Var(i) => {
                if i >= c {
                    self.var(i + d)
                } else {
                    t
                }
            }
            ANode::Lam(b) => {
                let b2 = self.lift_at(b, c + 1, d);
                if b2 == b {
                    t
                } else {
                    self.lam(b2)
                }
            }
            ANode::App(f, a) => {
                let (f2, a2) = (self.lift_at(f, c, d), self.lift_at(a, c, d));
                if f2 == f && a2 == a {
                    t
                } else {
                    self.app(f2, a2)
                }
            }
        }
    }

    fn unlift_at(&mut self, t: u32, c: u32, d: u32) -> Option<u32> {
        if d == 0 || self.max_fv[t as usize] <= c {
            return Some(t);
        }
        match self.node(t) {
            ANode::Var(i) => {
                if i < c {
                    Some(t)
                } else if i < c + d {
                    None
                } else {
                    Some(self.var(i - d))
                }
            }
            ANode::Lam(b) => {
                let b2 = self.unlift_at(b, c + 1, d)?;
                Some(if b2 == b { t } else { self.lam(b2) })
            }
            ANode::App(f, a) => {
                let (f2, a2) = (self.unlift_at(f, c, d)?, self.unlift_at(a, c, d)?);
                Some(if f2 == f && a2 == a {
                    t
                } else {
                    self.app(f2, a2)
                })
            }
        }
    }

    fn subst(&mut self, t: u32, j: u32, u: u32) -> u32 {
        if self.max_fv[t as usize] <= j {
            return t;
        }
        match self.node(t) {
            ANode::Var(i) => {
                if i == j {
                    u
                } else if i > j {
                    self.var(i - 1)
                } else {
                    t
                }
            }
            ANode::Lam(b) => {
                let u1 = self.lift_at(u, 0, 1);
                let b2 = self.subst(b, j + 1, u1);
                if b2 == b {
                    t
                } else {
                    self.lam(b2)
                }
            }
            ANode::App(f, a) => {
                let (f2, a2) = (self.subst(f, j, u), self.subst(a, j, u));
                if f2 == f && a2 == a {
                    t
                } else {
                    self.app(f2, a2)
                }
            }
        }
    }

    fn strip_lams(&self, mut t: u32) -> u32 {
        while let ANode::Lam(b) = self.node(t) {
            t = b;
        }
        t
    }

    fn step_lo(&mut self, t: u32) -> Option<u32> {
        if !self.red(t) || self.over_cap() {
            return None;
        }
        match self.node(t) {
            ANode::Var(_) => None,
            ANode::Lam(b) => self.step_lo(b).map(|b2| self.lam(b2)),
            ANode::App(f, a) => {
                if let ANode::Lam(b) = self.node(f) {
                    return Some(self.subst(b, 0, a));
                }
                self.step_lo(f)
                    .map(|f2| self.app(f2, a))
                    .or_else(|| self.step_lo(a).map(|a2| self.app(f, a2)))
            }
        }
    }

    fn step_in(&mut self, t: u32) -> Option<u32> {
        if !self.red(t) || self.over_cap() {
            return None;
        }
        match self.node(t) {
            ANode::Var(_) => None,
            ANode::Lam(b) => self.step_in(b).map(|b2| self.lam(b2)),
            ANode::App(f, a) => {
                if let Some(f2) = self.step_in(f) {
                    return Some(self.app(f2, a));
                }
                if let Some(a2) = self.step_in(a) {
                    return Some(self.app(f, a2));
                }
                if let ANode::Lam(b) = self.node(f) {
                    return Some(self.subst(b, 0, a));
                }
                None
            }
        }
    }

    fn match_ctx1(&mut self, t: u32, pat: u32, amb: u32) -> Option<u32> {
        if matches!(self.node(pat), ANode::Var(_)) {
            return None;
        }
        fn rec(
            ar: &mut Arena,
            t: u32,
            pat: u32,
            amb: u32,
            dp: u32,
            bound: &mut Option<u32>,
        ) -> bool {
            match ar.node(pat) {
                ANode::Var(j) if j == dp => {
                    let Some(c) = ar.unlift_at(t, 0, dp) else {
                        return false;
                    };
                    match *bound {
                        None => {
                            *bound = Some(c);
                            true
                        }
                        Some(p) => p == c,
                    }
                }
                ANode::Var(j) => ar.node(t) == ANode::Var(if j < dp { j } else { j - 1 + amb }),
                ANode::Lam(pb) => {
                    matches!(ar.node(t), ANode::Lam(tb) if rec(ar, tb, pb, amb, dp + 1, bound))
                }
                ANode::App(pf, pa) => matches!(ar.node(t), ANode::App(tf, ta)
                    if rec(ar, tf, pf, amb, dp, bound) && rec(ar, ta, pa, amb, dp, bound)),
            }
        }
        let mut bound = None;
        if !rec(self, t, pat, amb, 0, &mut bound) {
            return None;
        }
        let arg = bound?;
        let kd = self.lift_at(pat, 1, amb);
        (self.subst(kd, 0, arg) == t).then_some(arg)
    }

    fn step_skip_ctx(&mut self, t: u32, d: u32, k_ctx: u32, ro: bool) -> Option<u32> {
        if !self.red(t) || self.over_cap() {
            return None;
        }
        if let Some(arg) = self.match_ctx1(t, k_ctx, d) {
            return self.step_skip_ctx(arg, d, k_ctx, ro).map(|arg2| {
                let kd = self.lift_at(k_ctx, 1, d);
                self.subst(kd, 0, arg2)
            });
        }
        match self.node(t) {
            ANode::Var(_) => None,
            ANode::Lam(b) => self
                .step_skip_ctx(b, d + 1, k_ctx, ro)
                .map(|b2| self.lam(b2)),
            ANode::App(f, a) if ro => {
                if let Some(a2) = self.step_skip_ctx(a, d, k_ctx, ro) {
                    return Some(self.app(f, a2));
                }
                if let ANode::Lam(b) = self.node(f) {
                    return Some(self.subst(b, 0, a));
                }
                self.step_skip_ctx(f, d, k_ctx, ro)
                    .map(|f2| self.app(f2, a))
            }
            ANode::App(f, a) => {
                if let ANode::Lam(b) = self.node(f) {
                    return Some(self.subst(b, 0, a));
                }
                self.step_skip_ctx(f, d, k_ctx, ro)
                    .map(|f2| self.app(f2, a))
                    .or_else(|| {
                        self.step_skip_ctx(a, d, k_ctx, ro)
                            .map(|a2| self.app(f, a2))
                    })
            }
        }
    }

    fn find_app_vars(&self, t: u32, v1: u32, v0: u32, d: u32) -> bool {
        if !self.has_var(t, v1 + d) || !self.has_var(t, v0 + d) {
            return false;
        }
        match self.node(t) {
            ANode::Var(_) => false,
            ANode::Lam(b) => self.find_app_vars(b, v1, v0, d + 1),
            ANode::App(f, a) => {
                (self.node(f) == ANode::Var(v1 + d) && self.node(a) == ANode::Var(v0 + d))
                    || self.find_app_vars(f, v1, v0, d)
                    || self.find_app_vars(a, v1, v0, d)
            }
        }
    }

    fn find_w_law(&self, t: u32) -> bool {
        fn find_in(ar: &Arena, t: u32, va: u32, da: u32) -> bool {
            if !ar.has_var(t, va + da) || !ar.has_var(t, da) {
                return false;
            }
            if let ANode::App(f, a) = ar.node(t) {
                if ar.node(f) == ANode::Var(va + da)
                    && matches!(ar.node(a), ANode::Lam(bv) if ar.find_app_vars(bv, da + 1, 0, 0))
                {
                    return true;
                }
            }
            match ar.node(t) {
                ANode::Var(_) => false,
                ANode::Lam(b) => find_in(ar, b, va, da + 1),
                ANode::App(f, a) => find_in(ar, f, va, da) || find_in(ar, a, va, da),
            }
        }
        fn find_out(ar: &Arena, t: u32, dw: u32, vis: &mut HashSet<(u32, u32)>) -> bool {
            if !ar.has_var(t, dw) || !vis.insert((t, dw)) {
                return false;
            }
            if let ANode::App(f, a) = ar.node(t) {
                if ar.node(f) == ANode::Var(dw)
                    && matches!(ar.node(a), ANode::Lam(bu) if find_in(ar, bu, dw + 1, 0))
                {
                    return true;
                }
            }
            match ar.node(t) {
                ANode::Var(_) => false,
                ANode::Lam(b) => find_out(ar, b, dw + 1, vis),
                ANode::App(f, a) => find_out(ar, f, dw, vis) || find_out(ar, a, dw, vis),
            }
        }
        find_out(self, t, 0, &mut HashSet::new())
    }

    fn verify_law_k(&mut self, k_ctx: u32) -> Option<(bool, usize)> {
        if !self.red(k_ctx) || !self.has_var(k_ctx, 0) {
            return None;
        }
        let mut cur = k_ctx;
        for step in 1..=MAX_LAW_STEPS_LO {
            if self.sz(cur) > MAX_LAW_SZ || self.over_cap() {
                break;
            }
            cur = self.step_lo(cur)?;
            if self.find_w_law(cur) {
                return Some((false, step));
            }
        }
        None
    }

    fn has_multi_pair_sub(&mut self, root: u32, k_ctx: u32) -> bool {
        fn find_in(
            ar: &mut Arena,
            t: u32,
            k_ctx: u32,
            dd: u32,
            d1: u32,
            vis: &mut HashSet<(u32, u32)>,
        ) -> bool {
            if !ar.has_var(t, d1) || !vis.insert((t, d1)) {
                return false;
            }
            if let Some(b4) = ar.match_ctx1(t, k_ctx, dd + 1 + d1) {
                if matches!(ar.node(b4), ANode::Lam(by) if ar.find_app_vars(by, d1 + 1, 0, 0)) {
                    return true;
                }
            }
            match ar.node(t) {
                ANode::Var(_) => false,
                ANode::Lam(b) => find_in(ar, b, k_ctx, dd, d1 + 1, vis),
                ANode::App(f, a) => {
                    find_in(ar, f, k_ctx, dd, d1, vis) || find_in(ar, a, k_ctx, dd, d1, vis)
                }
            }
        }
        fn find_out(
            ar: &mut Arena,
            t: u32,
            k_ctx: u32,
            dd: u32,
            vis: &mut HashSet<(u32, u32)>,
        ) -> bool {
            if !vis.insert((t, dd)) {
                return false;
            }
            if let Some(a4) = ar.match_ctx1(t, k_ctx, dd) {
                if let ANode::Lam(bx) = ar.node(a4) {
                    if find_in(ar, bx, k_ctx, dd, 0, &mut HashSet::new()) {
                        return true;
                    }
                }
            }
            match ar.node(t) {
                ANode::Var(_) => false,
                ANode::Lam(b) => find_out(ar, b, k_ctx, dd + 1, vis),
                ANode::App(f, a) => {
                    find_out(ar, f, k_ctx, dd, vis) || find_out(ar, a, k_ctx, dd, vis)
                }
            }
        }
        find_out(self, root, k_ctx, 0, &mut HashSet::new())
    }

    fn collect_k_cands(
        &mut self,
        t: u32,
        d: u32,
        vis: &mut HashSet<(u32, u32)>,
        out: &mut HashSet<u32>,
    ) {
        if !vis.insert((t, d)) || self.over_cap() {
            return;
        }
        let v0 = self.var(0);
        if matches!(self.node(t), ANode::Lam(_)) && self.sz(t) <= 120 {
            if let Some(f0) = self.unlift_at(t, 0, d) {
                let fl = self.lift_at(f0, 0, 1);
                let fv0 = self.app(fl, v0);
                out.insert(fv0);
                if self.sz(f0) <= 45 {
                    out.insert(self.app(fl, fv0));
                }
            }
        }
        if let ANode::App(f, a) = self.node(t) {
            if !matches!(self.node(f), ANode::Var(_)) && self.sz(f) <= 120 {
                if let Some(f0) = self.unlift_at(f, 0, d) {
                    let fl = self.lift_at(f0, 0, 1);
                    out.insert(self.app(fl, v0));
                }
            }
            if !matches!(self.node(f), ANode::Var(_)) && self.sz(f) <= 75 {
                if let ANode::App(f2, _) = self.node(a) {
                    if !matches!(self.node(f2), ANode::Var(_)) && self.sz(f2) <= 75 {
                        if let (Some(f1_0), Some(f2_0)) =
                            (self.unlift_at(f, 0, d), self.unlift_at(f2, 0, d))
                        {
                            let (f1l, f2l) = (self.lift_at(f1_0, 0, 1), self.lift_at(f2_0, 0, 1));
                            let in1 = self.app(f2l, v0);
                            out.insert(self.app(f1l, in1));
                        }
                    }
                }
            }
        }
        match self.node(t) {
            ANode::Var(_) => {}
            ANode::Lam(b) => self.collect_k_cands(b, d + 1, vis, out),
            ANode::App(f, a) => {
                self.collect_k_cands(f, d, vis, out);
                self.collect_k_cands(a, d, vis, out);
            }
        }
    }

    fn format_open_blc(&self, t: u32, out: &mut String) {
        match self.node(t) {
            ANode::Var(i) => {
                for _ in 0..=i {
                    out.push('1');
                }
                out.push('0');
            }
            ANode::Lam(b) => {
                out.push_str("00");
                self.format_open_blc(b, out);
            }
            ANode::App(f, a) => {
                out.push_str("01");
                self.format_open_blc(f, out);
                self.format_open_blc(a, out);
            }
        }
    }

    fn try_subterm(
        &mut self,
        sb: u32,
        sub_path: &str,
        cfg: &SearchCfg,
        law_cache: &mut HashMap<u32, Option<(bool, usize)>>,
    ) -> Option<BohmLoopCert> {
        let (mut kcands, mut kvis) = (HashSet::new(), HashSet::new());
        if cfg.pre_in {
            for use_in in [false, true] {
                let mut tmp = sb;
                for _ in 0..=12 {
                    self.collect_k_cands(tmp, 0, &mut kvis, &mut kcands);
                    let nxt = if use_in {
                        self.step_in(tmp)
                    } else {
                        self.step_lo(tmp)
                    };
                    tmp = match nxt {
                        Some(n) if self.sz(n) < 1_200 => n,
                        _ => break,
                    };
                }
            }
        } else {
            self.collect_k_cands(sb, 0, &mut kvis, &mut kcands);
            let v0 = self.var(0);
            let mut small_f: Vec<u32> = kcands
                .iter()
                .filter_map(|&k| match self.node(k) {
                    ANode::App(fl, a) if self.node(a) == ANode::Var(0) && self.sz(fl) <= 65 => {
                        Some(fl)
                    }
                    _ => None,
                })
                .collect();
            small_f.sort_by_key(|&x| (self.sz(x), x));
            small_f.dedup();
            for &f1 in small_f.iter().take(8) {
                for &f2 in small_f.iter().take(8) {
                    if self.sz(f1) + self.sz(f2) + 3 <= 85 {
                        let in1 = self.app(f2, v0);
                        kcands.insert(self.app(f1, in1));
                    }
                }
            }
        }
        let mut kvec: Vec<u32> = kcands.into_iter().filter(|&k| self.sz(k) <= 85).collect();
        kvec.sort_by_key(|&k| (self.sz(k), k));
        kvec.truncate(cfg.max_cands);
        for k_ctx in kvec {
            if self.over_cap() {
                break;
            }
            let law = if let Some(&c) = law_cache.get(&k_ctx) {
                c
            } else {
                let r = self.verify_law_k(k_ctx);
                law_cache.insert(k_ctx, r);
                r
            };
            let Some((law_in, law_steps)) = law else {
                continue;
            };
            for skip_ro in [true, false] {
                let mut r = sb;
                for skip_steps in 0..=cfg.max_skip {
                    if self.has_multi_pair_sub(r, k_ctx) {
                        let mut k_bits = String::new();
                        self.format_open_blc(k_ctx, &mut k_bits);
                        return Some(BohmLoopCert::MultiPairLoop {
                            pre_in: cfg.pre_in,
                            pre_steps: cfg.pre_steps,
                            sub_path: sub_path.to_owned(),
                            skip_ro,
                            skip_steps,
                            law_in,
                            law_steps,
                            k_bits,
                        });
                    }
                    let Some(r2) = self.step_skip_ctx(r, 0, k_ctx, skip_ro) else {
                        break;
                    };
                    if self.sz(r2) > cfg.max_skip_sz || self.over_cap() {
                        break;
                    }
                    r = r2;
                }
            }
        }
        None
    }
}

fn collect_sub_paths(
    ar: &Arena,
    t: u32,
    path: &mut String,
    seen_sb: &mut HashSet<u32>,
    out: &mut Vec<(u32, String)>,
) {
    let sb = ar.strip_lams(t);
    if (18..=90).contains(&ar.sz(sb)) && seen_sb.insert(sb) {
        out.push((
            sb,
            if path.is_empty() {
                "-".to_owned()
            } else {
                path.clone()
            },
        ));
    }
    match ar.node(t) {
        ANode::Var(_) => {}
        ANode::Lam(b) => {
            path.push('0');
            collect_sub_paths(ar, b, path, seen_sb, out);
            path.pop();
        }
        ANode::App(f, a) => {
            path.push('0');
            collect_sub_paths(ar, f, path, seen_sb, out);
            path.pop();
            path.push('1');
            collect_sub_paths(ar, a, path, seen_sb, out);
            path.pop();
        }
    }
}

/// Search for a Lean-verifiable `BBL MPL` (`MultiHolePairLoop(K)`) divergence certificate.
pub(crate) fn find_multi_pair_loop(t: &SchemeTerm) -> Option<BohmLoopCert> {
    let mut ar = Arena::new();
    let root = ar.intern_scheme(t);
    if !ar.is_lambda_i(root) {
        return None;
    }
    let body0 = ar.strip_lams(root);
    let mut law_cache: HashMap<u32, Option<(bool, usize)>> = HashMap::new();

    // Phase A: Direct root search (`pre_in = false`, `pre_steps = 0`, plus `3` on compact terms).
    let max_pre = if ar.sz(body0) <= 100 { 3 } else { 0 };
    let mut cur = body0;
    for pre_steps in 0..=max_pre {
        if pre_steps == 0 || pre_steps == 3 {
            let cfg = SearchCfg {
                pre_in: false,
                pre_steps,
                max_cands: 80,
                max_skip: 35,
                max_skip_sz: 1_500,
            };
            if let Some(cert) = ar.try_subterm(ar.strip_lams(cur), "-", &cfg, &mut law_cache) {
                return Some(cert);
            }
        }
        if pre_steps == max_pre {
            break;
        }
        cur = match ar.step_lo(cur) {
            Some(n) if ar.sz(n) <= 1_500 && !ar.over_cap() => n,
            _ => break,
        };
    }

    // Phase B: `step_in` subterm harvest on compact terms (closes `LID 545200425` = `B46_55`).
    if ar.sz(body0) <= 60 {
        let mut r_in = body0;
        let mut seen_global = HashSet::from([body0]);
        for pre_steps in 1..=8 {
            r_in = match ar.step_in(r_in) {
                Some(n) if ar.sz(n) <= 800 && !ar.over_cap() => n,
                _ => break,
            };
            let (mut subs, mut path) = (Vec::new(), String::new());
            collect_sub_paths(&ar, r_in, &mut path, &mut seen_global, &mut subs);
            subs.sort_by_key(|&(sb, _)| ar.sz(sb));
            let cfg = SearchCfg {
                pre_in: true,
                pre_steps,
                max_cands: 96,
                max_skip: 20,
                max_skip_sz: 1_200,
            };
            for (sb, sub_path) in subs.into_iter().take(8) {
                if ar.over_cap() {
                    break;
                }
                if let Some(cert) = ar.try_subterm(sb, &sub_path, &cfg, &mut law_cache) {
                    return Some(cert);
                }
            }
        }
    }
    None
}
