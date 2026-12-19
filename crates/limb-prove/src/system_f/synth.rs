use super::*;

fn h_key<T: Hash>(x: &T) -> u64 {
    let mut h = DefaultHasher::new();
    x.hash(&mut h);
    h.finish()
}

struct Synth<'a> {
    ar: &'a mut Arena,
    ops: &'a [TermOp],
    fuel: usize,
    steps: usize,
    limit: usize,
    use_cps: bool,
    failed: HashSet<u64>,
    scache: HashMap<u64, Option<(Deriv, TyId)>>,
}

impl<'a> Synth<'a> {
    fn tick(&mut self) -> bool {
        self.steps += 1;
        self.steps <= self.limit
    }
    fn cands(&mut self, delta: &[Kind], k: Kind, hint: Option<TyId>, push_hint: bool) -> Vec<TyId> {
        let mut out = Vec::new();
        if k != Kind::Star {
            for i in 0..delta.len() {
                if delta[delta.len() - 1 - i] == Kind::StarArr {
                    let v = self.ar.var(i);
                    out.push(v);
                }
            }
            return out;
        }
        if let Some(h) = hint {
            if push_hint {
                out.push(h);
            }
            let wh = self.ar.whnf(self.fuel, h);
            if let TyNode::Arr(_, cod) = self.ar.nodes[wh] {
                if !out.contains(&cod) {
                    out.push(cod);
                }
            }
        }
        for i in 0..delta.len() {
            if delta[delta.len() - 1 - i] == Kind::Star {
                let v = self.ar.var(i);
                if !out.contains(&v) {
                    out.push(v);
                }
                if i == 0 {
                    if self.use_cps {
                        for p in [1, 2, 5] {
                            let tp = self.ar.tpow(p, v);
                            if !out.contains(&tp) {
                                out.push(tp);
                            }
                        }
                        let (t2, t3) = (self.ar.tpow(2, v), self.ar.tpow(3, v));
                        for c in [self.ar.cps(t2), self.ar.cps(t3)] {
                            if !out.contains(&c) {
                                out.push(c);
                            }
                        }
                    } else {
                        let e = self.ar.endo(v);
                        if !out.contains(&e) {
                            out.push(e);
                        }
                    }
                }
            }
        }
        if !self.use_cps {
            let n = self.ar.nat();
            if !out.contains(&n) {
                out.push(n);
            }
        }
        let b = self.ar.mk(TyNode::Base);
        if !out.contains(&b) {
            out.push(b);
        }
        out
    }
    fn inst_to(
        &mut self,
        delta: &[Kind],
        d: Deriv,
        ty: TyId,
        exp: TyId,
        depth: usize,
    ) -> Option<Deriv> {
        if !self.tick() || self.ar.depth[ty] > MAX_TY_DEPTH {
            return None;
        }
        if self.ar.eq(self.fuel, ty, exp) {
            return Some(d);
        }
        if depth >= 2 {
            return None;
        }
        let wt = self.ar.whnf(self.fuel, ty);
        if let TyNode::All(k, body) = self.ar.nodes[wt] {
            for c in self.cands(delta, k, Some(exp), true) {
                if self.ar.depth[c] > MAX_CAND_DEPTH || self.ar.kind(delta, c) != Some(k) {
                    continue;
                }
                let sub = self.ar.subst(0, c, body);
                if let Some(r) = self.inst_to(
                    delta,
                    Deriv::TApp(Box::new(d.clone()), c),
                    sub,
                    exp,
                    depth + 1,
                ) {
                    return Some(r);
                }
            }
        }
        None
    }
    fn inst_for_app(
        &mut self,
        delta: &[Kind],
        d: Deriv,
        ty: TyId,
        target: TyId,
        depth: usize,
    ) -> Vec<(Deriv, TyId)> {
        let mut out = Vec::new();
        if !self.tick() || depth > 2 || self.ar.depth[ty] > MAX_TY_DEPTH {
            return out;
        }
        let wt = self.ar.whnf(self.fuel, ty);
        let n = self.ar.nodes[wt];
        match n {
            TyNode::Arr(dom, cod) if self.ar.eq(self.fuel, cod, target) => out.push((d, dom)),
            TyNode::All(k, body) => {
                for c in self.cands(delta, k, Some(target), true) {
                    if self.ar.depth[c] > MAX_CAND_DEPTH || self.ar.kind(delta, c) != Some(k) {
                        continue;
                    }
                    let sub = self.ar.subst(0, c, body);
                    out.extend(self.inst_for_app(
                        delta,
                        Deriv::TApp(Box::new(d.clone()), c),
                        sub,
                        target,
                        depth + 1,
                    ));
                    if out.len() >= 2 {
                        break;
                    }
                }
            }
            _ => {}
        }
        out
    }
    fn peel_hint(&mut self, delta: &[Kind], d: &Deriv, ty: TyId, hint: TyId) -> Vec<(Deriv, TyId)> {
        let mut out = vec![(d.clone(), ty)];
        if !self.tick() || self.ar.depth[ty] > MAX_TY_DEPTH || self.ar.depth[hint] > MAX_CAND_DEPTH
        {
            return out;
        }
        let wt = self.ar.whnf(self.fuel, ty);
        if let TyNode::All(Kind::Star, body) = self.ar.nodes[wt] {
            if self.ar.kind(delta, hint) == Some(Kind::Star) {
                let t1 = self.ar.subst(0, hint, body);
                if self.ar.depth[t1] <= MAX_TY_DEPTH {
                    out.push((Deriv::TApp(Box::new(d.clone()), hint), t1));
                }
            }
        }
        out
    }
    fn check_via_arg(
        &mut self,
        pos: usize,
        j: usize,
        delta: &[Kind],
        gamma: &[TyId],
        tn: TyId,
    ) -> Option<Deriv> {
        let (da, at) = self.synth(pos + j, delta, gamma)?;
        for (dai, ati) in self.peel_hint(delta, &da, at, tn) {
            let need = self.ar.arr(ati, tn);
            if let Some(df) = self.check(pos + 1, delta, gamma, need) {
                return Some(Deriv::App(Box::new(df), Box::new(dai)));
            }
        }
        None
    }
    fn check_direct(
        &mut self,
        pos: usize,
        delta: &[Kind],
        gamma: &[TyId],
        tn: TyId,
    ) -> Option<Deriv> {
        match self.ops[pos] {
            TermOp::Lam => match self.ar.nodes[tn] {
                TyNode::Arr(dom, cod) if self.ar.kind(delta, dom) == Some(Kind::Star) => {
                    let mut g = gamma.to_vec();
                    g.push(dom);
                    Some(Deriv::Lam(
                        dom,
                        Box::new(self.check(pos + 1, delta, &g, cod)?),
                    ))
                }
                _ => None,
            },
            TermOp::Var(i) => self.inst_to(
                delta,
                Deriv::Var,
                gamma.len().checked_sub(i + 1).map(|idx| gamma[idx])?,
                tn,
                0,
            ),
            TermOp::App(j) => {
                let a_app = matches!(self.ops[pos + j], TermOp::App(_));
                if a_app {
                    if let Some(d) = self.check_via_arg(pos, j, delta, gamma, tn) {
                        return Some(d);
                    }
                }
                if let Some((df, ft)) = self.synth(pos + 1, delta, gamma) {
                    for (dfi, dom) in self.inst_for_app(delta, df.clone(), ft, tn, 0) {
                        if let Some(da) = self.check(pos + j, delta, gamma, dom) {
                            return Some(Deriv::App(Box::new(dfi), Box::new(da)));
                        }
                    }
                    if let Some((da, at)) = self.synth(pos + j, delta, gamma) {
                        for (dai, ati) in self.peel_hint(delta, &da, at, tn) {
                            if let Some((dfi, rt)) = self.apply_synth(delta, df.clone(), ft, ati, 0)
                            {
                                if let Some(di) = self.inst_to(
                                    delta,
                                    Deriv::App(Box::new(dfi), Box::new(dai)),
                                    rt,
                                    tn,
                                    0,
                                ) {
                                    return Some(di);
                                }
                            }
                        }
                    }
                }
                if !a_app {
                    self.check_via_arg(pos, j, delta, gamma, tn)
                } else {
                    None
                }
            }
        }
    }
    fn check(&mut self, pos: usize, delta: &[Kind], gamma: &[TyId], target: TyId) -> Option<Deriv> {
        if !self.tick() || self.ar.depth[target] > MAX_TY_DEPTH {
            return None;
        }
        let key = h_key(&(pos, delta, gamma, target));
        if self.failed.contains(&key) {
            return None;
        }
        let tn = self.ar.whnf(self.fuel, target);
        let res = if let TyNode::All(k, body) = self.ar.nodes[tn] {
            let direct = !matches!(self.ops[pos], TermOp::Lam)
                && matches!(self.ar.nodes[body], TyNode::Arr(_, _));
            if direct {
                if let Some(d) = self.check_direct(pos, delta, gamma, tn) {
                    return Some(d);
                }
            }
            let mut d2 = delta.to_vec();
            d2.push(k);
            let g2: Vec<TyId> = gamma.iter().map(|&t| self.ar.lift(0, t)).collect();
            self.check(pos, &d2, &g2, body)
                .map(|db| Deriv::TAbs(k, Box::new(db)))
                .or_else(|| {
                    if !direct && !matches!(self.ops[pos], TermOp::Lam) {
                        self.check_direct(pos, delta, gamma, tn)
                    } else {
                        None
                    }
                })
        } else {
            self.check_direct(pos, delta, gamma, tn)
        };
        if res.is_none() && self.steps <= self.limit {
            self.failed.insert(key);
        }
        res
    }
    fn probe(
        &mut self,
        pos: usize,
        delta: &[Kind],
        gamma: &[TyId],
        cands: &[TyId],
    ) -> Option<(Deriv, TyId)> {
        let (saved, slice) = (self.limit, if self.use_cps { 1200 } else { 250 });
        for &c in cands {
            if self.ar.kind(delta, c) != Some(Kind::Star) {
                continue;
            }
            self.limit = (self.steps + slice).min(saved);
            let hit = self.check(pos, delta, gamma, c);
            self.limit = saved;
            if let Some(d) = hit {
                return Some((d, c));
            }
            if self.steps >= saved {
                break;
            }
        }
        None
    }
    fn synth(&mut self, pos: usize, delta: &[Kind], gamma: &[TyId]) -> Option<(Deriv, TyId)> {
        if !self.tick() {
            return None;
        }
        if gamma.is_empty() && !delta.is_empty() {
            return self.synth(pos, &[], &[]);
        }
        let key = h_key(&(pos, delta, gamma));
        if let Some(cached) = self.scache.get(&key) {
            return cached.clone();
        }
        let res = match self.ops[pos] {
            TermOp::Var(i) => gamma
                .len()
                .checked_sub(i + 1)
                .map(|idx| (Deriv::Var, gamma[idx])),
            TermOp::Lam => {
                let cs = lam_cands(self.ar, self.use_cps);
                self.probe(pos, delta, gamma, &cs)
            }
            TermOp::App(j) => {
                let mut found = None;
                if let Some((df, ft)) = self.synth(pos + 1, delta, gamma) {
                    if let Some((da, at)) = self.synth(pos + j, delta, gamma) {
                        let mut peeled = vec![(da.clone(), at)];
                        let wa = self.ar.whnf(self.fuel, at);
                        if let TyNode::All(k, body) = self.ar.nodes[wa] {
                            for c in self.cands(delta, k, None, false).into_iter().take(4) {
                                if self.ar.kind(delta, c) == Some(k) {
                                    let t1 = self.ar.subst(0, c, body);
                                    if self.ar.depth[t1] <= MAX_TY_DEPTH {
                                        peeled.push((Deriv::TApp(Box::new(da.clone()), c), t1));
                                    }
                                }
                            }
                        }
                        for (dai, ati) in peeled {
                            if let Some((dfi, cod)) =
                                self.apply_synth(delta, df.clone(), ft, ati, 0)
                            {
                                found = Some((Deriv::App(Box::new(dfi), Box::new(dai)), cod));
                                break;
                            }
                        }
                    }
                    if found.is_none() {
                        let wf = self.ar.whnf(self.fuel, ft);
                        if let TyNode::Arr(dom, cod) = self.ar.nodes[wf] {
                            if let Some(da) = self.check(pos + j, delta, gamma, dom) {
                                found = Some((Deriv::App(Box::new(df), Box::new(da)), cod));
                            }
                        }
                    }
                }
                if found.is_none() {
                    let cs = app_cands(self.ar, self.use_cps);
                    found = self.probe(pos, delta, gamma, &cs);
                }
                found
            }
        };
        if self.steps <= self.limit {
            self.scache.insert(key, res.clone());
        }
        res
    }
    fn apply_synth(
        &mut self,
        delta: &[Kind],
        d: Deriv,
        ft: TyId,
        at: TyId,
        depth: usize,
    ) -> Option<(Deriv, TyId)> {
        if !self.tick() || depth > 2 || self.ar.depth[ft] > MAX_TY_DEPTH {
            return None;
        }
        let wf = self.ar.whnf(self.fuel, ft);
        let n = self.ar.nodes[wf];
        match n {
            TyNode::Arr(dom, cod) if self.ar.eq(self.fuel, dom, at) => Some((d, cod)),
            TyNode::All(k, body) => {
                for c in self.cands(delta, k, Some(at), false) {
                    if self.ar.depth[c] > MAX_CAND_DEPTH || self.ar.kind(delta, c) != Some(k) {
                        continue;
                    }
                    let sub = self.ar.subst(0, c, body);
                    if let Some(r) = self.apply_synth(
                        delta,
                        Deriv::TApp(Box::new(d.clone()), c),
                        sub,
                        at,
                        depth + 1,
                    ) {
                        return Some(r);
                    }
                }
                None
            }
            _ => None,
        }
    }
}

fn lam_cands(ar: &mut Arena, use_cps: bool) -> Vec<TyId> {
    if !use_cps {
        let (n, an) = (ar.nat(), ar.arr_nat());
        let aan = ar.arr(an, an);
        return vec![n, an, aan];
    }
    let v0 = ar.var(0);
    let t2 = ar.tpow(2, v0);
    let h0 = ar.all(Kind::Star, t2);
    let (hh, w4, w6) = (ar.hh(), ar.wm(4), ar.wm(6));
    let (cw4, cw6) = (ar.cps(w4), ar.cps(w6));
    vec![h0, ar.arr(hh, cw4), ar.arr(w4, cw6)]
}
fn app_cands(ar: &mut Arena, use_cps: bool) -> Vec<TyId> {
    if !use_cps {
        return vec![ar.arr_nat(), ar.nat()];
    }
    let (hh, w4, w6) = (ar.hh(), ar.wm(4), ar.wm(6));
    vec![hh, ar.cps(w4), ar.cps(w6)]
}
pub(super) fn try_system_f(ar: &mut Arena, ops: &[TermOp], fuel: usize) -> Option<Deriv> {
    if let Some(d) = try_stlc(ar, ops) {
        return Some(d);
    }
    let v0 = ar.var(0);
    let e0 = ar.endo(v0);
    let ee0 = ar.endo(e0);
    let ee_e = ar.arr(ee0, e0);
    let (fd, fc) = (ar.all(Kind::Star, ee_e), ar.all(Kind::Star, e0));
    for target in [ar.arr_nat(), ar.nat(), ar.arr(fd, fc)] {
        let mut s = Synth {
            ar,
            ops,
            fuel,
            steps: 0,
            limit: 600,
            use_cps: false,
            failed: HashSet::new(),
            scache: HashMap::new(),
        };
        if let Some(d) = s.check(0, &[], &[], target) {
            return Some(d);
        }
    }
    if ops.windows(5).any(|w| {
        matches!(
            w,
            [
                TermOp::Lam,
                TermOp::Lam,
                TermOp::App(_),
                TermOp::Var(0),
                TermOp::Lam
            ]
        )
    }) {
        let (hh, w4, w6) = (ar.hh(), ar.wm(4), ar.wm(6));
        let t2 = ar.tpow(2, v0);
        let h0 = ar.all(Kind::Star, t2);
        for target in [hh, ar.cps(w4), ar.cps(w6), h0] {
            let mut s = Synth {
                ar,
                ops,
                fuel,
                steps: 0,
                limit: 5000,
                use_cps: true,
                failed: HashSet::new(),
                scache: HashMap::new(),
            };
            if let Some(d) = s.check(0, &[], &[], target) {
                return Some(d);
            }
        }
    }
    None
}
