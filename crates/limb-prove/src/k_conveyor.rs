//! Multi-Slot Swap-Conveyor Realizability Certificate Synthesizer (`BKC`).
//!
//! Pure Rust, zero floats, `wasm32-unknown-unknown` compatible.
//! Emits the exact wire format verified by `lean/Theory/KConveyor.lean`.

use limb_codec::{Node, APP};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tm {
    Var(usize),
    HVar,
    AVar,
    SVar(usize),
    Lam(Box<Tm>),
    App(Box<Tm>, Box<Tm>),
}

impl Tm {
    fn from_nodes(tree: &[Node]) -> Option<Self> {
        fn go(tree: &[Node], idx: &mut usize, depth: u64) -> Option<Tm> {
            let n = *tree.get(*idx)?;
            *idx += 1;
            let d = depth.checked_add(n.k)?;
            let mut body = if n.v == APP {
                let f = go(tree, idx, d)?;
                if *idx != n.right {
                    return None;
                }
                Tm::App(Box::new(f), Box::new(go(tree, idx, d)?))
            } else {
                if n.v >= d {
                    return None;
                }
                Tm::Var((d - 1 - n.v) as usize)
            };
            for _ in 0..n.k {
                body = Tm::Lam(Box::new(body));
            }
            Some(body)
        }
        if tree.is_empty() {
            return None;
        }
        let mut idx = 0;
        let t = go(tree, &mut idx, 0)?;
        (idx == tree.len()).then_some(t)
    }
    fn to_blc(&self, out: &mut String) {
        match self {
            Tm::Var(i) => {
                for _ in 0..=*i {
                    out.push('1');
                }
                out.push('0');
            }
            Tm::Lam(b) => {
                out.push_str("00");
                b.to_blc(out);
            }
            Tm::App(f, a) => {
                out.push_str("01");
                f.to_blc(out);
                a.to_blc(out);
            }
            _ => {}
        }
    }
    fn blc_string(&self) -> String {
        let mut s = String::new();
        self.to_blc(&mut s);
        s
    }
    fn size(&self) -> usize {
        match self {
            Tm::Lam(b) => 1 + b.size(),
            Tm::App(f, a) => 1 + f.size() + a.size(),
            _ => 1,
        }
    }
    fn has_bvar(&self, k: usize) -> bool {
        match self {
            Tm::Var(i) => *i == k,
            Tm::Lam(b) => b.has_bvar(k + 1),
            Tm::App(f, a) => f.has_bvar(k) || a.has_bvar(k),
            _ => false,
        }
    }
    fn lift(&self, cut: usize) -> Tm {
        match self {
            Tm::Var(i) => Tm::Var(if *i < cut { *i } else { *i + 1 }),
            Tm::Lam(b) => Tm::Lam(Box::new(b.lift(cut + 1))),
            Tm::App(f, a) => Tm::App(Box::new(f.lift(cut)), Box::new(a.lift(cut))),
            o => o.clone(),
        }
    }
    fn unlift(&self, cut: usize) -> Tm {
        match self {
            Tm::Var(i) => Tm::Var(if *i < cut { *i } else { i.saturating_sub(1) }),
            Tm::Lam(b) => Tm::Lam(Box::new(b.unlift(cut + 1))),
            Tm::App(f, a) => Tm::App(Box::new(f.unlift(cut)), Box::new(a.unlift(cut))),
            o => o.clone(),
        }
    }
    fn lift0(&self, d: usize) -> Tm {
        (0..d).fold(self.clone(), |c, _| c.lift(0))
    }
    fn subst(&self, k: usize, u: &Tm) -> Tm {
        match self {
            Tm::Var(i) => {
                if *i < k {
                    Tm::Var(*i)
                } else if *i == k {
                    u.clone()
                } else {
                    Tm::Var(*i - 1)
                }
            }
            Tm::Lam(b) => Tm::Lam(Box::new(b.subst(k + 1, &u.lift(0)))),
            Tm::App(f, a) => Tm::App(Box::new(f.subst(k, u)), Box::new(a.subst(k, u))),
            o => o.clone(),
        }
    }
    fn subst_a(&self, u: &Tm, bd: usize) -> Tm {
        match self {
            Tm::AVar => u.lift0(bd),
            Tm::Lam(b) => Tm::Lam(Box::new(b.subst_a(u, bd + 1))),
            Tm::App(f, a) => Tm::App(Box::new(f.subst_a(u, bd)), Box::new(a.subst_a(u, bd))),
            o => o.clone(),
        }
    }
    fn abstract_a(&self, d: usize) -> Tm {
        match self {
            Tm::AVar => Tm::Var(d),
            Tm::Lam(b) => Tm::Lam(Box::new(b.abstract_a(d + 1))),
            Tm::App(f, a) => Tm::App(Box::new(f.abstract_a(d)), Box::new(a.abstract_a(d))),
            o => o.clone(),
        }
    }
    fn has_hvar(&self) -> bool {
        match self {
            Tm::HVar => true,
            Tm::Lam(b) => b.has_hvar(),
            Tm::App(f, a) => f.has_hvar() || a.has_hvar(),
            _ => false,
        }
    }
    fn is_concrete(&self) -> bool {
        match self {
            Tm::Var(_) => true,
            Tm::Lam(b) => b.is_concrete(),
            Tm::App(f, a) => f.is_concrete() && a.is_concrete(),
            _ => false,
        }
    }
    fn wrap_k(&self, p: usize) -> Tm {
        (0..p).fold(self.clone(), |c, _| Tm::Lam(Box::new(c.lift(0))))
    }
    fn strip_k(&self, p: usize) -> Option<Tm> {
        let mut cur = self.clone();
        for _ in 0..p {
            match cur {
                Tm::Lam(b) if !b.has_bvar(0) => {
                    let inner = b.unlift(0);
                    if inner.lift(0) != *b {
                        return None;
                    }
                    cur = inner;
                }
                _ => return None,
            }
        }
        Some(cur)
    }
}

fn wrap_l(l_body: &Tm, j: usize, x: &Tm) -> Tm {
    (0..j).fold(x.clone(), |c, _| l_body.subst(0, &c))
}
fn apply_args(hd: Tm, args: &[Tm]) -> Tm {
    args.iter()
        .fold(hd, |h, a| Tm::App(Box::new(h), Box::new(a.clone())))
}
fn push_apps<'a>(mut t: &'a Tm, stk: &mut Vec<&'a Tm>) -> &'a Tm {
    while let Tm::App(f, a) = t {
        stk.push(a);
        t = f;
    }
    stk.reverse();
    t
}
fn head_step(t: &Tm) -> Option<Tm> {
    if let Tm::App(f, a) = t {
        return match f.as_ref() {
            Tm::Lam(b) => Some(b.subst(0, a)),
            _ => head_step(f).map(|f2| Tm::App(Box::new(f2), a.clone())),
        };
    }
    None
}
fn head_step_path(t: &Tm, pref: &str) -> Option<(Tm, String)> {
    if let Tm::App(f, a) = t {
        return match f.as_ref() {
            Tm::Lam(b) => Some((b.subst(0, a), pref.to_string())),
            _ => head_step_path(f, &format!("{pref}0"))
                .map(|(f2, rp)| (Tm::App(Box::new(f2), a.clone()), rp)),
        };
    }
    None
}
fn beta_at(t: &Tm, path: &[bool]) -> Option<Tm> {
    match (path, t) {
        ([], Tm::App(f, a)) => {
            if let Tm::Lam(b) = f.as_ref() {
                Some(b.subst(0, a))
            } else {
                None
            }
        }
        ([false, r @ ..], Tm::Lam(b)) => beta_at(b, r).map(|b2| Tm::Lam(Box::new(b2))),
        ([false, r @ ..], Tm::App(f, a)) => {
            beta_at(f, r).map(|f2| Tm::App(Box::new(f2), a.clone()))
        }
        ([true, r @ ..], Tm::App(f, a)) => beta_at(a, r).map(|a2| Tm::App(f.clone(), Box::new(a2))),
        _ => None,
    }
}
fn check_beta_walk(src: &Tm, paths: &[String], tgt: &Tm) -> bool {
    let mut cur = src.clone();
    for ps in paths {
        let p: Vec<bool> = if ps == "-" {
            Vec::new()
        } else {
            ps.bytes().map(|b| b == b'1').collect()
        };
        let Some(nxt) = beta_at(&cur, &p) else {
            return false;
        };
        cur = nxt;
    }
    &cur == tgt
}

fn find_paths_to(src: &Tm, tgt: &Tm) -> Option<Vec<String>> {
    fn go(s: &Tm, t: &Tm, pref: &str, paths: &mut Vec<String>, budget: &mut usize) -> Option<Tm> {
        if *budget == 0 {
            return None;
        }
        *budget -= 1;
        if s == t {
            return Some(s.clone());
        }
        let (mut cur, mut steps) = (s.clone(), 0usize);
        while &cur != t && steps < 40 {
            let Tm::App(f, a) = &cur else { break };
            let Tm::Lam(b) = f.as_ref() else { break };
            if matches!(t, Tm::App(tf, _) if tf.as_ref() == f.as_ref()) {
                break;
            }
            paths.push(if pref.is_empty() {
                "-".to_string()
            } else {
                pref.to_string()
            });
            cur = b.subst(0, a);
            steps += 1;
            if cur.size() > 1024 {
                return None;
            }
        }
        if &cur == t {
            return Some(cur);
        }
        match (&cur, t) {
            (Tm::Lam(sb), Tm::Lam(tb)) => Some(Tm::Lam(Box::new(go(
                sb,
                tb,
                &format!("{pref}0"),
                paths,
                budget,
            )?))),
            (Tm::App(sf, sa), Tm::App(tf, ta)) => {
                let save = paths.len();
                if let (Some(f2), Some(a2)) = (
                    go(sf, tf, &format!("{pref}0"), paths, budget),
                    go(sa, ta, &format!("{pref}1"), paths, budget),
                ) {
                    let cand = Tm::App(Box::new(f2), Box::new(a2));
                    if &cand == t {
                        return Some(cand);
                    }
                }
                paths.truncate(save);
                let mut c = cur.clone();
                for _ in 0..40 {
                    let (nxt, rp) = head_step_path(&c, pref)?;
                    if nxt.size() > 1024 {
                        return None;
                    }
                    paths.push(if rp.is_empty() { "-".to_string() } else { rp });
                    c = nxt;
                    if &c == t {
                        return Some(c);
                    }
                    if std::mem::discriminant(&c) == std::mem::discriminant(t) {
                        let save2 = paths.len();
                        if let Some(r) = go(&c, t, pref, paths, budget) {
                            if &r == t {
                                return Some(r);
                            }
                        }
                        paths.truncate(save2);
                    }
                }
                None
            }
            _ => {
                let mut c = cur;
                for _ in 0..40 {
                    let (nxt, rp) = head_step_path(&c, pref)?;
                    if nxt.size() > 1024 {
                        return None;
                    }
                    paths.push(if rp.is_empty() { "-".to_string() } else { rp });
                    c = nxt;
                    if &c == t {
                        return Some(c);
                    }
                }
                None
            }
        }
    }
    let (mut paths, mut budget) = (Vec::new(), 4096);
    let res = go(src, tgt, "", &mut paths, &mut budget)?;
    (&res == tgt).then_some(paths)
}

fn fmt_paths(ps: &[String]) -> String {
    if ps.is_empty() {
        ".".to_string()
    } else {
        ps.join(",")
    }
}

/// Verified Multi-Slot Swap-Conveyor certificate (`BKC`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KConveyorCert {
    pub c_body_blc: String,
    pub g_body_blc: String,
    pub l_body_blc: String,
    pub h0_blc: String,
    pub p: usize,
    pub r: usize,
    pub q: usize,
    pub abs_k: usize,
    pub g_k: usize,
    pub c_k: usize,
    pub seed_k: usize,
    pub n0: usize,
    pub slot_paths: Vec<Vec<String>>,
    pub entry_k: usize,
    pub entry_paths: Vec<String>,
}

impl KConveyorCert {
    /// Emit exact wire line consumed by `Limb.Theory.KConveyor.verifyBlcKConveyorLine`.
    pub fn format_blc(&self, bits: &str) -> String {
        let slots = if self.slot_paths.is_empty() {
            ".".to_string()
        } else {
            self.slot_paths
                .iter()
                .map(|ps| fmt_paths(ps))
                .collect::<Vec<_>>()
                .join(";")
        };
        format!(
            "BKC {bits} {} {} {} {} {} {} {} {} {} {} {} {} {slots} {} {}",
            self.c_body_blc,
            self.g_body_blc,
            self.l_body_blc,
            self.h0_blc,
            self.p,
            self.r,
            self.q,
            self.abs_k,
            self.g_k,
            self.c_k,
            self.seed_k,
            self.n0,
            self.entry_k,
            fmt_paths(&self.entry_paths),
        )
    }
}

fn try_synth(t: &Tm, a_term: &Tm, w_body: &Tm, p: usize) -> Option<KConveyorCert> {
    let g_body = Tm::Lam(Box::new(Tm::App(
        Box::new(Tm::Var(1)),
        Box::new(Tm::Var(0).wrap_k(p)),
    )));
    let g_h = g_body.subst(0, &Tm::HVar);
    if head_step(&Tm::App(Box::new(g_h.clone()), Box::new(Tm::AVar)))
        != Some(Tm::App(Box::new(Tm::HVar), Box::new(Tm::AVar.wrap_k(p))))
    {
        return None;
    }
    let c_body = w_body.subst(0, &g_body);
    if !c_body.is_concrete() {
        return None;
    }
    let mut cur = Tm::App(
        Box::new(c_body.subst(0, &Tm::HVar)),
        Box::new(Tm::AVar.wrap_k(p)),
    );
    let mut found_c = None;
    for step in 1..=12 {
        cur = head_step(&cur)?;
        if cur.size() > 256 {
            return None;
        }
        let (mut q, mut tail) = (0usize, &cur);
        while let Tm::App(f, arg) = tail {
            if f.as_ref() == &g_h {
                q += 1;
                tail = arg;
            } else {
                break;
            }
        }
        if q >= 2 && !tail.has_hvar() {
            let l_body = tail.abstract_a(0);
            if l_body.is_concrete() {
                found_c = Some((step, q, l_body));
                break;
            }
        }
    }
    let (c_k, q, l_body) = found_c?;
    let mut abs_hit = None;
    for r in 1..=4 {
        let mut c = apply_args(
            l_body.subst(0, &Tm::AVar),
            &(0..r).map(Tm::SVar).collect::<Vec<_>>(),
        );
        for step in 1..=12 {
            let Some(nxt) = head_step(&c) else { break };
            if nxt.size() > 256 {
                break;
            }
            c = nxt;
            if c == Tm::AVar {
                abs_hit = Some((r, step));
                break;
            }
        }
        if abs_hit.is_some() {
            break;
        }
    }
    let (r, abs_k) = abs_hit?;
    let x1 = w_body.subst(0, a_term);
    let x2 = w_body.subst(0, &x1);
    let x3 = w_body.subst(0, &x2);
    let c_a = c_body.subst(0, &Tm::AVar);
    for h0 in [x2, x1, x3] {
        if h0.size() > 256 {
            continue;
        }
        let c_h0 = c_body.subst(0, &h0);
        let mut sc = Tm::App(Box::new(h0.clone()), Box::new(Tm::AVar.wrap_k(p)));
        let mut seed_hit = None;
        for step in 1..=40 {
            let Some(nxt) = head_step(&sc) else { break };
            if nxt.size() > 4096 {
                break;
            }
            sc = nxt;
            let mut stk = Vec::new();
            if push_apps(&sc, &mut stk) == &Tm::AVar && stk.len() >= 2 * r && stk.len() % r == 0 {
                let n0 = stk.len() / r;
                let mut slot_paths = Vec::with_capacity(n0);
                let mut ok = true;
                for j in 0..n0 {
                    let Some(ej) = stk[r * j].strip_k(p) else {
                        ok = false;
                        break;
                    };
                    let src = ej.subst_a(&wrap_l(&l_body, j, &Tm::AVar), 0);
                    let Some(ps) = find_paths_to(&src, &c_a) else {
                        ok = false;
                        break;
                    };
                    if !check_beta_walk(&src, &ps, &c_a) {
                        ok = false;
                        break;
                    }
                    slot_paths.push(ps);
                }
                if ok {
                    seed_hit = Some((step, n0, slot_paths));
                    break;
                }
            }
        }
        let Some((seed_k, n0, slot_paths)) = seed_hit else {
            continue;
        };
        let mut ec = t.clone();
        for estep in 0..=30 {
            let mut stk = Vec::new();
            if push_apps(&ec, &mut stk) == &h0 && !stk.is_empty() {
                if let Some(e_ent) = stk[0].strip_k(p) {
                    if let Some(entry_paths) = find_paths_to(&e_ent, &c_h0) {
                        if check_beta_walk(&e_ent, &entry_paths, &c_h0) {
                            return Some(KConveyorCert {
                                c_body_blc: c_body.blc_string(),
                                g_body_blc: g_body.blc_string(),
                                l_body_blc: l_body.blc_string(),
                                h0_blc: h0.blc_string(),
                                p,
                                r,
                                q,
                                abs_k,
                                g_k: 1,
                                c_k,
                                seed_k,
                                n0,
                                slot_paths,
                                entry_k: estep,
                                entry_paths,
                            });
                        }
                    }
                }
            }
            let Some(nxt) = head_step(&ec) else { break };
            if nxt.size() > 4096 {
                break;
            }
            ec = nxt;
        }
    }
    None
}

/// Synthesize a verified `BKC` Multi-Slot Swap-Conveyor certificate for `tree`.
pub fn find_k_conveyor_nodes(tree: &[Node]) -> Option<KConveyorCert> {
    let t = Tm::from_nodes(tree)?;
    let Tm::App(f, a) = &t else { return None };
    let Tm::Lam(fb) = f.as_ref() else { return None };
    let Tm::App(fv1, fv2) = fb.as_ref() else {
        return None;
    };
    if fv1.as_ref() != &Tm::Var(0) || fv2.as_ref() != &Tm::Var(0) {
        return None;
    }
    let Tm::Lam(ab) = a.as_ref() else { return None };
    let Tm::App(av, w_body) = ab.as_ref() else {
        return None;
    };
    if av.as_ref() != &Tm::Var(0) {
        return None;
    }
    (1..=2).find_map(|p| try_synth(&t, a, w_body, p))
}
