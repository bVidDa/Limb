//! Abstract Krivine Pushdown System (`post*` Direct-ε) Synthesizer (`BPDS`).
//!
//! Pure Rust, zero floats, `wasm32-unknown-unknown` compatible.
//! Event-driven Bouajjani–Esparza–Maler `post*` saturation + forward bisimulation
//! NFA minimization. Emits the exact wire format verified by `lean/Theory/KrivinePds.lean`.

use limb_codec::{Node, APP};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Tm {
    Var(usize),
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
        }
    }
    fn blc_string(&self) -> String {
        let mut s = String::new();
        self.to_blc(&mut s);
        s
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Op {
    Var(usize),
    Lam {
        bid: usize,
        bmap: Vec<Option<usize>>,
    },
    App {
        fid: usize,
        fmap: Vec<usize>,
        aid: usize,
        amap: Vec<usize>,
    },
}

impl Op {
    fn kind_tag(&self) -> u8 {
        match self {
            Op::Var(_) => 1,
            Op::Lam { .. } => 2,
            Op::App { .. } => 3,
        }
    }
}

struct CompiledDag {
    root: usize,
    asts: Vec<Tm>,
    fvs: Vec<Vec<usize>>,
    ops: Vec<Op>,
    arities: Vec<usize>,
    is_k: Vec<bool>,
}

fn compile_fvs(t: &Tm) -> CompiledDag {
    fn go(
        tm: &Tm,
        asts: &mut Vec<Tm>,
        fvs: &mut Vec<Vec<usize>>,
        ops: &mut Vec<Op>,
        memo: &mut HashMap<Tm, usize>,
    ) -> usize {
        if let Some(&id) = memo.get(tm) {
            return id;
        }
        let id = match tm {
            Tm::Var(i) => {
                let idx = ops.len();
                asts.push(tm.clone());
                fvs.push(vec![*i]);
                ops.push(Op::Var(*i));
                idx
            }
            Tm::Lam(b) => {
                let bid = go(b, asts, fvs, ops, memo);
                let bfv = fvs[bid].clone();
                let mut fv: Vec<usize> = bfv.iter().filter(|&&v| v > 0).map(|&v| v - 1).collect();
                fv.sort_unstable();
                fv.dedup();
                let pos: HashMap<usize, usize> =
                    fv.iter().enumerate().map(|(i, &v)| (v, i)).collect();
                let bmap = bfv
                    .iter()
                    .map(|&v| if v == 0 { None } else { Some(pos[&(v - 1)]) })
                    .collect();
                let idx = ops.len();
                asts.push(tm.clone());
                fvs.push(fv);
                ops.push(Op::Lam { bid, bmap });
                idx
            }
            Tm::App(f, a) => {
                let fid = go(f, asts, fvs, ops, memo);
                let aid = go(a, asts, fvs, ops, memo);
                let ffv = fvs[fid].clone();
                let afv = fvs[aid].clone();
                let mut fv = ffv.clone();
                fv.extend_from_slice(&afv);
                fv.sort_unstable();
                fv.dedup();
                let pos: HashMap<usize, usize> =
                    fv.iter().enumerate().map(|(i, &v)| (v, i)).collect();
                let fmap = ffv.iter().map(|v| pos[v]).collect();
                let amap = afv.iter().map(|v| pos[v]).collect();
                let idx = ops.len();
                asts.push(tm.clone());
                fvs.push(fv);
                ops.push(Op::App {
                    fid,
                    fmap,
                    aid,
                    amap,
                });
                idx
            }
        };
        memo.insert(tm.clone(), id);
        id
    }
    let (mut asts, mut fvs, mut ops, mut memo) =
        (Vec::new(), Vec::new(), Vec::new(), HashMap::new());
    let root = go(t, &mut asts, &mut fvs, &mut ops, &mut memo);
    let (mut arities, mut is_k) = (vec![0usize; ops.len()], vec![false; ops.len()]);
    for i in 0..ops.len() {
        if let Op::Lam { bid, bmap } = &ops[i] {
            arities[i] = 1 + arities[*bid];
            is_k[i] = !bmap.iter().any(Option::is_none);
        }
    }
    CompiledDag {
        root,
        asts,
        fvs,
        ops,
        arities,
        is_k,
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TagMode {
    Kind,
    KindArity,
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum TrEnvItem {
    Free,
    Tag(u8, usize, bool),
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum TrVal {
    Free,
    Node(usize, Vec<TrEnvItem>),
}
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum CloVal {
    Free,
    Node(usize, Vec<TrVal>),
}

fn tr_of_clo(dag: &CompiledDag, clo: &CloVal, mode: TagMode) -> TrVal {
    match clo {
        CloVal::Free => TrVal::Free,
        CloVal::Node(nid, env) => TrVal::Node(
            *nid,
            env.iter()
                .map(|e| match e {
                    TrVal::Free => TrEnvItem::Free,
                    TrVal::Node(en, _) => match mode {
                        TagMode::Kind => TrEnvItem::Tag(dag.ops[*en].kind_tag(), 0, false),
                        TagMode::KindArity => {
                            TrEnvItem::Tag(dag.ops[*en].kind_tag(), dag.arities[*en], dag.is_k[*en])
                        }
                    },
                })
                .collect(),
        ),
    }
}

/// Verified `BPDS` Abstract Krivine Pushdown System certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KrivinePdsCert {
    pub asts_blc: Vec<String>,
    pub fvs: Vec<Vec<usize>>,
    pub ops_str: Vec<String>,
    pub root: usize,
    pub root_cid: usize,
    pub clos: Vec<(usize, Vec<usize>)>,
    pub clo_tr: Vec<usize>,
    pub clo_state: Vec<usize>,
    pub pool: Vec<Vec<usize>>,
    pub num_states: usize,
    pub eps: Vec<Vec<usize>>,
    pub trans: Vec<Vec<(usize, usize)>>,
    pub lam_reach: Vec<Vec<usize>>,
    pub app_next: Vec<(usize, usize)>,
    pub lam_free: Vec<Option<usize>>,
    pub lam_pops: Vec<Vec<(usize, usize)>>,
}

fn fmt_nat_list(xs: &[usize]) -> String {
    if xs.is_empty() {
        ".".to_string()
    } else {
        xs.iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join(",")
    }
}
fn fmt_opt_nat_list(xs: &[Option<usize>]) -> String {
    if xs.is_empty() {
        ".".to_string()
    } else {
        xs.iter()
            .map(|o| o.map_or_else(|| "-".to_string(), |v| v.to_string()))
            .collect::<Vec<_>>()
            .join(",")
    }
}
fn fmt_pair_list(xs: &[(usize, usize)]) -> String {
    if xs.is_empty() {
        ".".to_string()
    } else {
        xs.iter()
            .map(|(a, b)| format!("{a}.{b}"))
            .collect::<Vec<_>>()
            .join(",")
    }
}
fn fmt_semi<T, F: Fn(&T) -> String>(xs: &[T], f: F) -> String {
    if xs.is_empty() {
        ".".to_string()
    } else {
        xs.iter().map(f).collect::<Vec<_>>().join(";")
    }
}

impl KrivinePdsCert {
    /// Emit exact wire line consumed by `Limb.Theory.KrivinePds.verifyBlcKrivinePdsLine`.
    pub fn format_blc(&self, bits: &str) -> String {
        format!(
            "BPDS {bits} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            fmt_semi(&self.asts_blc, Clone::clone),
            fmt_semi(&self.fvs, |v| fmt_nat_list(v)),
            fmt_semi(&self.ops_str, Clone::clone),
            self.root,
            self.root_cid,
            fmt_semi(&self.clos, |(n, e)| format!("{n}:{}", fmt_nat_list(e))),
            fmt_nat_list(&self.clo_tr),
            fmt_nat_list(&self.clo_state),
            fmt_semi(&self.pool, |v| fmt_nat_list(v)),
            self.num_states,
            fmt_semi(&self.eps, |v| fmt_nat_list(v)),
            fmt_semi(&self.trans, |v| fmt_pair_list(v)),
            fmt_semi(&self.lam_reach, |v| fmt_nat_list(v)),
            fmt_semi(&self.app_next, |(a, b)| format!("{a}.{b}")),
            fmt_opt_nat_list(&self.lam_free),
            fmt_semi(&self.lam_pops, |v| fmt_pair_list(v)),
        )
    }
}

type BisimOut = (
    HashMap<usize, usize>,
    usize,
    HashMap<usize, Vec<usize>>,
    HashMap<usize, Vec<(usize, usize)>>,
);

fn minimize_forward_bisim(
    active: &[usize],
    eps_adj: &[HashSet<usize>],
    trans: &[HashSet<(usize, usize)>],
    ne: &[bool],
) -> BisimOut {
    let s_set: HashSet<usize> = active.iter().copied().collect();
    let mut eps_r = HashMap::with_capacity(active.len());
    let mut tr_r = HashMap::with_capacity(active.len());
    for &s in active {
        let mut es: Vec<usize> = eps_adj[s]
            .iter()
            .copied()
            .filter(|&v| v != s && s_set.contains(&v))
            .collect();
        es.sort_unstable();
        eps_r.insert(s, es);
        let mut ts: Vec<(usize, usize)> = trans[s]
            .iter()
            .copied()
            .filter(|&(_, v)| s_set.contains(&v) && ne[v])
            .collect();
        ts.sort_unstable();
        tr_r.insert(s, ts);
    }
    let mut cls: HashMap<usize, usize> = active.iter().map(|&s| (s, usize::from(s != 0))).collect();
    let mut num_cls = if active.len() > 1 { 2 } else { 1 };
    loop {
        let mut sig_to_id = HashMap::new();
        let mut new_cls = HashMap::with_capacity(active.len());
        for &s in active {
            let sig = if s == 0 {
                (true, Vec::new(), Vec::new())
            } else {
                let c = cls[&s];
                let mut e_sig: Vec<usize> = eps_r[&s]
                    .iter()
                    .map(|v| cls[v])
                    .filter(|&vc| vc != c)
                    .collect();
                e_sig.sort_unstable();
                e_sig.dedup();
                let mut t_sig: Vec<(usize, usize)> =
                    tr_r[&s].iter().map(|&(a, v)| (a, cls[&v])).collect();
                t_sig.sort_unstable();
                t_sig.dedup();
                (false, e_sig, t_sig)
            };
            let next_id = sig_to_id.len();
            new_cls.insert(s, *sig_to_id.entry(sig).or_insert(next_id));
        }
        if sig_to_id.len() == num_cls {
            break;
        }
        num_cls = sig_to_id.len();
        cls = new_cls;
    }
    let z = cls[&0];
    if z != 0 {
        for v in cls.values_mut() {
            if *v == 0 {
                *v = z;
            } else if *v == z {
                *v = 0;
            }
        }
    }
    (cls, num_cls, eps_r, tr_r)
}

fn run_saturation(
    dag: &CompiledDag,
    mode: TagMode,
    max_clos: usize,
    max_edges: usize,
) -> Option<KrivinePdsCert> {
    if !dag.fvs[dag.root].is_empty() {
        return None;
    }
    let s_init = 0usize;
    let (mut eps_adj, mut rev_eps) = (vec![HashSet::new()], vec![HashSet::new()]);
    let (mut trans, mut rev_trans) = (vec![HashSet::new()], vec![HashSet::new()]);
    let (mut ne, mut lam_reach, mut state_clos) =
        (vec![true], vec![HashSet::new()], vec![HashSet::new()]);
    let (mut clo_to_id, mut id_to_clo): (HashMap<CloVal, usize>, Vec<CloVal>) =
        (HashMap::new(), Vec::new());
    let (mut tr_to_id, mut id_to_tr) = (HashMap::from([(TrVal::Free, 0)]), vec![TrVal::Free]);
    let mut clo_to_state: HashMap<usize, usize> = HashMap::new();
    let mut pool: HashMap<usize, HashSet<usize>> = HashMap::new();
    let mut var_wait: HashMap<usize, HashSet<usize>> = HashMap::new();
    let mut fired_clo = HashSet::new();
    let mut app_next_map: HashMap<usize, (usize, usize)> = HashMap::new();
    let mut lam_free_map: HashMap<usize, usize> = HashMap::new();
    let mut lam_pops_map: HashMap<usize, BTreeMap<usize, usize>> = HashMap::new();
    let mut edge_count = 0usize;
    let mut q_fire: VecDeque<(usize, usize)> = VecDeque::new();
    let (mut q_ne, mut q_eps, mut q_trans, mut q_lr, mut q_pool) = (
        VecDeque::new(),
        VecDeque::new(),
        VecDeque::new(),
        VecDeque::new(),
        VecDeque::new(),
    );

    let intern_tr = |tr: TrVal, m: &mut HashMap<TrVal, usize>, v: &mut Vec<TrVal>| {
        if let Some(&r) = m.get(&tr) {
            return r;
        }
        let r = v.len();
        m.insert(tr.clone(), r);
        v.push(tr);
        r
    };
    let intern_clo = |c: CloVal, m: &mut HashMap<CloVal, usize>, v: &mut Vec<CloVal>| {
        if let Some(&r) = m.get(&c) {
            return r;
        }
        let r = v.len();
        m.insert(c.clone(), r);
        v.push(c);
        r
    };
    macro_rules! get_p {
        ($cid:expr) => {{
            let cid_v: usize = $cid;
            if let Some(&s) = clo_to_state.get(&cid_v) {
                s
            } else {
                let s = eps_adj.len();
                eps_adj.push(HashSet::new());
                rev_eps.push(HashSet::new());
                trans.push(HashSet::new());
                rev_trans.push(HashSet::new());
                ne.push(false);
                lam_reach.push(HashSet::new());
                state_clos.push(HashSet::new());
                clo_to_state.insert(cid_v, s);
                state_clos[s].insert(cid_v);
                s
            }
        }};
    }
    macro_rules! add_eps {
        ($u:expr, $v:expr) => {{
            let (u_v, v_v): (usize, usize) = ($u, $v);
            if u_v != v_v && eps_adj[u_v].insert(v_v) {
                rev_eps[v_v].insert(u_v);
                edge_count += 1;
                q_eps.push_back((u_v, v_v));
            }
        }};
    }
    macro_rules! add_trans {
        ($u:expr, $a:expr, $v:expr) => {{
            let (u_v, a_v, v_v): (usize, usize, usize) = ($u, $a, $v);
            if trans[u_v].insert((a_v, v_v)) {
                rev_trans[v_v].insert((u_v, a_v));
                edge_count += 1;
                q_trans.push_back((u_v, a_v, v_v));
            }
        }};
    }
    macro_rules! mark_ne {
        ($u:expr) => {{
            let u_v: usize = $u;
            if !ne[u_v] {
                ne[u_v] = true;
                q_ne.push_back(u_v);
            }
        }};
    }
    macro_rules! add_lr {
        ($l:expr, $s:expr) => {{
            let (l_v, s_v): (usize, usize) = ($l, $s);
            if lam_reach[s_v].insert(l_v) {
                q_lr.push_back((l_v, s_v));
            }
        }};
    }
    macro_rules! reg_pool {
        ($cid:expr) => {{
            let cid_v: usize = $cid;
            let trid = intern_tr(
                tr_of_clo(dag, &id_to_clo[cid_v], mode),
                &mut tr_to_id,
                &mut id_to_tr,
            );
            if pool.entry(trid).or_default().insert(cid_v) {
                q_pool.push_back((trid, cid_v));
            }
            trid
        }};
    }
    macro_rules! fire_pop {
        ($l:expr, $atrid:expr, $s2:expr) => {{
            let (l_v, a_v, s2_v): (usize, usize, usize) = ($l, $atrid, $s2);
            let CloVal::Node(nid, env) = id_to_clo[l_v].clone() else {
                return None;
            };
            let Op::Lam { bid, bmap } = &dag.ops[nid] else {
                return None;
            };
            let atr = id_to_tr[a_v].clone();
            let benv = bmap
                .iter()
                .map(|m| m.map_or_else(|| atr.clone(), |idx| env[idx].clone()))
                .collect();
            let bcid = intern_clo(CloVal::Node(*bid, benv), &mut clo_to_id, &mut id_to_clo);
            lam_pops_map.entry(l_v).or_default().insert(a_v, bcid);
            add_eps!(get_p!(bcid), s2_v);
        }};
    }

    let free_cid = intern_clo(CloVal::Free, &mut clo_to_id, &mut id_to_clo);
    let root_cid = intern_clo(
        CloVal::Node(dag.root, Vec::new()),
        &mut clo_to_id,
        &mut id_to_clo,
    );
    reg_pool!(root_cid);
    add_eps!(get_p!(root_cid), s_init);

    while !(q_eps.is_empty()
        && q_trans.is_empty()
        && q_ne.is_empty()
        && q_lr.is_empty()
        && q_pool.is_empty()
        && q_fire.is_empty())
    {
        if id_to_clo.len() > max_clos || edge_count > max_edges {
            return None;
        }
        while let Some((cid, v)) = q_fire.pop_front() {
            if !fired_clo.insert(cid) {
                continue;
            }
            let CloVal::Node(nid, env) = id_to_clo[cid].clone() else {
                return None;
            };
            match &dag.ops[nid] {
                Op::App {
                    fid,
                    fmap,
                    aid,
                    amap,
                } => {
                    let fcid = intern_clo(
                        CloVal::Node(*fid, fmap.iter().map(|&i| env[i].clone()).collect()),
                        &mut clo_to_id,
                        &mut id_to_clo,
                    );
                    let acid = intern_clo(
                        CloVal::Node(*aid, amap.iter().map(|&i| env[i].clone()).collect()),
                        &mut clo_to_id,
                        &mut id_to_clo,
                    );
                    let atrid = reg_pool!(acid);
                    app_next_map.insert(cid, (fcid, acid));
                    add_trans!(get_p!(fcid), atrid, v);
                }
                Op::Var(_) => {
                    let tr = env[0].clone();
                    if tr == TrVal::Free {
                        return None;
                    }
                    let trid = intern_tr(tr, &mut tr_to_id, &mut id_to_tr);
                    var_wait.entry(trid).or_default().insert(cid);
                    if let Some(vs) = pool.get(&trid).cloned() {
                        for vcid in vs {
                            if vcid == free_cid {
                                return None;
                            }
                            add_eps!(get_p!(vcid), v);
                        }
                    }
                }
                Op::Lam { .. } => add_lr!(cid, v),
            }
        }
        while let Some((u, v)) = q_eps.pop_front() {
            if ne[v] {
                mark_ne!(u);
            }
            for l in lam_reach[u].iter().copied().collect::<Vec<_>>() {
                add_lr!(l, v);
            }
        }
        while let Some((u, atrid, v)) = q_trans.pop_front() {
            if ne[v] {
                mark_ne!(u);
                for l in lam_reach[u].iter().copied().collect::<Vec<_>>() {
                    fire_pop!(l, atrid, v);
                }
            }
        }
        while let Some(v) = q_ne.pop_front() {
            for u in rev_eps[v].iter().copied().collect::<Vec<_>>() {
                mark_ne!(u);
            }
            for (u, atrid) in rev_trans[v].iter().copied().collect::<Vec<_>>() {
                mark_ne!(u);
                for l in lam_reach[u].iter().copied().collect::<Vec<_>>() {
                    fire_pop!(l, atrid, v);
                }
            }
            for cid in state_clos[v].iter().copied().collect::<Vec<_>>() {
                if !fired_clo.contains(&cid) {
                    q_fire.push_back((cid, v));
                }
            }
        }
        while let Some((l, s)) = q_lr.pop_front() {
            if s == s_init {
                reg_pool!(free_cid);
                let CloVal::Node(nid, env) = id_to_clo[l].clone() else {
                    return None;
                };
                let Op::Lam { bid, bmap } = &dag.ops[nid] else {
                    return None;
                };
                let benv = bmap
                    .iter()
                    .map(|m| m.map_or(TrVal::Free, |idx| env[idx].clone()))
                    .collect();
                let bcid = intern_clo(CloVal::Node(*bid, benv), &mut clo_to_id, &mut id_to_clo);
                lam_free_map.insert(l, bcid);
                add_eps!(get_p!(bcid), s_init);
            }
            for v in eps_adj[s].iter().copied().collect::<Vec<_>>() {
                add_lr!(l, v);
            }
            for (atrid, s2) in trans[s].iter().copied().collect::<Vec<_>>() {
                if ne[s2] {
                    fire_pop!(l, atrid, s2);
                }
            }
        }
        while let Some((trid, vcid)) = q_pool.pop_front() {
            if let Some(vars) = var_wait.get(&trid).cloned() {
                for var_cid in vars {
                    if vcid == free_cid {
                        return None;
                    }
                    add_eps!(get_p!(vcid), get_p!(var_cid));
                }
            }
        }
    }

    let mut active_set: BTreeSet<usize> = fired_clo.iter().copied().collect();
    for &(_, acid) in app_next_map.values() {
        active_set.insert(acid);
    }
    if active_set.contains(&free_cid) {
        return None;
    }
    let active_cids: Vec<usize> = active_set.into_iter().collect();
    let cid_remap: HashMap<usize, usize> = active_cids
        .iter()
        .enumerate()
        .map(|(n, &o)| (o, n))
        .collect();
    let mut used_states: HashSet<usize> = HashSet::from([0]);
    for &old in &active_cids {
        used_states.insert(clo_to_state[&old]);
    }
    let active_states: Vec<usize> = (0..eps_adj.len())
        .filter(|&s| ne[s] || used_states.contains(&s))
        .collect();
    if active_states.first().copied() != Some(0) {
        return None;
    }

    let (cls, num_states, eps_r, tr_r) =
        minimize_forward_bisim(&active_states, &eps_adj, &trans, &ne);
    let mut eps_new: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); num_states];
    let mut trans_new: Vec<BTreeSet<(usize, usize)>> = vec![BTreeSet::new(); num_states];
    for &s in &active_states {
        let u = cls[&s];
        for &v in &eps_r[&s] {
            let w = cls[&v];
            if w != u {
                eps_new[u].insert(w);
            }
        }
        for &(a, v) in &tr_r[&s] {
            trans_new[u].insert((a, cls[&v]));
        }
    }
    let eps: Vec<Vec<usize>> = eps_new
        .iter()
        .map(|s| s.iter().copied().collect())
        .collect();
    let trans_out: Vec<Vec<(usize, usize)>> = trans_new
        .iter()
        .map(|s| s.iter().copied().collect())
        .collect();

    let mut lr_sets: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); num_states];
    for &old in &active_cids {
        if let CloVal::Node(nid, _) = &id_to_clo[old] {
            if matches!(dag.ops[*nid], Op::Lam { .. }) {
                let (ncid, s0) = (cid_remap[&old], cls[&clo_to_state[&old]]);
                if lr_sets[s0].insert(ncid) {
                    let mut stk = vec![s0];
                    while let Some(u) = stk.pop() {
                        for &v in &eps[u] {
                            if lr_sets[v].insert(ncid) {
                                stk.push(v);
                            }
                        }
                    }
                }
            }
        }
    }
    let lam_reach_out: Vec<Vec<usize>> = lr_sets
        .iter()
        .map(|s| s.iter().copied().collect())
        .collect();

    let mut pool_out = vec![Vec::new(); id_to_tr.len()];
    for (&trid, cset) in &pool {
        if trid == 0 {
            continue;
        }
        let mut v: Vec<usize> = cset
            .iter()
            .filter_map(|c| cid_remap.get(c).copied())
            .collect();
        v.sort_unstable();
        v.dedup();
        pool_out[trid] = v;
    }

    let (mut clos_out, mut clo_tr_out, mut clo_state_out) = (Vec::new(), Vec::new(), Vec::new());
    let (mut app_next_out, mut lam_free_out, mut lam_pops_out) =
        (Vec::new(), Vec::new(), Vec::new());
    for &old in &active_cids {
        let CloVal::Node(nid, env) = &id_to_clo[old] else {
            return None;
        };
        clos_out.push((*nid, env.iter().map(|e| tr_to_id[e]).collect()));
        clo_tr_out.push(
            *tr_to_id
                .get(&tr_of_clo(dag, &id_to_clo[old], mode))
                .unwrap_or(&0),
        );
        clo_state_out.push(cls[&clo_to_state[&old]]);
        app_next_out.push(if let Some(&(fc, ac)) = app_next_map.get(&old) {
            (*cid_remap.get(&fc)?, *cid_remap.get(&ac)?)
        } else {
            (0, 0)
        });
        lam_free_out.push(if let Some(&bc) = lam_free_map.get(&old) {
            Some(*cid_remap.get(&bc)?)
        } else {
            None
        });
        let mut ps = Vec::new();
        if let Some(pm) = lam_pops_map.get(&old) {
            for (&atrid, &bc) in pm {
                if let Some(&nbc) = cid_remap.get(&bc) {
                    ps.push((atrid, nbc));
                }
            }
            ps.sort_unstable();
        }
        lam_pops_out.push(ps);
    }

    let rc_new = *cid_remap.get(&root_cid)?;
    let eps_or_eq = |u: usize, v: usize| u == v || eps[u].binary_search(&v).is_ok();
    if !eps_or_eq(clo_state_out[rc_new], 0) {
        return None;
    }
    for &lcid in &lam_reach_out[0] {
        if !eps_or_eq(clo_state_out[lam_free_out[lcid]?], 0) {
            return None;
        }
    }
    for u in 0..num_states {
        for &(atrid, s2) in &trans_out[u] {
            for &lcid in &lam_reach_out[u] {
                let idx = lam_pops_out[lcid]
                    .binary_search_by_key(&atrid, |p| p.0)
                    .ok()?;
                if !eps_or_eq(clo_state_out[lam_pops_out[lcid][idx].1], s2) {
                    return None;
                }
            }
        }
    }
    let ops_str = dag
        .ops
        .iter()
        .map(|op| match op {
            Op::Var(i) => format!("v{i}"),
            Op::Lam { bid, bmap } => format!("l{bid}:{}", fmt_opt_nat_list(bmap)),
            Op::App {
                fid,
                fmap,
                aid,
                amap,
            } => format!("a{fid}:{}:{aid}:{}", fmt_nat_list(fmap), fmt_nat_list(amap)),
        })
        .collect();
    Some(KrivinePdsCert {
        asts_blc: dag.asts.iter().map(Tm::blc_string).collect(),
        fvs: dag.fvs.clone(),
        ops_str,
        root: dag.root,
        root_cid: rc_new,
        clos: clos_out,
        clo_tr: clo_tr_out,
        clo_state: clo_state_out,
        pool: pool_out,
        num_states,
        eps,
        trans: trans_out,
        lam_reach: lam_reach_out,
        app_next: app_next_out,
        lam_free: lam_free_out,
        lam_pops: lam_pops_out,
    })
}

/// Synthesize a verified `BPDS` Abstract Krivine Pushdown System certificate for `tree`.
pub fn find_krivine_pds_nodes(tree: &[Node]) -> Option<KrivinePdsCert> {
    let t = Tm::from_nodes(tree)?;
    let dag = compile_fvs(&t);
    [TagMode::Kind, TagMode::KindArity]
        .into_iter()
        .find_map(|m| run_saturation(&dag, m, 6000, 200_000))
}
