//! Engine 1 (`Tag R`): Exact Rust mirror of `GR2` (`evalG2` + `evalGArg2`)
//! from `lean/Theory/IndexedMarks.lean`.

use super::Policy2::{self, MidClamp, ParityClamp, PlainSub, SumShift};
use crate::schemes::SchemeTerm::{self, App, Lam, Var};

#[derive(Clone, PartialEq, Eq)]
struct RLin(usize, Vec<usize>);

const fn rc(c: usize) -> RLin {
    RLin(c, Vec::new())
}

fn radd(a: &RLin, b: &RLin) -> RLin {
    RLin(a.0 + b.0, [a.1.as_slice(), b.1.as_slice()].concat())
}

fn radd_c(a: &RLin, k: usize) -> RLin {
    RLin(a.0 + k, a.1.clone())
}

fn rpred(a: &RLin) -> RLin {
    RLin(a.0.saturating_sub(1), a.1.clone())
}

#[derive(Clone, PartialEq, Eq)]
enum GArg2 {
    Quiet,
    Fixed(RLin, usize),
    Sym(usize, RLin),
    SymLe(RLin, RLin),
}

fn qf_arg(r: RLin, k: usize) -> GArg2 {
    if r == rc(0) && k == 0 {
        GArg2::Quiet
    } else {
        GArg2::Fixed(r, k)
    }
}

struct G2Ctx<'a>(Policy2, &'a [RLin]);

impl G2Ctx<'_> {
    fn le(&self, lhs: &RLin, rhs: &RLin) -> bool {
        let mut cur = rhs.clone();
        for _ in 0..=self.1.len() * 3 + 2 {
            let mut rem = cur.1.clone();
            if lhs.0 <= cur.0
                && lhs.1.iter().all(|x| {
                    rem.iter()
                        .position(|y| y == x)
                        .map(|i| rem.remove(i))
                        .is_some()
                })
            {
                return true;
            }
            let pick = cur
                .1
                .iter()
                .find(|&&v| !lhs.1.contains(&v) && v < self.1.len())
                .or_else(|| cur.1.iter().find(|&&v| v < self.1.len()));
            let Some(&v) = pick else { return false };
            let mut nxt = rc(cur.0);
            for w in cur.1 {
                if w == v {
                    nxt = radd(&nxt, &self.1[v]);
                } else {
                    nxt.1.push(w);
                }
            }
            cur = nxt;
        }
        false
    }

    fn guard(&self, rf: &RLin, ra: &RLin, ka: usize) -> bool {
        let z = rc(0);
        match self.0 {
            PlainSub => true,
            SumShift(d) => *ra == z || self.le(&radd_c(rf, d), &radd_c(ra, ka)),
            MidClamp | ParityClamp => {
                ka == 0
                    || *ra == z
                    || self.le(rf, &rc(ka))
                    || self.le(&rc(ka + 1), ra)
                    || self.le(rf, ra)
            }
        }
    }

    fn apply_fixed(&self, rf: &RLin, ra: &RLin, ka: usize) -> Option<(RLin, usize)> {
        let (z, one) = (rc(0), rc(1));
        if *ra == z && ka == 0 {
            return Some((z, 0));
        }
        if !self.guard(rf, ra, ka) {
            return None;
        }
        if ka == 0 {
            return Some((z, 0));
        }
        let par_ok = ka == 1 && self.le(&one, ra) && (*ra == radd_c(rf, 1) || *rf == radd_c(ra, 1));
        if self.le(&rc(ka + 1), rf) {
            return match self.0 {
                MidClamp if self.le(&one, ra) => Some((ra.clone(), 0)),
                MidClamp | ParityClamp if *ra == z => Some((z, 0)),
                ParityClamp if par_ok => Some((ra.clone(), 0)),
                PlainSub | SumShift(_) => Some((z, 0)),
                _ => None,
            };
        }
        if (self.0 == MidClamp && ka == 1 && self.le(&one, ra)) || (self.0 == ParityClamp && par_ok)
        {
            return Some((ra.clone(), 0));
        }
        if self.0.is_sub() && self.le(&rc(ka), rf) {
            return Some((ra.clone(), 0));
        }
        (rf.1.is_empty() && rf.0 <= ka).then(|| (ra.clone(), ka - rf.0))
    }

    fn arg(
        &self,
        fl: usize,
        bud: &mut usize,
        lim: &RLin,
        d: usize,
        env: &[Option<(RLin, usize)>],
        t: &SchemeTerm,
    ) -> Option<GArg2> {
        use GArg2::{Fixed, Quiet, Sym, SymLe};
        if *bud == 0 {
            return None;
        }
        *bud -= 1;
        let (z, one, ps) = (rc(0), rc(1), self.0 == PlainSub);
        match t {
            Var(i) if *i == d => Some(Sym(0, z)),
            Var(i) if *i < d => None,
            Var(i) => env
                .get(i - d - 1)?
                .as_ref()
                .map(|(rv, k)| qf_arg(rv.clone(), *k)),
            Lam(b) => match self.arg(fl, bud, lim, d + 1, env, b) {
                Some(Quiet) => Some(Quiet),
                Some(Fixed(rv, k)) => Some(Fixed(rv, k + 1)),
                Some(Sym(p, m)) if m == z => Some(Sym(p + 1, z)),
                Some(Sym(0, m)) if m == one => Some(Sym(0, z)),
                Some(Sym(0, m)) if ps && m.0 >= 1 => Some(Sym(0, rpred(&m))),
                Some(Sym(..)) => None,
                _ => {
                    let mut e = vec![None; d + 1];
                    e.extend_from_slice(env);
                    let (r, k) = self.eval(fl, bud, &e, t)?;
                    Some(qf_arg(r, k))
                }
            },
            App(f, a) => match self.arg(fl, bud, lim, d, env, f)? {
                Quiet => Some(Quiet),
                Fixed(rv, k) if k > 0 => Some(Fixed(rv, k - 1)),
                Sym(p, m) if p > 0 && m == z => Some(Sym(p - 1, z)),
                Sym(0, m) if m == z => (ps || self.le(&one, lim)).then_some(Sym(0, one)),
                Sym(0, m) if matches!(self.0, MidClamp | ParityClamp) => {
                    let wp = 1 + usize::from(self.0 == ParityClamp);
                    match self.arg(fl, bud, lim, d, env, a)? {
                        Sym(p, ma) if p == wp && ma == z && self.le(&one, &m) => {
                            let m1 = radd_c(&m, 1);
                            self.le(&m1, lim).then_some(Sym(0, m1))
                        }
                        _ => None,
                    }
                }
                Sym(0, m) if ps => match self.arg(fl, bud, lim, d, env, a)? {
                    Sym(0, ma) if ma == z => Some(SymLe(radd_c(&m, 1), radd_c(&m, 1))),
                    _ => None,
                },
                Fixed(rv, 0) if self.le(&one, &rv) => match self.arg(fl, bud, lim, d, env, a)? {
                    Quiet => Some(Quiet),
                    Fixed(ra, ka) => {
                        let (r2, k2) = self.apply_fixed(&rv, &ra, ka)?;
                        Some(qf_arg(r2, k2))
                    }
                    SymLe(m, cap) if ps && self.le(&cap, &rv) => Some(Sym(0, radd(&m, &rv))),
                    Sym(0, m) if m == z && (ps || self.le(&rv, lim)) => Some(Sym(0, rv)),
                    Sym(1, m)
                        if m == z
                            && rv.0 >= 1
                            && (ps || (self.0.is_sub() && self.le(&rv, &radd_c(lim, 1)))) =>
                    {
                        Some(Sym(0, rpred(&rv)))
                    }
                    Sym(0, m)
                        if m != z && (ps || (self.0.is_sub() && self.le(&radd(&m, &rv), lim))) =>
                    {
                        Some(Sym(0, radd(&m, &rv)))
                    }
                    _ => None,
                },
                _ => None,
            },
        }
    }

    fn eval(
        &self,
        fl: usize,
        bud: &mut usize,
        env: &[Option<(RLin, usize)>],
        t: &SchemeTerm,
    ) -> Option<(RLin, usize)> {
        let (z, one) = (rc(0), rc(1));
        if fl == 0 || *bud == 0 {
            return None;
        }
        *bud -= 1;
        match t {
            Var(i) => env.get(*i)?.clone(),
            Lam(body) => {
                let mut nx = vec![None];
                nx.extend_from_slice(env);
                if let Some((rv, k)) = self.eval(fl - 1, bud, &nx, body) {
                    return Some(if rv == z && k == 0 {
                        (z, 0)
                    } else {
                        (rv, k + 1)
                    });
                }
                let mut cs = Vec::new();
                if self.0 == PlainSub {
                    if let Some(GArg2::Sym(0, m)) = self.arg(fl - 1, bud, &z, 0, env, body) {
                        cs.push(m);
                    }
                }
                for x in [rc(1), rc(2), rc(3)].into_iter().chain(
                    env.iter()
                        .flatten()
                        .flat_map(|(r, _)| [r.clone(), radd_c(r, 1), radd(r, r), rpred(r)]),
                ) {
                    if !cs.contains(&x) {
                        cs.push(x);
                    }
                }
                cs.into_iter().find_map(|rv| {
                    nx[0] = Some((rc(0), 0));
                    if !rv.1.iter().all(|&v| v < self.1.len())
                        || !self.le(&one, &rv)
                        || self.eval(fl - 1, bud, &nx, body) != Some((rc(0), 0))
                    {
                        return None;
                    }
                    let mut lbs2 = self.1.to_vec();
                    lbs2.push(match self.0 {
                        SumShift(d) if rv.0 >= 1 => radd_c(&rpred(&rv), d),
                        SumShift(d) => radd_c(&rv, d),
                        _ => rc(usize::from(rv.0 == 0)),
                    });
                    nx[0] = Some((RLin(usize::from(rv.0 >= 1), vec![self.1.len()]), 0));
                    let ok = G2Ctx(self.0, &lbs2).eval(fl - 1, bud, &nx, body) == Some((rc(0), 0));
                    (ok && self.arg(fl - 1, bud, &rv, 0, env, body)
                        == Some(GArg2::Sym(0, rv.clone())))
                    .then_some((rv, 0))
                })
            }
            App(f, a) => {
                let (rf, kf) = self.eval(fl - 1, bud, env, f)?;
                if rf == z && kf == 0 {
                    return Some((z, 0));
                }
                if kf > 0 {
                    return Some((rf, kf - 1));
                }
                self.le(&one, &rf).then_some(())?;
                let (ra, ka) = self.eval(fl - 1, bud, env, a)?;
                self.apply_fixed(&rf, &ra, ka)
            }
        }
    }
}

pub(super) fn verify_r(pol: Policy2, w: &SchemeTerm) -> bool {
    let mut bud = 50_000;
    G2Ctx(pol, &[]).eval(32, &mut bud, &[], w) == Some((rc(0), 0))
}
