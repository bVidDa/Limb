//! Structural rule for passive-chain towers `P_d(t) = F^d(t)` (Modes A, B, C).

use super::{Builder, Id, Term};
use Term::{App, Lam, Var};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Mode {
    A,
    B,
    C,
}

fn function(ts: &[Term], id: Id) -> Option<Mode> {
    let mut t = id;
    for _ in 0..3 {
        let Lam(b) = ts[t as usize] else { return None };
        t = b;
    }
    let mut refs = [0; 5];
    for slot in &mut refs[..4] {
        let App(f, x) = ts[t as usize] else {
            return None;
        };
        let Var(i) = ts[f as usize] else { return None };
        *slot = i;
        t = x;
    }
    let Var(end) = ts[t as usize] else {
        return None;
    };
    refs[4] = end;
    match refs {
        [2, 2, 2, 1, 2] => Some(Mode::A),
        [0, 2, 2, 1, 2] => Some(Mode::B),
        [2, 2, 1, 1, 2] => Some(Mode::C),
        _ => None,
    }
}

fn tripler(ts: &[Term], f: Id) -> bool {
    let Lam(body) = ts[f as usize] else {
        return false;
    };
    let App(pair, z) = ts[body as usize] else {
        return false;
    };
    let App(x, y) = ts[pair as usize] else {
        return false;
    };
    [x, y, z].iter().all(|&id| ts[id as usize] == Var(0))
}

fn recognize(ts: &[Term], root: Id) -> Option<(Mode, u32, bool)> {
    let App(f, arg) = ts[root as usize] else {
        return None;
    };
    if let Some(m) = function(ts, f) {
        let mut d: u32 = 1;
        let mut t = arg;
        while let App(x, y) = ts[t as usize] {
            if function(ts, x)? != m {
                return None;
            }
            d = d.checked_add(1)?;
            t = y;
        }
        return (function(ts, t)? == m).then_some((m, d, false));
    }
    let m = function(ts, arg)?;
    if let Lam(mut body) = ts[f as usize] {
        let mut d = 0;
        while let App(x, y) = ts[body as usize] {
            if ts[x as usize] != Var(0) {
                break;
            }
            d += 1;
            body = y;
        }
        if d > 0 && ts[body as usize] == Var(0) {
            return Some((m, d, false));
        }
    }
    if let App(x, y) = ts[f as usize] {
        if function(ts, x)? != m || function(ts, y)? != m {
            return None;
        }
    } else if !tripler(ts, f) {
        return None;
    }
    Some((m, if m == Mode::B { 3 } else { 4 }, true))
}

impl Mode {
    fn feed(self, g: &mut Builder, y: Id, x: Id) -> Option<Id> {
        let z = g.app(y, x)?;
        if self == Self::C {
            g.app(y, z)
        } else {
            Some(z)
        }
    }

    fn wrap(self, g: &mut Builder, t: Id) -> Option<Id> {
        if self == Self::B {
            let z = g.var(0)?;
            let body = g.app(z, t)?;
            g.lam(body)
        } else {
            g.lam(t)
        }
    }

    fn base(self, g: &mut Builder) -> Option<Id> {
        let x = g.var(2)?;
        let y = g.var(1)?;
        let z = self.feed(g, y, x)?;
        let b = g.rep(if self == Self::A { 3 } else { 2 }, x, z)?;
        let t = self.wrap(g, b)?;
        let t = g.lam(t)?;
        g.lam(t)
    }
}

enum Power {
    Small(u128),
    Macro(Id),
}

impl Power {
    fn next(self, g: &mut Builder, m: Mode, t: Id, y: Id) -> Option<Self> {
        let factor = if m == Mode::C { 2 } else { 3 };
        let old = match self {
            Self::Small(k) => {
                let add = u128::from(m == Mode::B);
                if let Some(v) = k.checked_mul(factor).and_then(|n| n.checked_add(add)) {
                    if v.checked_add(add).is_some() {
                        return Some(Self::Small(v));
                    }
                }
                g.rep(k, t, y)?
            }
            Self::Macro(id) => id,
        };
        let mut z = y;
        for _ in 0..factor {
            z = g.call(old, &[t, z])?;
        }
        if m == Mode::B {
            z = g.app(t, z)?;
        }
        Some(Self::Macro(z))
    }

    fn apply(&self, g: &mut Builder, m: Mode, t: Id, u: Id) -> Option<Id> {
        let extra = m == Mode::B;
        match *self {
            Self::Small(k) => g.rep(k.checked_add(u128::from(extra))?, t, u),
            Self::Macro(id) => {
                let z = g.call(id, &[t, u])?;
                if extra {
                    g.app(t, z)
                } else {
                    Some(z)
                }
            }
        }
    }
}

pub(super) fn matches(ts: &[Term], root: Id) -> bool {
    recognize(ts, root).is_some()
}

pub(super) fn compile(ts: &[Term], root: Id, g: &mut Builder) -> Option<Id> {
    let (m, depth, extra) = recognize(ts, root)?;
    let h = |d| match m {
        Mode::A => 3usize.checked_pow(d),
        Mode::B => 3usize.checked_pow(d).map(|p| p.div_ceil(2)),
        Mode::C => 2usize.checked_pow(d),
    };
    let count = h(depth)?;
    if count > 32_768 || count as u64 >= g.max_bits {
        return None;
    }
    g.spend(count)?;

    let t = g.param(0)?;
    let y = g.param(1)?;
    let v = g.var(0)?;
    let (mut supply, mut wrap, mut prefix) = (y, t, t);
    let mut power = Power::Small(u128::from(m != Mode::B));
    let mut j = 0usize;
    let mut closed = vec![m.base(g)?];
    for d in 1..=depth {
        let needed = h(d)?;
        while j < needed {
            let arg = m.feed(g, y, prefix)?;
            supply = g.call(supply, &[t, arg])?;
            wrap = m.wrap(g, wrap)?;
            power = power.next(g, m, t, y)?;
            let u = g.call(supply, &[t, v])?;
            let body = power.apply(g, m, t, u)?;
            let body = g.call(wrap, &[body])?;
            prefix = g.lam(body)?;
            j += 1;
        }
        let mut u = g.var(d)?;
        for &x in closed.iter().rev() {
            u = m.feed(g, u, x)?;
        }
        let mut body = g.call(prefix, &[u])?;
        for _ in 0..d {
            body = m.wrap(g, body)?;
        }
        closed.push(g.lam(body)?);
    }
    let z = *closed.last()?;
    if extra {
        m.wrap(g, z)
    } else {
        Some(z)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{dag::Graph, grammar::metrics};
    use limb_codec::lid;

    fn nodes(ts: &[Term], root: Id) -> String {
        let mut g = Builder::new(100_000, 512);
        let id = compile(ts, root, &mut g).unwrap();
        let rules = g.compact(id).unwrap();
        assert!(rules.len() < 700);
        metrics::measure_with(&rules, 512, &mut g.fuel)
            .unwrap()
            .0
            .to_string()
    }

    #[test]
    fn triples_chains_and_near_misses() {
        for (n, triple, chain) in [
            (
                50_118_297,
                "300610832196242746430450504893917118805388148689944663703399",
                "22224999",
            ),
            (50_149_401, "154518645671", "32173"),
            (
                51_673_497,
                "199754525972366410206599451081863375274284843508357369",
                "193769",
            ),
        ] {
            let mut raw = vec![];
            lid::decode(n, 0, &mut raw).unwrap();
            let mut graph = Graph::default();
            let root = graph.prepare(&raw, 0, 1000).unwrap();
            let mut ts = graph.terms().to_vec();
            assert_eq!(nodes(&ts, root), triple);
            assert!(compile(&ts, root, &mut Builder::new(10, 512)).is_none());
            let App(_, f) = ts[root as usize] else {
                panic!("expected App")
            };
            let pair = ts.len() as Id;
            ts.extend([App(f, f), App(pair, f), App(f, pair), App(pair, pair)]);
            assert_eq!(nodes(&ts, pair + 1), triple);
            assert_eq!(nodes(&ts, pair + 2), chain);
            assert!(recognize(&ts, pair + 3).is_none());
            let mut long = f;
            for _ in 0..16 {
                ts.push(App(f, long));
                long = (ts.len() - 1) as Id;
            }
            let mut unbounded = Builder::new(usize::MAX, u64::MAX);
            assert!(compile(&ts, long, &mut unbounded).is_none());
            assert!(unbounded.rules.is_empty());
            *ts.iter_mut().find(|t| **t == Var(2)).unwrap() = Var(0);
            assert!(recognize(&ts, root).is_none());
        }
    }
}
