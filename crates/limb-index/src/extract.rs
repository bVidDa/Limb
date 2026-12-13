//! Direct dynamic-programming search for the minimum strictly smaller 1-step beta
//! predecessor of a closed LID (up to 128-bit ranks), without enumerating origins or subsets.

use limb_codec::{lid, Node, Rank, APP};
use num_traits::ToPrimitive;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    Overflow,
    Budget,
}

#[derive(Clone, Copy)]
struct Affine(u128, u128);

impl Affine {
    const ID: Self = Self(0, 1);

    #[inline]
    fn apply(self, q: u128) -> u128 {
        self.0.saturating_add(self.1.saturating_mul(q))
    }

    #[inline]
    fn then(self, next: Self) -> Self {
        Self(self.apply(next.0), self.1.saturating_mul(next.1))
    }

    #[inline]
    fn node(depth: u64, inner: u64, v: u64, last: bool) -> Self {
        let mut f = Self::ID;
        lid::emit(depth, inner, v, last, &mut |a, b| {
            f = f.then(Self(a, b));
            Some(())
        })
        .expect("node within scope");
        f
    }
}

#[derive(Default)]
struct Search {
    tree: Vec<Node>,
    depth: Vec<u64>,
    end: Vec<usize>,
    prefix: Vec<Affine>,
    tail: Vec<u128>,
    body: Vec<Affine>,
    choices: Vec<(u128, usize, Affine)>,
    dp: Vec<u128>,
    work: usize,
}

impl Search {
    fn charge(&mut self, n: usize) -> Result<(), Error> {
        self.work = self.work.checked_sub(n).ok_or(Error::Budget)?;
        Ok(())
    }

    fn prepare(&mut self, rank: &Rank, budget: usize) -> Result<(), Error> {
        rank.decode(0, &mut self.tree).ok_or(Error::Overflow)?;
        let n = self.tree.len();
        self.work = budget;
        self.charge(n)?;
        self.depth.resize(n, 0);
        self.end.resize(n, 0);
        self.body.resize(n, Affine::ID);
        self.prefix.resize(n + 1, Affine::ID);
        self.tail.resize(n + 1, 0);
        self.tail[n] = 0;
        self.dp.resize(n + 1, 0);
        for i in 0..n {
            let node = self.tree[i];
            let cuts = u128::from(node.k) + 1;
            if cuts.saturating_mul(cuts + 1) / 2 > self.work as u128 {
                return Err(Error::Budget);
            }
            let inner = self.depth[i]
                .checked_add(node.k)
                .filter(|&v| v < APP)
                .ok_or(Error::Overflow)?;
            if node.v == APP {
                self.depth[i + 1] = inner;
                self.depth[node.right] = inner;
            }
        }
        for i in (0..n).rev() {
            let node = self.tree[i];
            self.end[i] = if node.v == APP {
                self.end[node.right]
            } else {
                i + 1
            };
            let d = self.depth[i];
            let f = Affine::node(d, d + node.k, node.v, self.end[i] == n);
            self.body[i] = f;
            self.tail[i] = f.apply(self.tail[i + 1]);
        }
        for i in 0..n {
            self.prefix[i + 1] = self.prefix[i].then(self.body[i]);
        }
        Ok(())
    }

    fn argument(&self, i: usize, t: u64, d: u64, stop: usize) -> Option<u128> {
        let h = self.depth[i] + t;
        let delta = h - d;
        let mut q = self.tail[stop];
        for l in (i..self.end[i]).rev() {
            let node = self.tree[l];
            let v = match node.v {
                APP => APP,
                v if v < d => v,
                v if v < h => return None,
                v => v - delta,
            };
            let before = if l == i { d } else { self.depth[l] - delta };
            let inner = self.depth[l] + node.k - delta;
            let last = stop == self.tree.len() && self.end[l] == self.end[i];
            q = Affine::node(before, inner, v, last).apply(q);
        }
        Some(q)
    }

    fn site(&mut self, j: usize, s: u64, limit: u128) -> Result<u128, Error> {
        let stop = self.end[j];
        self.charge(stop - j)?;
        let d = self.depth[j] + s;
        let app = Affine::node(self.depth[j], d, APP, stop == self.tree.len());
        let prefix = self.prefix[j].then(app);
        let mut erased = self.tail[stop].saturating_mul(if d == 0 { 6 } else { d as u128 + 2 });
        self.choices.clear();
        for i in (j..stop).rev() {
            let node = self.tree[i];
            let before = if i == j { d } else { self.depth[i] + 1 };
            let inner = self.depth[i] + node.k + 1;
            let v = if node.v == APP || node.v < d {
                node.v
            } else {
                node.v + 1
            };
            self.body[i] = Affine::node(before, inner, v, false);
            erased = self.body[i].apply(erased);
            let first = if i == j { s } else { 0 };
            for t in first..=node.k {
                self.charge(self.end[i] - i)?;
                if let Some(q) = self.argument(i, t, d, stop) {
                    if prefix.apply(q) < limit {
                        let replacement = Affine::node(before, self.depth[i] + t + 1, d, false);
                        self.choices.push((q, i, replacement));
                    }
                }
            }
        }
        let mut best = limit.min(prefix.apply(erased));
        self.choices
            .sort_unstable_by_key(|&(q, i, _)| (q, std::cmp::Reverse(i)));
        let mut pos = 0;
        while pos < self.choices.len() {
            let q = self.choices[pos].0;
            if prefix.apply(q) >= best {
                break;
            }
            self.charge(stop - j)?;
            self.dp[stop] = q;
            for i in (j..stop).rev() {
                let mut value = self.body[i].apply(self.dp[i + 1]);
                if let Some(&(arg, k, replacement)) = self.choices.get(pos) {
                    if arg == q && k == i {
                        value = value.min(replacement.apply(self.dp[self.end[i]]));
                        pos += 1;
                    }
                }
                self.dp[i] = value;
            }
            best = best.min(prefix.apply(self.dp[j]));
        }
        Ok(best)
    }

    fn run(&mut self, rank: &Rank, budget: usize) -> Result<Option<(u128, String)>, Error> {
        let mut best = match rank {
            Rank::Small(n) => *n as u128,
            Rank::Big(n) => n.to_u128().ok_or(Error::Overflow)?,
        };
        self.prepare(rank, budget)?;
        let mut found = None;
        for j in 0..self.tree.len() {
            for s in 0..=self.tree[j].k {
                let candidate = self.site(j, s, best)?;
                if candidate < best {
                    best = candidate;
                    found = Some(j);
                }
            }
        }
        Ok(found.map(|j| {
            let mut path = String::new();
            let mut i = 0;
            while i < j {
                let right = self.tree[i].right;
                if j < right {
                    path.push('0');
                    i += 1;
                } else {
                    path.push('1');
                    i = right;
                }
            }
            (best, path)
        }))
    }
}

/// Find the minimum strictly smaller direct beta predecessor of a single rank.
pub fn best_expansion(target: &Rank, max_work: usize) -> Result<Option<(u128, String)>, Error> {
    Search::default().run(target, max_work)
}

/// Batch version of [`best_expansion`] with independent per-target work budgets.
pub fn best_expansions(
    targets: &[Rank],
    max_work: usize,
) -> Result<Vec<Option<(u128, String)>>, Error> {
    #[cfg(not(target_arch = "wasm32"))]
    {
        targets
            .par_iter()
            .map_init(Search::default, |state, n| state.run(n, max_work))
            .collect()
    }
    #[cfg(target_arch = "wasm32")]
    {
        let mut state = Search::default();
        targets.iter().map(|n| state.run(n, max_work)).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inverse::InverseIndex;
    use limb_eval::Engine;
    use num_bigint::BigUint;

    #[test]
    fn exact_against_forward_sweep() {
        let index = InverseIndex::new(0, 20_000).unwrap();
        let targets = (0..20_000).map(Rank::Small).collect::<Vec<_>>();
        let results = best_expansions(&targets, 1_000_000).unwrap();
        for (i, (target, answer)) in targets.iter().zip(results).enumerate() {
            let expected = index
                .minimum(target)
                .filter(|(n, _)| *n < i as u64)
                .map(|(n, p)| (u128::from(n), p));
            assert_eq!(answer, expected, "target {i}");
        }
    }

    #[test]
    fn limits_and_large_witnesses() {
        assert_eq!(best_expansion(&Rank::Small(0), 0), Err(Error::Budget));
        let huge = Rank::Big(BigUint::from(1u8) << 128usize);
        assert_eq!(best_expansion(&huge, 1_000_000), Err(Error::Overflow));
        let chain = lid::encode(&[Node::var(1 << 28, 0)], 0).unwrap();
        assert_eq!(best_expansion(&chain, 1_000_000), Err(Error::Budget));
        let mut engine = Engine::default();
        let source = Rank::Small(9 + 108 * ((1 << 17) - 1));
        let duplicated = engine.at(&source, 0, "").unwrap().unwrap();
        assert!(matches!(duplicated, Rank::Big(_)));
        let (origin, path) = best_expansion(&duplicated, 1_000_000).unwrap().unwrap();
        assert_eq!(
            engine.at(&Rank::from(BigUint::from(origin)), 0, &path),
            Some(Some(duplicated))
        );
        for i in [u128::MAX, (1 << 90) - 1, (1 << 65) + 441, (1 << 75) + 21185] {
            let rank = Rank::from(BigUint::from(i));
            if let Some((origin, path)) = best_expansion(&rank, 10_000_000).unwrap() {
                assert!(origin < i);
                assert_eq!(
                    engine.at(&Rank::from(BigUint::from(origin)), 0, &path),
                    Some(Some(rank))
                );
            }
        }
    }
}
