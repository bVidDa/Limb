//! Beta-meet union-find forest.
//!
//! Each link records the original endpoint ranks and their exact beta contraction routes
//! to a common reduct, never synthetic representative-to-representative edges.

use limb_codec::Rank;
use limb_eval::Engine;
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Link {
    pub left: u64,
    pub right: u64,
    pub path: String,
    pub other: String,
}

/// Disjoint-set forest over a strictly sorted slice of unique `u64` closed ranks.
pub struct Groups<'a> {
    ids: &'a [u64],
    positions: HashMap<u64, usize>,
    parents: Vec<usize>,
    pub links: Vec<Link>,
}

fn route(path: &str) -> &str {
    if path.is_empty() {
        "r"
    } else {
        path
    }
}

/// Replay a comma-separated sequence of compressed beta paths (`"-"` = zero steps, `"r"` = root).
pub fn follow(e: &mut Engine, n: u64, paths: &str) -> Option<Rank> {
    let mut x = Rank::Small(n);
    if paths != "-" {
        for p in paths.split(',') {
            if p.is_empty() {
                return None;
            }
            x = e.at(&x, 0, if p == "r" { "" } else { p })??;
        }
    }
    Some(x)
}

impl<'a> Groups<'a> {
    pub fn new(ids: &'a [u64]) -> Option<Self> {
        if ids.windows(2).any(|p| p[0] >= p[1]) {
            return None;
        }
        Some(Self {
            ids,
            positions: ids.iter().enumerate().map(|(i, &n)| (n, i)).collect(),
            parents: (0..ids.len()).collect(),
            links: vec![],
        })
    }

    fn root(&mut self, mut i: usize) -> usize {
        while self.parents[i] != i {
            self.parents[i] = self.parents[self.parents[i]];
            i = self.parents[i];
        }
        i
    }

    fn join(&mut self, a: usize, b: usize, p: &str, q: &str) -> bool {
        let i = self.root(a);
        let j = self.root(b);
        if i == j {
            return false;
        }
        self.parents[i.max(j)] = i.min(j);
        self.links.push(Link {
            left: self.ids[a],
            right: self.ids[b],
            path: p.into(),
            other: q.into(),
        });
        true
    }

    /// Merge two members only after independently replaying both reduction branches to equality.
    pub fn replay(&mut self, e: &mut Engine, n: u64, m: u64, p: &str, q: &str) -> Option<bool> {
        if follow(e, n, p)? != follow(e, m, q)? {
            return None;
        }
        Some(self.join(*self.positions.get(&n)?, *self.positions.get(&m)?, p, q))
    }

    pub fn representatives(&mut self) -> Vec<u64> {
        (0..self.ids.len())
            .map(|i| self.ids[self.root(i)])
            .collect()
    }

    /// Discover all 1-step beta meets (direct edges and shared external reducts).
    pub fn discover(&mut self) -> Option<()> {
        let mut engine = Engine::default();
        let mut seen: HashMap<Rank, (usize, String)> = HashMap::new();
        for (i, &n) in self.ids.iter().enumerate() {
            for (p, dest) in engine.successors(&Rank::Small(n), 0)? {
                if let Rank::Small(y) = &dest {
                    if let Some(&j) = self.positions.get(y) {
                        self.join(i, j, route(&p), "-");
                        continue;
                    }
                }
                if let Some((j, q)) = seen.get(&dest) {
                    self.join(i, *j, route(&p), route(q));
                } else {
                    seen.insert(dest, (i, p));
                }
            }
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exact_edges_and_external_meets() {
        let mut g = Groups::new(&[1, 2, 17, 441, 21185]).unwrap();
        g.discover().unwrap();
        assert_eq!(g.representatives(), [1, 2, 1, 441, 1]);
        let mut e = Engine::default();
        for row in &g.links {
            assert_eq!(
                follow(&mut e, row.left, &row.path).unwrap(),
                follow(&mut e, row.right, &row.other).unwrap()
            );
        }
        assert_eq!(g.replay(&mut e, 1, 2, "r", "-"), None);
        assert!(Groups::new(&[1, 1]).is_none());
        assert_eq!(follow(&mut e, 13, "r,r"), Some(Rank::Small(0)));
        assert_eq!(follow(&mut e, 13, "r,"), None);
    }
}
