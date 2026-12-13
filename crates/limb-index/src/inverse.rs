//! Exhaustive 1-step beta-predecessor index for closed origins in a `u64` interval.
//!
//! Targets are exact (including `BigUint` targets outside the interval). All edges from
//! each origin are retained in preorder, including self-loops and multi-paths to one target.

use limb_codec::{edges, lid, Node, Rank, APP};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;
use std::mem::size_of;

const BLOCK: usize = 8192;

// A `u64` rank decodes to at most 64 applications and 129 compressed nodes,
// so the redex node index fits in the low byte while the upper 56 bits store the offset.
type SmallEdge = (u64, u64);
type BigEdge = (BigUint, u64);

#[derive(Default)]
struct Edges {
    small: Vec<SmallEdge>,
    big: Vec<BigEdge>,
}

fn block(start: u64, offset: usize, len: usize) -> Option<Edges> {
    let targets = if len >= 1024 {
        limb_arith::project(start + offset as u64, len)
    } else {
        Vec::new()
    };
    let mut tree = Vec::new();
    let mut output = Vec::new();
    let mut pairs = Edges {
        small: Vec::with_capacity(len),
        big: Vec::new(),
    };
    for j in 0..len {
        let local = (offset + j) as u64;
        let n = start + local;
        lid::decode(n, 0, &mut tree)?;
        let mut first = true;
        for i in 0..tree.len() - 1 {
            if tree[i].v != APP || tree[i + 1].k == 0 {
                continue;
            }
            let code = (local << 8) | u64::from(u8::try_from(i).ok()?);
            if first {
                first = false;
                if let Some(y) = targets
                    .get(j)
                    .copied()
                    .filter(|&y| y != u64::MAX)
                    .or_else(|| limb_arith::shortcut(n))
                {
                    pairs.small.push((y, code));
                    continue;
                }
            }
            edges::contract(&tree, 0, i, &mut output)?;
            match lid::encode(&output, 0)? {
                Rank::Small(y) => pairs.small.push((y, code)),
                Rank::Big(y) => pairs.big.push((y, code)),
            }
        }
    }
    Some(pairs)
}

fn distinct<T: Eq>(rows: &[(T, u64)]) -> usize {
    usize::from(!rows.is_empty()) + rows.windows(2).filter(|x| x[0].0 != x[1].0).count()
}

fn equal_range<'a, T: Ord>(rows: &'a [(T, u64)], target: &T) -> &'a [(T, u64)] {
    let start = rows.partition_point(|(v, _)| v < target);
    let slice = &rows[start..];
    &slice[..slice.partition_point(|(v, _)| v == target)]
}

pub struct InverseIndex {
    start: u64,
    count: usize,
    data: Edges,
    distinct: usize,
}

impl InverseIndex {
    /// Build an exhaustive 1-step inverse index over closed origins `[start, start + count)`.
    /// Supports up to `2^56` origins per index.
    pub fn new(start: u64, count: usize) -> Result<Self, &'static str> {
        if count > 0 && start.checked_add(count as u64 - 1).is_none() {
            return Err("interval overflows u64");
        }
        if count as u64 > 1u64 << 56 {
            return Err("more than 2^56 origins in one index");
        }
        let build_chunk = |j: usize| {
            let offset = j * BLOCK;
            block(start, offset, (count - offset).min(BLOCK)).ok_or("failed to build beta edge")
        };
        #[cfg(not(target_arch = "wasm32"))]
        let chunks: Vec<_> = (0..count.div_ceil(BLOCK))
            .into_par_iter()
            .map(build_chunk)
            .collect::<Result<Vec<_>, _>>()?;
        #[cfg(target_arch = "wasm32")]
        let chunks: Vec<_> = (0..count.div_ceil(BLOCK))
            .map(build_chunk)
            .collect::<Result<Vec<_>, _>>()?;

        let mut data = Edges::default();
        data.small
            .try_reserve_exact(chunks.iter().map(|x| x.small.len()).sum())
            .map_err(|_| "index too large")?;
        data.big
            .try_reserve_exact(chunks.iter().map(|x| x.big.len()).sum())
            .map_err(|_| "index too large")?;
        for mut chunk in chunks {
            data.small.append(&mut chunk.small);
            data.big.append(&mut chunk.big);
        }
        #[cfg(not(target_arch = "wasm32"))]
        let (small, big) = rayon::join(
            || {
                data.small.par_sort_unstable();
                distinct(&data.small)
            },
            || {
                data.big.par_sort_unstable();
                distinct(&data.big)
            },
        );
        #[cfg(target_arch = "wasm32")]
        let (small, big) = {
            data.small.sort_unstable();
            data.big.sort_unstable();
            (distinct(&data.small), distinct(&data.big))
        };
        Ok(Self {
            start,
            count,
            data,
            distinct: small + big,
        })
    }

    pub fn start(&self) -> u64 {
        self.start
    }

    pub fn count(&self) -> usize {
        self.count
    }

    pub fn edges(&self) -> usize {
        self.data.small.len() + self.data.big.len()
    }

    pub fn big_edges(&self) -> usize {
        self.data.big.len()
    }

    pub fn distinct(&self) -> usize {
        self.distinct
    }

    pub fn storage_bytes(&self) -> usize {
        self.data.small.capacity() * size_of::<SmallEdge>()
            + self.data.big.capacity() * size_of::<BigEdge>()
            + self
                .data
                .big
                .iter()
                .map(|(x, _)| x.bits().div_ceil(8) as usize)
                .sum::<usize>()
    }

    fn codes(&self, target: &Rank) -> impl ExactSizeIterator<Item = u64> + '_ {
        let (small, big) = match target {
            Rank::Small(y) => (equal_range(&self.data.small, y), &[][..]),
            Rank::Big(y) => match y.to_u64() {
                Some(x) => (equal_range(&self.data.small, &x), &[][..]),
                None => (&[][..], equal_range(&self.data.big, y)),
            },
        };
        (0..small.len() + big.len()).map(move |i| {
            if small.is_empty() {
                big[i].1
            } else {
                small[i].1
            }
        })
    }

    fn unpack(&self, code: u64, tree: &mut Vec<Node>) -> (u64, String) {
        let n = self.start + (code >> 8);
        let pos = (code & 255) as usize;
        let mut path = String::new();
        if pos != 0 {
            lid::decode(n, 0, tree).expect("origin already decoded during index build");
            let mut j = 0;
            while j < pos {
                if pos < tree[j].right {
                    j += 1;
                    path.push('0');
                } else {
                    j = tree[j].right;
                    path.push('1');
                }
            }
        }
        (n, path)
    }

    pub fn multiplicity(&self, target: &Rank) -> usize {
        self.codes(target).len()
    }

    /// Minimum direct predecessor `(origin, compressed_path)` in the indexed interval.
    pub fn minimum(&self, target: &Rank) -> Option<(u64, String)> {
        self.codes(target)
            .next()
            .map(|c| self.unpack(c, &mut Vec::new()))
    }

    pub fn predecessors(&self, target: &Rank) -> Vec<(u64, String)> {
        let mut tree = Vec::new();
        self.codes(target)
            .map(|c| self.unpack(c, &mut tree))
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use limb_eval::Engine;
    use std::collections::HashMap;

    fn compare(start: u64, count: usize) -> usize {
        let index = InverseIndex::new(start, count).unwrap();
        let mut reference = HashMap::<Rank, Vec<(u64, String)>>::new();
        let mut engine = Engine::default();
        for i in 0..count {
            let n = start + i as u64;
            for (p, y) in engine.successors(&Rank::Small(n), 0).unwrap() {
                reference.entry(y).or_default().push((n, p));
            }
        }
        assert_eq!(
            index.edges(),
            reference.values().map(Vec::len).sum::<usize>()
        );
        assert_eq!(index.distinct(), reference.len());
        let mut big = 0;
        for (target, pairs) in reference {
            if matches!(target, Rank::Big(_)) {
                big += pairs.len();
            }
            assert_eq!(index.multiplicity(&target), pairs.len());
            assert_eq!(index.minimum(&target).as_ref(), pairs.first());
            assert_eq!(index.predecessors(&target), pairs);
        }
        assert_eq!(index.big_edges(), big);
        big
    }

    #[test]
    fn all_edges_and_boundaries() {
        compare(0, 10_000);
        compare(100_000_000, 1536);
        assert!(compare(u64::MAX - 4095, 4096) > 0);
        assert!(InverseIndex::new(u64::MAX, 2).is_err());
        let empty = InverseIndex::new(u64::MAX, 0).unwrap();
        assert_eq!(empty.minimum(&Rank::Small(0)), None);
        assert_eq!(empty.edges(), 0);
        let d = InverseIndex::new(13, 1).unwrap();
        assert_eq!(
            d.predecessors(&Rank::Small(1)),
            [(13, String::new()), (13, "1".into())]
        );
        assert_eq!(d.multiplicity(&Rank::Big(BigUint::from(1u8))), 2);
        let omega = InverseIndex::new(441, 1).unwrap();
        assert_eq!(omega.minimum(&Rank::Small(441)), Some((441, String::new())));
        let max = InverseIndex::new(u64::MAX, 1).unwrap();
        assert_eq!(
            max.minimum(&Rank::Small(u64::MAX >> 1)),
            Some((u64::MAX, "0".repeat(63)))
        );
    }
}
