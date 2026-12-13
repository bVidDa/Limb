//! Rank/select negative bitset, packed-path codecs, DSU helpers, and shared late-LID resolver.

use super::format::{ClassesError, LateKey, NEG};
use super::manifest::validate_signs;
use limb_codec::Rank;
use limb_eval::{grammar, Engine};
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use std::collections::BTreeMap;

const LONG_PATH: u64 = 1 << 63;

/// Rank/select bitset of negative LIDs for O(1) index lookup during meet discovery and audit.
pub(crate) struct Exceptions {
    pub(crate) ids: Vec<u32>,
    bits: Vec<u64>,
    offsets: Vec<u32>,
}

impl Exceptions {
    pub(crate) fn from_signs(limit: u32, signs: &[u8]) -> Result<Self, ClassesError> {
        validate_signs(limit, signs)?;
        let words = limit.div_ceil(64) as usize;
        let mut bits = vec![0u64; words];
        for (i, chunk) in signs.chunks(8).enumerate() {
            let mut buf = [0u8; 8];
            buf[..chunk.len()].copy_from_slice(chunk);
            bits[i] = u64::from_le_bytes(buf);
        }
        let mut ids = Vec::new();
        let mut offsets = Vec::with_capacity(words);
        let mut total = 0u32;
        for (i, &word) in bits.iter().enumerate() {
            offsets.push(total);
            total = total.wrapping_add(word.count_ones());
            let base = (i as u32) * 64;
            let mut w = word;
            while w != 0 {
                let tz = w.trailing_zeros();
                ids.push(base + tz);
                w &= w - 1;
            }
        }
        Ok(Self { ids, bits, offsets })
    }

    #[inline]
    pub(crate) fn pos(&self, n: u32) -> Option<u32> {
        let i = (n as usize) / 64;
        let w = *self.bits.get(i)?;
        let b = 1u64 << (n % 64);
        (w & b != 0).then(|| self.offsets[i] + (w & (b - 1)).count_ones())
    }
}

pub(crate) fn dsu_root(parents: &mut [u32], mut i: u32) -> u32 {
    while parents[i as usize] != i {
        let p = parents[i as usize];
        parents[i as usize] = parents[p as usize];
        i = parents[i as usize];
    }
    i
}

#[inline]
pub(crate) fn route(p: &str) -> &str {
    if p.is_empty() {
        "r"
    } else {
        p
    }
}

/// Pack a binary beta path into `u64` (< 63 bits) with side-table fallback for deep paths.
pub(crate) fn pack_path(path: &str, long_paths: &mut Vec<String>) -> Result<u64, ClassesError> {
    if !path.bytes().all(|b| b == b'0' || b == b'1') {
        return Err(ClassesError::BuildFailed(format!(
            "invalid binary beta path '{path}'"
        )));
    }
    if path.len() < 63 {
        let mut v = 1u64;
        for b in path.bytes() {
            v = (v << 1) | u64::from(b == b'1');
        }
        Ok(v)
    } else {
        let idx = u64::try_from(long_paths.len())
            .map_err(|_| ClassesError::BuildFailed("long path side-table overflow".into()))?;
        if idx >= LONG_PATH {
            return Err(ClassesError::BuildFailed(
                "long path side-table overflow".into(),
            ));
        }
        long_paths.push(path.to_owned());
        Ok(LONG_PATH | idx)
    }
}

pub(crate) fn unpack_path(packed: u64, long_paths: &[String]) -> Result<String, ClassesError> {
    if packed & LONG_PATH != 0 {
        let idx = (packed & !LONG_PATH) as usize;
        return long_paths
            .get(idx)
            .cloned()
            .ok_or_else(|| ClassesError::BuildFailed("missing packed long path".into()));
    }
    if packed == 0 {
        return Err(ClassesError::BuildFailed("corrupt packed path 0".into()));
    }
    if packed == 1 {
        return Ok("r".to_owned());
    }
    let len = (63 - packed.leading_zeros()) as usize;
    let mut out = String::with_capacity(len);
    for shift in (0..len).rev() {
        out.push(if (packed >> shift) & 1 != 0 { '1' } else { '0' });
    }
    Ok(out)
}

pub(crate) struct Forest<'a> {
    pub(crate) ids: &'a Exceptions,
    pub(crate) parents: Vec<u32>,
    pub(crate) links: usize,
    pub(crate) out: String,
}

impl<'a> Forest<'a> {
    pub(crate) fn new(ids: &'a Exceptions) -> Self {
        let count = ids.ids.len() as u32;
        Self {
            ids,
            parents: (0..count).collect(),
            links: 0,
            out: String::new(),
        }
    }

    pub(crate) fn join(&mut self, a: u32, b: u32, p: &str, q: &str) {
        let x = dsu_root(&mut self.parents, a);
        let y = dsu_root(&mut self.parents, b);
        if x != y {
            self.parents[x.max(y) as usize] = x.min(y);
            self.out.push_str(&format!(
                "{} {} {p} {q}\n",
                self.ids.ids[a as usize], self.ids.ids[b as usize]
            ));
            self.links += 1;
        }
    }
}

/// Shared late-positive classifier parameterized by tape-to-rank encoder (`prefix_rank` vs `preorder_rank`).
pub(crate) fn resolve_late_with(
    limit: u32,
    lids: &[u32],
    max_nodes: u64,
    budget: grammar::Budget,
    parallel: bool,
    encode_tape: fn(&[u64]) -> Option<Rank>,
) -> Result<BTreeMap<u32, LateKey>, ClassesError> {
    if limit == 0 || limit >= NEG {
        return Err(ClassesError::InvalidFormat(format!(
            "invalid limit {limit}"
        )));
    }
    if lids.is_empty() {
        return Ok(BTreeMap::new());
    }
    for (i, &n) in lids.iter().enumerate() {
        if n >= limit || (i > 0 && n <= lids[i - 1]) {
            return Err(ClassesError::InvalidFormat(format!(
                "late LIDs must be strictly ascending and < {limit}, got {n}"
            )));
        }
    }
    let ids: Vec<Rank> = lids.iter().map(|&n| Rank::Small(u64::from(n))).collect();
    let classes = grammar::classify(&ids, 0, budget, 1200, parallel);
    let mut engine = Engine::default();
    let mut out = BTreeMap::new();
    let node_cap = BigUint::from(max_nodes);
    for (i, class_opt) in classes.into_iter().enumerate() {
        let n = lids[i];
        let c = class_opt
            .ok_or_else(|| ClassesError::BuildFailed(format!("failed to classify late LID {n}")))?;
        if c.ambiguous {
            return Err(ClassesError::BuildFailed(format!(
                "ambiguous compact classification for late LID {n}"
            )));
        }
        let rep = *lids.get(c.representative).ok_or_else(|| {
            ClassesError::BuildFailed(format!("invalid representative index for late LID {n}"))
        })?;
        if rep > n {
            return Err(ClassesError::BuildFailed(format!(
                "representative {rep} exceeds late LID {n}"
            )));
        }
        let is_compact =
            c.symbol.is_some() || c.nodes.as_ref().is_none_or(|nodes| nodes > &node_cap);
        let key = if is_compact {
            LateKey::Compact(rep)
        } else {
            let form = engine
                .normalize_compact(&ids[i], 0, budget)
                .ok_or_else(|| {
                    ClassesError::BuildFailed(format!("normalize_compact failed for late LID {n}"))
                })?;
            let len = (&form.nodes + &form.binders).to_usize().ok_or_else(|| {
                ClassesError::BuildFailed(format!("prefix length overflow for late LID {n}"))
            })?;
            if len > 1_000_000 {
                return Err(ClassesError::BuildFailed(format!(
                    "explicit late prefix exceeds 1_000_000 tokens for LID {n}"
                )));
            }
            let tokens = form.prefix(len + 1, 5_000_000).ok_or_else(|| {
                ClassesError::BuildFailed(format!("prefix extraction failed for late LID {n}"))
            })?;
            if tokens.len() != len {
                return Err(ClassesError::BuildFailed(format!(
                    "prefix token count mismatch for late LID {n}"
                )));
            }
            let rank = encode_tape(&tokens).ok_or_else(|| {
                ClassesError::BuildFailed(format!("rank reconstruction failed for late LID {n}"))
            })?;
            LateKey::Explicit(rank)
        };
        out.insert(n, key);
    }
    Ok(out)
}
