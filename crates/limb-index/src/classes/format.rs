//! Binary `formas.bin` codecs (`FormsEncoder`, `FormsTable`, `InverseTable`) and re-exports.

pub use super::manifest::{ClassesError, Fact, Manifest, COMPACT_SENTINEL, FORMAT_ID, NEG};
pub use super::text::{
    format_late, parse_late, parse_links, prefix_rank, preorder_rank, validate_route, LateKey,
    LinkRow,
};

use super::manifest::{bit, mark, read_u32_le};
use limb_codec::Rank;
use num_bigint::BigUint;
use num_traits::ToPrimitive;
use std::collections::{HashMap, HashSet};

/// Encoder for `formas.bin` enforcing canonical strictly ascending directory entries.
pub struct FormsEncoder {
    limit: u32,
    last_r: Option<u32>,
    entries: Vec<(u32, u32)>,
    payload: Vec<u8>,
}

impl FormsEncoder {
    pub fn new(limit: u32) -> Self {
        Self {
            limit,
            last_r: None,
            entries: Vec::new(),
            payload: Vec::new(),
        }
    }

    fn record_root(&mut self, r: u32) -> Result<(), ClassesError> {
        if r >= self.limit {
            return Err(ClassesError::OutOfBounds {
                lid: r,
                limit: self.limit,
            });
        }
        if self.last_r.is_some_and(|prev| r <= prev) {
            return Err(ClassesError::InvalidFormat(format!(
                "non-ascending forms root {r}"
            )));
        }
        self.last_r = Some(r);
        Ok(())
    }

    pub fn push_rank(&mut self, r: u32, key: &Rank) -> Result<(), ClassesError> {
        let small = match key {
            Rank::Small(x) => Some(*x),
            Rank::Big(b) => b.to_u64(),
        };
        if let Some(x) = small {
            if x == u64::from(r) {
                return Ok(());
            }
            if x < u64::from(NEG) {
                if x <= u64::from(r) {
                    return Err(ClassesError::InvalidFormat(format!(
                        "redundant or backward inline normal form {x} for root {r}"
                    )));
                }
                self.record_root(r)?;
                self.entries.push((r, x as u32));
                return Ok(());
            }
            self.record_root(r)?;
            let offset = self.push_payload(&x.to_le_bytes())?;
            self.entries.push((r, NEG | offset));
            return Ok(());
        }
        if let Rank::Big(b) = key {
            self.record_root(r)?;
            let offset = self.push_payload(&b.to_bytes_le())?;
            self.entries.push((r, NEG | offset));
        }
        Ok(())
    }

    pub fn push_compact(&mut self, r: u32) -> Result<(), ClassesError> {
        self.record_root(r)?;
        self.entries.push((r, COMPACT_SENTINEL));
        Ok(())
    }

    fn push_payload(&mut self, bytes: &[u8]) -> Result<u32, ClassesError> {
        let offset = u32::try_from(self.payload.len())
            .map_err(|_| ClassesError::InvalidFormat("formas.bin payload exceeds 2 GiB".into()))?;
        if offset >= NEG - 1 {
            return Err(ClassesError::InvalidFormat(
                "formas.bin offset exceeds 2^31 - 2".into(),
            ));
        }
        let len = u32::try_from(bytes.len())
            .map_err(|_| ClassesError::InvalidFormat("rank payload exceeds u32::MAX".into()))?;
        self.payload.extend_from_slice(&len.to_le_bytes());
        self.payload.extend_from_slice(bytes);
        Ok(offset)
    }

    pub fn finish(self) -> Result<Vec<u8>, ClassesError> {
        let count = u32::try_from(self.entries.len())
            .map_err(|_| ClassesError::InvalidFormat("formas.bin entry count overflow".into()))?;
        let mut out = Vec::with_capacity(4 + 8 * self.entries.len() + self.payload.len());
        out.extend_from_slice(&count.to_le_bytes());
        for (r, code) in self.entries {
            out.extend_from_slice(&r.to_le_bytes());
            out.extend_from_slice(&code.to_le_bytes());
        }
        out.extend_from_slice(&self.payload);
        Ok(out)
    }
}

/// Zero-copy binary-search view over `formas.bin`.
#[derive(Clone, Debug)]
pub struct FormsTable {
    limit: u32,
    count: usize,
    payload_offset: usize,
    data: Vec<u8>,
}

impl FormsTable {
    pub fn parse(limit: u32, data: Vec<u8>) -> Result<Self, ClassesError> {
        if limit == 0 || limit >= NEG {
            return Err(ClassesError::InvalidFormat(format!(
                "invalid limit {limit}"
            )));
        }
        let count = read_u32_le(&data)
            .ok_or_else(|| ClassesError::InvalidFormat("formas.bin truncated header".into()))?;
        if count > limit {
            return Err(ClassesError::InvalidFormat(
                "formas.bin count exceeds limit".into(),
            ));
        }
        let count = count as usize;
        let payload_offset = count
            .checked_mul(8)
            .and_then(|n| n.checked_add(4))
            .ok_or_else(|| ClassesError::InvalidFormat("formas.bin directory overflow".into()))?;
        if payload_offset > data.len() {
            return Err(ClassesError::InvalidFormat(
                "formas.bin truncated directory".into(),
            ));
        }
        Ok(Self {
            limit,
            count,
            payload_offset,
            data,
        })
    }

    #[inline]
    fn key_at(&self, i: usize) -> u32 {
        read_u32_le(&self.data[4 + 8 * i..]).unwrap_or(0)
    }

    #[inline]
    fn code_at(&self, i: usize) -> u32 {
        read_u32_le(&self.data[8 + 8 * i..]).unwrap_or(0)
    }

    /// Look up the explicit normal LID for a positive class representative `r`.
    /// Returns `Ok(None)` for compact/symbolic forms (`u32::MAX`).
    pub fn normal_lid(&self, r: u32) -> Result<Option<Rank>, ClassesError> {
        if r >= self.limit {
            return Err(ClassesError::OutOfBounds {
                lid: r,
                limit: self.limit,
            });
        }
        let (mut lo, mut hi) = (0usize, self.count);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            match self.key_at(mid).cmp(&r) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => {
                    let code = self.code_at(mid);
                    if code == COMPACT_SENTINEL {
                        return Ok(None);
                    }
                    if code < NEG {
                        return Ok(Some(Rank::Small(u64::from(code))));
                    }
                    let start = self.payload_offset + (code & !NEG) as usize;
                    let len =
                        read_u32_le(self.data.get(start..).unwrap_or(&[])).ok_or_else(|| {
                            ClassesError::InvalidFormat("truncated forms payload length".into())
                        })? as usize;
                    let body = self.data.get(start + 4..start + 4 + len).ok_or_else(|| {
                        ClassesError::InvalidFormat("truncated forms payload body".into())
                    })?;
                    return decode_payload_rank(body).map(Some);
                }
            }
        }
        Ok(Some(Rank::Small(u64::from(r))))
    }
}

fn decode_payload_rank(bytes: &[u8]) -> Result<Rank, ClassesError> {
    if bytes.len() < 8 {
        return Err(ClassesError::InvalidFormat(
            "forms payload shorter than 8 bytes".into(),
        ));
    }
    if bytes.len() == 8 {
        let arr: [u8; 8] = bytes
            .try_into()
            .map_err(|_| ClassesError::InvalidFormat("invalid 8-byte rank".into()))?;
        let x = u64::from_le_bytes(arr);
        if x < u64::from(NEG) {
            return Err(ClassesError::InvalidFormat(
                "inline rank stored in payload".into(),
            ));
        }
        Ok(Rank::Small(x))
    } else {
        if bytes[bytes.len() - 1] == 0 {
            return Err(ClassesError::InvalidFormat(
                "non-canonical trailing zero in big rank".into(),
            ));
        }
        Ok(Rank::Big(BigUint::from_bytes_le(bytes)))
    }
}

/// Strict auditor inverse map enforcing every ordering, contiguity, and bijectivity invariant.
pub struct InverseTable {
    limit: u32,
    changed: Vec<u8>,
    explicit: HashMap<Rank, u32>,
    compact: HashSet<u32>,
}

impl InverseTable {
    pub fn parse(limit: u32, data: &[u8]) -> Result<Self, ClassesError> {
        if limit == 0 || limit >= NEG {
            return Err(ClassesError::InvalidFormat(format!(
                "invalid limit {limit}"
            )));
        }
        let count_u32 = read_u32_le(data)
            .ok_or_else(|| ClassesError::InvalidFormat("formas.bin header truncated".into()))?;
        if count_u32 > limit {
            return Err(ClassesError::InvalidFormat(
                "formas.bin header count exceeds limit".into(),
            ));
        }
        let count = count_u32 as usize;
        if count > (data.len() - 4) / 8 {
            return Err(ClassesError::InvalidFormat(
                "formas.bin directory truncated".into(),
            ));
        }
        let (directory, tail) = data[4..].split_at(8 * count);
        let mut table = Self {
            limit,
            changed: vec![0; limit.div_ceil(8) as usize],
            explicit: HashMap::with_capacity(count),
            compact: HashSet::new(),
        };
        let mut lower = 0u32;
        let mut offset = 0usize;
        for chunk in directory.as_chunks::<8>().0 {
            let r = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let code = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
            if r < lower || r >= limit || bit(&table.changed, r) {
                return Err(ClassesError::InvalidFormat(format!(
                    "invalid forms root {r}"
                )));
            }
            mark(&mut table.changed, r);
            lower = r + 1;
            let rank = if code == COMPACT_SENTINEL {
                table.compact.insert(r);
                continue;
            } else if code < NEG {
                if code <= r {
                    return Err(ClassesError::InvalidFormat(format!(
                        "redundant or backward redirection {code} at root {r}"
                    )));
                }
                if code < limit {
                    mark(&mut table.changed, code);
                }
                Rank::Small(u64::from(code))
            } else {
                if (code & !NEG) as usize != offset || tail.len().saturating_sub(offset) < 4 {
                    return Err(ClassesError::InvalidFormat(
                        "non-contiguous forms offset".into(),
                    ));
                }
                let len = read_u32_le(&tail[offset..])
                    .ok_or_else(|| ClassesError::InvalidFormat("truncated payload length".into()))?
                    as usize;
                offset += 4;
                if len < 8 || len > tail.len() - offset {
                    return Err(ClassesError::InvalidFormat(
                        "invalid forms payload length".into(),
                    ));
                }
                let bytes = &tail[offset..offset + len];
                offset += len;
                decode_payload_rank(bytes)?
            };
            if table.explicit.insert(rank, r).is_some() {
                return Err(ClassesError::InvalidFormat(
                    "duplicate normal form in formas.bin".into(),
                ));
            }
        }
        if offset != tail.len() {
            return Err(ClassesError::InvalidFormat(
                "trailing bytes in formas.bin".into(),
            ));
        }
        Ok(table)
    }

    pub fn limit(&self) -> u32 {
        self.limit
    }

    pub fn root(&self, rank: &Rank) -> Option<u32> {
        if let Rank::Small(n) = rank {
            if *n < u64::from(self.limit) && !bit(&self.changed, *n as u32) {
                return Some(*n as u32);
            }
        }
        self.explicit.get(rank).copied()
    }

    pub fn is_compact(&self, root: u32) -> bool {
        self.compact.contains(&root)
    }

    pub fn exceptional_count(&self) -> usize {
        self.explicit.len() + self.compact.len()
    }
}
