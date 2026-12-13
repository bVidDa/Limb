//! Three-state sign prefix (`Positive`, `Negative`, `Open`) for streaming census proving.
//!
//! Stores two aligned LSB-first bitmasks (`known` and `negative`) of exact length
//! `limit.div_ceil(8)` with trailing padding bits strictly zeroed:
//! - `known = 1, negative = 0` -> [`SignState::Positive`]
//! - `known = 1, negative = 1` -> [`SignState::Negative`]
//! - `known = 0, negative = 0` -> [`SignState::Open`]
//!
//! The invariant `negative[i] & !known[i] == 0` ensures `negative_bytes()` is 100%
//! byte-compatible with `NL-classes-1` (`signos.bin`) and `NuevoLambda`'s `censo500`/`censo1000`.
//! Pure Rust, `wasm32-unknown-unknown` clean, zero `unwrap()` panics in library code.

/// Classification state of a LID inside a [`TriSigns`] prefix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignState {
    Positive,
    Negative,
    Open,
}

/// Compact 2-bit-per-LID sign prefix over `[0, limit)` supporting open cases without
/// freezing confluence-link transfer for subsequent chunks.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TriSigns {
    limit: u64,
    known: Vec<u8>,
    negative: Vec<u8>,
}

#[inline]
fn byte_len(limit: u64) -> Result<usize, &'static str> {
    usize::try_from(limit.div_ceil(8)).map_err(|_| "TriSigns limit exceeds address space")
}

#[inline]
fn tail_mask(limit: u64) -> u8 {
    let rem = (limit % 8) as u8;
    if rem == 0 {
        0xFF
    } else {
        (1u8 << rem) - 1
    }
}

fn all_known_mask(limit: u64, len: usize) -> Vec<u8> {
    let mut known = vec![0xFFu8; len];
    if let Some(last) = known.last_mut() {
        *last = tail_mask(limit);
    }
    known
}

#[inline]
fn set_range_ones(bits: &mut [u8], start: u64, end: u64) {
    if start >= end {
        return;
    }
    let first_byte = (start / 8) as usize;
    let last_byte = ((end - 1) / 8) as usize;
    let start_bit = (start % 8) as u8;
    let end_bit = ((end - 1) % 8) as u8;
    let start_mask = 0xFFu8 << start_bit;
    let end_mask = if end_bit == 7 {
        0xFFu8
    } else {
        (1u8 << (end_bit + 1)) - 1
    };
    if first_byte == last_byte {
        bits[first_byte] |= start_mask & end_mask;
        return;
    }
    bits[first_byte] |= start_mask;
    if first_byte + 1 < last_byte {
        bits[first_byte + 1..last_byte].fill(0xFF);
    }
    bits[last_byte] |= end_mask;
}

#[inline]
fn clear_range_zeros(bits: &mut [u8], start: u64, end: u64) {
    if start >= end {
        return;
    }
    let first_byte = (start / 8) as usize;
    let last_byte = ((end - 1) / 8) as usize;
    let start_bit = (start % 8) as u8;
    let end_bit = ((end - 1) % 8) as u8;
    let start_mask = 0xFFu8 << start_bit;
    let end_mask = if end_bit == 7 {
        0xFFu8
    } else {
        (1u8 << (end_bit + 1)) - 1
    };
    if first_byte == last_byte {
        bits[first_byte] &= !(start_mask & end_mask);
        return;
    }
    bits[first_byte] &= !start_mask;
    if first_byte + 1 < last_byte {
        bits[first_byte + 1..last_byte].fill(0);
    }
    bits[last_byte] &= !end_mask;
}

impl TriSigns {
    /// Construct an empty prefix covering `[0, 0)`.
    pub fn new() -> Self {
        Self::default()
    }

    /// Construct a fully known, all-positive prefix covering `[0, limit)`.
    pub fn new_all_positive(limit: u64) -> Self {
        let len = byte_len(limit).expect("bitmask size fits in usize");
        Self {
            limit,
            known: all_known_mask(limit, len),
            negative: vec![0u8; len],
        }
    }

    /// Construct a fully known prefix from a 1-bit closed `signs` bitmask (`1` = negative,
    /// `0` = positive). Resizes or masks trailing padding bits to uphold all invariants.
    pub fn from_known_signs(limit: u64, mut signs: Vec<u8>) -> Self {
        let len = byte_len(limit).expect("bitmask size fits in usize");
        signs.resize(len, 0);
        if let Some(last) = signs.last_mut() {
            *last &= tail_mask(limit);
        }
        Self {
            limit,
            known: all_known_mask(limit, len),
            negative: signs,
        }
    }

    /// Construct a [`TriSigns`] prefix from explicit `(limit, known, negative)` bitmasks,
    /// validating exact lengths, zeroed trailing padding bits, and the open-excludes-negative
    /// invariant (`negative[i] & !known[i] == 0`).
    pub fn from_parts(limit: u64, known: Vec<u8>, negative: Vec<u8>) -> Result<Self, &'static str> {
        let expected = byte_len(limit)?;
        if known.len() != expected {
            return Err("known bitmask length mismatch");
        }
        if negative.len() != expected {
            return Err("negative bitmask length mismatch");
        }
        let rem = (limit % 8) as u8;
        if rem != 0 {
            if let (Some(&k_last), Some(&n_last)) = (known.last(), negative.last()) {
                if (k_last >> rem) != 0 || (n_last >> rem) != 0 {
                    return Err("non-zero trailing padding bits");
                }
            }
        }
        for (&k, &n) in known.iter().zip(negative.iter()) {
            if (n & !k) != 0 {
                return Err("negative bit set on open LID");
            }
        }
        Ok(Self {
            limit,
            known,
            negative,
        })
    }

    /// Number of LIDs covered by this prefix (`[0, limit)`).
    #[inline]
    pub fn limit(&self) -> u64 {
        self.limit
    }

    /// Returns `true` when `limit == 0`.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.limit == 0
    }

    /// Query the classification state of `lid`, returning `None` for `lid >= self.limit()`.
    #[inline]
    pub fn state(&self, lid: u64) -> Option<SignState> {
        if lid >= self.limit {
            return None;
        }
        let idx = usize::try_from(lid / 8).ok()?;
        let mask = 1u8 << (lid % 8);
        let k = *self.known.get(idx)?;
        if k & mask == 0 {
            return Some(SignState::Open);
        }
        let n = *self.negative.get(idx)?;
        if n & mask != 0 {
            Some(SignState::Negative)
        } else {
            Some(SignState::Positive)
        }
    }

    /// Extend the prefix to cover `[chunk_start, chunk_end)`.
    ///
    /// Every LID in `[chunk_start, chunk_end)` is marked `known = 1` and `negative = 0`
    /// by default; LIDs in `negatives` within the chunk receive `negative = 1`; LIDs in
    /// `open` within the chunk receive `known = 0, negative = 0`. Any gap `[self.limit,
    /// chunk_start)` remains `Open` (`known = 0, negative = 0`), and trailing padding
    /// bits stay strictly `0`.
    pub fn extend_chunk(
        &mut self,
        chunk_start: u64,
        chunk_end: u64,
        negatives: &[u64],
        open: &[u64],
    ) {
        if chunk_end <= chunk_start {
            return;
        }
        let new_limit = self.limit.max(chunk_end);
        let new_len = byte_len(new_limit).expect("bitmask size fits in usize");
        if self.known.len() < new_len {
            self.known.resize(new_len, 0);
            self.negative.resize(new_len, 0);
        }
        set_range_ones(&mut self.known, chunk_start, chunk_end);
        clear_range_zeros(&mut self.negative, chunk_start, chunk_end);
        for &lid in negatives {
            if lid >= chunk_start && lid < chunk_end {
                let idx = (lid / 8) as usize;
                self.negative[idx] |= 1u8 << (lid % 8);
            }
        }
        for &lid in open {
            if lid >= chunk_start && lid < chunk_end {
                let idx = (lid / 8) as usize;
                let mask = 1u8 << (lid % 8);
                self.known[idx] &= !mask;
                self.negative[idx] &= !mask;
            }
        }
        self.limit = new_limit;
    }

    /// Raw LSB-first `known` bitmask (`limit.div_ceil(8)` bytes, `1` = resolved, `0` = open).
    #[inline]
    pub fn known_bytes(&self) -> &[u8] {
        &self.known
    }

    /// Raw LSB-first `negative` bitmask (`limit.div_ceil(8)` bytes, `1` = negative, `0` = positive or open).
    /// Byte-identical to `signos.bin` for `NL-classes-1` and `NuevoLambda`.
    #[inline]
    pub fn negative_bytes(&self) -> &[u8] {
        &self.negative
    }

    /// Return all open LIDs in `[0, limit)` in strictly ascending order.
    pub fn open_lids(&self) -> Vec<u64> {
        let mut out = Vec::new();
        let last_idx = self.known.len().saturating_sub(1);
        let last_valid = tail_mask(self.limit);
        for (i, &byte) in self.known.iter().enumerate() {
            let valid = if i == last_idx { last_valid } else { 0xFF };
            let mut open_bits = (!byte) & valid;
            while open_bits != 0 {
                let tz = open_bits.trailing_zeros();
                out.push((i as u64) * 8 + u64::from(tz));
                open_bits &= open_bits - 1;
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::queue::pack_signs;

    #[test]
    fn padding_and_validation_invariants() {
        let pos = TriSigns::new_all_positive(13);
        assert_eq!(pos.limit(), 13);
        assert_eq!(pos.known_bytes(), &[0xFF, 0x1F]);
        assert_eq!(pos.negative_bytes(), &[0x00, 0x00]);
        assert!(pos.open_lids().is_empty());
        for lid in 0..13 {
            assert_eq!(pos.state(lid), Some(SignState::Positive));
        }
        assert_eq!(pos.state(13), None);

        // Reject length mismatch, dirty padding, and negative-on-open violations.
        assert!(TriSigns::from_parts(13, vec![0xFF], vec![0, 0]).is_err());
        assert!(TriSigns::from_parts(13, vec![0xFF, 0x1F], vec![0]).is_err());
        assert!(TriSigns::from_parts(13, vec![0xFF, 0x3F], vec![0, 0]).is_err());
        assert!(TriSigns::from_parts(13, vec![0xFF, 0x1F], vec![0, 0x20]).is_err());
        assert!(TriSigns::from_parts(13, vec![0xFE, 0x1F], vec![0x01, 0x00]).is_err());

        // Valid open LID with negative=0 passes.
        let ok = TriSigns::from_parts(13, vec![0xFD, 0x1F], vec![0x01, 0x00]).unwrap();
        assert_eq!(ok.state(0), Some(SignState::Negative));
        assert_eq!(ok.state(1), Some(SignState::Open));
        assert_eq!(ok.state(2), Some(SignState::Positive));
        assert_eq!(ok.open_lids(), vec![1]);
    }

    #[test]
    fn extend_chunk_and_open_exclusion() {
        let mut tri = TriSigns::new();
        tri.extend_chunk(0, 10, &[3, 7, 99], &[5, 7]);
        assert_eq!(tri.limit(), 10);
        // LID 7 was in both negatives and open: open wins and clears negative bit.
        assert_eq!(tri.state(0), Some(SignState::Positive));
        assert_eq!(tri.state(3), Some(SignState::Negative));
        assert_eq!(tri.state(5), Some(SignState::Open));
        assert_eq!(tri.state(7), Some(SignState::Open));
        assert_eq!(tri.state(9), Some(SignState::Positive));
        assert_eq!(tri.state(10), None);
        assert_eq!(tri.open_lids(), vec![5, 7]);
        // Trailing pad bits strictly 0.
        assert_eq!(tri.known_bytes()[1] >> 2, 0);
        assert_eq!(tri.negative_bytes()[1] >> 2, 0);

        // Extend second chunk across byte boundaries.
        tri.extend_chunk(10, 29, &[10, 16, 28], &[15, 27]);
        assert_eq!(tri.limit(), 29);
        assert_eq!(tri.state(3), Some(SignState::Negative));
        assert_eq!(tri.state(5), Some(SignState::Open));
        assert_eq!(tri.state(10), Some(SignState::Negative));
        assert_eq!(tri.state(15), Some(SignState::Open));
        assert_eq!(tri.state(16), Some(SignState::Negative));
        assert_eq!(tri.state(27), Some(SignState::Open));
        assert_eq!(tri.state(28), Some(SignState::Negative));
        assert_eq!(tri.state(29), None);
        assert_eq!(tri.open_lids(), vec![5, 7, 15, 27]);
        assert!(TriSigns::from_parts(
            tri.limit(),
            tri.known_bytes().to_vec(),
            tri.negative_bytes().to_vec()
        )
        .is_ok());
    }

    #[test]
    fn nl_classes_byte_parity() {
        let negs = [441, 883, 1521, 3033, 5293, 9999];
        let packed = pack_signs(10_005, &negs);
        let from_1bit = TriSigns::from_known_signs(10_005, packed.clone());
        assert_eq!(from_1bit.negative_bytes(), packed.as_slice());
        assert!(from_1bit.open_lids().is_empty());

        let mut streamed = TriSigns::new();
        streamed.extend_chunk(0, 4096, &[441, 883, 1521, 3033], &[]);
        streamed.extend_chunk(4096, 10_005, &[5293, 9999], &[]);
        assert_eq!(streamed.negative_bytes(), packed.as_slice());
        assert_eq!(streamed, from_1bit);
    }
}
