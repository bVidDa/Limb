//! Two-level block division reader for radices known only dynamically during decode.
//!
//! Maintains `N = r + m * Q` with `r < m`. When `b | m`, dividing both `r` and `m` by `b`
//! extracts the digit without touching `Q`. Supplying `b^k` rewrites `Q = t + b^k * Q'`
//! and updates `(r, m) -> (r + m * t, m * b^k)`.

use crate::lid::{head, head_big, packed_head, read_tree};
use crate::{Node, APP, GAMMA};
use num_bigint::BigUint;
use num_integer::Integer;
use num_traits::ToPrimitive;

// R = N - b * Q fits in a u64 word. Computing (low - q * b) mod 2^64 recovers R
// directly from the quotient while reusing N's buffer.
#[inline]
fn take_digit(value: &mut BigUint, b: u64) -> u64 {
    let low = value.iter_u64_digits().next().unwrap_or(0);
    if let Ok(base) = u32::try_from(b) {
        *value = std::mem::take(value) / base;
    } else {
        *value /= b;
    }
    let q = value.iter_u64_digits().next().unwrap_or(0);
    low.wrapping_sub(q.wrapping_mul(b))
}

struct Block {
    value: BigUint,
    modulus: BigUint,
    spent: u64,
}

impl Block {
    fn new() -> Self {
        Self {
            value: BigUint::ZERO,
            modulus: 1u32.into(),
            spent: 1,
        }
    }

    // Consumed factors only affect `modulus` on the next extension or join.
    fn sync(&mut self) {
        if self.spent != 1 {
            self.modulus /= self.spent;
            self.spent = 1;
        }
    }

    fn consume(&mut self, b: u64) {
        if let Some(product) = self.spent.checked_mul(b) {
            self.spent = product;
        } else {
            self.sync();
            self.spent = b;
        }
    }

    // Powers of two only shift the high BigUint.
    fn extend_bits(&mut self, rest: &mut BigUint, words: u32) {
        self.sync();
        let low = BigUint::new(rest.iter_u32_digits().take(words as usize).collect());
        let bits = words * 32;
        *rest >>= bits;
        self.value += &self.modulus * low;
        self.modulus <<= bits;
    }

    fn extend(&mut self, rest: &mut BigUint, factor: &BigUint) {
        self.sync();
        let (q, r) = rest.div_rem(factor);
        *rest = q;
        self.value += &self.modulus * r;
        self.modulus *= factor;
    }

    fn join(&mut self, rest: &mut BigUint) {
        self.sync();
        *rest *= &self.modulus;
        *rest += &self.value;
        *self = Self::new();
    }
}

#[derive(Default, Clone, Copy)]
struct Supply {
    radix: u64,
    digits: u32,
    words: u32,
}

const SMALL: usize = 64;
const LARGE_SLOTS: usize = 256;
const SLOTS: usize = SMALL + LARGE_SLOTS;

fn power(b: u64) -> (u32, u64) {
    if b == 2 {
        return (32, 1 << 32);
    }
    let mut digits = 1;
    let mut word = b;
    while let Some(next) = word.checked_mul(b) {
        word = next;
        digits += 1;
    }
    (digits, word)
}

struct Reader {
    high: BigUint,
    mid: Block,
    low: Block,
    supply: [Supply; SLOTS],
}

impl Reader {
    fn new(n: &BigUint) -> Self {
        Self {
            high: n.clone(),
            mid: Block::new(),
            low: Block::new(),
            supply: [Supply::default(); SLOTS],
        }
    }

    fn join(&mut self) {
        self.mid.join(&mut self.high);
        self.low.join(&mut self.high);
        self.supply.fill(Supply::default());
    }

    #[inline]
    fn stock(&mut self, b: u64, qty: u32) {
        let i = if b < SMALL as u64 {
            b as usize
        } else {
            // After stripping powers of two, large radices are odd; drop bit 0 for full table spread.
            SMALL + (b >> 1) as usize % LARGE_SLOTS
        };
        if self.supply[i].radix != b || self.supply[i].digits < qty {
            self.refill(b, i);
        }
        self.supply[i].digits -= qty;
    }

    fn refill(&mut self, b: u64, i: usize) {
        if self.supply[i].radix != 0 && self.supply[i].radix != b {
            self.join();
        }
        let stock = &mut self.supply[i];
        stock.radix = b;
        let (digits, word) = power(b);
        if stock.words == 0 && self.high != BigUint::ZERO {
            let count = if b >= SMALL as u64 {
                1
            } else if b == 2 {
                16
            } else {
                (self.high.bits() / 2048).clamp(1, 16) as u32
            };
            if b == 2 {
                self.mid.extend_bits(&mut self.high, count);
            } else {
                self.mid
                    .extend(&mut self.high, &BigUint::from(word).pow(count));
            }
            stock.words = count;
        }
        self.low.sync();
        let r = if b == 2 {
            let lo = self.mid.value.iter_u32_digits().next().unwrap_or(0);
            self.mid.value >>= 32u32;
            u64::from(lo)
        } else {
            take_digit(&mut self.mid.value, word)
        };
        self.low.value += &self.low.modulus * r;
        self.low.modulus *= word;
        if self.high != BigUint::ZERO {
            self.mid.consume(word);
            stock.words -= 1;
        }
        stock.digits += digits;
    }

    fn digit(&mut self, b: u64, offset: u64) -> u64 {
        if b < SMALL as u64 {
            let mut k = b;
            let z = k.trailing_zeros();
            if z != 0 {
                self.stock(2, z);
                k >>= z;
            }
            for p in [3, 5, 7] {
                if k.is_multiple_of(p) {
                    k /= p;
                    let mut qty = 1;
                    while k.is_multiple_of(p) {
                        k /= p;
                        qty += 1;
                    }
                    self.stock(p, qty);
                }
            }
            if k > 1 {
                self.stock(k, 1);
            }
        } else {
            let z = b.trailing_zeros();
            let odd = b >> z;
            if odd > 1 {
                self.stock(odd, 1);
            }
            if z > 32 {
                self.stock(2, 32);
                self.stock(2, z - 32);
            } else if z != 0 {
                self.stock(2, z);
            }
        }
        if offset != 0 {
            if self.low.value.to_u64().is_some_and(|x| x < offset) {
                self.join();
                if let Some(v) = self.high.to_u64().filter(|v| *v < offset) {
                    self.high = BigUint::ZERO;
                    return v;
                }
                self.high -= offset;
                let bit = self.high.bit(0);
                self.high >>= 1;
                return offset + u64::from(bit);
            }
            self.low.value -= offset;
        }
        let r = take_digit(&mut self.low.value, b);
        self.low.consume(b);
        offset + r
    }

    fn node(&mut self, depth: u64, more: bool) -> Option<Node> {
        if depth > u64::MAX - GAMMA - 2 {
            self.join();
            return head_big(&mut self.high, depth, more);
        }
        for k in 0..GAMMA {
            let d = depth + k;
            let r = if more {
                self.digit(d + 2, 0)
            } else {
                self.digit(2, d)
            };
            if r != d {
                return Some(Node {
                    k,
                    v: if r > d { APP } else { r },
                    right: 0,
                });
            }
        }
        // v_2(n+1) counts trailing ones of n; carry stops at first zero bit.
        let mut z = 0;
        while self.digit(2, 0) != 0 {
            z += 1;
            if z == 64 {
                return None;
            }
        }
        let mut extra = (1u64 << z) - 1;
        for i in 0..z {
            extra += self.digit(2, 0) << i;
        }
        let d = (depth + GAMMA).checked_add(extra)?;
        if more && d != u64::MAX {
            let r = self.digit(d + 1, 0);
            return Some(Node {
                k: d - depth,
                v: if r == d { APP } else { r },
                right: 0,
            });
        }
        self.join();
        packed_head(&mut self.high, depth, d, more)
    }
}

pub(crate) fn decode(n: &BigUint, context: u64, out: &mut Vec<Node>) -> Option<()> {
    let mut reader = Reader::new(n);
    let mut spine = if context == 0 { n.trailing_ones() } else { 0 };
    reader.high >>= spine;
    let mut small = None;
    read_tree(context, out, |d, more| {
        if spine != 0 {
            spine -= 1;
            return Some(Node {
                k: 0,
                v: APP,
                right: 0,
            });
        }
        if let Some(n) = &mut small {
            return head(n, d, more);
        }
        if reader.high == BigUint::ZERO && reader.mid.value == BigUint::ZERO {
            if let Some(mut n) = reader.low.value.to_u64() {
                let t = head(&mut n, d, more)?;
                small = Some(n);
                return Some(t);
            }
        }
        reader.node(d, more)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn quotient_and_remainder() {
        for b in [
            2,
            3,
            7,
            1 << 31,
            u32::MAX as u64,
            1 << 32,
            1 << 63,
            u64::MAX,
        ] {
            for q in [
                BigUint::ZERO,
                BigUint::from(u64::MAX),
                (BigUint::from(1u8) << 2001usize) + 35u8,
            ] {
                for r in [0, 1, b - 1] {
                    let mut n = &q * b + r;
                    assert_eq!(take_digit(&mut n, b), r);
                    assert_eq!(n, q);
                }
            }
        }
    }

    #[test]
    fn shared_factors_and_collisions() {
        let mut value = (BigUint::from(1u8) << 32768usize) - 173u32;
        let mut r = Reader::new(&value);
        for pass in 0..96 {
            for b in (2..64).chain([
                130,
                6,
                15,
                27,
                131,
                643,
                262,
                259,
                8,
                63,
                64,
                192,
                1u64 << 63,
                3u64 << 62,
                386,
                u64::MAX,
            ]) {
                let offset = if b == 2 { 99 } else { 0 };
                if value < BigUint::from(offset) {
                    assert_eq!(r.digit(b, offset), value.to_u64().unwrap());
                    value = BigUint::ZERO;
                    break;
                }
                let (q, x) = (&value - offset).div_rem(&BigUint::from(b));
                assert_eq!(
                    r.digit(b, offset),
                    offset + x.to_u64().unwrap(),
                    "{pass} {b}"
                );
                value = q;
            }
            if pass % 13 == 0 {
                r.join();
                assert_eq!(r.high, value);
            }
        }
        r.join();
        assert_eq!(r.high, value);
        assert_eq!(value, BigUint::ZERO);
    }

    #[test]
    fn borrow_from_high_and_partly_used_words() {
        let mut value = BigUint::from(1u8) << 8192usize;
        let mut r = Reader::new(&value);
        for (base, offset) in [(2u64, 9u64), (32, 0), (12, 0), (27, 0), (30, 0), (7, 0)]
            .into_iter()
            .cycle()
            .take(900)
        {
            let (q, x) = (&value - offset).div_rem(&BigUint::from(base));
            assert_eq!(r.digit(base, offset), offset + x.to_u64().unwrap());
            value = q;
        }
        r.join();
        assert_eq!(r.high, value);
    }
}
