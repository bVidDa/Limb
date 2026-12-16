//! Certified Chaitin's Omega (`Ω_λ`) for Binary Lambda Calculus in exact `2^{-128}`
//! fixed-point (`u128`) arithmetic — zero floating-point operations anywhere.
//!
//! Combines three exact components into a mathematically sound `[lower, upper]` interval:
//! 1. Exact Kraft sum `K_closed` of all closed BLC terms computed via `BigUint::sqrt`
//!    interval propagation (`k_d = 2 - sqrt(2 + 2^{1-d} - k_{d+1})`) to 1 ULP (`2^{-128}`).
//! 2. Monotone Knaster–Tarski fixed-point solvers in `Q0.128` (rounded strictly down) over
//!    pairwise-disjoint, Lean-verified normalizing (`omega_norm`) and divergent (`omega_div`)
//!    structural grammars, plus their exact finite DP truncations `<= max_bits` to obtain
//!    rigorous infinite tail lower bounds `> max_bits`.
//! 3. Exhaustive BLC census on `4..=max_bits` contributing exact normalizing mass to `lower`
//!    and exact proven-divergent mass subtracted from `K_closed_hi` for `upper`.

use crate::census::{census_range, CensusConfig, CensusReport};
use crate::omega_div::{div_prefix_dp, solve_div_q128};
use crate::omega_norm::{norm_prefix_dp, solve_norm_q128};
use num_bigint::BigUint;
use num_traits::ToPrimitive;

/// Fixed-point depth for the structural fixed-point solvers (`0..=STRUCT_DEPTH`).
pub(crate) const STRUCT_DEPTH: usize = 42;
/// Fixed-point depth for exact `K_closed` interval propagation via `BigUint::sqrt`.
const K_DEPTH: usize = 180;
/// Internal binary precision for `K_closed` (`BigUint::sqrt`) before rounding to `Q0.128`.
const K_PREC: usize = 160;

/// Exact floor multiplication `floor((a * b) / 2^128)` for `Q0.128` fixed-point values.
#[inline]
pub fn q128_mul_floor(a: u128, b: u128) -> u128 {
    let mask = 0xffff_ffff_ffff_ffffu128;
    let a_lo = a & mask;
    let a_hi = a >> 64;
    let b_lo = b & mask;
    let b_hi = b >> 64;
    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;
    let mid = (p0 >> 64) + (p1 & mask) + (p2 & mask);
    p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64)
}

/// Exact `2^{-k}` in `Q0.128` (`1 <= k <= 128`).
#[inline]
pub const fn q128_pow2_neg(k: usize) -> u128 {
    if k == 0 || k > 128 {
        0
    } else {
        1u128 << (128 - k)
    }
}

/// Format a `Q0.128` fixed-point fraction `v / 2^128` as `"0.<bits>"` in binary (exact, zero floats).
pub fn format_q128_binary(v: u128, bits: usize) -> String {
    let n = bits.min(128);
    let mut out = String::with_capacity(n + 2);
    out.push_str("0.");
    for i in 0..n {
        let bit = (v >> (127 - i)) & 1;
        out.push(if bit == 1 { '1' } else { '0' });
    }
    out
}

/// Format a `Q0.128` fixed-point fraction `v / 2^128` as `"0.<digits>"` in base 10 (exact, zero floats).
pub fn format_q128_decimal(v: u128, digits: usize) -> String {
    decimal_endpoint(v, digits, false)
}

/// Round outward so displaying fewer digits can never shrink a certified interval.
pub fn format_q128_decimal_upper(v: u128, digits: usize) -> String {
    decimal_endpoint(v, digits, true)
}

fn decimal_endpoint(v: u128, digits: usize, upper: bool) -> String {
    // All Q0.128 fractions terminate within 128 decimal places.
    let n = digits.min(128);
    let scale = BigUint::from(10u8).pow(n as u32);
    let scaled = BigUint::from(v) * &scale;
    let mut units = &scaled >> 128usize;
    if upper && v.trailing_zeros() < 128 - n as u32 {
        units += 1u8;
    }
    let mut out = if units == scale {
        format!("1.{}", "0".repeat(n))
    } else if n == 0 {
        "0.".to_owned()
    } else {
        format!("0.{units:0n$}")
    };
    out.extend(std::iter::repeat_n('0', digits - n));
    out
}

/// Round a Q0.128 upper endpoint up to the requested binary precision.
pub fn format_q128_binary_upper(v: u128, bits: usize) -> String {
    if bits >= 128 || v == 0 {
        return format_q128_binary(v, bits);
    }
    if bits == 0 {
        return "1.".into();
    }
    let mask = u128::MAX >> bits;
    match v.checked_add(mask) {
        Some(rounded) => format_q128_binary(rounded, bits),
        None => format!("1.{}", "0".repeat(bits)),
    }
}

/// Exact integer ceiling square root `ceil(sqrt(n))`.
fn isqrt_ceil(n: &BigUint) -> BigUint {
    let s = n.sqrt();
    if &(&s * &s) < n {
        s + 1u8
    } else {
        s
    }
}

/// Compute certified `[k_lo[d], k_hi[d]]` in `Q0.128` for all binder depths `0..=max_d`,
/// accurate to within 1 ULP (`2^{-128}`).
pub fn k_depth_bounds(max_d: usize) -> (Vec<u128>, Vec<u128>) {
    let depth = K_DEPTH.max(max_d + 140);
    let one = BigUint::from(1u8) << K_PREC;
    let two = BigUint::from(2u8) << K_PREC;

    let mut lo = vec![BigUint::ZERO; depth + 1];
    let mut hi = vec![BigUint::ZERO; depth + 1];
    lo[depth] = BigUint::ZERO;
    hi[depth] = one.clone();

    for d in (0..depth).rev() {
        let (term_lo, term_hi) = if d == 0 {
            (two.clone(), two.clone())
        } else if d <= K_PREC + 1 {
            let t = BigUint::from(1u8) << (K_PREC + 1 - d);
            (t.clone(), t)
        } else {
            (BigUint::ZERO, BigUint::from(1u8))
        };
        let rad_hi = &two + &term_hi - &lo[d + 1];
        let sq_hi = isqrt_ceil(&(&rad_hi << K_PREC));
        lo[d] = if sq_hi >= two {
            BigUint::ZERO
        } else {
            &two - &sq_hi
        };

        let rad_lo = &two + &term_lo - &hi[d + 1];
        let sq_lo = (&rad_lo << K_PREC).sqrt();
        hi[d] = if sq_lo >= two {
            BigUint::ZERO
        } else {
            &two - &sq_lo
        };
    }

    let drop_bits = K_PREC - 128;
    let round_up = (BigUint::from(1u8) << drop_bits) - 1u8;
    let mut q_lo = Vec::with_capacity(max_d + 1);
    let mut q_hi = Vec::with_capacity(max_d + 1);
    for d in 0..=max_d {
        let l = (&lo[d] >> drop_bits).to_u128().unwrap_or(u128::MAX);
        let h = ((&hi[d] + &round_up) >> drop_bits)
            .to_u128()
            .unwrap_or(u128::MAX);
        q_lo.push(l);
        q_hi.push(h);
    }
    (q_lo, q_hi)
}

/// Certified `[K_closed_lo, K_closed_hi]` in `Q0.128` accurate to 1 ULP (`2^{-128}`).
pub fn k_closed_bounds() -> (u128, u128) {
    let (lo, hi) = k_depth_bounds(0);
    (lo[0], hi[0])
}

/// Certified Chaitin's Omega (`Ω_λ`) interval proof in exact `2^{-128}` fixed-point (`u128`).
#[derive(Clone, Debug)]
pub struct OmegaCert {
    pub max_bits: usize,
    pub k_closed_lo: u128,
    pub k_closed_hi: u128,
    pub census_normal_q128: u128,
    pub census_divergent_q128: u128,
    pub census_open: u64,
    pub structural_total_lo_q128: u128,
    pub structural_prefix_q128: u128,
    pub structural_tail_lo_q128: u128,
    pub div_structural_total_lo_q128: u128,
    pub div_structural_prefix_q128: u128,
    pub div_structural_tail_lo_q128: u128,
    pub lower_q128: u128,
    pub upper_q128: u128,
    pub certified_binary: String,
    pub certified_digits: usize,
}

impl OmegaCert {
    pub fn lower_decimal(&self, digits: usize) -> String {
        format_q128_decimal(self.lower_q128, digits)
    }

    pub fn upper_decimal(&self, digits: usize) -> String {
        format_q128_decimal_upper(self.upper_q128, digits)
    }

    pub fn lower_binary(&self, bits: usize) -> String {
        format_q128_binary(self.lower_q128, bits)
    }

    pub fn upper_binary(&self, bits: usize) -> String {
        format_q128_binary_upper(self.upper_q128, bits)
    }
}

/// Build a certified [`OmegaCert`] from an already-computed exhaustive BLC [`CensusReport`]
/// covering `4..=max_bits`.
pub fn certify_omega_from_census(report: &CensusReport) -> OmegaCert {
    let max_bits = report.rows.last().map_or(0, |r| r.bits);
    let (k_lo, k_hi) = k_depth_bounds(STRUCT_DEPTH);
    let norm = solve_norm_q128(&k_lo);
    let structural_total_lo = norm.a[0] + norm.l[0];
    let div_structural_total_lo = solve_div_q128(&k_lo, &norm);
    let (structural_prefix, div_structural_prefix) = if max_bits >= 4 {
        let norm_dp = norm_prefix_dp(max_bits);
        let (div_prefix, _) = div_prefix_dp(max_bits, &norm_dp);
        (norm_dp.prefix_q128, div_prefix)
    } else {
        (0, 0)
    };
    let structural_tail_lo = structural_total_lo.saturating_sub(structural_prefix);
    let div_structural_tail_lo = div_structural_total_lo.saturating_sub(div_structural_prefix);

    let mut census_normal = 0u128;
    let mut census_divergent = 0u128;
    let mut census_open = 0u64;
    for row in &report.rows {
        if row.bits >= 4 && row.bits <= 128 {
            census_normal += u128::from(row.normal) << (128 - row.bits);
            census_divergent += u128::from(row.divergent) << (128 - row.bits);
        }
        census_open += row.open;
    }

    let lower_q128 = census_normal + structural_tail_lo;
    let upper_q128 = k_hi[0]
        .saturating_sub(census_divergent)
        .saturating_sub(div_structural_tail_lo);

    let mut certified_binary = String::from("0.");
    let mut certified_digits = 0usize;
    for i in 0..128 {
        let lb = (lower_q128 >> (127 - i)) & 1;
        let ub = (upper_q128 >> (127 - i)) & 1;
        if lb == ub {
            certified_binary.push(if lb == 1 { '1' } else { '0' });
            certified_digits += 1;
        } else {
            break;
        }
    }

    OmegaCert {
        max_bits,
        k_closed_lo: k_lo[0],
        k_closed_hi: k_hi[0],
        census_normal_q128: census_normal,
        census_divergent_q128: census_divergent,
        census_open,
        structural_total_lo_q128: structural_total_lo,
        structural_prefix_q128: structural_prefix,
        structural_tail_lo_q128: structural_tail_lo,
        div_structural_total_lo_q128: div_structural_total_lo,
        div_structural_prefix_q128: div_structural_prefix,
        div_structural_tail_lo_q128: div_structural_tail_lo,
        lower_q128,
        upper_q128,
        certified_binary,
        certified_digits,
    }
}

/// Run an exhaustive BLC census over `4..=max_bits` and certify Chaitin's Omega `Ω_λ`.
pub fn certify_omega(max_bits: usize, cfg: CensusConfig) -> OmegaCert {
    let report = census_range(4, max_bits, cfg);
    certify_omega_from_census(&report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rounded_views_enclose_exact_endpoints() {
        let half = 1u128 << 127;
        for (v, decimal, binary) in [
            (0, "0.00", "0.00"),
            (1, "0.01", "0.01"),
            (half, "0.50", "0.10"),
            (half + 1, "0.51", "0.11"),
            (u128::MAX, "1.00", "1.00"),
        ] {
            assert_eq!(format_q128_decimal_upper(v, 2), decimal);
            assert_eq!(format_q128_binary_upper(v, 2), binary);
            assert_eq!(
                format_q128_decimal_upper(v, 129),
                format_q128_decimal(v, 129)
            );
            assert_eq!(format_q128_binary_upper(v, 128), format_q128_binary(v, 128));
        }
        let hi = 42868580434809121013914314210632381715;
        assert_eq!(format_q128_decimal_upper(hi, 11), "0.12597943533");
    }

    #[test]
    fn k_closed_accurate_to_1_ulp_q128() {
        let (lo, hi) = k_closed_bounds();
        assert!(lo <= hi);
        assert!(
            hi - lo <= 1,
            "K_closed interval width exceeded 1 ULP: {}",
            hi - lo
        );
        assert!(format_q128_decimal(lo, 12).starts_with("0.126002847974"));
        assert!(format_q128_binary(lo, 12).starts_with("0.001000000100"));
    }

    #[test]
    fn structural_fixed_point_dominates_finite_dp() {
        let (k_lo, _) = k_depth_bounds(STRUCT_DEPTH);
        let norm = solve_norm_q128(&k_lo);
        let total = norm.a[0] + norm.l[0];
        let div_total = solve_div_q128(&k_lo, &norm);
        let norm_dp = norm_prefix_dp(24);
        let (div_prefix, _) = div_prefix_dp(24, &norm_dp);
        assert!(total > norm_dp.prefix_q128);
        assert!(div_total > div_prefix);
        assert!(total + div_total < k_lo[0]);
    }

    #[test]
    fn dp_never_overcounts_exhaustive_census_up_to_35() {
        let report = census_range(4, 35, CensusConfig::default());
        let norm_dp = norm_prefix_dp(35);
        let (_, div_counts) = div_prefix_dp(35, &norm_dp);
        for row in &report.rows {
            let n = row.bits;
            let norm_cnt = norm_dp.s_a[n][0] + norm_dp.s_l[n][0];
            let div_cnt = div_counts[n];
            assert!(
                norm_cnt <= u128::from(row.normal),
                "norm DP overcounted at n={n}: dp={norm_cnt} > census={}",
                row.normal
            );
            assert!(
                div_cnt <= u128::from(row.divergent),
                "div DP overcounted at n={n}: dp={div_cnt} > census={}",
                row.divergent
            );
        }
    }
}
