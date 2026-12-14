//! Certified Chaitin's Omega (`Ω_λ`) for Binary Lambda Calculus in exact `2^{-128}`
//! fixed-point (`u128`) arithmetic — zero floating-point operations anywhere.
//!
//! Combines three exact components into a mathematically sound `[lower, upper]` interval:
//! 1. Exact Kraft sum `K_closed` of all closed BLC terms computed via `BigUint::sqrt`
//!    interval propagation (`k_d = 2 - sqrt(2 + 2^{1-d} - k_{d+1})`) to 1 ULP (`2^{-128}`).
//! 2. Monotone Knaster–Tarski fixed-point solver in `Q0.128` (rounded strictly down) over a
//!    pairwise-disjoint, provably normalizing structural grammar (`A`, `L`, `A_no`, `L_no`,
//!    `A_st`, `L_sf`, `L_app`), plus its exact finite DP truncation `<= max_bits` to obtain a
//!    rigorous infinite tail lower bound `> max_bits`.
//! 3. Exhaustive BLC census on `4..=max_bits` contributing exact normalizing mass to `lower`
//!    and exact proven-divergent mass subtracted from `K_closed_hi` for `upper`.

use crate::census::{census_range, CensusConfig, CensusReport};
use crate::enum_blc::count_table_u128;
use num_bigint::BigUint;
use num_traits::ToPrimitive;

/// Fixed-point depth for the structural fixed-point solver (`0..=STRUCT_DEPTH`).
const STRUCT_DEPTH: usize = 42;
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
    let mut rem = BigUint::from(v);
    let shift = 128usize;
    let mask = (BigUint::from(1u8) << shift) - 1u8;
    let mut out = String::with_capacity(digits + 2);
    out.push_str("0.");
    for _ in 0..digits {
        rem *= 10u8;
        let d = (&rem >> shift).to_u8().unwrap_or(0);
        out.push((b'0' + d) as char);
        rem &= &mask;
    }
    out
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
        // 2^{1 - d} scaled by 2^{K_PREC}:
        let (term_lo, term_hi) = if d == 0 {
            (two.clone(), two.clone())
        } else if d <= K_PREC + 1 {
            let t = BigUint::from(1u8) << (K_PREC + 1 - d);
            (t.clone(), t)
        } else {
            (BigUint::ZERO, BigUint::from(1u8))
        };
        // k_d = 2 - sqrt(2 + 2^{1-d} - k_{d+1})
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

/// Minimal-closure leaf tables `(A_no, L_no, A_st_used, L_sf_used)` and structural fixed-point
/// lower bound `H_struct[0]` in exact `Q0.128` (Knaster–Tarski monotone iteration, rounded down).
struct StructuralTables {
    a_no: Vec<Vec<u128>>,
    l_no: Vec<Vec<u128>>,
    a_st_used: Vec<Vec<u128>>,
    l_sf_used: Vec<Vec<u128>>,
    a: Vec<u128>,
    l: Vec<u128>,
}

/// Solve the subtraction-free monotone structural fixed point in exact `Q0.128` (floor rounding).
fn solve_structural_q128(k_lo: &[u128]) -> StructuralTables {
    let d_max = STRUCT_DEPTH;
    let mut a_no = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_no_app = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_no = vec![vec![0u128; d_max + 1]; d_max + 1];

    // Pass 1: Monotone fixed point for (A_no, L_no) — terms avoiding Var(t) in normal form.
    for _ in 0..220 {
        for d in (1..d_max).rev() {
            let v_d = (1u128 << 127) - (1u128 << (127 - d));
            for t in 0..d {
                let vt = v_d - q128_pow2_neg(t + 2);
                let h_cur = a_no[d][t] + l_no[d][t];
                let an = vt
                    + (q128_mul_floor(a_no[d][t], h_cur) >> 2)
                    + (q128_mul_floor(a_no[d + 1][t + 1], a_no[d][t]) >> 4);
                let lap = (q128_mul_floor(l_no_app[d][t], a_no[d][t]) >> 2)
                    + (q128_mul_floor(l_no[d + 1][t + 1], a_no[d][t]) >> 4);
                let h_next = a_no[d + 1][t + 1] + l_no[d + 1][t + 1];
                let ln = (h_next >> 2) + lap;
                a_no[d][t] = an;
                l_no_app[d][t] = lap;
                l_no[d][t] = ln;
            }
        }
    }

    // Pass 2: Monotone fixed point for (A_st_used, L_sf_used) — disjoint from (A_no, L_no),
    // using Var(t) safely (never in function position).
    let mut a_st_used = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_sf_used = vec![vec![0u128; d_max + 1]; d_max + 1];
    for _ in 0..220 {
        for d in (1..d_max).rev() {
            for t in 0..d {
                let var_t = q128_pow2_neg(t + 2);
                let var_tp1 = q128_pow2_neg(t + 3);
                let an_cur = a_no[d][t];
                let ln_cur = l_no[d][t];
                let ast_cur = a_st_used[d][t];
                let lsf_cur = l_sf_used[d][t];
                let h_sf_used = ast_cur + lsf_cur + var_t;
                let h_sf = an_cur + ln_cur + h_sf_used;
                let a_st = an_cur + ast_cur;

                let ast_next = (q128_mul_floor(an_cur, h_sf_used) >> 2)
                    + (q128_mul_floor(ast_cur, h_sf) >> 2)
                    + (q128_mul_floor(a_no[d + 1][t + 1], ast_cur) >> 4)
                    + (q128_mul_floor(a_st_used[d + 1][t + 1], a_st) >> 4);

                let h_sf_used_up = a_st_used[d + 1][t + 1] + l_sf_used[d + 1][t + 1] + var_tp1;
                let lsf_next = (h_sf_used_up >> 2)
                    + (q128_mul_floor(l_no[d + 1][t + 1], ast_cur) >> 4)
                    + (q128_mul_floor(l_sf_used[d + 1][t + 1] + var_tp1, a_st) >> 4);

                a_st_used[d][t] = ast_next;
                l_sf_used[d][t] = lsf_next;
            }
        }
    }

    // Pass 3: Main monotone fixed point for (A, L_app, L) using fixed Pass-1 & Pass-2 tables.
    let mut a = vec![0u128; d_max + 1];
    let mut l_other_app = vec![0u128; d_max + 1];
    let mut l = vec![0u128; d_max + 1];
    let ki_body = q128_pow2_neg(4); // Lam(Var(0)) = 0010 (4 bits), inside L_no[d+1][0]
    let k_body = q128_pow2_neg(5); // Lam(Var(1)) = 00110 (5 bits), inside L_sf_used[d+1][0]

    for _ in 0..260 {
        for d in (0..d_max).rev() {
            let v_d = if d == 0 {
                0
            } else {
                (1u128 << 127) - (1u128 << (127 - d))
            };
            let h_cur = a[d] + l[d];
            let h_up = a[d + 1] + l[d + 1];
            let a_no_up = a_no[d + 1][0];
            let l_no_up = l_no[d + 1][0];
            let h_no_up = a_no_up + l_no_up;
            let a_st_u_up = a_st_used[d + 1][0];
            let l_sf_u_up = l_sf_used[d + 1][0];
            let var0_up = q128_pow2_neg(2); // Var(0) = 10 (2 bits)
            let h_sf_u_up = a_st_u_up + l_sf_u_up + var0_up;
            let h_sf_up = h_no_up + h_sf_u_up;
            let a_st_up = a_no_up + a_st_u_up;

            // Fixed-constant subtraction is strictly monotone in a[d+1] and l[d+1].
            let a_unsafe_up = a[d + 1].saturating_sub(a_st_up + var0_up);
            let l_unsafe_up = h_up.saturating_sub(h_sf_up).saturating_sub(a_unsafe_up);

            // Disjoint App-to-Lambda subcategories inside L_app[d]:
            //   l_no_app: App(I, Lam(H_no)) [8 bits + |b|] + App(K, H[d]) [9 bits + |x|]
            //   l_sf_app: App(I, Lam(H_sf_used)) [8 bits + |b|] + App(K_I, K[d]) [8 bits + |x|]
            let l_no_app = (h_no_up >> 8) + (h_cur >> 9);
            let l_sf_app = (h_sf_u_up >> 8) + (k_lo[d] >> 8);

            // Remaining App terms in L_app[d] (strictly disjoint from l_no_app and l_sf_app):
            let l_no_minus_ki = l_no_up.saturating_sub(ki_body);
            let l_sf_u_minus_k = l_sf_u_up.saturating_sub(k_body);
            let l_minus_lam_sf = l[d].saturating_sub(h_sf_up >> 2);

            let l_other_next = (q128_mul_floor(l_no_minus_ki, k_lo[d]) >> 4)
                + (q128_mul_floor(l_sf_u_minus_k, h_cur) >> 4)
                + (l_minus_lam_sf >> 6) // App(I, arg in L[d] \ Lam(H_sf))
                + (q128_mul_floor(l_unsafe_up, a[d]) >> 4)
                + (h_sf_up >> 12) // App(Lam(App(Var(0), m in H_sf)), I)
                + (q128_mul_floor(k_lo[d + 1], l_no_up) >> 10) // App(Lam(App(Var(0), m)), Lam(L_no))
                + (q128_mul_floor(l_no_app, k_lo[d]) >> 2)
                + (q128_mul_floor(l_sf_app, h_cur) >> 2)
                + (q128_mul_floor(l_other_app[d], a[d]) >> 2);

            let a_next = v_d
                + (q128_mul_floor(a[d], h_cur) >> 2)
                + (q128_mul_floor(a_no_up, k_lo[d]) >> 4)
                + (q128_mul_floor(a_st_u_up, h_cur) >> 4)
                + (a[d] >> 6) // App(I, arg in A[d])
                + (q128_mul_floor(a_unsafe_up, a[d]) >> 4)
                + (q128_mul_floor(k_lo[d + 1], a_no_up) >> 10);

            a[d] = a_next;
            l_other_app[d] = l_other_next;
            l[d] = (h_up >> 2) + l_no_app + l_sf_app + l_other_next;
        }
    }

    StructuralTables {
        a_no,
        l_no,
        a_st_used,
        l_sf_used,
        a,
        l,
    }
}

/// Solve the subtraction-free monotone divergent structural fixed point in exact `Q0.128`
/// (floor rounding) combining `Trap.Safe` table `R_div` (`(1,0,1)`, `(6,-,6)`, `(6,-,1)`,
/// `(0,1,6)`, `(2,2,1)`, `(2,6,6)`, `(2t,2t,1)`, `(3,6,6)`, `(7,1,1)`, `(7,6,6)`, `(7t,1,1)`,
/// `(4,-,3)`, `(5,-,2)`, `(8,-,7)`) with Church-Rosser confluence over `A[d]` / `A_no[d][0]`.
fn solve_divergent_q128(k_lo: &[u128], norm: &StructuralTables) -> u128 {
    let d_max = STRUCT_DEPTH;
    let mut x2 = vec![0u128; d_max + 1];
    let mut s3_app = vec![0u128; d_max + 1];
    let mut b2 = vec![0u128; d_max + 1];
    let mut m2 = vec![0u128; d_max + 1];
    let mut m3_pure = vec![0u128; d_max + 1];
    let mut m3_app = vec![0u128; d_max + 1];
    let mut d_hered = vec![0u128; d_max + 1];
    let mut d_top = vec![0u128; d_max + 1];

    // Pass 1: X2[d] = Var(0)-equivalent terms (mark 2 under Var0:2, mark 6 under Var0:6):
    //   Var(0) | App(I, X2) | App(Lam(Var(1)), T[d])
    let v0 = q128_pow2_neg(2);
    for _ in 0..80 {
        for d in 1..d_max {
            x2[d] = v0 + (x2[d] >> 6) + (k_lo[d] >> 7);
        }
    }

    // Pass 2: Syntactically disjoint lambda bodies:
    //   s3_pure_body = {Var(0), Lam(Var(1)), Lam(App(Var(1), Var(0))), Lam(Lam(Var(2))), App(I, Var(0))}
    //   s3_app[d] -> L3_app (mark 3, safe on D_hered); excludes App(I, Var(0)) so App(X2, ...) is disjoint
    //   b2[d] -> L2 (mark 2, safe on M2 and D_hered); includes App(X2, X2), App(X2, L2[0] U B2),
    //            App(Lam(x y | y x), X2 U B2)
    let (k1, xy, k2, ix) = (
        q128_pow2_neg(5),
        q128_pow2_neg(9),
        q128_pow2_neg(8),
        q128_pow2_neg(8),
    );
    let s3_pure_body = v0 + k1 + xy + k2 + ix;
    let s3_pure_no_x = k1 + xy + k2;
    let l3_pure = s3_pure_body >> 2;
    let (lam_xx, h0_lam) = (q128_pow2_neg(10), (norm.a[0] + norm.l[0]) >> 2);
    let lam_v1_excl = q128_pow2_neg(2) + q128_pow2_neg(3);
    for _ in 0..180 {
        let l2_closed = b2[1] >> 2;
        for d in 1..d_max {
            let ano = norm.a_no[d][0];
            let s3_all = s3_pure_body + s3_app[d];
            let s3_no_x = s3_pure_no_x + s3_app[d];
            let lam_v1_app = k_lo[d + 1].saturating_sub(lam_v1_excl) >> 7;
            // App(I, s3_no_x) excludes {Var0, App(I, Var0)}, so S3_app is 100% disjoint from X2.
            s3_app[d] = lam_v1_app
                + ((ano + l3_pure + h0_lam) >> 4)
                + (q128_mul_floor(s3_app[d], k_lo[d]) >> 2) // App(S3_app, T)
                + (q128_mul_floor(ano, s3_all) >> 2) // App(A_no, S3)
                + (s3_no_x >> 6) // App(I, S3 \ {Var0, I Var0})
                + (s3_all >> 9); // App(K, S3)
            let x2_b2 = x2[d] + b2[d];
            b2[d] = lam_xx // Lam(App(Var(1), Var(1)))
                + (k_lo[d + 1] >> 12) // Lam(App(App(Var(1), Var(1)), T))
                + (q128_mul_floor(x2[d], x2[d] + l2_closed + b2[d]) >> 2) // App(X2, X2 U L2[0] U B2)
                + (q128_mul_floor(l2_closed, x2_b2) >> 2) // App(L2[0], X2 U B2)
                + (x2_b2 >> 10) // App(Lam(x y), X2 U B2) + App(Lam(y x), X2 U B2): 2 * (>> 11)
                + (b2[d] >> 6) // App(I, B2)
                + (b2[d] >> 9) // App(K, B2)
                + (q128_mul_floor(b2[d], k_lo[d]) >> 2) // App(B2, T)
                + (q128_mul_floor(ano, b2[d]) >> 2); // App(A_no, B2)
        }
    }

    // Pass 2: M2 (mark 2), M3_pure (mark 7), M3_app (mark 3), closed under I, K_I A, and K _ A.
    for _ in 0..180 {
        let (m2_lam, m3p_lam, m3a_lam) = (m2[0] >> 2, m3_pure[0] >> 2, m3_app[0] >> 2);
        for d in 0..d_max {
            let kd = k_lo[d];
            m2[d] = (b2[d + 1] >> 2)
                + (q128_mul_floor(m2_lam, kd) >> 2)
                + (m2[d] >> 6)
                + (q128_mul_floor(m2[d], kd) >> 11) // App(App(K, M2), T)
                + (q128_mul_floor(kd, m2[d]) >> 10); // App(App(K_I, T), M2)
            m3_pure[d] = l3_pure
                + (q128_mul_floor(m3p_lam, kd) >> 2)
                + (m3_pure[d] >> 6)
                + (q128_mul_floor(m3_pure[d], kd) >> 11)
                + (q128_mul_floor(kd, m3_pure[d]) >> 10);
            m3_app[d] = (s3_app[d + 1] >> 2)
                + (q128_mul_floor(m3a_lam, kd) >> 2)
                + (m3_app[d] >> 6)
                + (q128_mul_floor(m3_app[d], kd) >> 11)
                + (q128_mul_floor(kd, m3_app[d]) >> 10);
        }
    }

    // Pass 3: Monotone divergent sets D_hered (mark 6) and D_top (mark 1).
    let l3_yx = q128_pow2_neg(11); // Lam(Lam(App(Var(0), Var(1)))) = 11 bits, mark 7t: (7t, 1, 1)
    let l2_yxx = q128_pow2_neg(16); // Lam(Lam(App(Var(0), App(Var(1), Var(1))))) = 16 bits, mark 2t
    for _ in 0..240 {
        let d0_lam = d_hered[0] >> 2;
        let lam_x_d0 = d_top[0] >> 6; // Lam(App(Var(0), D_top[0])) has mark 1 (closed right child)
        for d in (0..d_max).rev() {
            let d_common = (q128_mul_floor(d_hered[d], k_lo[d]) >> 2)
                + (q128_mul_floor(norm.a[d], d_top[d]) >> 2)
                + (q128_mul_floor(m2[d], m2[d] + d_hered[d]) >> 2)
                + (q128_mul_floor(m3_app[d], d_hered[d]) >> 2);
            let d_app_hered = d_common + (q128_mul_floor(m3_pure[d], d_hered[d]) >> 2);
            // Extra D_top apps: App(L3_yx, D_top), App(L2_yxx, M2 + L2_yxx), App(M2, L2_yxx), App(Lam(x D0), A)
            let d_app_top = d_common
                + (q128_mul_floor(m3_pure[d] + l3_yx, d_top[d]) >> 2)
                + (q128_mul_floor(l2_yxx, m2[d] + l2_yxx) >> 2)
                + (q128_mul_floor(m2[d], l2_yxx) >> 2)
                + (q128_mul_floor(lam_x_d0, norm.a[d]) >> 2);
            let d_open_lam = if d >= 1 {
                q128_mul_floor(norm.a_no[d + 1][0], d_top[0]) >> 4
            } else {
                0
            };
            d_hered[d] = d_app_hered + d0_lam + d_open_lam;
            d_top[d] = d_app_top + (d_top[d + 1] >> 2);
        }
    }
    d_top[0]
}

/// Exact integer DP counting the exact number of closed terms of length `n <= max_bits`
/// belonging to the SAME normalizing and divergent structural grammars solved in `Q0.128`.
/// Returns `(norm_prefix_q128, div_prefix_q128)`.
fn structural_prefixes_q128(max_bits: usize) -> (u128, u128) {
    let d_max = STRUCT_DEPTH;
    let total_t = count_table_u128(max_bits);

    let mut s_ano = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_lno_app = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_lno = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_ast_u = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_lsf_u = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_a = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_lno_app0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_lsf_app0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_lother = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_x2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_s3_app = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_s3 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_b2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3p = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3a = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_d = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dtop = vec![vec![0u128; d_max + 1]; max_bits + 1];

    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);
        for d in 1..=d_lim {
            for t in 0..d {
                let vt = u128::from(n - 2 < d && n - 2 != t);
                let mut an = vt;
                let mut lap = 0u128;
                let mut ast_u = 0u128;
                let mut lsf_u = 0u128;
                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let hno_r = s_ano[r][d][t] + s_lno[r][d][t];
                        let var_t_r = u128::from(r == t + 2);
                        let hsf_u_r = s_ast_u[r][d][t] + s_lsf_u[r][d][t] + var_t_r;
                        let hsf_r = hno_r + hsf_u_r;
                        an += s_ano[j][d][t] * hno_r;
                        lap += s_lno_app[j][d][t] * s_ano[r][d][t];
                        ast_u += s_ano[j][d][t] * hsf_u_r + s_ast_u[j][d][t] * hsf_r;
                    }
                }
                if n >= 8 {
                    for j in 2..=n - 6 {
                        let r = n - 4 - j;
                        let ast_r = s_ano[r][d][t] + s_ast_u[r][d][t];
                        let var_tp1_j = u128::from(j == t + 3);
                        an += s_ano[j][d + 1][t + 1] * s_ano[r][d][t];
                        lap += s_lno[j][d + 1][t + 1] * s_ano[r][d][t];
                        ast_u += s_ano[j][d + 1][t + 1] * s_ast_u[r][d][t]
                            + s_ast_u[j][d + 1][t + 1] * ast_r;
                        lsf_u += s_lno[j][d + 1][t + 1] * s_ast_u[r][d][t]
                            + (s_lsf_u[j][d + 1][t + 1] + var_tp1_j) * ast_r;
                    }
                }
                let ln = (s_ano[n - 2][d + 1][t + 1] + s_lno[n - 2][d + 1][t + 1]) + lap;
                let var_tp1_up = u128::from(n - 2 == t + 3);
                lsf_u += s_ast_u[n - 2][d + 1][t + 1] + s_lsf_u[n - 2][d + 1][t + 1] + var_tp1_up;
                s_ano[n][d][t] = an;
                s_lno_app[n][d][t] = lap;
                s_lno[n][d][t] = ln;
                s_ast_u[n][d][t] = ast_u;
                s_lsf_u[n][d][t] = lsf_u;
            }
        }

        for d in 0..=d_lim {
            let v = u128::from(n - 2 < d);
            let t_d = |len: usize| -> u128 {
                total_t
                    .get(len)
                    .and_then(|row| row.get(d))
                    .copied()
                    .unwrap_or(0)
            };
            let t_dp1 = |len: usize| -> u128 {
                total_t
                    .get(len)
                    .and_then(|row| row.get(d + 1))
                    .copied()
                    .unwrap_or(0)
            };

            let l_no_app = if n >= 8 {
                s_ano[n - 8][d + 1][0] + s_lno[n - 8][d + 1][0]
            } else {
                0
            } + if n >= 9 {
                s_a[n - 9][d] + s_l[n - 9][d]
            } else {
                0
            };
            let l_sf_app = if n >= 8 {
                let var0 = u128::from(n - 8 == 2);
                s_ast_u[n - 8][d + 1][0] + s_lsf_u[n - 8][d + 1][0] + var0 + t_d(n - 8)
            } else {
                0
            };

            let mut a_val = v;
            let mut l_other = 0u128;

            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let h_r = s_a[r][d] + s_l[r][d];
                    a_val += s_a[j][d] * h_r;
                    l_other += s_lno_app0[j][d] * t_d(r)
                        + s_lsf_app0[j][d] * h_r
                        + s_lother[j][d] * s_a[r][d];
                }
            }
            if n >= 8 {
                for j in 2..=n - 6 {
                    let r = n - 4 - j;
                    let h_r = s_a[r][d] + s_l[r][d];
                    let a_no_j = s_ano[j][d + 1][0];
                    let l_no_j = s_lno[j][d + 1][0];
                    let a_st_u_j = s_ast_u[j][d + 1][0];
                    let l_sf_u_j = s_lsf_u[j][d + 1][0];
                    let var0_j = u128::from(j == 2);
                    let h_sf_j = a_no_j + l_no_j + a_st_u_j + l_sf_u_j + var0_j;
                    let a_st_j = a_no_j + a_st_u_j;
                    let h_up_j = s_a[j][d + 1] + s_l[j][d + 1];
                    let a_unsafe_j = s_a[j][d + 1].saturating_sub(a_st_j + var0_j);
                    let l_unsafe_j = h_up_j.saturating_sub(h_sf_j).saturating_sub(a_unsafe_j);

                    let l_no_minus_ki = l_no_j.saturating_sub(u128::from(j == 4));
                    let l_sf_u_minus_k = l_sf_u_j.saturating_sub(u128::from(j == 5));

                    a_val += a_no_j * t_d(r) + a_st_u_j * h_r + a_unsafe_j * s_a[r][d];
                    l_other +=
                        l_no_minus_ki * t_d(r) + l_sf_u_minus_k * h_r + l_unsafe_j * s_a[r][d];
                }
            }
            // App(I, arg): 6 + |arg|
            if n >= 8 {
                let r = n - 6;
                a_val += s_a[r][d];
                let lam_hsf_r = if r >= 4 {
                    let b = r - 2;
                    s_ano[b][d + 1][0]
                        + s_lno[b][d + 1][0]
                        + s_ast_u[b][d + 1][0]
                        + s_lsf_u[b][d + 1][0]
                        + u128::from(b == 2)
                } else {
                    0
                };
                l_other += s_l[r][d].saturating_sub(lam_hsf_r);
            }
            // App(Lam(App(Var(0), m in H_sf)), I): 12 + |m|
            if n >= 14 {
                let m = n - 12;
                let hsf_m = s_ano[m][d + 1][0]
                    + s_lno[m][d + 1][0]
                    + s_ast_u[m][d + 1][0]
                    + s_lsf_u[m][d + 1][0]
                    + u128::from(m == 2);
                l_other += hsf_m;
            }
            // App(Lam(App(Var(0), m)), Lam(c in H_no)): 10 + |m| + |c|
            if n >= 14 {
                for j in 2..=n - 12 {
                    let r = n - 10 - j;
                    let m_cnt = t_dp1(j);
                    a_val += m_cnt * s_ano[r][d + 1][0];
                    l_other += m_cnt * s_lno[r][d + 1][0];
                }
            }

            let l_val = (s_a[n - 2][d + 1] + s_l[n - 2][d + 1]) + l_no_app + l_sf_app + l_other;
            debug_assert!(
                a_val + l_val <= t_d(n),
                "structural DP exceeded total count at n={n}, d={d}"
            );
            s_a[n][d] = a_val;
            s_lno_app0[n][d] = l_no_app;
            s_lsf_app0[n][d] = l_sf_app;
            s_lother[n][d] = l_other;
            s_l[n][d] = l_val;

            // Exact divergent structural grammar DP matching solve_divergent_q128 term-for-term.
            let x2_val = if d >= 1 {
                u128::from(n == 2)
                    + if n >= 8 { s_x2[n - 6][d] } else { 0 }
                    + if n >= 9 { t_d(n - 7) } else { 0 }
            } else {
                0
            };
            let mut s3_a = u128::from(d >= 1 && (n == 8 || n == 11 || n == 15))
                + 2 * u128::from(d >= 1 && n == 14); // l3_pure has 4, 7, 10, 10, 11 -> +4 = 8, 11, 14, 14, 15
            let mut b2_val = u128::from(d >= 1 && n == 10);
            if d >= 1 {
                if n >= 6 {
                    s3_a += s_ano[n - 4][d][0];
                }
                if n >= 8 {
                    s3_a += s_a[n - 6][0] + s_l[n - 6][0]; // App(Var(0), Lam(H[0]))
                    s3_a += s_s3[n - 6][d].saturating_sub(u128::from(n == 8 || n == 14)); // App(I, S3 \ {Var0, I Var0})
                    b2_val += s_b2[n - 6][d];
                }
                if n >= 9 {
                    s3_a += t_dp1(n - 7).saturating_sub(u128::from(n == 9 || n == 10));
                }
                if n >= 11 {
                    s3_a += s_s3[n - 9][d];
                    b2_val += s_b2[n - 9][d];
                }
                if n >= 13 {
                    b2_val += 2 * (s_x2[n - 11][d] + s_b2[n - 11][d]); // App(Lam(x y | y x), X2 U B2)
                }
                if n >= 14 {
                    b2_val += t_dp1(n - 12); // Lam(App(App(Var(1), Var(1)), T))
                }
            }
            let mut m2_val = if n >= 4 { s_b2[n - 2][d + 1] } else { 0 }
                + if n >= 8 { s_m2[n - 6][d] } else { 0 };
            let mut m3p_val = u128::from(n == 4 || n == 7 || n == 11)
                + 2 * u128::from(n == 10) // 10 = Lam^3(Var2) and Lam(App(I, Var0))
                + if n >= 8 { s_m3p[n - 6][d] } else { 0 };
            let mut m3a_val = if n >= 4 { s_s3_app[n - 2][d + 1] } else { 0 }
                + if n >= 8 { s_m3a[n - 6][d] } else { 0 };
            let mut d_common = 0u128;
            let mut d_pure_h = 0u128;
            let mut d_pure_t = if n >= 15 { s_dtop[n - 13][d] } else { 0 }; // App(L3_yx, D_top)
            let mut d_lam_x = u128::from(n == 34); // App(L2_yxx, L2_yxx): 2+16+16 = 34
            if n >= 20 {
                d_lam_x += 2 * s_m2[n - 18][d]; // App(L2_yxx, M2) + App(M2, L2_yxx)
            }
            let mut d_open_lam = 0u128;
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    if d >= 1 {
                        s3_a += s_s3_app[j][d] * t_d(r) + s_ano[j][d][0] * s_s3[r][d];
                        let l2_r = if r >= 4 { s_b2[r - 2][1] } else { 0 };
                        b2_val += s_x2[j][d] * (s_x2[r][d] + l2_r + s_b2[r][d])
                            + s_b2[j][d] * t_d(r)
                            + s_ano[j][d][0] * s_b2[r][d];
                        if j >= 4 {
                            b2_val += s_b2[j - 2][1] * (s_x2[r][d] + s_b2[r][d]);
                        }
                        if n >= 8 && j <= n - 6 {
                            let r2 = n - 4 - j;
                            d_open_lam += s_ano[j][d + 1][0] * s_dtop[r2][0];
                        }
                    }
                    if j >= 4 {
                        m2_val += s_m2[j - 2][0] * t_d(r);
                        m3p_val += s_m3p[j - 2][0] * t_d(r);
                        m3a_val += s_m3a[j - 2][0] * t_d(r);
                    }
                    if j >= 8 {
                        d_lam_x += s_dtop[j - 6][0] * s_a[r][d];
                    }
                    if n >= 13 && j <= n - 11 {
                        let r_k = n - 11 - j;
                        m2_val += s_m2[j][d] * t_d(r_k);
                        m3p_val += s_m3p[j][d] * t_d(r_k);
                        m3a_val += s_m3a[j][d] * t_d(r_k);
                    }
                    if n >= 12 && j <= n - 10 {
                        let r_ki = n - 10 - j;
                        m2_val += t_d(j) * s_m2[r_ki][d];
                        m3p_val += t_d(j) * s_m3p[r_ki][d];
                        m3a_val += t_d(j) * s_m3a[r_ki][d];
                    }
                    d_common += s_d[j][d] * t_d(r)
                        + s_a[j][d] * s_dtop[r][d]
                        + s_m2[j][d] * (s_m2[r][d] + s_d[r][d])
                        + s_m3a[j][d] * s_d[r][d];
                    d_pure_h += s_m3p[j][d] * s_d[r][d];
                    d_pure_t += s_m3p[j][d] * s_dtop[r][d];
                }
            }
            let s3_val = u128::from(d >= 1 && (n == 2 || n == 5 || n == 9))
                + 2 * u128::from(d >= 1 && n == 8)
                + s3_a;
            let d_val = d_common + d_pure_h + d_open_lam + if n >= 4 { s_d[n - 2][0] } else { 0 };
            let dtop_val =
                d_common + d_pure_t + d_lam_x + if n >= 4 { s_dtop[n - 2][d + 1] } else { 0 };
            debug_assert!(
                a_val + l_val + dtop_val <= t_d(n),
                "norm + div structural DP exceeded total count at n={n}, d={d}"
            );
            s_x2[n][d] = x2_val;
            s_s3_app[n][d] = s3_a;
            s_s3[n][d] = s3_val;
            s_b2[n][d] = b2_val;
            s_m2[n][d] = m2_val;
            s_m3p[n][d] = m3p_val;
            s_m3a[n][d] = m3a_val;
            s_d[n][d] = d_val;
            s_dtop[n][d] = dtop_val;
        }
    }

    let (mut norm_sum, mut div_sum) = (0u128, 0u128);
    for n in 4..=max_bits {
        if n <= 128 {
            norm_sum += (s_a[n][0] + s_l[n][0]) << (128 - n);
            div_sum += s_dtop[n][0] << (128 - n);
        }
    }
    (norm_sum, div_sum)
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
        format_q128_decimal(self.upper_q128, digits)
    }

    pub fn lower_binary(&self, bits: usize) -> String {
        format_q128_binary(self.lower_q128, bits)
    }

    pub fn upper_binary(&self, bits: usize) -> String {
        format_q128_binary(self.upper_q128, bits)
    }
}

/// Build a certified [`OmegaCert`] from an already-computed exhaustive BLC [`CensusReport`]
/// covering `4..=max_bits`.
pub fn certify_omega_from_census(report: &CensusReport) -> OmegaCert {
    let max_bits = report.rows.last().map_or(0, |r| r.bits);
    let (k_lo, k_hi) = k_depth_bounds(STRUCT_DEPTH);
    let tables = solve_structural_q128(&k_lo);
    let structural_total_lo = tables.a[0] + tables.l[0];
    let div_structural_total_lo = solve_divergent_q128(&k_lo, &tables);
    let (structural_prefix, div_structural_prefix) = if max_bits >= 4 {
        structural_prefixes_q128(max_bits)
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

    // Exact common leading binary digits shared by lower_q128 and upper_q128.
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

    // Keep structural tables referenced (sanity invariant: A_no <= H_no, etc.).
    debug_assert!(tables.a_no[1][0] + tables.l_no[1][0] <= tables.a[1] + tables.l[1]);
    debug_assert!(tables.a_st_used[1][0] + tables.l_sf_used[1][0] <= tables.a[1] + tables.l[1]);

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
/// `max_bits >= 30` certifies at least 9 leading binary digits (`0.001000000...`).
pub fn certify_omega(max_bits: usize, cfg: CensusConfig) -> OmegaCert {
    let report = census_range(4, max_bits, cfg);
    certify_omega_from_census(&report)
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let tables = solve_structural_q128(&k_lo);
        let total = tables.a[0] + tables.l[0];
        let div_total = solve_divergent_q128(&k_lo, &tables);
        let (prefix, div_prefix) = structural_prefixes_q128(24);
        assert!(total > prefix);
        assert!(div_total > div_prefix);
        assert!(total + div_total < k_lo[0]);
    }
}
