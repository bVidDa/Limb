//! Provably divergent structural grammar (`Q0.128` Knaster-Tarski fixed point + exact finite DP)
//! backed by the clean, non-overloaded `Trap.Safe` marking table `R_v5`.
//!
//! Mark layout (`R_v5`, formally verified via `decide` in `lean/OmegaVerify.lean`):
//! - Core: `0` (neutral `A`), `1` (`D_top`), `6` (`D_hered`).
//! - Neutral lambdas: `18` (`Lam(A_no)`), `19` (`Lam(A0)`).
//! - Strict propagation: `3,4,24,25,26` (`M3_app = Lam(S6)`), `7,8,27,28,29` (`M3_top = Lam(S7)`),
//!   `12,13,31,32,33` (`M3_both`), `14,15,16,30` (`K` on `D_top`/`D_hered`).
//! - Self-application: `2` (`M2`, never overloaded), `5/20` (`K_2/K_20`), `17/21/34/35/36`
//!   (`I_17/M2_ki`, never overloaded), `9/10/11/22/23` (`M2t`).
//! - Binder rules: `42..=51` (`Lam(App(Var(0), ...))`, `L3_xy`, `L3_yx`, `I_17`, `K_2`, `K`, `18`, `19`).

use crate::enum_blc::count_table_u128;
use crate::omega::{q128_mul_floor, q128_pow2_neg, STRUCT_DEPTH};
use crate::omega_norm::{NormDpTables, NormTables};

/// Solve the subtraction-free monotone `R_v5` divergent fixed point in exact `Q0.128` (floor).
pub(crate) fn solve_div_q128(k_lo: &[u128], norm: &NormTables) -> u128 {
    let d_max = STRUCT_DEPTH;
    let mut x2 = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut b2_sh = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut b2_u0 = vec![0u128; d_max + 1];
    let mut s6_sh = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut s6_u0 = vec![0u128; d_max + 1];
    let mut s7 = vec![vec![0u128; d_max + 1]; d_max + 1];

    let mut m2_ki = vec![0u128; d_max + 1];
    let mut i_17 = vec![0u128; d_max + 1];
    let mut k_2_sh = vec![0u128; d_max + 1];
    let mut k_2_u0 = vec![0u128; d_max + 1];
    let mut m2_sh = vec![0u128; d_max + 1];
    let mut m2_u0 = vec![0u128; d_max + 1];
    let mut m2_sym = vec![0u128; d_max + 1];
    let mut m2t = vec![0u128; d_max + 1];

    let mut m3a_sh = vec![0u128; d_max + 1];
    let mut m3a_u0 = vec![0u128; d_max + 1];
    let mut m3_both = vec![0u128; d_max + 1];
    let mut m3_top = vec![0u128; d_max + 1];

    let mut d_hered_sh = vec![0u128; d_max + 1];
    let mut d_hered_u0 = vec![0u128; d_max + 1];
    let mut d_hered = vec![0u128; d_max + 1];
    let mut d_top_rest = vec![0u128; d_max + 1];
    let mut d_top_only = vec![0u128; d_max + 1];

    let i_comb = q128_pow2_neg(4);
    let k_comb = q128_pow2_neg(7);
    let l_i_v0 = q128_pow2_neg(10); // Lam(App(I, Var(0))) = 10 bits
    let l3_xy = q128_pow2_neg(11); // Lam(Lam(App(Var(1), Var(0)))) = 11 bits
    let l_both_pure = i_comb + l_i_v0 + l3_xy;
    let h_sf1_lam = norm.h_sf1 >> 2; // Closed safe lambdas Lam(H_sf[1][0]), 100% disjoint from M2[0], D_top
    let delta = q128_pow2_neg(8); // Lam(App(Var(0), Var(0))) = 8 bits!
    let l2_yxx = q128_pow2_neg(16); // Lam(Lam(App(Var(0), App(Var(1), Var(1))))) = 16 bits
    let lam_v1_excl = q128_pow2_neg(2) + q128_pow2_neg(3); // Var(0) + Var(1)

    // Pass 1: Multi-binder X2[d][t] (1 <= d < d_max, 0 <= t < d).
    // Includes Var(t), Lam(App(Var(t+1), Var(0))), Lam(App(Var(0), Var(t+1))),
    // App(I, X2), App(Lam(Var(t+1)), T), App(L3_xy/yx, X2), App(App(K, X2), T), App(App(K_I, T), X2).
    for _ in 0..100 {
        for d in 1..d_max {
            let kd = k_lo[d];
            for (t, cell) in x2[d].iter_mut().enumerate().take(d) {
                let x = *cell;
                // Lam(App(Var(t+1), Var(0))) + Lam(App(Var(0), Var(t+1))): 2 * 2^{-(t+9)} = 2^{-(t+8)}.
                let open_eta = q128_pow2_neg(t + 8);
                *cell = q128_pow2_neg(t + 2)
                    + open_eta
                    + (x >> 6)
                    + (kd >> (t + 7))
                    + (x >> 12)
                    + (q128_mul_floor(x, kd) >> 11)
                    + (q128_mul_floor(kd, x) >> 10);
            }
        }
    }

    // Pass 2: Coupled monotone fixed point over B2, S6, S7, M2/K_2/I_17/M2_ki/M2t, M3, D_hered, D_top.
    for _ in 0..240 {
        let m2_0 = m2_sh[0];
        let m3a_0 = m3a_sh[0];
        let m3b_0 = m3_both[0];
        let m3t_0 = m3_top[0];
        let d_h0 = d_hered[0];
        let d_to0 = d_top_only[0];
        let d_t0 = d_h0 + d_to0;

        // Multi-binder B2_sh[d][t], B2_u0[d], S6_sh[d][t], S6_u0[d], S7[d][t].
        for d in (1..d_max).rev() {
            let kd = k_lo[d];
            let ano_d0 = norm.a_no[d][0];
            for t in 0..d {
                let x = x2[d][t];
                let b = b2_sh[d][t];
                let s6_c = s6_sh[d][t];
                let s7_c = s7[d][t];
                let ano_dt = norm.a_no[d][t];

                let x_no_vt = x.saturating_sub(q128_pow2_neg(t + 2));
                let b2_x_app = if t == 1 {
                    q128_pow2_neg(8) + (q128_mul_floor(x_no_vt, x + b + m2_0) >> 2)
                } else {
                    q128_mul_floor(x, x + b + m2_0) >> 2
                };

                b2_sh[d][t] = (b2_sh[d + 1][t + 1] >> 2)
                    + b2_x_app
                    + (q128_mul_floor(m2_0 + m3a_0, b) >> 2)
                    + (q128_mul_floor(m2_0, x) >> 2)
                    + (q128_mul_floor(b, kd) >> 2)
                    + (b >> 6)
                    + (b >> 13)
                    + (q128_mul_floor(b, kd) >> 11)
                    + (q128_mul_floor(kd, b) >> 10);

                let s6_lam = if t == 0 {
                    k_lo[d + 1].saturating_sub(lam_v1_excl) >> 7
                } else {
                    s6_sh[d + 1][t + 1] >> 2
                };
                // Closed safe lambdas Lam(H_sf[1][0]) + open Lam(Var(t+1)) + recursive S6_sh:
                // 100% disjoint from X2, B2, M2[0], D_top.
                let s6_arg = h_sf1_lam + q128_pow2_neg(t + 5) + (kd >> 8) + s6_c;
                s6_sh[d][t] = s6_lam
                    + (s6_arg >> (t + 4))
                    + (q128_mul_floor(s6_c, kd) >> 2)
                    + (s6_c >> 6)
                    + (s6_c >> 13)
                    + (q128_mul_floor(s6_c, kd) >> 11)
                    + (q128_mul_floor(kd, s6_c) >> 10)
                    + (q128_mul_floor(m2_0 + m3a_0, s6_c) >> 2);

                let vt = q128_pow2_neg(t + 2);
                let s7_base = if t >= 1 { vt } else { 0 };
                let s7_for_app = if t >= 1 { s7_c + vt } else { s7_c };
                let s7_vt_app = if t >= 2 { ano_dt >> (t + 4) } else { 0 };
                let s7_i = if t >= 1 { (s7_c + vt) >> 6 } else { s7_c >> 6 };
                let m3_no_i = m3t_0 + m3b_0.saturating_sub(i_comb);
                s7[d][t] = s7_base
                    + (s7[d + 1][t + 1] >> 2)
                    + (q128_mul_floor(ano_dt, s7_c + vt) >> 2)
                    + s7_vt_app
                    + (q128_mul_floor(s7_c, ano_dt) >> 2)
                    + s7_i
                    + (q128_mul_floor(m3_no_i, s7_for_app) >> 2)
                    + (q128_mul_floor(s7_for_app, kd) >> 11)
                    + (q128_mul_floor(kd, s7_for_app) >> 10);
            }

            // Open B2_u0[d] and S6_u0[d] (d >= 2, t = 0): require A_no[d][0] (so Var(1..d-1) : 0).
            if d >= 2 {
                let x = x2[d][0];
                let bu = b2_u0[d];
                let b_all = b2_sh[d][0] + bu;
                b2_u0[d] = (q128_mul_floor(ano_d0, b_all) >> 2)
                    + (q128_mul_floor(x + m2_0 + m3a_0, bu) >> 2)
                    + (q128_mul_floor(bu, kd) >> 2)
                    + (bu >> 6)
                    + (bu >> 13)
                    + (q128_mul_floor(bu, kd) >> 11)
                    + (q128_mul_floor(kd, bu) >> 10);

                let su = s6_u0[d];
                let s_all = s6_sh[d][0] + su;
                s6_u0[d] = ((ano_d0 + su) >> 4)
                    + (q128_mul_floor(ano_d0, s_all) >> 2)
                    + (q128_mul_floor(su, kd) >> 2)
                    + (su >> 6)
                    + (su >> 13)
                    + (q128_mul_floor(su, kd) >> 11)
                    + (q128_mul_floor(kd, su) >> 10)
                    + (q128_mul_floor(m2_0 + m3a_0, su) >> 2);
            }
        }

        // Main depth 0..d_max.
        let i17_0 = i_17[0];
        let m3a_lam = m3a_sh[0] >> 2;
        let m3b_lam = m3_both[0] >> 2;
        let m3t_lam = m3_top[0] >> 2;
        let m2t_lam = m2t[0] >> 2;
        let m2_sym_lam = m2_sym[0] >> 2;
        let lam_v0_dh0 = d_h0 >> 6;
        let lam_v0_dto0 = d_to0 >> 6;
        let f_46 = q128_mul_floor(m2_0, m2_0 + d_h0) >> 8;

        for d in (0..d_max).rev() {
            let kd = k_lo[d];
            let kdp1 = k_lo[d + 1];
            let ad = norm.a[d];

            m2_ki[d] = (i17_0 >> 2) + (i_17[d] >> 9);
            i_17[d] = i_comb + (q128_mul_floor(m2_ki[d], kd) >> 2) + (i_17[d] >> 6);

            // Split K_2 and M2 cleanly into sh (valid under Var(0):none) + u0 (needs Var(0):0).
            k_2_sh[d] = (m2_0 >> 2) + (m2_sh[d] >> 9) + (k_2_sh[d] >> 6);
            m2_sh[d] = (b2_sh[d + 1][0] >> 2)
                + (q128_mul_floor(k_2_sh[d], kd) >> 2)
                + (q128_mul_floor(i_17[d], m2_sh[d]) >> 2)
                + (m2_sh[d] >> 12);
            if d >= 1 {
                k_2_u0[d] = (m2_u0[d] >> 9) + (k_2_u0[d] >> 6);
                m2_u0[d] = (b2_u0[d + 1] >> 2)
                    + (q128_mul_floor(k_2_u0[d], kd) >> 2)
                    + (q128_mul_floor(i_17[d], m2_u0[d]) >> 2)
                    + (m2_u0[d] >> 12);
            }
            let m2_d = m2_sh[d] + m2_u0[d];
            let k2_d = k_2_sh[d] + k_2_u0[d];

            m2_sym[d] = delta
                + (q128_mul_floor(m2_sym_lam, kd) >> 2)
                + (q128_mul_floor(i_17[d], m2_sym[d]) >> 2)
                + (q128_mul_floor(m2_sym[d], kd) >> 11);

            m2t[d] = l2_yxx
                + (q128_mul_floor(m2t_lam, kd) >> 2)
                + (m2t[d] >> 6)
                + (q128_mul_floor(m2t[d], kd) >> 11)
                + (q128_mul_floor(kd, m2t[d]) >> 10);

            m3a_sh[d] = (s6_sh[d + 1][0] >> 2)
                + (q128_mul_floor(m3a_lam, kd) >> 2)
                + (m3a_sh[d] >> 6)
                + (q128_mul_floor(m3a_sh[d], kd) >> 11)
                + (q128_mul_floor(kd, m3a_sh[d]) >> 10);
            if d >= 1 {
                m3a_u0[d] = (s6_u0[d + 1] >> 2)
                    + (m3a_u0[d] >> 6)
                    + (q128_mul_floor(m3a_u0[d], kd) >> 11)
                    + (q128_mul_floor(kd, m3a_u0[d]) >> 10);
            }
            let m3a_d = m3a_sh[d] + m3a_u0[d];

            m3_both[d] = l_both_pure
                + (q128_mul_floor(m3b_lam, kd) >> 2)
                + (m3_both[d] >> 6)
                + (q128_mul_floor(m3_both[d], kd) >> 11)
                + (q128_mul_floor(kd, m3_both[d]) >> 10);

            m3_top[d] = (s7[d + 1][0] >> 2)
                + (q128_mul_floor(m3t_lam, kd) >> 2)
                + (m3_top[d] >> 6)
                + (q128_mul_floor(m3_top[d], kd) >> 11)
                + (q128_mul_floor(kd, m3_top[d]) >> 10);

            let d_top_d = d_hered[d] + d_top_only[d];
            let d_k_hered = d_hered[d] >> 9;
            let d_k_top = d_top_only[d] >> 9;

            let f_48 =
                (q128_mul_floor(kdp1, m2_0 + d_h0) >> 8) + (q128_mul_floor(kdp1, kdp1) >> 12);
            let f_49 = q128_mul_floor(q128_mul_floor(m2_0, kdp1), m2_0 + d_h0) >> 10;
            let f_50 = q128_mul_floor(kdp1, d_t0) >> 8;
            let f_51 = q128_mul_floor(norm.a_no[d + 1][0], d_t0) >> 8;
            // Mark-37/38/40 rule: M38 = {Lam(App(App(v0, Lam(v1)), v0)), Lam(App(v0, App(v0, Lam(v1))))} (2 * 15b),
            // M40 = Lam(App(App(v0, Lam(v1)), X2\{v0} U B2 U M2[0])) U Lam(App(X2\{v0} U M2[0], App(v0, Lam(v1)))).
            let m38 = q128_pow2_neg(14); // 2 * 2^{-15} = 2^{-14}
            let x2_no_v0 = x2[d + 1][0].saturating_sub(q128_pow2_neg(2));
            let m40 = (q128_mul_floor(x2_no_v0 + b2_sh[d + 1][0] + m2_0, q128_pow2_neg(13)))
                + (q128_mul_floor(x2_no_v0 + m2_0, q128_pow2_neg(13)));
            let d_binders = (q128_mul_floor(lam_v0_dh0, m2_d + d_hered[d] + m3a_d + m3_both[d])
                >> 2)
                + (q128_mul_floor(f_46, i_17[d]) >> 2)
                + (q128_mul_floor(f_48, k2_d) >> 2)
                + (f_49 >> 9)
                + (q128_mul_floor(f_50, norm.a_no[d + 1][0] >> 2) >> 2)
                + (f_51 >> 6)
                + (q128_mul_floor(m38 + m40, m2_sym[d]) >> 2)
                + (q128_mul_floor(m2_sym[d] + m38, m38) >> 2);

            let d_hered_next = if d == 0 {
                (d_hered_sh[1] >> 2)
                    + (q128_mul_floor(d_hered[0], kd) >> 2)
                    + (q128_mul_floor(ad, d_top_d) >> 2)
                    + (q128_mul_floor(m2_d, m2_d + d_hered[0]) >> 2)
                    + (q128_mul_floor(m3a_d + m3_both[0], d_hered[0]) >> 2)
                    + (q128_mul_floor(d_k_hered, kd) >> 2)
                    + d_binders
            } else {
                // Full subtraction-free split D_hered[d] = D_hered_sh[d] U D_hered_u0[d] at d >= 1!
                let dhs = d_hered_sh[d];
                let dhu = d_hered_u0[d];
                let m2s = m2_sh[d];
                let m2u = m2_u0[d];
                let m3as = m3a_sh[d];
                let m3au = m3a_u0[d];
                let m3b = m3_both[d];
                // Note: d_hered_sh[1] has NO free vars with mark 0, so Lam(d_hered_sh[1]) is closed!
                let dhs_next = (d_hered_sh[1] >> 2)
                    + (q128_mul_floor(dhs, kd) >> 2)
                    + (q128_mul_floor(m2s, m2s + dhs) >> 2)
                    + (q128_mul_floor(m3as + m3b, dhs) >> 2)
                    + (q128_mul_floor(norm.a_no[d][0], dhs + d_to0) >> 2)
                    + (q128_mul_floor(dhs, kd) >> 11);
                let dhu_next = (q128_mul_floor(dhu, kd) >> 2)
                    + (q128_mul_floor(norm.a_u0[d], d_top_d) >> 2)
                    + (q128_mul_floor(norm.a_no[d][0], dhu) >> 2)
                    + (q128_mul_floor(m2s, m2u + dhu) >> 2)
                    + (q128_mul_floor(m2u, m2_d + d_hered[d]) >> 2)
                    + (q128_mul_floor(m3as + m3b, dhu) >> 2)
                    + (q128_mul_floor(m3au, d_hered[d]) >> 2)
                    + (q128_mul_floor(dhu, kd) >> 11)
                    + d_binders;
                d_hered_sh[d] = dhs_next;
                d_hered_u0[d] = dhu_next;
                dhs_next + dhu_next
            };

            let m3t_no_k = m3_top[d].saturating_sub(k_comb);
            let d_top_rest_next = (d_top_only[d + 1] >> 2)
                + (d_hered_u0[d + 1] >> 2)
                + (q128_mul_floor(d_top_rest[d], ad) >> 2)
                + (q128_mul_floor(d_to0 >> 2, norm.l[d] + d_top_d) >> 2) // App(Lam(D_top_only[0]), L U D_top) via mark 14
                + (q128_mul_floor(d_k_top, kd) >> 2)
                + (q128_mul_floor(m3t_no_k, d_top_d) >> 2)
                + (q128_mul_floor(m3_both[d], d_top_only[d]) >> 2)
                + (q128_mul_floor(m2t[d], m2_d + m2t[d] + d_hered[d]) >> 2)
                + (q128_mul_floor(m2_sym[d], m2t[d]) >> 2)
                + (q128_mul_floor(lam_v0_dh0, m3_top[d]) >> 2)
                + (q128_mul_floor(lam_v0_dto0, m3_top[d] + m3_both[d]) >> 2);

            d_hered[d] = d_hered_next;
            d_top_rest[d] = d_top_rest_next;
            d_top_only[d] = d_k_hered + d_k_top + d_top_rest_next;
        }
    }

    d_hered[0] + d_top_only[0]
}

/// Exact integer DP matching `solve_div_q128` term-for-term up to `max_bits`.
/// Returns `(div_prefix_q128, per_bits_counts)`.
pub(crate) fn div_prefix_dp(max_bits: usize, norm_dp: &NormDpTables) -> (u128, Vec<u128>) {
    let d_max = STRUCT_DEPTH;
    let total_t = count_table_u128(max_bits);

    let mut s_x2 = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_b2_sh = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_b2_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_s6_sh = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_s6_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_s7 = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];

    let mut s_m2ki = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_i17 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_k2_sh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_k2_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2_sh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2s = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2t = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3a_sh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3a_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3b = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3t = vec![vec![0u128; d_max + 1]; max_bits + 1];

    let mut s_dh_sh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dh_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dtr = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dto = vec![vec![0u128; d_max + 1]; max_bits + 1];

    let get_t = |len: usize, depth: usize| -> u128 {
        total_t
            .get(len)
            .and_then(|row| row.get(depth))
            .copied()
            .unwrap_or(0)
    };
    let l_both_pure = |len: usize| -> u128 { u128::from(len == 4 || len == 10 || len == 11) };

    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);

        // Multi-binder X2, B2_sh, B2_u0, S6_sh, S6_u0, S7 at length n.
        for d in 1..=d_lim {
            for t in 0..d {
                let mut xv = u128::from(n == t + 2) + 2 * u128::from(n == t + 9);
                let mut bv = if n >= 4 {
                    s_b2_sh[n - 2][d + 1][t + 1]
                } else {
                    0
                } + u128::from(t == 1 && n == 8);
                let mut v6 = if t == 0 {
                    if n >= 9 {
                        get_t(n - 7, d + 1).saturating_sub(u128::from(n == 9 || n == 10))
                    } else {
                        0
                    }
                } else if n >= 4 {
                    s_s6_sh[n - 2][d + 1][t + 1]
                } else {
                    0
                };
                let mut v7 = u128::from(t >= 1 && n == t + 2)
                    + if n >= 4 { s_s7[n - 2][d + 1][t + 1] } else { 0 };

                if n >= 8 {
                    xv += s_x2[n - 6][d][t];
                    bv += s_b2_sh[n - 6][d][t];
                    v6 += s_s6_sh[n - 6][d][t];
                    v7 += s_s7[n - 6][d][t] + u128::from(t >= 1 && n - 6 == t + 2);
                }
                if n >= t + 9 {
                    xv += get_t(n - t - 7, d);
                }
                if n >= 15 {
                    xv += 2 * s_x2[n - 13][d][t];
                    bv += s_b2_sh[n - 13][d][t];
                    v6 += s_s6_sh[n - 13][d][t];
                }
                if n >= t + 6 {
                    let r = n - t - 4;
                    let hsf1_lam_r = if r >= 4 { norm_dp.s_hsf1[r - 2] } else { 0 };
                    let ki_app_r = if r >= 8 { get_t(r - 8, d) } else { 0 };
                    v6 += hsf1_lam_r + u128::from(r == t + 5) + ki_app_r + s_s6_sh[r][d][t];
                    if t >= 2 {
                        v7 += norm_dp.s_ano[r][d][t];
                    }
                }

                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let tr = get_t(r, d);
                        let m2_0_j = s_m2_sh[j][0];
                        let m3a_0_j = s_m3a_sh[j][0];
                        let x_j = if t == 1 {
                            s_x2[j][d][t].saturating_sub(u128::from(j == 3))
                        } else {
                            s_x2[j][d][t]
                        };
                        bv += x_j * (s_x2[r][d][t] + s_b2_sh[r][d][t] + s_m2_sh[r][0])
                            + (m2_0_j + m3a_0_j) * s_b2_sh[r][d][t]
                            + m2_0_j * s_x2[r][d][t]
                            + s_b2_sh[j][d][t] * tr;
                        v6 += s_s6_sh[j][d][t] * tr + (m2_0_j + m3a_0_j) * s_s6_sh[r][d][t];
                        let vt_r = u128::from(r == t + 2);
                        let s7_r = s_s7[r][d][t] + if t >= 1 { vt_r } else { 0 };
                        let m3_no_i_j =
                            s_m3t[j][0] + s_m3b[j][0].saturating_sub(u128::from(j == 4));
                        v7 += norm_dp.s_ano[j][d][t] * (s_s7[r][d][t] + vt_r)
                            + s_s7[j][d][t] * norm_dp.s_ano[r][d][t]
                            + m3_no_i_j * s7_r;

                        if n >= 13 && j <= n - 11 {
                            let rk = n - 11 - j;
                            let trk = get_t(rk, d);
                            xv += s_x2[j][d][t] * trk;
                            bv += s_b2_sh[j][d][t] * trk;
                            v6 += s_s6_sh[j][d][t] * trk;
                            let s7_j = s_s7[j][d][t] + u128::from(t >= 1 && j == t + 2);
                            v7 += s7_j * trk;
                        }
                        if n >= 12 && j <= n - 10 {
                            let rki = n - 10 - j;
                            let tj = get_t(j, d);
                            xv += tj * s_x2[rki][d][t];
                            bv += tj * s_b2_sh[rki][d][t];
                            v6 += tj * s_s6_sh[rki][d][t];
                            let s7_rki = s_s7[rki][d][t] + u128::from(t >= 1 && rki == t + 2);
                            v7 += tj * s7_rki;
                        }
                    }
                }
                s_x2[n][d][t] = xv;
                s_b2_sh[n][d][t] = bv;
                s_s6_sh[n][d][t] = v6;
                s_s7[n][d][t] = v7;
            }

            if d >= 2 {
                let mut bu = 0u128;
                let mut su = 0u128;
                if n >= 6 {
                    su += norm_dp.s_ano[n - 4][d][0] + s_s6_u0[n - 4][d];
                }
                if n >= 8 {
                    bu += s_b2_u0[n - 6][d];
                    su += s_s6_u0[n - 6][d];
                }
                if n >= 15 {
                    bu += s_b2_u0[n - 13][d];
                    su += s_s6_u0[n - 13][d];
                }
                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let tr = get_t(r, d);
                        let m_0_j = s_m2_sh[j][0] + s_m3a_sh[j][0];
                        bu += norm_dp.s_ano[j][d][0] * (s_b2_sh[r][d][0] + s_b2_u0[r][d])
                            + (s_x2[j][d][0] + m_0_j) * s_b2_u0[r][d]
                            + s_b2_u0[j][d] * tr;
                        su += norm_dp.s_ano[j][d][0] * (s_s6_sh[r][d][0] + s_s6_u0[r][d])
                            + s_s6_u0[j][d] * tr
                            + m_0_j * s_s6_u0[r][d];
                        if n >= 13 && j <= n - 11 {
                            let trk = get_t(n - 11 - j, d);
                            bu += s_b2_u0[j][d] * trk;
                            su += s_s6_u0[j][d] * trk;
                        }
                        if n >= 12 && j <= n - 10 {
                            let rki = n - 10 - j;
                            let tj = get_t(j, d);
                            bu += tj * s_b2_u0[rki][d];
                            su += tj * s_s6_u0[rki][d];
                        }
                    }
                }
                s_b2_u0[n][d] = bu;
                s_s6_u0[n][d] = su;
            }
        }

        // Main depth 0..=d_lim.
        for d in 0..=d_lim {
            let m2ki_v = if n >= 4 { s_i17[n - 2][0] } else { 0 }
                + if n >= 11 { s_i17[n - 9][d] } else { 0 };
            let mut i17_v = u128::from(n == 4) + if n >= 8 { s_i17[n - 6][d] } else { 0 };
            let k2_sh_v = if n >= 4 { s_m2_sh[n - 2][0] } else { 0 }
                + if n >= 11 { s_m2_sh[n - 9][d] } else { 0 }
                + if n >= 8 { s_k2_sh[n - 6][d] } else { 0 };
            let k2_u0_v = if d >= 1 {
                (if n >= 11 { s_m2_u0[n - 9][d] } else { 0 })
                    + if n >= 8 { s_k2_u0[n - 6][d] } else { 0 }
            } else {
                0
            };
            let mut m2_sh_v = if n >= 4 { s_b2_sh[n - 2][d + 1][0] } else { 0 }
                + if n >= 15 { 2 * s_m2_sh[n - 13][d] } else { 0 };
            let mut m2_u0_v = if d >= 1 {
                (if n >= 4 { s_b2_u0[n - 2][d + 1] } else { 0 })
                    + if n >= 15 { 2 * s_m2_u0[n - 13][d] } else { 0 }
            } else {
                0
            };
            let mut m2s_v = u128::from(n == 8);
            let mut m2t_v = u128::from(n == 16) + if n >= 8 { s_m2t[n - 6][d] } else { 0 };
            let mut m3a_sh_v = if n >= 4 { s_s6_sh[n - 2][d + 1][0] } else { 0 }
                + if n >= 8 { s_m3a_sh[n - 6][d] } else { 0 };
            let mut m3a_u0_v = if d >= 1 {
                (if n >= 4 { s_s6_u0[n - 2][d + 1] } else { 0 })
                    + if n >= 8 { s_m3a_u0[n - 6][d] } else { 0 }
            } else {
                0
            };
            let mut m3b_v = l_both_pure(n) + if n >= 8 { s_m3b[n - 6][d] } else { 0 };
            let mut m3t_v = if n >= 4 { s_s7[n - 2][d + 1][0] } else { 0 }
                + if n >= 8 { s_m3t[n - 6][d] } else { 0 };

            let mut dhsh_v = if d >= 1 && n >= 4 {
                s_dh_sh[n - 2][1]
            } else {
                0
            };
            let mut dhu0_v = 0u128;
            let mut dh0_v = if d == 0 && n >= 4 {
                s_dh_sh[n - 2][1]
            } else {
                0
            };
            let mut dtr_v = if n >= 4 {
                s_dto[n - 2][d + 1] + s_dh_u0[n - 2][d + 1]
            } else {
                0
            };

            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let tr = get_t(r, d);
                    let tj = get_t(j, d);
                    let ad_j = norm_dp.s_a[j][d];
                    let ad_r = norm_dp.s_a[r][d];

                    i17_v += s_m2ki[j][d] * tr;
                    m2_sh_v += s_k2_sh[j][d] * tr + s_i17[j][d] * s_m2_sh[r][d];
                    if d >= 1 {
                        m2_u0_v += s_k2_u0[j][d] * tr + s_i17[j][d] * s_m2_u0[r][d];
                    }
                    m2s_v += s_i17[j][d] * s_m2s[r][d];
                    if j >= 4 {
                        m2s_v += s_m2s[j - 2][0] * tr;
                        m2t_v += s_m2t[j - 2][0] * tr;
                        m3a_sh_v += s_m3a_sh[j - 2][0] * tr;
                        m3b_v += s_m3b[j - 2][0] * tr;
                        m3t_v += s_m3t[j - 2][0] * tr;
                    }
                    let m2_j = s_m2_sh[j][d] + s_m2_u0[j][d];
                    let m2_r = s_m2_sh[r][d] + s_m2_u0[r][d];
                    let m3a_j = s_m3a_sh[j][d] + s_m3a_u0[j][d];
                    let m3a_r = s_m3a_sh[r][d] + s_m3a_u0[r][d];
                    let k2_r = s_k2_sh[r][d] + s_k2_u0[r][d];
                    let dtop_r = s_dh[r][d] + s_dto[r][d];

                    if d >= 1 {
                        dhsh_v += s_dh_sh[j][d] * tr
                            + s_m2_sh[j][d] * (s_m2_sh[r][d] + s_dh_sh[r][d])
                            + (s_m3a_sh[j][d] + s_m3b[j][d]) * s_dh_sh[r][d]
                            + norm_dp.s_ano[j][d][0] * (s_dh_sh[r][d] + s_dto[r][0]);
                        dhu0_v += s_dh_u0[j][d] * tr
                            + norm_dp.s_a_u0[j][d] * dtop_r
                            + norm_dp.s_ano[j][d][0] * s_dh_u0[r][d]
                            + s_m2_sh[j][d] * (s_m2_u0[r][d] + s_dh_u0[r][d])
                            + s_m2_u0[j][d] * (m2_r + s_dh[r][d])
                            + (s_m3a_sh[j][d] + s_m3b[j][d]) * s_dh_u0[r][d]
                            + s_m3a_u0[j][d] * s_dh[r][d];
                    } else {
                        dh0_v += s_dh[j][0] * tr
                            + ad_j * dtop_r
                            + m2_j * (m2_r + s_dh[r][0])
                            + (m3a_j + s_m3b[j][0]) * s_dh[r][0];
                    }
                    if n >= 13 && j <= n - 11 {
                        let rk = n - 11 - j;
                        let trk = get_t(rk, d);
                        m2s_v += s_m2s[j][d] * trk;
                        m2t_v += s_m2t[j][d] * trk;
                        m3a_sh_v += s_m3a_sh[j][d] * trk;
                        if d >= 1 {
                            m3a_u0_v += s_m3a_u0[j][d] * trk;
                            dhsh_v += s_dh_sh[j][d] * trk;
                            dhu0_v += s_dh_u0[j][d] * trk;
                        } else {
                            dh0_v += s_dh[j][0] * trk;
                        }
                        m3b_v += s_m3b[j][d] * trk;
                        m3t_v += s_m3t[j][d] * trk;
                        dtr_v += s_dto[j][d] * trk;
                    }
                    if n >= 12 && j <= n - 10 {
                        let rki = n - 10 - j;
                        m2t_v += tj * s_m2t[rki][d];
                        m3a_sh_v += tj * s_m3a_sh[rki][d];
                        if d >= 1 {
                            m3a_u0_v += tj * s_m3a_u0[rki][d];
                        }
                        m3b_v += tj * s_m3b[rki][d];
                        m3t_v += tj * s_m3t[rki][d];
                    }

                    let mut binders = 0u128;
                    if j >= 8 {
                        let dh0_j = s_dh[j - 6][0];
                        let dto0_j = s_dto[j - 6][0];
                        binders += dh0_j * (m2_r + s_dh[r][d] + m3a_r + s_m3b[r][d]);
                        dtr_v += dh0_j * s_m3t[r][d] + dto0_j * (s_m3t[r][d] + s_m3b[r][d]);
                    }
                    if j >= 12 {
                        let mut f46_j = 0u128;
                        let mut f48_j = 0u128;
                        let mut f50_j = 0u128;
                        for a in 2..=j - 10 {
                            let b = j - 8 - a;
                            f46_j += s_m2_sh[a][0] * (s_m2_sh[b][0] + s_dh[b][0]);
                            f48_j += get_t(a, d + 1) * (s_m2_sh[b][0] + s_dh[b][0]);
                            f50_j += get_t(a, d + 1) * (s_dh[b][0] + s_dto[b][0]);
                        }
                        if j >= 16 {
                            for a in 2..=j - 14 {
                                let b = j - 12 - a;
                                f48_j += get_t(a, d + 1) * get_t(b, d + 1);
                            }
                        }
                        binders += f46_j * s_i17[r][d] + f48_j * k2_r;
                        if r >= 4 {
                            binders += f50_j * norm_dp.s_ano[r - 2][d + 1][0];
                        }
                    }
                    // Mark-37/38/40: App(M38+M40, M2_sym) + App(M2_sym+M38, M38).
                    if j >= 15 {
                        let m38_40_j = 2 * (s_x2[j - 13][d + 1][0] + s_m2_sh[j - 13][0])
                            + s_b2_sh[j - 13][d + 1][0];
                        binders += m38_40_j * s_m2s[r][d];
                    }
                    if r == 15 {
                        binders += 2 * (s_m2s[j][d] + 2 * u128::from(j == 15));
                    }
                    if d == 0 {
                        dh0_v += binders;
                    } else {
                        dhu0_v += binders;
                    }

                    let m3t_no_k_j = s_m3t[j][d].saturating_sub(u128::from(j == 7));
                    let lam_dto0_j = if j >= 4 { s_dto[j - 2][0] } else { 0 };
                    dtr_v += s_dtr[j][d] * ad_r
                        + lam_dto0_j * (norm_dp.s_l[r][d] + dtop_r)
                        + m3t_no_k_j * dtop_r
                        + s_m3b[j][d] * s_dto[r][d]
                        + s_m2t[j][d] * (m2_r + s_m2t[r][d] + s_dh[r][d])
                        + s_m2s[j][d] * s_m2t[r][d];
                }
            }

            let mut b_extra = 0u128;
            if n >= 18 {
                for (a, ano_row) in norm_dp.s_ano.iter().enumerate().take(n - 15).skip(2) {
                    let b = n - 14 - a;
                    b_extra += ano_row[d + 1][0] * (s_dh[b][0] + s_dto[b][0]);
                }
            }
            if n >= 25 {
                for a in 2..=n - 23 {
                    let ma = s_m2_sh[a][0];
                    if ma == 0 {
                        continue;
                    }
                    for b in 2..=n - 21 - a {
                        let c = n - 19 - a - b;
                        b_extra += ma * get_t(b, d + 1) * (s_m2_sh[c][0] + s_dh[c][0]);
                    }
                }
            }
            if d == 0 {
                dh0_v += b_extra;
            } else {
                dhu0_v += b_extra;
            }

            let dh_v = if d == 0 { dh0_v } else { dhsh_v + dhu0_v };
            let dk_h = if n >= 11 { s_dh[n - 9][d] } else { 0 };
            let dk_t = if n >= 11 { s_dto[n - 9][d] } else { 0 };
            let dto_v = dk_h + dk_t + dtr_v;

            debug_assert!(
                norm_dp.s_a[n][d] + norm_dp.s_l[n][d] + dh_v + dto_v <= get_t(n, d),
                "norm + div DP exceeded total count at n={n}, d={d}: norm={} div={} tot={}",
                norm_dp.s_a[n][d] + norm_dp.s_l[n][d],
                dh_v + dto_v,
                get_t(n, d)
            );

            s_m2ki[n][d] = m2ki_v;
            s_i17[n][d] = i17_v;
            s_k2_sh[n][d] = k2_sh_v;
            s_k2_u0[n][d] = k2_u0_v;
            s_m2_sh[n][d] = m2_sh_v;
            s_m2_u0[n][d] = m2_u0_v;
            s_m2s[n][d] = m2s_v;
            s_m2t[n][d] = m2t_v;
            s_m3a_sh[n][d] = m3a_sh_v;
            s_m3a_u0[n][d] = m3a_u0_v;
            s_m3b[n][d] = m3b_v;
            s_m3t[n][d] = m3t_v;
            s_dh_sh[n][d] = dhsh_v;
            s_dh_u0[n][d] = dhu0_v;
            s_dh[n][d] = dh_v;
            s_dtr[n][d] = dtr_v;
            s_dto[n][d] = dto_v;
        }
    }

    let mut div_sum = 0u128;
    let mut per_bits = vec![0u128; max_bits + 1];
    for n in 4..=max_bits {
        let cnt = s_dh[n][0] + s_dto[n][0];
        per_bits[n] = cnt;
        if n <= 128 {
            div_sum += cnt << (128 - n);
        }
    }
    (div_sum, per_bits)
}
