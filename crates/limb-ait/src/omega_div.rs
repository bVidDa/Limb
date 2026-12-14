//! Provably divergent structural grammar (`Q0.128` Knaster-Tarski fixed point + exact finite DP)
//! backed by the clean, non-overloaded `Trap.Safe` marking table `R_v6`.
//!
//! Mark layout (`R_v6`, formally verified via `decide` in `lean/OmegaDivVerify.lean`):
//! - Core: `0` (neutral `A`), `1` (`D_top`), `6` (`D_hered`).
//! - Neutral lambdas: `18` (`Lam(A_no)`), `19` (`Lam(A0)`).
//! - Strict propagation: `3,4,24,25,26` (`M3_app = Lam(S6)`), `7,8,27,28,29` (`M3_top = Lam(S7)`),
//!   `12,13,31,32,33` (`M3_both`), `14,15,16,30` (`K` on `D_top`/`D_hered`).
//! - Self-application: `2` (`M2`, never overloaded), `5/20/36` (`K_2/K_20`), `17/21/34/35`
//!   (`I_17/M2_ki`, with `(17, some 37, 37)`, `(17, some 54, 54)`, `(17, some 57, 57)`),
//!   `9/10/11/22/23` (`M2t`, 2D `B2_top`), `37/38/39/40/56` (`M2_sym`/`m38`/`m40` + `(37, some 9, 1)`),
//!   `54/55` (`I`-absorbing `M2_I`), `57/58/59` (`K`-self-app `M2_kself`).
//! - Binder rules: `42..=51`.

#[path = "omega_div_dp.rs"]
mod dp;

pub(crate) use dp::div_prefix_dp;

use crate::omega::{q128_mul_floor, q128_pow2_neg, STRUCT_DEPTH};
use crate::omega_norm::NormTables;

/// Solve the subtraction-free monotone `R_v6` divergent fixed point in exact `Q0.128` (floor).
pub(crate) fn solve_div_q128(k_lo: &[u128], norm: &NormTables) -> u128 {
    let d_max = STRUCT_DEPTH;
    let mut x2 = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut b2_sh = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut b2_u0 = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut b2_top = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut s6_sh = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut s6_sh_nh = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut s6_u0 = vec![0u128; d_max + 1];
    let mut s7 = vec![vec![0u128; d_max + 1]; d_max + 1];

    let mut m2_ki = vec![0u128; d_max + 1];
    let mut i_17 = vec![0u128; d_max + 1];
    let mut k_2_sh = vec![0u128; d_max + 1];
    let mut k_2_u0 = vec![0u128; d_max + 1];
    let mut m2_i = vec![0u128; d_max + 1];
    let mut m2_sh = vec![0u128; d_max + 1];
    let mut m2_u0 = vec![0u128; d_max + 1];
    let mut m2_sym = vec![0u128; d_max + 1];
    let mut m2_kself = vec![0u128; d_max + 1];
    let mut m2t = vec![0u128; d_max + 1];

    let mut m3a_sh = vec![0u128; d_max + 1];
    let mut m3a_u0 = vec![0u128; d_max + 1];
    let mut m3_both = vec![0u128; d_max + 1];
    let mut m3_top = vec![0u128; d_max + 1];

    let mut dh_nf = vec![0u128; d_max + 1];
    let mut dh_sh = vec![0u128; d_max + 1];
    let mut dh_u0 = vec![0u128; d_max + 1];
    let mut d_hered = vec![0u128; d_max + 1];
    let mut d_top_rest = vec![0u128; d_max + 1];
    let mut d_top_only = vec![0u128; d_max + 1];

    let var0 = q128_pow2_neg(2);
    let i_comb = q128_pow2_neg(4);
    let k_comb = q128_pow2_neg(7);
    let delta = q128_pow2_neg(8); // Lam(App(Var(0), Var(0))) = 8b
    let l_i_v0 = q128_pow2_neg(10); // Lam(App(I, Var(0))) = 10b
    let l3_xy = q128_pow2_neg(11); // Lam(Lam(App(Var(1), Var(0)))) = 11b
    let l_both_pure = i_comb + l_i_v0 + l3_xy;
    let h_sf1_lam = norm.h_sf1 >> 2;
    let lam_v1_excl = q128_pow2_neg(2) + q128_pow2_neg(3); // Var(0) + Var(1)
    let m38 = q128_pow2_neg(14); // 2 * 2^{-15}
    let m2_kself_base = q128_pow2_neg(20); // 2 * 2^{-21}
    let app_i_v0 = q128_pow2_neg(8); // App(I, Var(0)) = 8b
    let lam_v1_v0 = q128_pow2_neg(9); // Lam(App(Var(1), Var(0))) = 9b

    // Pass 1: Multi-binder X2[d][t] (1 <= d < d_max, 0 <= t < d).
    for _ in 0..100 {
        for d in 1..d_max {
            let kd = k_lo[d];
            for (t, cell) in x2[d].iter_mut().enumerate().take(d) {
                let x = *cell;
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

    // Pass 2: Coupled monotone fixed point for R_v6.
    for _ in 0..240 {
        let m3t_0 = m3_top[0];
        let m2t_0 = m2t[0];
        let d_to0 = d_top_only[0];

        // Multi-binder B2_sh[d][t], B2_u0[d][t], B2_top[d][t], S6_sh[d][t], S6_u0[d], S7[d][t].
        for d in (1..d_max).rev() {
            let kd = k_lo[d];
            let v_d = (1u128 << 127) - (1u128 << (127 - d));
            let v_dp1 = (1u128 << 127) - (1u128 << (127 - (d + 1)));
            let lam_v1_to_d = (v_dp1 - var0) >> 2;
            let ano_d0 = norm.a_no[d][0];
            let m2s_d = m2_sh[d];
            let m3as_d = m3a_sh[d];
            let m3b_d = m3_both[d];
            let h_norm_d = norm.a[d] + norm.l[d];
            let m3_no_i = m3t_0 + m3b_d.saturating_sub(i_comb);
            let m3_top_no_k = m3t_0.saturating_sub(k_comb) + m3b_d.saturating_sub(i_comb);
            let m3b_rest = m3b_d.saturating_sub(i_comb + l3_xy);

            for t in 0..d {
                let x = x2[d][t];
                let b = b2_sh[d][t];
                let bu = b2_u0[d][t];
                let bt = b2_top[d][t];
                let s6_c = s6_sh[d][t];
                let s7_c = s7[d][t];
                let ano_dt = norm.a_no[d][t];
                let vt = q128_pow2_neg(t + 2);

                // B2_sh[d][t]: Γ_none-valid under Var(t) ∈ {2, 6}, using [d] tables!
                let x_no_vt = x.saturating_sub(vt);
                let b2_x_app = if t == 1 {
                    q128_pow2_neg(8) + (q128_mul_floor(x_no_vt, x + b + m2s_d) >> 2)
                } else {
                    q128_mul_floor(x, x + b + m2s_d) >> 2
                };
                b2_sh[d][t] = (b2_sh[d + 1][t + 1] >> 2)
                    + b2_x_app
                    + (q128_mul_floor(m2s_d + m3as_d + m3b_rest, b) >> 2)
                    + (q128_mul_floor(m2s_d, x) >> 2)
                    + (q128_mul_floor(b, kd) >> 2)
                    + (b >> 6)
                    + (b >> 13)
                    + (q128_mul_floor(b, kd) >> 11)
                    + (q128_mul_floor(kd, b) >> 10);

                // 2D B2_u0[d][t]: valid under Var(0..t-1):none, Var(t):2/6, Var(t+1..d-1):0 (d >= t+2).
                if d >= t + 2 {
                    let b_all = b + bu;
                    let a_gt = if t == 0 {
                        ano_d0
                    } else {
                        v_d - ((1u128 << 127) - (1u128 << (127 - (t + 1))))
                    };
                    b2_u0[d][t] = (b2_u0[d + 1][t + 1] >> 2)
                        + (q128_mul_floor(a_gt, b_all) >> 2)
                        + (q128_mul_floor(x + m2s_d + m3as_d + m3b_rest, bu) >> 2)
                        + (q128_mul_floor(bu, kd) >> 2)
                        + (bu >> 6)
                        + (bu >> 13)
                        + (q128_mul_floor(bu, kd) >> 11)
                        + (q128_mul_floor(kd, bu) >> 10);
                }

                // 2D B2_top[d][t]: mark 1 under Var(t) ∈ {2, 9, 6} and all Var(i ≠ t) : 0.
                let vt_pair =
                    q128_pow2_neg(2 * t + 6) + (m2s_d >> (t + 4)) + (ano_dt >> (2 * t + 8));
                let v_lt = if t >= 1 {
                    (1u128 << 127) - (1u128 << (127 - t))
                } else {
                    0
                };
                b2_top[d][t] = (b2_top[d + 1][t + 1] >> 2)
                    + (q128_mul_floor(v_lt, vt_pair) >> 2)
                    + (vt_pair >> 9)
                    + (m2t_0 >> (t + 4))
                    + (q128_mul_floor(ano_dt, bt) >> 2)
                    + (q128_mul_floor(bt, ano_dt) >> 2)
                    + (bt >> 6)
                    + (q128_mul_floor(m3_top_no_k, bt) >> 2)
                    + (q128_mul_floor(bt, kd) >> 11)
                    + (q128_mul_floor(kd, bt) >> 10);

                // Expanded S6_sh[d][t]: recover Lam(S6_sh_nonhead[d+1][1]) at t=0,
                // all Lam(Var(1..d)) + App(K, H[d]), and Γ_none-valid m2_sh[d]/m3a_sh[d].
                let s6_lam = if t == 0 {
                    (k_lo[d + 1].saturating_sub(lam_v1_excl) >> 7) + (s6_sh_nh[d + 1][1] >> 2)
                } else {
                    s6_sh[d + 1][t + 1] >> 2
                };
                let s6_arg = h_sf1_lam + lam_v1_to_d + (h_norm_d >> 9) + (kd >> 8) + s6_c;
                let s6_nh = s6_lam
                    + (q128_mul_floor(s6_c, kd) >> 2)
                    + (s6_c >> 6)
                    + (s6_c >> 13)
                    + (q128_mul_floor(s6_c, kd) >> 11)
                    + (q128_mul_floor(kd, s6_c) >> 10)
                    + (q128_mul_floor(m2s_d + m3as_d + m3b_rest, s6_c) >> 2);
                s6_sh_nh[d][t] = s6_nh;
                s6_sh[d][t] = s6_nh + (s6_arg >> (t + 4));

                let s7_base = if t >= 1 { vt } else { 0 };
                let s7_for_app = if t >= 1 { s7_c + vt } else { s7_c };
                let s7_vt_app = if t >= 2 { ano_dt >> (t + 4) } else { 0 };
                let s7_i = if t >= 1 { (s7_c + vt) >> 6 } else { s7_c >> 6 };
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

            if d >= 2 {
                let su = s6_u0[d];
                let s_all = s6_sh[d][0] + su;
                s6_u0[d] = ((ano_d0 + su) >> 4)
                    + (q128_mul_floor(ano_d0, s_all) >> 2)
                    + (q128_mul_floor(su, kd) >> 2)
                    + (su >> 6)
                    + (su >> 13)
                    + (q128_mul_floor(su, kd) >> 11)
                    + (q128_mul_floor(kd, su) >> 10)
                    + (q128_mul_floor(m2s_d + m3as_d + m3b_rest, su) >> 2);
            }
        }

        // Main depth 0..d_max.
        let m2t_lam = m2t_0 >> 2;
        let m3t_lam = m3t_0 >> 2;
        let lam_v0_dto0 = (d_to0 >> 6) + (d_to0 >> 13);

        for d in (0..d_max).rev() {
            let kd = k_lo[d];
            let kdp1 = k_lo[d + 1];
            let ad = norm.a[d];
            let m2s_up = m2_sh[d + 1];
            let dhnf_up = dh_nf[d + 1];
            let i17_up = i_17[d + 1];

            // Γ_none-valid [d+1] lambdas inside m2_ki, k_2_sh, m2_i, m2_sym, m2_kself, m3a_sh, m3_both.
            m2_ki[d] = (i17_up >> 2) + (i_17[d] >> 9);
            i_17[d] = i_comb
                + (q128_mul_floor(m2_ki[d], kd) >> 2)
                + (i_17[d] >> 6)
                + (i_17[d] >> 12)
                + (i_17[d] >> 13);

            k_2_sh[d] = (m2s_up >> 2)
                + (m2_sh[d] >> 9)
                + (k_2_sh[d] >> 6)
                + (k_2_sh[d] >> 12)
                + (k_2_sh[d] >> 13)
                + (q128_mul_floor(k_2_sh[d], kd) >> 11)
                + (q128_mul_floor(kd, k_2_sh[d]) >> 10);
            m2_i[d] = (m2s_up >> 6)
                + (q128_mul_floor(m2_i[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], m2_i[d]) >> 2)
                + (m2_i[d] >> 12)
                + (m2_i[d] >> 13)
                + (q128_mul_floor(m2_i[d], kd) >> 11);
            m2_sh[d] = (b2_sh[d + 1][0] >> 2)
                + (q128_mul_floor(k_2_sh[d], kd) >> 2)
                + (q128_mul_floor(i_17[d], m2_sh[d]) >> 2)
                + (q128_mul_floor(m2_i[d], i_17[d]) >> 2)
                + (m2_sh[d] >> 12)
                + (m2_sh[d] >> 12);
            if d >= 1 {
                k_2_u0[d] = (m2_u0[d] >> 9)
                    + (k_2_u0[d] >> 6)
                    + (k_2_u0[d] >> 12)
                    + (k_2_u0[d] >> 13)
                    + (q128_mul_floor(k_2_u0[d], kd) >> 11)
                    + (q128_mul_floor(kd, k_2_u0[d]) >> 10);
                m2_u0[d] = (b2_u0[d + 1][0] >> 2)
                    + (q128_mul_floor(k_2_u0[d], kd) >> 2)
                    + (q128_mul_floor(i_17[d], m2_u0[d]) >> 2)
                    + (m2_u0[d] >> 12)
                    + (m2_u0[d] >> 12);
            }
            let m2_d = m2_sh[d] + m2_u0[d];

            m2_sym[d] = delta
                + (q128_mul_floor(m2_sym[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], m2_sym[d]) >> 2)
                + (m2_sym[d] >> 12)
                + (m2_sym[d] >> 13)
                + (q128_mul_floor(m2_sym[d], kd) >> 11);

            m2_kself[d] = m2_kself_base
                + (q128_mul_floor(m2_kself[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], m2_kself[d]) >> 2)
                + (m2_kself[d] >> 12)
                + (m2_kself[d] >> 13)
                + (q128_mul_floor(m2_kself[d], kd) >> 11);

            m2t[d] = (b2_top[d + 1][0] >> 2)
                + (q128_mul_floor(m2t_lam, kd) >> 2)
                + (m2t[d] >> 6)
                + (m2t[d] >> 12)
                + (m2t[d] >> 13)
                + (q128_mul_floor(m2t[d], kd) >> 11)
                + (q128_mul_floor(kd, m2t[d]) >> 10);

            m3a_sh[d] = (s6_sh[d + 1][0] >> 2)
                + (q128_mul_floor(m3a_sh[d + 1] >> 2, kd) >> 2)
                + (m3a_sh[d] >> 6)
                + (m3a_sh[d] >> 12)
                + (m3a_sh[d] >> 13)
                + (q128_mul_floor(m3a_sh[d], kd) >> 11)
                + (q128_mul_floor(kd, m3a_sh[d]) >> 10);
            if d >= 1 {
                m3a_u0[d] = (s6_u0[d + 1] >> 2)
                    + (m3a_u0[d] >> 6)
                    + (m3a_u0[d] >> 12)
                    + (m3a_u0[d] >> 13)
                    + (q128_mul_floor(m3a_u0[d], kd) >> 11)
                    + (q128_mul_floor(kd, m3a_u0[d]) >> 10);
            }

            m3_both[d] = l_both_pure
                + (q128_mul_floor(m3_both[d + 1] >> 2, kd) >> 2)
                + (m3_both[d] >> 6)
                + (m3_both[d] >> 12)
                + (m3_both[d] >> 13)
                + (q128_mul_floor(m3_both[d], kd) >> 11)
                + (q128_mul_floor(kd, m3_both[d]) >> 10);

            m3_top[d] = (s7[d + 1][0] >> 2)
                + (q128_mul_floor(m3t_lam, kd) >> 2)
                + (m3_top[d] >> 6)
                + (m3_top[d] >> 12)
                + (m3_top[d] >> 13)
                + (q128_mul_floor(m3_top[d], kd) >> 11)
                + (q128_mul_floor(kd, m3_top[d]) >> 10);

            let d_top_d = d_hered[d] + d_top_only[d];
            let d_k_hered = d_hered[d] >> 9;
            let d_k_top = d_top_only[d] >> 9;
            let lam_v0_dh_nf = (dhnf_up >> 6) + (dh_nf[d] >> 13);

            // Γ_none-valid binder rules (marks 42, 46, 47, 48, 49, 38/40/56, 54/55, 57/58/59).
            let f_46 = q128_mul_floor(m2s_up, m2s_up + dhnf_up) >> 8;
            let f_48 =
                (q128_mul_floor(kdp1, m2s_up + dhnf_up) >> 8) + (q128_mul_floor(kdp1, kdp1) >> 12);
            let f_49 = q128_mul_floor(q128_mul_floor(m2s_up, kdp1), m2s_up + dhnf_up) >> 10;
            let f_55 = (i17_up >> 10)
                + (q128_mul_floor(i17_up, m2s_up + dhnf_up) >> 8)
                + (q128_mul_floor(m2s_up, i17_up) >> 8);
            let m40_r = (app_i_v0 + lam_v1_v0 + m2s_up + dhnf_up + m38 + m2_kself[d + 1]) >> 13;
            let m40_l = (app_i_v0 + m2_sym[d + 1] + dhnf_up + m38 + m2_kself[d + 1]) >> 13;
            let dnf_c = dh_nf[d];
            let d_binders_nf =
                (q128_mul_floor(lam_v0_dh_nf, m2_sh[d] + dnf_c + m3a_sh[d] + m3_both[d]) >> 2)
                    + (q128_mul_floor(f_46, i_17[d]) >> 2)
                    + (q128_mul_floor(f_48, k_2_sh[d]) >> 2)
                    + (f_49 >> 9)
                    + (q128_mul_floor(f_55, m2_i[d]) >> 2)
                    + (q128_mul_floor(m38 + m40_r + m40_l, m2_sym[d]) >> 2)
                    + (q128_mul_floor(m2_sym[d] + m38, m38) >> 2)
                    + (q128_mul_floor(m2_kself[d], m2_kself[d] + m2_sym[d] + m38) >> 2)
                    + (q128_mul_floor(m2_sym[d] + m38, m2_kself[d]) >> 2);

            // 3-tier D_hered[d] = dh_nf[d] (Γ_none) ⊔ dh_sh[d] (Var(0):none, d>=2) ⊔ dh_u0[d] (AllZero, d>=1).
            let dnf_next = (dhnf_up >> 2)
                + (q128_mul_floor(dnf_c, kd) >> 2)
                + (q128_mul_floor(m2_sh[d], m2_sh[d] + dnf_c) >> 2)
                + (q128_mul_floor(m3a_sh[d] + m3_both[d], dnf_c) >> 2)
                + (q128_mul_floor(dnf_c, kd) >> 11)
                + d_binders_nf;
            dh_nf[d] = dnf_next;

            let dsh_next = if d >= 2 {
                let dsh_c = dh_sh[d];
                (q128_mul_floor(dsh_c, kd) >> 2)
                    + (q128_mul_floor(norm.a_no[d][0], dnf_c + dsh_c + d_to0) >> 2)
                    + (q128_mul_floor(m2_sh[d], dsh_c) >> 2)
                    + (q128_mul_floor(m3a_sh[d] + m3_both[d], dsh_c) >> 2)
                    + (q128_mul_floor(lam_v0_dh_nf, dsh_c) >> 2)
                    + (q128_mul_floor(dsh_c, kd) >> 11)
            } else {
                0
            };
            dh_sh[d] = dsh_next;

            let du0_next = if d >= 1 {
                let du0_c = dh_u0[d];
                let d_t0 = dh_nf[0] + d_to0;
                let f_50 = q128_mul_floor(kdp1, d_t0) >> 8;
                let f_51 = q128_mul_floor(norm.a_no[d + 1][0], d_t0) >> 8;
                let d_binders_u0 = (q128_mul_floor(lam_v0_dh_nf, m2_u0[d] + du0_c + m3a_u0[d])
                    >> 2)
                    + (q128_mul_floor(f_48, k_2_u0[d]) >> 2)
                    + (q128_mul_floor(f_50, norm.a_no[d + 1][0] >> 2) >> 2)
                    + (f_51 >> 6);
                (dh_sh[d + 1] >> 2)
                    + (q128_mul_floor(du0_c, kd) >> 2)
                    + (q128_mul_floor(norm.a_u0[d], d_top_d) >> 2)
                    + (q128_mul_floor(norm.a_no[d][0], du0_c) >> 2)
                    + (q128_mul_floor(m2_sh[d], m2_u0[d] + du0_c) >> 2)
                    + (q128_mul_floor(m2_u0[d], m2_d + d_hered[d]) >> 2)
                    + (q128_mul_floor(m3a_sh[d] + m3_both[d], du0_c) >> 2)
                    + (q128_mul_floor(m3a_u0[d], d_hered[d]) >> 2)
                    + (q128_mul_floor(du0_c, kd) >> 11)
                    + d_binders_u0
            } else {
                0
            };
            dh_u0[d] = du0_next;
            d_hered[d] = dnf_next + dsh_next + du0_next;

            let m3t_no_k = m3_top[d].saturating_sub(k_comb);
            let d_top_rest_next = (d_top_only[d + 1] >> 2)
                + (dh_u0[d + 1] >> 2)
                + (q128_mul_floor(d_top_rest[d], ad) >> 2)
                + (q128_mul_floor(d_to0 >> 2, norm.l[d] + d_top_d) >> 2)
                + (q128_mul_floor(d_k_top, kd) >> 2)
                + (q128_mul_floor(m3t_no_k, d_top_d) >> 2)
                + (q128_mul_floor(m3_both[d], d_top_only[d]) >> 2)
                + (q128_mul_floor(m2t[d], m2_d + m2t[d] + d_hered[d]) >> 2)
                + (q128_mul_floor(m2_sym[d], m2t[d]) >> 2)
                + (q128_mul_floor(lam_v0_dh_nf, m3_top[d]) >> 2)
                + (q128_mul_floor(lam_v0_dto0, m3_top[d] + m3_both[d]) >> 2);

            d_top_rest[d] = d_top_rest_next;
            d_top_only[d] = d_k_hered + d_k_top + d_top_rest_next;
        }
    }

    d_hered[0] + d_top_only[0]
}
