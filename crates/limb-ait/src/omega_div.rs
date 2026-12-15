//! Provably divergent structural grammar (`Q0.128` Knaster-Tarski fixed point + exact finite DP)
//! backed by the clean, non-overloaded `Trap.Safe` marking table `R_v7`.
//!
//! Mark layout (`R_v7`, formally verified via `decide` in `lean/OmegaDivVerify.lean`):
//! - Core: `0` (neutral `A`), `1` (`D_top`), `6` (`D_hered`).
//! - Neutral lambdas: `18` (`Lam(A_no)`), `19` (`Lam(A0)`).
//! - Strict propagation: `3,4,24,25,26` (`M3_app = Lam(S6)`), `7,8,27,28,29` (`M3_top = Lam(S7)`),
//!   `12,13,31,32,33` (`M3_both`), `14,15,16,30` (`K` on `D_top`/`D_hered`).
//! - Self-application: `2` (`M2`, never overloaded), `5/20/36` (`K_2/K_20`), `17/21/34/35`
//!   (`I_17/M2_ki`, closed under `(17,17,17)` & `(37,17,17)`), `9/10/11/22/23` (`M2t`, 2D `B2_top`),
//!   `37/38/39/40/56` (`M2_sym`/`m38`/`m40`), `44` (`M44 = Lam(m2_open)`), `54/55` (`M2_I`/`f_55`),
//!   `57/58/59` (`M2_kself`), `60/61/62` (`g_60`/`g_61`/`f_62`), `63` (`37×17` `I`-guarded `Delta`).
//! - Binder rules: `42..=51` + full `m3d` (`42/47`) closure.

#[path = "omega_div_dp.rs"]
mod dp;

pub(crate) use dp::div_prefix_dp;

use crate::omega::{q128_mul_floor, q128_pow2_neg, STRUCT_DEPTH};
use crate::omega_norm::NormTables;

/// Depth cap for 3D two-variable `B2_2v[d][a][b]` (`D5`).
pub(crate) const B2V_D: usize = 16;

/// Solve the subtraction-free monotone `R_v7` divergent fixed point in exact `Q0.128` (floor).
pub(crate) fn solve_div_q128(k_lo: &[u128], norm: &NormTables) -> u128 {
    let d_max = STRUCT_DEPTH;
    let mut x2 = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut b2_sh = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut b2_u0 = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut b2_top = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut b2_2v = vec![vec![vec![0u128; B2V_D + 1]; B2V_D + 1]; B2V_D + 1];
    let mut m2_open = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut s6_sh = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut s6_sh_nh = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut s6_u0 = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut s7 = vec![vec![0u128; d_max + 1]; d_max + 1];

    let mut m2_ki = vec![0u128; d_max + 1];
    let mut i_17 = vec![0u128; d_max + 1];
    let mut k_2_sh = vec![0u128; d_max + 1];
    let mut k_2_u0 = vec![0u128; d_max + 1];
    let mut m2_i = vec![0u128; d_max + 1];
    let mut m44 = vec![0u128; d_max + 1];
    let mut m2_sh = vec![0u128; d_max + 1];
    let mut m2_u0 = vec![0u128; d_max + 1];
    let mut m2_sym = vec![0u128; d_max + 1];
    let mut m38_w = vec![0u128; d_max + 1];
    let mut m2_kself = vec![0u128; d_max + 1];
    let mut m63 = vec![0u128; d_max + 1];
    let mut g60 = vec![0u128; d_max + 1];
    let mut g61 = vec![0u128; d_max + 1];
    let mut f62 = vec![0u128; d_max + 1];
    let mut m3d = vec![0u128; d_max + 1];
    let mut m3d_k = vec![0u128; d_max + 1];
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
    let l_i_v0 = q128_pow2_neg(10); // Lam(App(I, Var(0))) = 10b
    let l3_xy = q128_pow2_neg(11); // Lam(Lam(App(Var(1), Var(0)))) = 11b
    let l_both_pure = i_comb + l_i_v0 + l3_xy;
    let h_sf1_lam = norm.h_sf1 >> 2;
    let m38_base = q128_pow2_neg(14); // 2 * 2^{-15}
    let m2_kself_base = q128_pow2_neg(20); // 2 * 2^{-21}
    let m63_base = 3 * q128_pow2_neg(18); // 3 * 2^{-18} (t1, t2, t3)
    let app_i_v0 = q128_pow2_neg(8); // App(I, Var(0)) = 8b
    let lam_v1_v0 = q128_pow2_neg(9); // Lam(App(Var(1), Var(0))) = 9b
    let f62_base = q128_pow2_neg(11); // Lam(App(Var(0), Lam(Var(1)))) = 11b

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

    // Pass 2: Coupled monotone fixed point for R_v7 (D1..D7).
    for _ in 0..240 {
        let mut chg = false;
        let m3t_0 = m3_top[0];
        let m2t_0 = m2t[0];
        let d_to0 = d_top_only[0];

        // D5: 3D two-variable B2_2v[d][a][b] (2 <= d < B2V_D, 0 <= a < b < d).
        for d in (2..B2V_D).rev() {
            let kd = k_lo[d];
            let m2s_d = m2_sh[d];
            let m3as_d = m3a_sh[d];
            let m3b_rest = m3_both[d].saturating_sub(i_comb + l3_xy);
            for a in 0..d {
                let xa = x2[d][a];
                let ba = b2_sh[d][a];
                let ma = m2_open[d][a];
                for b in (a + 1)..d {
                    let xb = x2[d][b];
                    let bb = b2_sh[d][b];
                    let mb = m2_open[d][b];
                    let c = b2_2v[d][a][b];
                    let nc = (b2_2v[d + 1][a + 1][b + 1] >> 2)
                        + (q128_mul_floor(xa, xb + bb + mb) >> 2)
                        + (q128_mul_floor(xb, xa + ba + ma) >> 2)
                        + (q128_mul_floor(ma, xb + bb + mb) >> 2)
                        + (q128_mul_floor(mb, xa + ba + ma) >> 2)
                        + (q128_mul_floor(xa + xb + ma + mb + m2s_d + m3as_d + m3b_rest, c) >> 2)
                        + (q128_mul_floor(c, kd) >> 2)
                        + (c >> 6)
                        + (c >> 13)
                        + (q128_mul_floor(c, kd) >> 11)
                        + (q128_mul_floor(kd, c) >> 10);
                    if nc != c {
                        chg = true;
                        b2_2v[d][a][b] = nc;
                    }
                }
            }
        }

        // Multi-binder m2_open, B2_sh, B2_u0, B2_top, S6_sh, S6_u0 (2D), S7.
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
                // D5 + D7: m2_open[d][t] (subtract p2(t+6) before Lam to avoid open_eta overlap).
                if d + 1 < B2V_D {
                    let mo = m2_open[d][t];
                    let b2v_lam = b2_2v[d + 1][0][t + 1].saturating_sub(q128_pow2_neg(t + 6)) >> 2;
                    let nmo = b2v_lam
                        + (q128_mul_floor(m2_open[d + 1][t + 1] >> 2, kd) >> 2)
                        + (q128_mul_floor(i_17[d], mo) >> 2)
                        + (q128_mul_floor(m44[d], x2[d][t] + b2_sh[d][t] + mo) >> 2)
                        + (mo >> 12)
                        + (mo >> 13)
                        + (q128_mul_floor(mo, kd) >> 11)
                        + (q128_mul_floor(kd, mo) >> 10);
                    if nmo != mo {
                        chg = true;
                        m2_open[d][t] = nmo;
                    }
                }
                let mo = m2_open[d][t];
                let x = x2[d][t];
                let b = b2_sh[d][t];
                let bu = b2_u0[d][t];
                let bt = b2_top[d][t];
                let s6_c = s6_sh[d][t];
                let s7_c = s7[d][t];
                let ano_dt = norm.a_no[d][t];
                let vt = q128_pow2_neg(t + 2);

                // D2 + D5: B2_sh[d][t] (t == 1 restriction lifted thanks to lam_v1_safe in s6_sh[d][0]).
                let nb = (b2_sh[d + 1][t + 1] >> 2)
                    + (q128_mul_floor(x + mo, x + b + m2s_d + mo) >> 2)
                    + (q128_mul_floor(m2s_d + m3as_d + m3b_rest, b) >> 2)
                    + (q128_mul_floor(m2s_d, x + mo) >> 2)
                    + (q128_mul_floor(b, kd) >> 2)
                    + (b >> 6)
                    + (b >> 13)
                    + (q128_mul_floor(b, kd) >> 11)
                    + (q128_mul_floor(kd, b) >> 10);
                if nb != b {
                    chg = true;
                    b2_sh[d][t] = nb;
                }

                // 2D B2_u0[d][t] (d >= t+2).
                if d >= t + 2 {
                    let a_gt = if t == 0 {
                        ano_d0
                    } else {
                        v_d - ((1u128 << 127) - (1u128 << (127 - (t + 1))))
                    };
                    let nbu = (b2_u0[d + 1][t + 1] >> 2)
                        + (q128_mul_floor(a_gt, b + bu) >> 2)
                        + (q128_mul_floor(x + mo + m2s_d + m3as_d + m3b_rest, bu) >> 2)
                        + (q128_mul_floor(bu, kd) >> 2)
                        + (bu >> 6)
                        + (bu >> 13)
                        + (q128_mul_floor(bu, kd) >> 11)
                        + (q128_mul_floor(kd, bu) >> 10);
                    if nbu != bu {
                        chg = true;
                        b2_u0[d][t] = nbu;
                    }
                }

                // 2D B2_top[d][t] + D6 erasing-redex closures.
                let vt_pair =
                    q128_pow2_neg(2 * t + 6) + (m2s_d >> (t + 4)) + (ano_dt >> (2 * t + 8));
                let v_lt = if t >= 1 {
                    (1u128 << 127) - (1u128 << (127 - t))
                } else {
                    0
                };
                let nbt = (b2_top[d + 1][t + 1] >> 2)
                    + (q128_mul_floor(v_lt, vt_pair) >> 2)
                    + (vt_pair >> 9)
                    + (m2t_0 >> (t + 4))
                    + (q128_mul_floor(ano_dt, bt) >> 2)
                    + (q128_mul_floor(bt, ano_dt) >> 2)
                    + (bt >> 6)
                    + (q128_mul_floor(m3_top_no_k, bt) >> 2)
                    + (q128_mul_floor(bt, kd) >> 11)
                    + (q128_mul_floor(kd, bt) >> 10)
                    + (bt >> 12)
                    + (bt >> 13);
                if nbt != bt {
                    chg = true;
                    b2_top[d][t] = nbt;
                }

                // D2: S6_sh[d][t] with lam_v1_safe at t == 0 and expanded s6_arg (dh_nf + A_no).
                let s6_lam = if t == 0 {
                    let lam_v1_safe = norm.a_no[d + 1][1].saturating_sub(var0)
                        + h_sf1_lam
                        + ((norm.a[d + 1] + norm.l[d + 1]) >> 9)
                        + (k_lo[d + 1] >> 8);
                    (lam_v1_safe >> 7) + (s6_sh_nh[d + 1][1] >> 2)
                } else {
                    s6_sh[d + 1][t + 1] >> 2
                };
                let s6_arg = h_sf1_lam
                    + lam_v1_to_d
                    + (h_norm_d >> 9)
                    + (kd >> 8)
                    + s6_c
                    + dh_nf[d]
                    + if t <= 1 { ano_dt } else { 0 };
                let s6_nh = s6_lam
                    + (q128_mul_floor(s6_c, kd) >> 2)
                    + (s6_c >> 6)
                    + (s6_c >> 13)
                    + (q128_mul_floor(s6_c, kd) >> 11)
                    + (q128_mul_floor(kd, s6_c) >> 10)
                    + (q128_mul_floor(m2s_d + m3as_d + m3b_rest + mo, s6_c) >> 2);
                let ns6 = s6_nh + (s6_arg >> (t + 4));
                if ns6 != s6_c || s6_nh != s6_sh_nh[d][t] {
                    chg = true;
                    s6_sh_nh[d][t] = s6_nh;
                    s6_sh[d][t] = ns6;
                }

                // S7[d][t] + D6 (keep s7_vt_app strictly gated on t >= 2!).
                let s7_base = if t >= 1 { vt } else { 0 };
                let s7_for_app = if t >= 1 { s7_c + vt } else { s7_c };
                let s7_vt_app = if t >= 2 { ano_dt >> (t + 4) } else { 0 };
                let s7_i = if t >= 1 { (s7_c + vt) >> 6 } else { s7_c >> 6 };
                let ns7 = s7_base
                    + (s7[d + 1][t + 1] >> 2)
                    + (q128_mul_floor(ano_dt, s7_c + vt) >> 2)
                    + s7_vt_app
                    + (q128_mul_floor(s7_c, ano_dt) >> 2)
                    + s7_i
                    + (q128_mul_floor(m3_no_i, s7_for_app) >> 2)
                    + (q128_mul_floor(s7_for_app, kd) >> 11)
                    + (q128_mul_floor(kd, s7_for_app) >> 10)
                    + (s7_for_app >> 12)
                    + (s7_for_app >> 13);
                if ns7 != s7_c {
                    chg = true;
                    s7[d][t] = ns7;
                }

                // D2: 2D S6_u0[d][t] (d >= t + 2).
                if d >= t + 2 {
                    let su = s6_u0[d][t];
                    let a_gt = if t == 0 {
                        ano_d0
                    } else {
                        v_d - ((1u128 << 127) - (1u128 << (127 - (t + 1))))
                    };
                    let nsu = (s6_u0[d + 1][t + 1] >> 2)
                        + (su >> (t + 4))
                        + (q128_mul_floor(a_gt, s6_sh[d][t] + su) >> 2)
                        + (q128_mul_floor(su, kd) >> 2)
                        + (su >> 6)
                        + (su >> 13)
                        + (q128_mul_floor(su, kd) >> 11)
                        + (q128_mul_floor(kd, su) >> 10)
                        + (q128_mul_floor(m2s_d + m3as_d + m3b_rest + mo, su) >> 2);
                    if nsu != su {
                        chg = true;
                        s6_u0[d][t] = nsu;
                    }
                }
            }
        }

        // Main depth 0..d_max.
        let m2t_lam = m2t_0 >> 2;
        let m3t_lam = m3t_0 >> 2;

        for d in (0..d_max).rev() {
            let kd = k_lo[d];
            let kdp1 = k_lo[d + 1];
            let ad = norm.a[d];
            let m2s_up = m2_sh[d + 1];
            let dhnf_up = dh_nf[d + 1];
            let i17_up = i_17[d + 1];

            // Γ_none-valid [d+1] lambdas & closures.
            m2_ki[d] = (i17_up >> 2) + (i_17[d] >> 9);
            i_17[d] = i_comb
                + (q128_mul_floor(m2_ki[d], kd) >> 2)
                + (q128_mul_floor(i_17[d].saturating_sub(i_comb) + m2_sym[d], i_17[d]) >> 2)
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
                + (q128_mul_floor(m2_i[d], kd) >> 11)
                + (q128_mul_floor(kd, m2_i[d]) >> 10);
            m44[d] = (m2_open[d + 1][0] >> 2)
                + (q128_mul_floor(m44[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], m44[d]) >> 2)
                + (m44[d] >> 12)
                + (m44[d] >> 13)
                + (q128_mul_floor(m44[d], kd) >> 11)
                + (q128_mul_floor(kd, m44[d]) >> 10);
            m2_sh[d] = (b2_sh[d + 1][0] >> 2)
                + (q128_mul_floor(k_2_sh[d], kd) >> 2)
                + (q128_mul_floor(i_17[d], m2_sh[d]) >> 2)
                + (q128_mul_floor(m2_i[d], i_17[d]) >> 2)
                + (q128_mul_floor(m44[d], m2_sh[d] + dh_nf[d]) >> 2)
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
                    + (q128_mul_floor(m44[d], m2_u0[d] + dh_sh[d] + dh_u0[d]) >> 2)
                    + (m2_u0[d] >> 12)
                    + (m2_u0[d] >> 12);
            }
            let m2_d = m2_sh[d] + m2_u0[d];

            // D3, D4, D7: Symmetric & cross-mark families (37, 38, 57, 63, 60, 61, 62, m3d).
            m2_sym[d] = (q128_mul_floor(x2[d + 1][0], x2[d + 1][0]) >> 4)
                + (q128_mul_floor(m2_sym[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], m2_sym[d]) >> 2)
                + (m2_sym[d] >> 12)
                + (m2_sym[d] >> 13)
                + (q128_mul_floor(m2_sym[d], kd) >> 11)
                + (q128_mul_floor(kd, m2_sym[d]) >> 10);
            m38_w[d] = m38_base
                + (q128_mul_floor(m38_w[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], m38_w[d]) >> 2)
                + (m38_w[d] >> 12)
                + (m38_w[d] >> 13)
                + (q128_mul_floor(m38_w[d], kd) >> 11)
                + (q128_mul_floor(kd, m38_w[d]) >> 10);
            m2_kself[d] = m2_kself_base
                + (q128_mul_floor(m2_kself[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], m2_kself[d]) >> 2)
                + (m2_kself[d] >> 12)
                + (m2_kself[d] >> 13)
                + (q128_mul_floor(m2_kself[d], kd) >> 11)
                + (q128_mul_floor(kd, m2_kself[d]) >> 10);
            m63[d] = m63_base
                + (q128_mul_floor(m63[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], m63[d]) >> 2)
                + (m63[d] >> 12)
                + (m63[d] >> 13)
                + (q128_mul_floor(m63[d], kd) >> 11)
                + (q128_mul_floor(kd, m63[d]) >> 10);
            g60[d] = (q128_mul_floor(kdp1, x2[d + 1][0]) >> 8)
                + (q128_mul_floor(g60[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], g60[d]) >> 2)
                + (g60[d] >> 12)
                + (g60[d] >> 13)
                + (q128_mul_floor(g60[d], kd) >> 11)
                + (q128_mul_floor(kd, g60[d]) >> 10);
            g61[d] = (g60[d + 1] >> 2)
                + (g60[d] >> 9)
                + (g61[d] >> 6)
                + (g61[d] >> 12)
                + (g61[d] >> 13)
                + (q128_mul_floor(g61[d], kd) >> 11)
                + (q128_mul_floor(kd, g61[d]) >> 10);
            f62[d] = f62_base
                + (q128_mul_floor(f62[d + 1] >> 2, kd) >> 2)
                + (q128_mul_floor(i_17[d], f62[d]) >> 2)
                + (f62[d] >> 12)
                + (f62[d] >> 13)
                + (q128_mul_floor(f62[d], kd) >> 11)
                + (q128_mul_floor(kd, f62[d]) >> 10);
            m3d[d] = (dhnf_up >> 6)
                + (dh_nf[d] >> 13)
                + (q128_mul_floor(m3d[d + 1] >> 2, kd) >> 2)
                + (m3d[d] >> 6)
                + (m3d[d] >> 12)
                + (m3d[d] >> 13)
                + (q128_mul_floor(m3d[d], kd) >> 11)
                + (q128_mul_floor(kd, m3d[d]) >> 10);
            m3d_k[d] = (dh_nf[d] >> 13)
                + (q128_mul_floor(m3d_k[d + 1] >> 2, kd) >> 2)
                + (m3d_k[d] >> 6)
                + (m3d_k[d] >> 12)
                + (m3d_k[d] >> 13)
                + (q128_mul_floor(m3d_k[d], kd) >> 11)
                + (q128_mul_floor(kd, m3d_k[d]) >> 10);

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
                m3a_u0[d] = (s6_u0[d + 1][0] >> 2)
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

            // Γ_none-valid binder rules.
            let f_46 = q128_mul_floor(m2s_up, m2s_up + dhnf_up) >> 8;
            let f_48 =
                (q128_mul_floor(kdp1, m2s_up + dhnf_up) >> 8) + (q128_mul_floor(kdp1, kdp1) >> 12);
            let f_49 = q128_mul_floor(q128_mul_floor(m2s_up, kdp1), m2s_up + dhnf_up) >> 10;
            let f_55 = (i17_up >> 10)
                + (q128_mul_floor(i17_up, m2s_up + dhnf_up) >> 8)
                + (q128_mul_floor(m2s_up, i17_up) >> 8);
            let m40_r =
                (app_i_v0 + lam_v1_v0 + m2s_up + dhnf_up + m38_w[d + 1] + m2_kself[d + 1]) >> 13;
            let m40_l = (app_i_v0 + m2_sym[d + 1] + dhnf_up + m38_w[d + 1] + m2_kself[d + 1]) >> 13;
            let dnf_c = dh_nf[d];
            let d_binders_nf = (q128_mul_floor(m3d[d], m2_sh[d] + m3a_sh[d] + m3_both[d]) >> 2)
                + (q128_mul_floor(m3d_k[d], dnf_c) >> 2)
                + (q128_mul_floor(f_46, i_17[d]) >> 2)
                + (q128_mul_floor(f_48, k_2_sh[d]) >> 2)
                + (f_49 >> 9)
                + (q128_mul_floor(f_55, m2_i[d]) >> 2)
                + (q128_mul_floor(m38_w[d] + m40_r + m40_l + m63[d], m2_sym[d]) >> 2)
                + (q128_mul_floor(m2_sym[d] + m38_w[d], m38_w[d]) >> 2)
                + (q128_mul_floor(m2_kself[d], m2_kself[d] + m2_sym[d] + m38_w[d]) >> 2)
                + (q128_mul_floor(m2_sym[d] + m38_w[d], m2_kself[d]) >> 2)
                + (q128_mul_floor(m2_sym[d] + m63[d], m63[d]) >> 2)
                + (q128_mul_floor(f62[d], g60[d]) >> 2)
                + (q128_mul_floor(g60[d], g61[d]) >> 2);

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
                    + (q128_mul_floor(m2_sh[d] + m3a_sh[d] + m3_both[d] + m3d_k[d], dsh_c) >> 2)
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
                let d_binders_u0 = (q128_mul_floor(m3d[d], m2_u0[d] + m3a_u0[d]) >> 2)
                    + (q128_mul_floor(m3d_k[d], du0_c) >> 2)
                    + (q128_mul_floor(f_48, k_2_u0[d]) >> 2)
                    + (q128_mul_floor(f_50, norm.a_no[d + 1][0] >> 2) >> 2)
                    + (f_51 >> 6);
                let a_rest = norm.a[d].saturating_sub(norm.a_no[d][0] + norm.a_u0[d]);
                let dto_rest = d_top_only[d].saturating_sub(d_to0);
                (dh_sh[d + 1] >> 2)
                    + (q128_mul_floor(du0_c, kd) >> 2)
                    + (q128_mul_floor(norm.a_u0[d] + a_rest, d_top_d) >> 2)
                    + (q128_mul_floor(norm.a_no[d][0], du0_c + dto_rest) >> 2)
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
            let ndh = dnf_next + dsh_next + du0_next;

            let m3t_no_k = m3_top[d].saturating_sub(k_comb);
            let lam_v0_dto_d = (d_to0 >> 6) + (d_top_only[d] >> 13);
            let d_top_rest_next = (d_top_only[d + 1] >> 2)
                + (dh_u0[d + 1] >> 2)
                + (q128_mul_floor(d_top_rest[d], ad) >> 2)
                + (q128_mul_floor(d_to0 >> 2, norm.l[d] + d_top_d) >> 2)
                + (q128_mul_floor(d_k_top, kd) >> 2)
                + (q128_mul_floor(m3t_no_k, d_top_d) >> 2)
                + (q128_mul_floor(m3_both[d], d_top_only[d]) >> 2)
                + (q128_mul_floor(m2t[d], m2_d + m2t[d] + d_hered[d]) >> 2)
                + (q128_mul_floor(m2_sym[d], m2t[d]) >> 2)
                + (q128_mul_floor(m3d[d], m3_top[d]) >> 2)
                + (q128_mul_floor(lam_v0_dto_d, m3_top[d] + m3_both[d]) >> 2);

            let ndto = d_k_hered + d_k_top + d_top_rest_next;
            if ndh != d_hered[d] || ndto != d_top_only[d] || d_top_rest_next != d_top_rest[d] {
                chg = true;
            }
            d_hered[d] = ndh;
            d_top_rest[d] = d_top_rest_next;
            d_top_only[d] = ndto;
        }
        if !chg {
            break;
        }
    }

    d_hered[0] + d_top_only[0]
}
