//! Provably normalizing structural grammar v2 (`Q0.128` Knaster-Tarski fixed point + exact DP).
//!
//! Four-pass pairwise-disjoint grammar:
//! - Pass 0: `(K_no[d][t], K_vt[d][t])` — exact subtraction-free partition of BLC terms at depth
//!   `d` into those avoiding `Var(t)` vs those syntactically using `Var(t)`.
//! - Pass 0.5: Closed normalizing set `L_cl[0] ⊆ L_no[d+1][t+1]` for closed erasing in Passes 1–3.
//! - Pass 1: `(A_no[d][t], L_no[d][t])` — normalizing terms avoiding `Var(t)` with closed erasing
//!   `App(Lam(L_cl[0] \ {I}), K_no)` and Theorem T2 (carefully avoiding double-counting `App(I, A_no)`).
//! - Pass 2: Unified 6-mode parametric solver `m ∈ {Na, I, K, Ki, Kcomb, One}` with `K_vt` erasing,
//!   2-argument `K`/`K_I` rules, `App(L_other, A_all)`, and Theorem T2 inside every mode.
//! - Pass 3: Main `(A[d], L[d])` with full `L_app` subcategory routing (`l_app_ano`, `l_app_lno`,
//!   `l_app_i`, `l_app_1`) across `I`, `K`, `K_I`, `L3_xy`, `L3_yx`, `L_app_i`, `Lam(Lam(c))`,
//!   and Thrush `App(Lam(App(Var(0), x)), Lam(b))`.

#[path = "omega_norm_dp.rs"]
mod dp;
#[path = "omega_norm_modes.rs"]
mod modes;

pub(crate) use dp::norm_prefix_dp;
use modes::{solve_mode_q128, Mode};

use crate::omega::{q128_mul_floor, q128_pow2_neg, STRUCT_DEPTH};

/// Solved `Q0.128` normalizing structural tables exported to `omega` and `omega_div`.
pub(crate) struct NormTables {
    pub a_no: Vec<Vec<u128>>,
    pub a_u0: Vec<u128>,
    pub h_sf1: u128,
    pub a: Vec<u128>,
    pub l: Vec<u128>,
}

/// Exact integer DP counts for the normalizing grammar up to `max_bits`.
pub(crate) struct NormDpTables {
    pub s_ano: Vec<Vec<Vec<u128>>>,
    pub s_a_u0: Vec<Vec<u128>>,
    pub s_hsf1: Vec<u128>,
    pub s_a: Vec<Vec<u128>>,
    pub s_l: Vec<Vec<u128>>,
    pub prefix_q128: u128,
}

pub(crate) type Grid = Vec<Vec<u128>>;

/// Pass 0: Subtraction-free monotone `(K_no[d][t], K_vt[d][t])` partition in `Q0.128`.
fn solve_k_split_q128(d_max: usize) -> (Grid, Grid) {
    let mut k_no = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut k_vt = vec![vec![0u128; d_max + 1]; d_max + 1];
    for _ in 0..240 {
        for d in (1..d_max).rev() {
            let v_d = (1u128 << 127) - (1u128 << (127 - d));
            for t in 0..d {
                let var_t = q128_pow2_neg(t + 2);
                let vt = v_d - var_t;
                let kn = k_no[d][t];
                let kv = k_vt[d][t];
                k_no[d][t] = vt + (k_no[d + 1][t + 1] >> 2) + (q128_mul_floor(kn, kn) >> 2);
                k_vt[d][t] = var_t
                    + (k_vt[d + 1][t + 1] >> 2)
                    + (q128_mul_floor(kn, kv) >> 2)
                    + (q128_mul_floor(kv, kn + kv) >> 2);
            }
        }
    }
    (k_no, k_vt)
}

/// Pass 0.5: Closed normalizing terms `L_cl[0] ⊆ L_no[d+1][t+1]` using Pass-1 rules + T2 at depth `k`.
fn solve_cl_q128(d_max: usize, k_lo: &[u128]) -> u128 {
    let mut a_cl = vec![0u128; d_max + 1];
    let mut a_cl_t2 = vec![0u128; d_max + 1];
    let mut l_cl_other = vec![0u128; d_max + 1];
    let mut l_cl = vec![0u128; d_max + 1];
    let var0 = q128_pow2_neg(2);
    let ki_body = q128_pow2_neg(4);
    let k_body = q128_pow2_neg(5);

    for _ in 0..240 {
        let l_cl0_cur = l_cl[0];
        let l_cl_no_i = l_cl0_cur.saturating_sub(ki_body);
        let l_cl_plus_k = l_cl0_cur + k_body;
        for k in (0..d_max).rev() {
            let v_k = if k == 0 {
                0
            } else {
                (1u128 << 127) - (1u128 << (127 - k))
            };
            let v_kp1 = (1u128 << 127) - (1u128 << (127 - (k + 1)));
            let v_non0 = v_kp1 - var0;
            let ac = a_cl[k];
            let lc = l_cl[k];
            let kc = k_lo[k];
            let au = a_cl[k + 1];
            let lu = l_cl[k + 1];

            let l_k_a = ac >> 9;
            let l_k_l = lc >> 9;
            let l_ki = kc >> 8;
            let arg_ano_cl = if k + 1 < d_max { v_non0 >> 2 } else { 0 } + l_k_a;
            let arg_lno_cl = if k + 1 < d_max { l_cl0_cur >> 2 } else { 0 } + l_k_l;

            let ac_no_v0 = if k >= 1 { ac.saturating_sub(var0) } else { ac };
            let app_v0_h = if k >= 1 { (ac + lc) >> 4 } else { 0 };
            let app_rest = q128_mul_floor(ac_no_v0, ac + lc) >> 2;
            let excl_vnon0_v0 = if k >= 1 { (v_k - var0) >> 4 } else { 0 };
            let an_common = if k + 1 < d_max {
                (q128_mul_floor(v_non0, kc) >> 4)
                    + (q128_mul_floor(au.saturating_sub(v_non0), ac) >> 4)
                    + (q128_mul_floor(v_non0, lc) >> 8)
                    + (q128_mul_floor(a_cl_t2[k + 1], arg_ano_cl) >> 4)
                    + (q128_mul_floor(k_lo[k + 1], arg_ano_cl) >> 8)
            } else {
                0
            } + (q128_mul_floor(l_k_a, kc) >> 2)
                + (q128_mul_floor(l_ki, ac) >> 2);
            let a_next = v_k + app_v0_h + app_rest + an_common;
            let a_t2_next = app_rest.saturating_sub(excl_vnon0_v0) + an_common;

            let lo_next = (lc >> 6)
                + if k + 1 < d_max {
                    (q128_mul_floor(l_cl_no_i, kc) >> 4)
                        + (q128_mul_floor(lu.saturating_sub(l_cl_plus_k), ac + arg_ano_cl) >> 4)
                        + (q128_mul_floor(k_lo[k + 1], arg_lno_cl) >> 8)
                } else {
                    0
                }
                + (q128_mul_floor(l_k_l, kc) >> 2)
                + (q128_mul_floor(l_ki, lc) >> 2)
                + (q128_mul_floor(l_cl_other[k], ac + arg_ano_cl) >> 2);

            a_cl[k] = a_next;
            a_cl_t2[k] = a_t2_next;
            l_cl_other[k] = lo_next;
            l_cl[k] = ((au + lu) >> 2) + l_k_a + l_k_l + l_ki + lo_next;
        }
    }
    l_cl[0]
}

pub(super) struct Pass1Grids {
    pub a_no: Grid,
    pub a_no_t2: Grid,
    pub l_no: Grid,
    pub l_no_other: Grid,
}

/// Pass 1: Monotone `(A_no, A_no_t2, L_no, L_no_other)` avoiding `Var(t)` with closed erasing + T2.
fn solve_no_q128(d_max: usize, k_no: &[Vec<u128>], l_cl0: u128) -> Pass1Grids {
    let mut a_no = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut a_no_t2 = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_no_other = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_no = vec![vec![0u128; d_max + 1]; d_max + 1];
    let var0 = q128_pow2_neg(2);
    let ki_body = q128_pow2_neg(4);
    let k_body = q128_pow2_neg(5);
    let l_cl_no_i = l_cl0.saturating_sub(ki_body);
    let l_cl_plus_k = l_cl0 + k_body;

    for _ in 0..240 {
        for d in (1..d_max).rev() {
            let v_d = (1u128 << 127) - (1u128 << (127 - d));
            let v_dp1 = (1u128 << 127) - (1u128 << (127 - (d + 1)));
            for t in 0..d {
                let vt = v_d - q128_pow2_neg(t + 2);
                let v_non0 = v_dp1 - var0 - q128_pow2_neg(t + 3);
                let an_c = a_no[d][t];
                let ln_c = l_no[d][t];
                let kn_c = k_no[d][t];
                let an_u = a_no[d + 1][t + 1];
                let an_u_t2 = a_no_t2[d + 1][t + 1];
                let ln_u = l_no[d + 1][t + 1];
                let kn_u = k_no[d + 1][t + 1];

                let l_k_a = an_c >> 9;
                let l_k_l = ln_c >> 9;
                let l_ki = kn_c >> 8;
                let arg_ano_no = if d + 1 < d_max { v_non0 >> 2 } else { 0 } + l_k_a;
                let arg_lno_no = if d + 1 < d_max { l_cl0 >> 2 } else { 0 } + l_k_l;

                let an_no_v0 = if t >= 1 {
                    an_c.saturating_sub(var0)
                } else {
                    an_c
                };
                let app_v0_h = if t >= 1 { (an_c + ln_c) >> 4 } else { 0 };
                let app_rest = q128_mul_floor(an_no_v0, an_c + ln_c) >> 2;
                let excl_vnon0_v0 = if t >= 1 {
                    (v_d - var0 - q128_pow2_neg(t + 2)) >> 4
                } else {
                    0
                };
                // Note: Var(0) ∈ A_no[d+1][t+1] \ v_non0, so App(I, A_no) is ALREADY in
                // (an_u - v_non0) * an_c >> 4 (never add an_c >> 6 here!).
                let an_common = if d + 1 < d_max {
                    (q128_mul_floor(v_non0, kn_c) >> 4)
                        + (q128_mul_floor(an_u.saturating_sub(v_non0), an_c) >> 4)
                        + (q128_mul_floor(v_non0, ln_c) >> 8)
                        + (q128_mul_floor(an_u_t2, arg_ano_no) >> 4)
                        + (q128_mul_floor(kn_u, arg_ano_no) >> 8)
                } else {
                    0
                } + (q128_mul_floor(l_k_a, kn_c) >> 2)
                    + (q128_mul_floor(l_ki, an_c) >> 2);
                let an_next = vt + app_v0_h + app_rest + an_common;
                let an_t2_store = app_rest.saturating_sub(excl_vnon0_v0) + an_common;

                let ln_u_t2 = ln_u.saturating_sub(l_cl_plus_k);
                let lo_next = (ln_c >> 6)
                    + if d + 1 < d_max {
                        (q128_mul_floor(l_cl_no_i, kn_c) >> 4)
                            + (q128_mul_floor(ln_u_t2, an_c + arg_ano_no) >> 4)
                            + (q128_mul_floor(kn_u, arg_lno_no) >> 8)
                    } else {
                        0
                    }
                    + (q128_mul_floor(l_k_l, kn_c) >> 2)
                    + (q128_mul_floor(l_ki, ln_c) >> 2)
                    + (q128_mul_floor(l_no_other[d][t], an_c + arg_ano_no) >> 2);

                a_no[d][t] = an_next;
                a_no_t2[d][t] = an_t2_store;
                l_no_other[d][t] = lo_next;
                l_no[d][t] = ((an_u + ln_u) >> 2) + l_k_a + l_k_l + l_ki + lo_next;
            }
        }
    }
    Pass1Grids {
        a_no,
        a_no_t2,
        l_no,
        l_no_other,
    }
}

/// Solve the full 4-pass monotone normalizing structural fixed point in exact `Q0.128` (floor).
pub(crate) fn solve_norm_q128(k_lo: &[u128]) -> NormTables {
    let d_max = STRUCT_DEPTH;
    let (k_no, k_vt) = solve_k_split_q128(d_max);
    let l_cl0 = solve_cl_q128(d_max, k_lo);
    let p1 = solve_no_q128(d_max, &k_no, l_cl0);
    let m_na = solve_mode_q128(d_max, Mode::Na, &k_no, &k_vt, &p1, l_cl0, 0);
    let hna1_extra = (m_na.v[1][0] + m_na.l[1][0]).saturating_sub(q128_pow2_neg(5));
    let m_i = solve_mode_q128(d_max, Mode::I, &k_no, &k_vt, &p1, l_cl0, hna1_extra);
    let m_k = solve_mode_q128(d_max, Mode::K, &k_no, &k_vt, &p1, l_cl0, hna1_extra);
    let m_ki = solve_mode_q128(d_max, Mode::Ki, &k_no, &k_vt, &p1, l_cl0, hna1_extra);
    let m_kc = solve_mode_q128(d_max, Mode::Kcomb, &k_no, &k_vt, &p1, l_cl0, hna1_extra);
    let m_one = solve_mode_q128(d_max, Mode::One, &k_no, &k_vt, &p1, l_cl0, hna1_extra);

    let mut a = vec![0u128; d_max + 1];
    let mut l_app_ano = vec![0u128; d_max + 1];
    let mut l_app_lno_plain = vec![0u128; d_max + 1];
    let mut l_app_lno = vec![0u128; d_max + 1];
    let mut l_app_i = vec![0u128; d_max + 1];
    let mut l_app_ki = vec![0u128; d_max + 1];
    let mut l_app_kc = vec![0u128; d_max + 1];
    let mut l_app_1 = vec![0u128; d_max + 1];
    let mut l_other_app = vec![0u128; d_max + 1];
    let mut l = vec![0u128; d_max + 1];

    let var0 = q128_pow2_neg(2);
    let i_comb = q128_pow2_neg(4);
    let ki_body = q128_pow2_neg(4);
    let k_body = q128_pow2_neg(5);
    let ki_comb_val = q128_pow2_neg(6);
    let lam_lcl0 = l_cl0 >> 2;
    let k_comb = q128_pow2_neg(7);
    let l_i_v0 = q128_pow2_neg(10);
    let l3_bodies = q128_pow2_neg(8); // 2 * 2^{-9} (Lam(App(v1,v0)) + Lam(App(v0,v1))) in L_na
    let hna1_for_lam =
        (m_na.a[1][0] + m_na.v[1][0] + m_na.l[1][0]).saturating_sub(q128_pow2_neg(8));

    for _ in 0..280 {
        for d in (0..d_max).rev() {
            let v_d = if d == 0 {
                0
            } else {
                (1u128 << 127) - (1u128 << (127 - d))
            };
            let v_dp2_ge2 = if d == 0 || d + 2 > d_max {
                0
            } else {
                ((1u128 << 127) - (1u128 << (127 - (d + 2)))) - q128_pow2_neg(2) - q128_pow2_neg(3)
            };
            let v_lam2 = v_dp2_ge2 >> 2;

            let h_cur = a[d] + l[d];
            let h_up = a[d + 1] + l[d + 1];
            let kd = k_lo[d];

            let ano_u = p1.a_no[d + 1][0];
            let lno_u = p1.l_no[d + 1][0];
            let hno_u = ano_u + lno_u;

            let ana_u = m_na.a[d + 1][0];
            let vna_u = m_na.v[d + 1][0];
            let vna_r = m_na.v_rest[d + 1][0];
            let lna_u = m_na.l[d + 1][0];
            let hna_no_v0 = ana_u + vna_u + lna_u;
            let hna_u = hna_no_v0 + var0;
            let hsf_u = hno_u + hna_u;
            let asf_u = ano_u + ana_u + vna_u + var0;

            let c2 = ano_u + ana_u;
            let vna_v0 = c2 >> 4;
            let vna_rest = vna_r;

            let h_i_all =
                (m_i.a[d + 1][0] + m_i.v[d + 1][0] + m_i.l[d + 1][0]).saturating_sub(hna_no_v0);
            let h_i_un = h_i_all.saturating_sub(q128_pow2_neg(6));
            let h_one_tot = m_one.a[d + 1][0] + m_one.v[d + 1][0] + m_one.l[d + 1][0];
            let h_1_un = h_one_tot.saturating_sub(hna_no_v0);
            let h_kc_extra =
                (m_kc.a[d + 1][0] + m_kc.v[d + 1][0] + m_kc.l[d + 1][0]).saturating_sub(h_one_tot);
            let h_k_all =
                (m_k.a[d + 1][0] + m_k.v[d + 1][0] + m_k.l[d + 1][0]).saturating_sub(hna_no_v0);
            let h_k_rest = m_k.a[d + 1][0] + m_k.v_rest[d + 1][0] + m_k.l[d + 1][0];
            let h_k_un_no_v0 = h_k_rest.saturating_sub(ana_u + vna_r + lna_u);
            let h_ki_extra = (m_ki.a[d + 1][0] + m_ki.v_rest[d + 1][0] + m_ki.l[d + 1][0])
                .saturating_sub(h_k_rest);

            let a_unsafe = a[d + 1].saturating_sub(asf_u);
            let l_unsafe = l[d + 1].saturating_sub(lno_u + lna_u);
            let a_un_no_v0 =
                (a[d + 1].saturating_sub((h_up + 15) >> 4) + (c2 >> 4)).saturating_sub(asf_u);

            let arg_ano = (ano_u >> 2) + l_app_ano[d];
            let arg_lno = (lno_u >> 2) + l_app_lno[d];
            let arg_i = i_comb + l_app_i[d];
            let arg_1 = (hna_no_v0 >> 2) + l_app_1[d];
            let l_lam_un = h_up.saturating_sub(hsf_u) >> 2;
            let l_rest = l_lam_un + l_other_app[d];
            let l_for_v0 = arg_i + arg_1 + l_rest;

            let l_app_k_ano = arg_ano >> 9;
            let l_app_k_lno = arg_lno >> 9;
            let l_app_k_i = arg_i >> 9;
            let l_app_k_1 = arg_1 >> 9;
            let l_app_k_rest = l_rest >> 9;
            let arg_lno_for_v0 = (lno_u.saturating_sub(ki_body) >> 2) + l_app_lno_plain[d];

            let has_up = d + 1 < d_max;
            let has_d2 = d + 2 <= d_max;
            let has_l3 = d + 3 <= d_max;
            let arg_ki = (if has_d2 { ki_comb_val } else { 0 }) + l_app_ki[d];
            let arg_kc = (if has_l3 { k_comb } else { 0 }) + l_app_kc[d];
            let lno_k_a = ano_u >> 9;
            let lno_k_l = lno_u >> 9;
            let lno_ki = k_no[d + 1][0] >> 8;
            let lno_lam_lcl = if has_d2 { lam_lcl0 } else { 0 };
            let lam_hna1 = if has_l3 { hna1_for_lam >> 2 } else { 0 };
            let lno_i_comb = if has_d2 { l_i_v0 } else { 0 };
            let lno_routed_base =
                ki_body + v_lam2 + lno_lam_lcl + lno_k_a + lno_k_l + lno_ki + lno_i_comb;
            let lno_u_base = lno_u.saturating_sub(lno_routed_base);

            let lna_ki = k_vt[d + 1][0] >> 8;
            let lna_k_a = ana_u >> 9;
            let lna_k_l = (vna_u + var0 + lna_u) >> 9;
            let lna_l3 = if has_l3 { l3_bodies } else { 0 };
            let lna_u_rest = lna_u.saturating_sub(k_body + lna_ki + lna_k_a + lna_k_l + lna_l3);

            let l_app_ano_next = (arg_ano >> 6)
                + (a[d] >> 9)
                + (if has_l3 { arg_ano >> 13 } else { 0 })
                + (q128_mul_floor(l_app_i[d], arg_ano) >> 2)
                + (q128_mul_floor(l_app_k_ano, kd) >> 2)
                + (q128_mul_floor(k_lo[d + 1], l_app_k_ano) >> 8)
                + if has_up {
                    (q128_mul_floor(v_lam2 + lno_k_a, kd) >> 4)
                        + (q128_mul_floor(lna_k_a, h_cur) >> 4)
                } else {
                    0
                };

            let l_app_lno_plain_next = (arg_lno >> 6)
                + l_app_k_rest
                + (if has_l3 { arg_lno >> 13 } else { 0 })
                + (q128_mul_floor(l_app_i[d], arg_lno) >> 2)
                + (q128_mul_floor(l_app_k_lno, kd) >> 2)
                + (q128_mul_floor(k_lo[d + 1], l_app_k_lno) >> 8)
                + if has_up {
                    (q128_mul_floor(lno_lam_lcl + lno_k_l, kd) >> 4)
                        + (q128_mul_floor(lna_k_l, h_cur) >> 4)
                } else {
                    0
                };
            let l_app_lno_next =
                l_app_k_ano + l_app_k_lno + l_app_k_i + l_app_k_1 + l_app_lno_plain_next;

            let l_app_i_next = (arg_i >> 6)
                + (kd >> 8)
                + (arg_i >> 10)
                + (k_lo[d + 1] >> 14)
                + (if has_l3 { arg_i >> 13 } else { 0 })
                + (q128_mul_floor(l_app_i[d], arg_i) >> 2)
                + (q128_mul_floor(l_app_k_i, kd) >> 2)
                + (q128_mul_floor(k_lo[d + 1], l_app_k_i) >> 8)
                + if has_up {
                    q128_mul_floor(lno_ki + lna_ki + lno_i_comb, kd) >> 4
                } else {
                    0
                };

            let l_app_ki_next = (arg_ki >> 6)
                + (if has_l3 { arg_ki >> 13 } else { 0 })
                + (q128_mul_floor(l_app_i[d], arg_ki) >> 2)
                + (q128_mul_floor(arg_ki >> 9, kd) >> 2)
                + (q128_mul_floor(k_lo[d + 1], arg_ki >> 9) >> 8)
                + if has_up && has_d2 { kd >> 10 } else { 0 };

            let l_app_kc_next = (arg_kc >> 6)
                + (if has_l3 { arg_kc >> 13 } else { 0 })
                + (q128_mul_floor(l_app_i[d], arg_kc) >> 2)
                + (q128_mul_floor(arg_kc >> 9, kd) >> 2)
                + (q128_mul_floor(k_lo[d + 1], arg_kc >> 9) >> 8)
                + if has_up && has_l3 { kd >> 11 } else { 0 };

            let l_app_1_next = (arg_1 >> 6)
                + (if has_l3 {
                    ((a[d] + arg_1) >> 13) + (a[d] >> 13)
                } else {
                    0
                })
                + (q128_mul_floor(l_app_i[d], arg_1) >> 2)
                + (q128_mul_floor(l_app_k_1, kd) >> 2)
                + (q128_mul_floor(k_lo[d + 1], l_app_k_1) >> 8)
                + if has_up {
                    q128_mul_floor(lam_hna1, kd) >> 4
                } else {
                    0
                };

            let l_cl_extra = l[0].saturating_sub(p1.l_no[1][0]);
            let lno_ex_rest = (lno_u_base + l_cl_extra).saturating_sub(lam_hna1);
            let lno_un_rest = (lno_u_base + l_unsafe).saturating_sub(lam_hna1);
            let l_erasing_and_un = (q128_mul_floor(lno_ex_rest, kd.saturating_sub(a[d] + arg_ano))
                >> 4)
                + (q128_mul_floor(lno_un_rest, a[d] + arg_ano) >> 4);

            let arg_i0 = i_comb + l_app_i[0];
            let arg_lno0 = (p1.l_no[1][0] >> 2) + l_app_lno[0];
            let arg_10 = ((m_na.a[1][0] + m_na.v[1][0] + m_na.l[1][0]) >> 2) + l_app_1[0];
            let arg_ki0 = ki_comb_val + l_app_ki[0];
            let arg_kc0 = (if has_l3 { k_comb } else { 0 }) + l_app_kc[0];
            let open_i = if d >= 1 {
                k_no[d + 1][0].saturating_sub(k_no[1][0]) >> 8
            } else {
                0
            };
            let open_lno = if d >= 1 {
                v_lam2 + (ano_u >> 9) + (lno_u.saturating_sub(p1.l_no[1][0]) >> 9)
            } else {
                0
            };
            let open_1 = if d >= 1 && has_l3 { ano_u >> 12 } else { 0 };
            let thrush_app = (q128_mul_floor(arg_i0 + open_i, h_i_all) >> 10)
                + (q128_mul_floor(arg_lno0 + open_lno, h_k_all) >> 10)
                + (q128_mul_floor(arg_10 + open_1, h_1_un) >> 10)
                + (q128_mul_floor(arg_ki0, h_ki_extra) >> 10)
                + (q128_mul_floor(arg_kc0, h_kc_extra) >> 10);

            let l_other_next = l_erasing_and_un
                + (q128_mul_floor(lna_u_rest, h_cur) >> 4)
                + (if has_l3 {
                    (l_rest >> 13) + (l[d] >> 13)
                } else {
                    0
                })
                + (q128_mul_floor(vna_rest, l[d]) >> 4)
                + (q128_mul_floor(vna_v0, l_for_v0) >> 4)
                + (l_rest >> 6)
                + (q128_mul_floor(h_i_un, arg_i) >> 4)
                + (q128_mul_floor(h_k_un_no_v0, arg_lno) >> 4)
                + (q128_mul_floor(h_ki_extra, arg_ki) >> 4)
                + (q128_mul_floor(h_1_un, arg_1) >> 4)
                + (q128_mul_floor(h_kc_extra, arg_kc) >> 4)
                + thrush_app
                + (q128_mul_floor(k_lo[d + 1], arg_lno_for_v0) >> 8)
                + (q128_mul_floor(l_app_lno_plain[d], kd) >> 2)
                + (q128_mul_floor(l_app_i[d], l_rest) >> 2)
                + (q128_mul_floor(l_app_1[d], h_cur) >> 2)
                + (q128_mul_floor(l_other_app[d], a[d] + arg_ano) >> 2);

            let a_next = v_d
                + (q128_mul_floor(a[d], h_cur) >> 2)
                + (q128_mul_floor(ano_u, kd) >> 4)
                + (q128_mul_floor(ana_u, h_cur) >> 4)
                + (q128_mul_floor(vna_u, a[d]) >> 4)
                + (a[d] >> 6)
                + (q128_mul_floor(a_unsafe, a[d]) >> 4)
                + (q128_mul_floor(a_un_no_v0, arg_ano) >> 4)
                + (q128_mul_floor(k_lo[d + 1], arg_ano) >> 8)
                + (q128_mul_floor(l_app_ano[d], kd) >> 2)
                + (q128_mul_floor(l_app_i[d], a[d]) >> 2);

            a[d] = a_next;
            l_app_ano[d] = l_app_ano_next;
            l_app_lno_plain[d] = l_app_lno_plain_next;
            l_app_lno[d] = l_app_lno_next;
            l_app_i[d] = l_app_i_next;
            l_app_ki[d] = l_app_ki_next;
            l_app_kc[d] = l_app_kc_next;
            l_app_1[d] = l_app_1_next;
            l_other_app[d] = l_other_next;
            l[d] = (h_up >> 2)
                + l_app_ano_next
                + l_app_lno_next
                + l_app_i_next
                + l_app_1_next
                + l_other_next;
        }
    }

    debug_assert!(p1.a_no[1][0] + p1.l_no[1][0] <= a[1] + l[1]);
    debug_assert!(m_na.a[1][0] + m_na.v[1][0] + m_na.l[1][0] <= a[1] + l[1]);
    let mut a_u0 = vec![0u128; d_max + 1];
    for d in 1..d_max {
        a_u0[d] = m_i.a[d][0] + m_i.v[d][0] + var0;
        debug_assert!(p1.a_no[d][0] + a_u0[d] <= a[d]);
    }
    let h_sf1 = p1.a_no[1][0] + p1.l_no[1][0] + m_na.a[1][0] + m_na.v[1][0] + m_na.l[1][0] + var0;
    NormTables {
        a_no: p1.a_no,
        a_u0,
        h_sf1,
        a,
        l,
    }
}
