//! Provably normalizing structural grammar (`Q0.128` Knaster-Tarski fixed point + exact finite DP).
//!
//! Three-pass pairwise-disjoint grammar:
//! - Pass 0: `K_no[d][t]` — all BLC terms at depth `d` syntactically avoiding `Var(t)`.
//! - Pass 1: `(A_no[d][t], L_no[d][t])` — normalizing terms avoiding `Var(t)` with exact `K_no`,
//!   `App(I, L_no)`, `App(Lam(Var(i)), T_no)`, `App(App(K, A_no/L_no), T_no)`, and
//!   `App(App(K_I, T_no), A_no/L_no)`.
//! - Pass 2: Unified 4-mode parametric solver `m in {Na, I, K, One}` with 3-way split
//!   `(A_m, V_m, L_m)` satisfying `A_m ⊔ V_m ⊔ {Var(t)} ⊆ A[d]` and `L_m ⊆ L[d]`.
//! - Pass 3: Main `(A[d], L[d])` combining T1 (`subst_neutral_normal`), T2
//!   (`subst_erasing_neutral` via strictly monotone `h_un_no_v0`), modes `{I, K, One}`,
//!   `L_app` subcategories, and `App(App(K, A), T)` / `App(App(K_I, T), A)` inside `A[d]`.

use crate::enum_blc::count_table_u128;
use crate::omega::{q128_mul_floor, q128_pow2_neg, STRUCT_DEPTH};

/// Parametric Pass-2 substitution mode for `Var(t)`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// Arbitrary normalizing argument `u ∈ H[d]`.
    Na,
    /// Identity combinator `u = I = Lam(Var(0))`.
    I,
    /// Erasing lambda `u = Lam(L_no)` or 1-arg-safe lambda `u = Lam(H_na_used \ {Var(0)})`.
    K1,
}

/// Solved `Q0.128` normalizing structural tables exported to `omega` and `omega_div`.
pub(crate) struct NormTables {
    pub a_no: Vec<Vec<u128>>,
    pub a_u0: Vec<u128>,
    pub h_sf1: u128,
    pub a: Vec<u128>,
    pub l: Vec<u128>,
}

/// Exact integer DP counts for the normalizing grammar up to `max_bits` (`s_a`, `s_l`, `s_ano`).
pub(crate) struct NormDpTables {
    pub s_ano: Vec<Vec<Vec<u128>>>,
    pub s_a_u0: Vec<Vec<u128>>,
    pub s_hsf1: Vec<u128>,
    pub s_a: Vec<Vec<u128>>,
    pub s_l: Vec<Vec<u128>>,
    pub prefix_q128: u128,
}

/// Pass 0: Monotone lower bound on `K_no[d][t]` (all BLC terms at depth `d` avoiding `Var(t)`).
fn solve_k_no_q128(d_max: usize) -> Vec<Vec<u128>> {
    let mut k_no = vec![vec![0u128; d_max + 1]; d_max + 1];
    for _ in 0..220 {
        for d in (1..d_max).rev() {
            let v_d = (1u128 << 127) - (1u128 << (127 - d));
            for t in 0..d {
                let vt = v_d - q128_pow2_neg(t + 2);
                let cur = k_no[d][t];
                k_no[d][t] = vt + (k_no[d + 1][t + 1] >> 2) + (q128_mul_floor(cur, cur) >> 2);
            }
        }
    }
    k_no
}

/// Pass 1: Monotone `(A_no[d][t], L_no[d][t])` avoiding `Var(t)` in `Q0.128`.
fn solve_no_q128(d_max: usize, k_no: &[Vec<u128>]) -> (Vec<Vec<u128>>, Vec<Vec<u128>>) {
    let mut a_no = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_no_other = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_no = vec![vec![0u128; d_max + 1]; d_max + 1];
    let ki_body = q128_pow2_neg(4);
    let k_body = q128_pow2_neg(5);
    let ki_plus_k = ki_body + k_body;

    for _ in 0..240 {
        for d in (1..d_max).rev() {
            let v_d = (1u128 << 127) - (1u128 << (127 - d));
            let v_dp1 = (1u128 << 127) - (1u128 << (127 - (d + 1)));
            for t in 0..d {
                let vt = v_d - q128_pow2_neg(t + 2);
                let v_non0 = v_dp1 - q128_pow2_neg(2) - q128_pow2_neg(t + 3);
                let an_c = a_no[d][t];
                let ln_c = l_no[d][t];
                let kn_c = k_no[d][t];
                let an_u = a_no[d + 1][t + 1];
                let ln_u = l_no[d + 1][t + 1];

                let l_k_a = an_c >> 9;
                let l_k_l = ln_c >> 9;
                let l_ki = kn_c >> 8;

                let an_next = vt
                    + (q128_mul_floor(an_c, an_c + ln_c) >> 2)
                    + if d + 1 < d_max {
                        (q128_mul_floor(v_non0, kn_c) >> 4)
                            + (q128_mul_floor(an_u.saturating_sub(v_non0), an_c) >> 4)
                    } else {
                        0
                    }
                    + (q128_mul_floor(l_k_a, kn_c) >> 2)
                    + (q128_mul_floor(l_ki, an_c) >> 2);

                let lo_next = (ln_c >> 6)
                    + (q128_mul_floor(ln_u.saturating_sub(ki_plus_k), an_c) >> 4)
                    + (q128_mul_floor(l_k_l, kn_c) >> 2)
                    + (q128_mul_floor(l_ki, ln_c) >> 2)
                    + (q128_mul_floor(l_no_other[d][t], an_c) >> 2);

                a_no[d][t] = an_next;
                l_no_other[d][t] = lo_next;
                l_no[d][t] = ((an_u + ln_u) >> 2) + l_k_a + l_k_l + l_ki + lo_next;
            }
        }
    }
    (a_no, l_no)
}

type Grid = Vec<Vec<u128>>;

/// Pass 2: Parametric 3-way split `(A_m, V_m, L_m)` for mode `m ∈ {Na, I, K1}`.
fn solve_mode_q128(
    d_max: usize,
    mode: Mode,
    k_lo: &[u128],
    a_no: &[Vec<u128>],
    l_no: &[Vec<u128>],
) -> (Grid, Grid, Grid) {
    let mut a_m = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut v_m = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_m = vec![vec![0u128; d_max + 1]; d_max + 1];
    let ki_plus_k = q128_pow2_neg(4) + q128_pow2_neg(5);

    for _ in 0..240 {
        for d in (1..d_max).rev() {
            let v_dp1 = (1u128 << 127) - (1u128 << (127 - (d + 1)));
            for t in 0..d {
                let var_t = q128_pow2_neg(t + 2);
                let var_tp1 = q128_pow2_neg(t + 3);
                let v_non0 = v_dp1 - q128_pow2_neg(2) - var_tp1;
                let an_c = a_no[d][t];
                let ln_c = l_no[d][t];
                let am_c = a_m[d][t];
                let vm_c = v_m[d][t];
                let lm_c = l_m[d][t];
                let h_u = am_c + vm_c + lm_c + var_t;
                let h_all = an_c + ln_c + h_u;
                let a_all = an_c + am_c;

                let an_u = a_no[d + 1][t + 1];
                let ln_u = l_no[d + 1][t + 1];
                let am_u = a_m[d + 1][t + 1];
                let vm_u = v_m[d + 1][t + 1];
                let lm_u = l_m[d + 1][t + 1];
                let h_u_up = am_u + vm_u + lm_u + var_tp1;

                let (v0_to_a, v0_to_v) = match mode {
                    Mode::Na => (0u128, a_all >> (t + 4)),
                    Mode::I => (a_all >> (t + 4), (vm_c + var_t + ln_c + lm_c) >> (t + 4)),
                    Mode::K1 => (0u128, h_all >> (t + 4)),
                };

                let am_next = v0_to_a
                    + (q128_mul_floor(an_c, h_u) >> 2)
                    + (q128_mul_floor(am_c, h_all) >> 2)
                    + if d + 1 < d_max {
                        (q128_mul_floor(v_non0, h_u) >> 4)
                            + (q128_mul_floor(an_u.saturating_sub(v_non0), am_c) >> 4)
                            + (q128_mul_floor(am_u, a_all) >> 4)
                    } else {
                        0
                    };

                let vm_next = v0_to_v
                    + (q128_mul_floor(vm_c, a_all) >> 2)
                    + ((vm_c + var_t) >> 6)
                    + if d + 1 < d_max {
                        (k_lo[d] >> (t + 7)) + (q128_mul_floor(vm_u, a_all) >> 4)
                    } else {
                        0
                    };

                let lm_next = (h_u_up >> 2)
                    + (lm_c >> 6)
                    + (h_u >> 9)
                    + (h_u >> 8)
                    + (q128_mul_floor(ln_u.saturating_sub(ki_plus_k), am_c) >> 4)
                    + (q128_mul_floor(lm_u, a_all) >> 4);

                a_m[d][t] = am_next;
                v_m[d][t] = vm_next;
                l_m[d][t] = lm_next;
            }
        }
    }
    (a_m, v_m, l_m)
}

/// Solve the full 3-pass monotone normalizing structural fixed point in exact `Q0.128` (floor).
pub(crate) fn solve_norm_q128(k_lo: &[u128]) -> NormTables {
    let d_max = STRUCT_DEPTH;
    let k_no = solve_k_no_q128(d_max);
    let (a_no, l_no) = solve_no_q128(d_max, &k_no);
    let (a_na, v_na, l_na) = solve_mode_q128(d_max, Mode::Na, k_lo, &a_no, &l_no);
    let (a_i, v_i, l_i) = solve_mode_q128(d_max, Mode::I, k_lo, &a_no, &l_no);
    let (a_k1, v_k1, l_k1) = solve_mode_q128(d_max, Mode::K1, k_lo, &a_no, &l_no);

    let mut a = vec![0u128; d_max + 1];
    let mut l_other_app = vec![0u128; d_max + 1];
    let mut l = vec![0u128; d_max + 1];

    let var0 = q128_pow2_neg(2);
    let i_comb = q128_pow2_neg(4);
    let ki_body = q128_pow2_neg(4);
    let k_body = q128_pow2_neg(5);
    let app_i_i = q128_pow2_neg(10);

    for _ in 0..280 {
        for d in (0..d_max).rev() {
            let v_d = if d == 0 {
                0
            } else {
                (1u128 << 127) - (1u128 << (127 - d))
            };
            let h_cur = a[d] + l[d];
            let h_up = a[d + 1] + l[d + 1];

            let ano_u = a_no[d + 1][0];
            let lno_u = l_no[d + 1][0];
            let hno_u = ano_u + lno_u;

            let ana_u = a_na[d + 1][0];
            let vna_u = v_na[d + 1][0];
            let lna_u = l_na[d + 1][0];
            let hna_no_v0 = ana_u + vna_u + lna_u;
            let hna_u = hna_no_v0 + var0;
            let hsf_u = hno_u + hna_u;
            let asf_u = ano_u + ana_u + vna_u + var0;

            let c2 = ano_u + ana_u;
            let vna_v0 = c2 >> 4;
            let vna_rest = vna_u.saturating_sub((c2 + 15) >> 4);

            let h_i_un = (a_i[d + 1][0] + v_i[d + 1][0] + l_i[d + 1][0]).saturating_sub(hna_no_v0);
            let a_k_u = a_k1[d + 1][0];
            let v_k_u = v_k1[d + 1][0];
            let l_k_u = l_k1[d + 1][0];
            let h_1_un = (a_k_u + v_k_u + l_k_u).saturating_sub(hna_no_v0);
            let hk_excl = lno_u + a_k_u.saturating_sub(ana_u) + v_k_u + l_k_u + var0;
            let h_k_un_no_v0 = h_1_un.saturating_sub((hk_excl + 15) >> 4);

            // Strictly monotone unsafe sets (fixed-constant subtractions rounded safely).
            let a_unsafe = a[d + 1].saturating_sub(asf_u);
            let l_unsafe = l[d + 1].saturating_sub(lno_u + lna_u);
            let h_un_no_v0 =
                (h_up.saturating_sub((h_up + 15) >> 4) + (c2 >> 4)).saturating_sub(hsf_u);

            // 4 disjoint App-to-Lambda subcategories inside L_app[d].
            let l_app_ano = (ano_u >> 8) + (a[d] >> 9);
            let l_app_lno = (lno_u >> 8) + (l[d] >> 9);
            let l_app_i = app_i_i + (k_lo[d] >> 8);
            let l_app_1 = hna_no_v0 >> 8;

            let arg_ano = (ano_u >> 2) + l_app_ano;
            let arg_lno = (lno_u >> 2) + l_app_lno;
            let arg_i = i_comb + l_app_i;
            let arg_1 = (hna_no_v0 >> 2) + l_app_1;

            let l_for_v0 = (h_up.saturating_sub(hno_u) >> 2) + l_app_i + l_app_1 + l_other_app[d];
            let l_minus_lam_sf = l[d].saturating_sub((hsf_u + 3) >> 2);

            let l_other_next = (q128_mul_floor(lno_u.saturating_sub(ki_body), k_lo[d]) >> 4)
                + (q128_mul_floor(lna_u.saturating_sub(k_body), h_cur) >> 4)
                + (q128_mul_floor(vna_rest, l[d]) >> 4)
                + (q128_mul_floor(vna_v0, l_for_v0) >> 4)
                + (l_minus_lam_sf >> 6)
                + (q128_mul_floor(l_unsafe, a[d]) >> 4)
                + (q128_mul_floor(h_un_no_v0, arg_ano) >> 4)
                + (q128_mul_floor(h_i_un, arg_i) >> 4)
                + (q128_mul_floor(h_k_un_no_v0, arg_lno) >> 4)
                + (q128_mul_floor(h_1_un, arg_1) >> 4)
                + (q128_mul_floor(k_lo[d + 1], arg_lno) >> 8)
                + (q128_mul_floor(l_app_lno, k_lo[d]) >> 2)
                + (q128_mul_floor(l_app_i, l[d]) >> 2)
                + (q128_mul_floor(l_app_1, h_cur) >> 2)
                + (q128_mul_floor(l_other_app[d], a[d]) >> 2);

            let a_next = v_d
                + (q128_mul_floor(a[d], h_cur) >> 2)
                + (q128_mul_floor(ano_u, k_lo[d]) >> 4)
                + (q128_mul_floor(ana_u, h_cur) >> 4)
                + (q128_mul_floor(vna_u, a[d]) >> 4)
                + (a[d] >> 6)
                + (q128_mul_floor(a_unsafe, a[d]) >> 4)
                + (q128_mul_floor(k_lo[d + 1], arg_ano) >> 8)
                + (q128_mul_floor(l_app_ano, k_lo[d]) >> 2)
                + (q128_mul_floor(l_app_i, a[d]) >> 2);

            a[d] = a_next;
            l_other_app[d] = l_other_next;
            l[d] = (h_up >> 2) + l_app_ano + l_app_lno + l_app_i + l_app_1 + l_other_next;
        }
    }

    debug_assert!(a_no[1][0] + l_no[1][0] <= a[1] + l[1]);
    debug_assert!(a_na[1][0] + v_na[1][0] + l_na[1][0] <= a[1] + l[1]);
    let mut a_u0 = vec![0u128; d_max + 1];
    for d in 1..d_max {
        a_u0[d] = a_i[d][0] + v_i[d][0] + var0;
        debug_assert!(a_no[d][0] + a_u0[d] <= a[d]);
    }
    let h_sf1 = a_no[1][0] + l_no[1][0] + a_na[1][0] + v_na[1][0] + l_na[1][0] + var0;
    NormTables {
        a_no,
        a_u0,
        h_sf1,
        a,
        l,
    }
}

/// Exact integer DP matching `solve_norm_q128` term-for-term up to `max_bits`.
pub(crate) fn norm_prefix_dp(max_bits: usize) -> NormDpTables {
    let d_max = STRUCT_DEPTH;
    let total_t = count_table_u128(max_bits);

    let mut t_no = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_ano = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_lno_other = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_lno = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];

    // 3 mode tables: 0 = Na, 1 = I, 2 = K1.
    let mut sm_a = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 3];
    let mut sm_v = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 3];
    let mut sm_l = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 3];

    let mut s_a = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l_ano = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l_lno = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l_i = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l_1 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_lother = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l = vec![vec![0u128; d_max + 1]; max_bits + 1];

    let get_t = |len: usize, depth: usize| -> u128 {
        total_t
            .get(len)
            .and_then(|row| row.get(depth))
            .copied()
            .unwrap_or(0)
    };

    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);

        // Pass 0, 1, 2 at length n.
        for d in 1..=d_lim {
            for t in 0..d {
                let vt = u128::from(n - 2 < d && n - 2 != t);
                let mut kn = vt + t_no[n - 2][d + 1][t + 1];
                let mut an = vt;
                let mut lo = 0u128;

                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        kn += t_no[j][d][t] * t_no[r][d][t];
                        let hno_r = s_ano[r][d][t] + s_lno[r][d][t];
                        an += s_ano[j][d][t] * hno_r;
                        lo += s_lno_other[j][d][t] * s_ano[r][d][t];
                        if j >= 9 {
                            an += s_ano[j - 9][d][t] * t_no[r][d][t];
                            lo += s_lno[j - 9][d][t] * t_no[r][d][t];
                        }
                        if j >= 8 {
                            an += t_no[j - 8][d][t] * s_ano[r][d][t];
                            lo += t_no[j - 8][d][t] * s_lno[r][d][t];
                        }
                    }
                }
                if n >= 8 {
                    lo += s_lno[n - 6][d][t];
                    for j in 2..=n - 6 {
                        let r = n - 4 - j;
                        let is_vnon0 = u128::from(j >= 3 && j - 2 <= d && j - 2 != t + 1);
                        let an_j_sub = s_ano[j][d + 1][t + 1].saturating_sub(is_vnon0);
                        let ln_j_sub = s_lno[j][d + 1][t + 1]
                            .saturating_sub(u128::from(j == 4) + u128::from(j == 5));
                        an += is_vnon0 * t_no[r][d][t] + an_j_sub * s_ano[r][d][t];
                        lo += ln_j_sub * s_ano[r][d][t];
                    }
                }
                let l_k_a = if n >= 9 { s_ano[n - 9][d][t] } else { 0 };
                let l_k_l = if n >= 9 { s_lno[n - 9][d][t] } else { 0 };
                let l_ki = if n >= 8 { t_no[n - 8][d][t] } else { 0 };
                let ln = (s_ano[n - 2][d + 1][t + 1] + s_lno[n - 2][d + 1][t + 1])
                    + l_k_a
                    + l_k_l
                    + l_ki
                    + lo;

                debug_assert!(
                    an + ln <= kn,
                    "Pass 1 DP exceeded T_no at n={n}, d={d}, t={t}"
                );
                t_no[n][d][t] = kn;
                s_ano[n][d][t] = an;
                s_lno_other[n][d][t] = lo;
                s_lno[n][d][t] = ln;

                // Pass 2 modes (0=Na, 1=I, 2=K1).
                for m in 0..3 {
                    let mut am = 0u128;
                    let mut vm = 0u128;
                    let mut lm = sm_a[m][n - 2][d + 1][t + 1]
                        + sm_v[m][n - 2][d + 1][t + 1]
                        + sm_l[m][n - 2][d + 1][t + 1]
                        + u128::from(n - 2 == t + 3);

                    if n >= t + 6 {
                        let r = n - t - 4;
                        let a_all_r = s_ano[r][d][t] + sm_a[m][r][d][t];
                        let var_t_r = u128::from(r == t + 2);
                        let rest_r = sm_v[m][r][d][t] + var_t_r + s_lno[r][d][t] + sm_l[m][r][d][t];
                        match m {
                            0 => vm += a_all_r,
                            1 => {
                                am += a_all_r;
                                vm += rest_r;
                            }
                            _ => vm += a_all_r + rest_r,
                        }
                    }
                    if n >= 8 {
                        let r = n - 6;
                        vm += sm_v[m][r][d][t] + u128::from(r == t + 2);
                        lm += sm_l[m][r][d][t];
                    }
                    if n >= t + 9 {
                        vm += get_t(n - t - 7, d);
                    }
                    if n >= 10 {
                        let r = n - 8;
                        lm += sm_a[m][r][d][t]
                            + sm_v[m][r][d][t]
                            + sm_l[m][r][d][t]
                            + u128::from(r == t + 2);
                    }
                    if n >= 11 {
                        let r = n - 9;
                        lm += sm_a[m][r][d][t]
                            + sm_v[m][r][d][t]
                            + sm_l[m][r][d][t]
                            + u128::from(r == t + 2);
                    }
                    if n >= 6 {
                        for j in 2..=n - 4 {
                            let r = n - 2 - j;
                            let hu_r = sm_a[m][r][d][t]
                                + sm_v[m][r][d][t]
                                + sm_l[m][r][d][t]
                                + u128::from(r == t + 2);
                            let h_all_r = s_ano[r][d][t] + s_lno[r][d][t] + hu_r;
                            let a_all_r = s_ano[r][d][t] + sm_a[m][r][d][t];
                            am += s_ano[j][d][t] * hu_r + sm_a[m][j][d][t] * h_all_r;
                            vm += sm_v[m][j][d][t] * a_all_r;
                        }
                    }
                    if n >= 8 {
                        for j in 2..=n - 6 {
                            let r = n - 4 - j;
                            let is_vnon0 = u128::from(j >= 3 && j - 2 <= d && j - 2 != t + 1);
                            let an_j_sub = s_ano[j][d + 1][t + 1].saturating_sub(is_vnon0);
                            let ln_j_sub = s_lno[j][d + 1][t + 1]
                                .saturating_sub(u128::from(j == 4) + u128::from(j == 5));
                            let hu_r = sm_a[m][r][d][t]
                                + sm_v[m][r][d][t]
                                + sm_l[m][r][d][t]
                                + u128::from(r == t + 2);
                            let a_all_r = s_ano[r][d][t] + sm_a[m][r][d][t];
                            am += is_vnon0 * hu_r
                                + an_j_sub * sm_a[m][r][d][t]
                                + sm_a[m][j][d + 1][t + 1] * a_all_r;
                            vm += sm_v[m][j][d + 1][t + 1] * a_all_r;
                            lm += ln_j_sub * sm_a[m][r][d][t] + sm_l[m][j][d + 1][t + 1] * a_all_r;
                        }
                    }
                    sm_a[m][n][d][t] = am;
                    sm_v[m][n][d][t] = vm;
                    sm_l[m][n][d][t] = lm;
                }
            }
        }

        // Pass 3 at length n.
        for d in 0..=d_lim {
            let v = u128::from(n - 2 < d);
            let l_app_ano = if n >= 8 { s_ano[n - 8][d + 1][0] } else { 0 }
                + if n >= 9 { s_a[n - 9][d] } else { 0 };
            let l_app_lno = if n >= 8 { s_lno[n - 8][d + 1][0] } else { 0 }
                + if n >= 9 { s_l[n - 9][d] } else { 0 };
            let l_app_i = u128::from(n == 10) + if n >= 8 { get_t(n - 8, d) } else { 0 };
            let l_app_1 = if n >= 8 {
                let b = n - 8;
                sm_a[0][b][d + 1][0] + sm_v[0][b][d + 1][0] + sm_l[0][b][d + 1][0]
            } else {
                0
            };

            let arg_ano = |len: usize| -> u128 {
                (if len >= 4 {
                    s_ano[len - 2][d + 1][0]
                } else {
                    0
                }) + s_l_ano[len][d]
            };
            let arg_lno = |len: usize| -> u128 {
                (if len >= 4 {
                    s_lno[len - 2][d + 1][0]
                } else {
                    0
                }) + s_l_lno[len][d]
            };
            let arg_i = |len: usize| -> u128 { u128::from(len == 4) + s_l_i[len][d] };
            let arg_1 = |len: usize| -> u128 {
                (if len >= 4 {
                    let b = len - 2;
                    sm_a[0][b][d + 1][0] + sm_v[0][b][d + 1][0] + sm_l[0][b][d + 1][0]
                } else {
                    0
                }) + s_l_1[len][d]
            };

            let mut a_val = v;
            let mut l_other = 0u128;

            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let h_r = s_a[r][d] + s_l[r][d];
                    a_val +=
                        s_a[j][d] * h_r + s_l_ano[j][d] * get_t(r, d) + s_l_i[j][d] * s_a[r][d];
                    l_other += s_l_lno[j][d] * get_t(r, d)
                        + s_l_i[j][d] * s_l[r][d]
                        + s_l_1[j][d] * h_r
                        + s_lother[j][d] * s_a[r][d];
                }
            }
            if n >= 8 {
                let r6 = n - 6;
                a_val += s_a[r6][d];
                let lam_hsf_r = if r6 >= 4 {
                    let b = r6 - 2;
                    s_ano[b][d + 1][0]
                        + s_lno[b][d + 1][0]
                        + sm_a[0][b][d + 1][0]
                        + sm_v[0][b][d + 1][0]
                        + sm_l[0][b][d + 1][0]
                        + u128::from(b == 2)
                } else {
                    0
                };
                l_other += s_l[r6][d].saturating_sub(lam_hsf_r);

                for j in 2..=n - 6 {
                    let r = n - 4 - j;
                    let h_r = s_a[r][d] + s_l[r][d];
                    let ano_j = s_ano[j][d + 1][0];
                    let lno_j = s_lno[j][d + 1][0];
                    let ana_j = sm_a[0][j][d + 1][0];
                    let vna_j = sm_v[0][j][d + 1][0];
                    let lna_j = sm_l[0][j][d + 1][0];
                    let var0_j = u128::from(j == 2);
                    let hna_no_v0_j = ana_j + vna_j + lna_j;
                    let hsf_j = ano_j + lno_j + hna_no_v0_j + var0_j;
                    let asf_j = ano_j + ana_j + vna_j + var0_j;

                    let vna_v0_j = if j >= 6 {
                        s_ano[j - 4][d + 1][0] + sm_a[0][j - 4][d + 1][0]
                    } else {
                        0
                    };
                    let vna_rest_j = vna_j.saturating_sub(vna_v0_j);

                    let a_un_j = s_a[j][d + 1].saturating_sub(asf_j);
                    let l_un_j = s_l[j][d + 1].saturating_sub(lno_j + lna_j);
                    let h_up_j = s_a[j][d + 1] + s_l[j][d + 1];
                    let app_v0_un_j = if j >= 6 {
                        let m = j - 4;
                        (s_a[m][d + 1] + s_l[m][d + 1])
                            .saturating_sub(s_ano[m][d + 1][0] + sm_a[0][m][d + 1][0])
                    } else {
                        0
                    };
                    let h_un_no_v0_j = h_up_j.saturating_sub(hsf_j).saturating_sub(app_v0_un_j);

                    let h_i_un_j =
                        (sm_a[1][j][d + 1][0] + sm_v[1][j][d + 1][0] + sm_l[1][j][d + 1][0])
                            .saturating_sub(hna_no_v0_j);
                    let h_1_un_j =
                        (sm_a[2][j][d + 1][0] + sm_v[2][j][d + 1][0] + sm_l[2][j][d + 1][0])
                            .saturating_sub(hna_no_v0_j);
                    let hk_v0_excl_j = if j >= 6 {
                        let m = j - 4;
                        s_lno[m][d + 1][0]
                            + sm_a[2][m][d + 1][0].saturating_sub(sm_a[0][m][d + 1][0])
                            + sm_v[2][m][d + 1][0]
                            + sm_l[2][m][d + 1][0]
                            + u128::from(m == 2)
                    } else {
                        0
                    };
                    let h_k_un_no_v0_j = h_1_un_j.saturating_sub(hk_v0_excl_j);

                    let l_for_v0_r = (if r >= 4 {
                        (s_a[r - 2][d + 1] + s_l[r - 2][d + 1])
                            .saturating_sub(s_ano[r - 2][d + 1][0] + s_lno[r - 2][d + 1][0])
                    } else {
                        0
                    }) + s_l_i[r][d]
                        + s_l_1[r][d]
                        + s_lother[r][d];

                    a_val +=
                        ano_j * get_t(r, d) + ana_j * h_r + vna_j * s_a[r][d] + a_un_j * s_a[r][d];
                    l_other += lno_j.saturating_sub(u128::from(j == 4)) * get_t(r, d)
                        + lna_j.saturating_sub(u128::from(j == 5)) * h_r
                        + vna_rest_j * s_l[r][d]
                        + vna_v0_j * l_for_v0_r
                        + l_un_j * s_a[r][d]
                        + h_un_no_v0_j * arg_ano(r)
                        + h_i_un_j * arg_i(r)
                        + h_k_un_no_v0_j * arg_lno(r)
                        + h_1_un_j * arg_1(r);
                }
            }
            // App(Lam(App(Var(0), T[d+1])), arg_ano / arg_lno): 8 + |m| + |arg|
            if n >= 12 {
                for j in 2..=n - 10 {
                    let r = n - 8 - j;
                    let m_cnt = get_t(j, d + 1);
                    a_val += m_cnt * arg_ano(r);
                    l_other += m_cnt * arg_lno(r);
                }
            }

            let l_val = (s_a[n - 2][d + 1] + s_l[n - 2][d + 1])
                + l_app_ano
                + l_app_lno
                + l_app_i
                + l_app_1
                + l_other;
            debug_assert!(
                a_val + l_val <= get_t(n, d),
                "norm structural DP exceeded total count at n={n}, d={d}: {} + {} > {}",
                a_val,
                l_val,
                get_t(n, d)
            );
            s_a[n][d] = a_val;
            s_l_ano[n][d] = l_app_ano;
            s_l_lno[n][d] = l_app_lno;
            s_l_i[n][d] = l_app_i;
            s_l_1[n][d] = l_app_1;
            s_lother[n][d] = l_other;
            s_l[n][d] = l_val;
        }
    }

    let mut prefix_q128 = 0u128;
    for n in 4..=max_bits {
        if n <= 128 {
            prefix_q128 += (s_a[n][0] + s_l[n][0]) << (128 - n);
        }
    }
    let mut s_a_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);
        for d in 1..=d_lim {
            s_a_u0[n][d] = sm_a[1][n][d][0] + sm_v[1][n][d][0] + u128::from(n == 2);
            debug_assert!(s_ano[n][d][0] + s_a_u0[n][d] <= s_a[n][d]);
        }
    }
    let mut s_hsf1 = vec![0u128; max_bits + 1];
    for n in 2..=max_bits {
        s_hsf1[n] = s_ano[n][1][0]
            + s_lno[n][1][0]
            + sm_a[0][n][1][0]
            + sm_v[0][n][1][0]
            + sm_l[0][n][1][0]
            + u128::from(n == 2);
    }
    NormDpTables {
        s_ano,
        s_a_u0,
        s_hsf1,
        s_a,
        s_l,
        prefix_q128,
    }
}
