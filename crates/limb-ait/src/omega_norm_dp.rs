//! Exact integer DP matching `omega_norm::solve_norm_q128` term-for-term up to `max_bits`.

use super::NormDpTables;
use crate::enum_blc::count_table_u128;
use crate::omega::STRUCT_DEPTH;

type Grid2 = Vec<Vec<u128>>;
type Grid3 = Vec<Vec<Vec<u128>>>;

/// Precompute Pass 0 (`t_no`, `t_vt`) and Pass 0.5 (`s_lcl[n][0]`) up to `max_bits`.
fn dp_pass0_and_cl(max_bits: usize, total_t: &[Vec<u128>]) -> (Grid3, Grid3, Vec<u128>) {
    let d_max = STRUCT_DEPTH;
    let get_t = |l: usize, d: usize| total_t.get(l).and_then(|r| r.get(d)).copied().unwrap_or(0);
    let mut s_acl = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_lcl_o = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_lcl = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut t_no = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut t_vt = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];

    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);
        for k in 0..=d_lim {
            let mut ac = u128::from(n - 2 < k);
            let mut lo = 0u128;
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    ac += s_acl[j][k] * (s_acl[r][k] + s_lcl[r][k]);
                    lo += s_lcl_o[j][k] * s_acl[r][k];
                    if j >= 9 {
                        ac += s_acl[j - 9][k] * get_t(r, k);
                        lo += s_lcl[j - 9][k] * get_t(r, k);
                    }
                    if j >= 8 {
                        ac += get_t(j - 8, k) * s_acl[r][k];
                        lo += get_t(j - 8, k) * s_lcl[r][k];
                    }
                }
            }
            if n >= 8 {
                lo += s_lcl[n - 6][k];
                for j in 2..=n - 6 {
                    let r = n - 4 - j;
                    let vn = u128::from(j >= 3 && j - 2 <= k);
                    let lc_sub =
                        s_lcl[j][k + 1].saturating_sub(u128::from(j == 4) + u128::from(j == 5));
                    ac += vn * get_t(r, k) + s_acl[j][k + 1].saturating_sub(vn) * s_acl[r][k];
                    lo += lc_sub * s_acl[r][k];
                }
            }
            let lka = if n >= 9 { s_acl[n - 9][k] } else { 0 };
            let lkl = if n >= 9 { s_lcl[n - 9][k] } else { 0 };
            let lki = if n >= 8 { get_t(n - 8, k) } else { 0 };
            s_acl[n][k] = ac;
            s_lcl_o[n][k] = lo;
            s_lcl[n][k] = s_acl[n - 2][k + 1] + s_lcl[n - 2][k + 1] + lka + lkl + lki + lo;
        }
        for d in 1..=d_lim {
            for t in 0..d {
                let vt = u128::from(n - 2 < d && n - 2 != t);
                let mut kn = vt + t_no[n - 2][d + 1][t + 1];
                let mut kv = u128::from(n == t + 2) + t_vt[n - 2][d + 1][t + 1];
                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        kn += t_no[j][d][t] * t_no[r][d][t];
                        kv += t_no[j][d][t] * t_vt[r][d][t]
                            + t_vt[j][d][t] * (t_no[r][d][t] + t_vt[r][d][t]);
                    }
                }
                debug_assert_eq!(kn + kv, get_t(n, d));
                t_no[n][d][t] = kn;
                t_vt[n][d][t] = kv;
            }
        }
    }
    let s_lcl0 = (0..=max_bits).map(|n| s_lcl[n][0]).collect();
    (t_no, t_vt, s_lcl0)
}

/// Exact integer DP matching `solve_norm_q128` term-for-term up to `max_bits`.
#[allow(clippy::needless_range_loop)]
pub(crate) fn norm_prefix_dp(max_bits: usize) -> NormDpTables {
    let d_max = STRUCT_DEPTH;
    let total_t = count_table_u128(max_bits);
    let get_t = |l: usize, d: usize| total_t.get(l).and_then(|r| r.get(d)).copied().unwrap_or(0);
    let (t_no, t_vt, s_lcl0) = dp_pass0_and_cl(max_bits, &total_t);

    let mut s_ano = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_ano_t2 = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_lno_o = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_lno = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];

    // 6 modes: 0=Na, 1=I, 2=K, 3=Ki, 4=Kcomb, 5=One.
    let mut sm_a = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 6];
    let mut sm_a_t2 = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 6];
    let mut sm_v = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 6];
    let mut sm_vr = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 6];
    let mut sm_isub = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 6];
    let mut sm_ea = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut sm_el = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut sm_ki = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut sm_lo = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 6];
    let mut sm_l = vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 6];

    let mut s_a: Grid2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l_ano: Grid2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l_lno_p: Grid2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l_lno: Grid2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l_i: Grid2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l_1: Grid2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_lother: Grid2 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_l: Grid2 = vec![vec![0u128; d_max + 1]; max_bits + 1];

    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);

        for d in 1..=d_lim {
            for t in 0..d {
                // Pass 1 at (n, d, t).
                let vt = u128::from(n - 2 < d && n - 2 != t);
                let mut an_t2 = 0u128;
                let mut app_v0 = 0u128;
                let mut lo = 0u128;
                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let hno_r = s_ano[r][d][t] + s_lno[r][d][t];
                        let is_v0 = u128::from(t >= 1 && j == 2);
                        app_v0 += is_v0 * hno_r;
                        let excl =
                            u128::from(t >= 1 && r == 2 && j >= 3 && j - 2 < d && j - 2 != t);
                        an_t2 += (s_ano[j][d][t] - is_v0) * hno_r - excl;
                        lo += s_lno_o[j][d][t] * s_ano[r][d][t];
                        if j >= 9 {
                            an_t2 += s_ano[j - 9][d][t] * t_no[r][d][t];
                            lo += s_lno[j - 9][d][t] * t_no[r][d][t];
                        }
                        if j >= 8 {
                            an_t2 += t_no[j - 8][d][t] * s_ano[r][d][t];
                            lo += t_no[j - 8][d][t] * s_lno[r][d][t];
                        }
                    }
                }
                if n >= 8 {
                    lo += s_lno[n - 6][d][t];
                    for j in 2..=n - 6 {
                        let r = n - 4 - j;
                        let vn = u128::from(j >= 3 && j - 2 <= d && j - 2 != t + 1);
                        let lcl_j = s_lcl0[j];
                        let arg_ano_r = u128::from(r >= 5 && r - 4 <= d && r - 4 != t + 1)
                            + if r >= 9 { s_ano[r - 9][d][t] } else { 0 };
                        an_t2 += vn * t_no[r][d][t]
                            + s_ano[j][d + 1][t + 1].saturating_sub(vn) * s_ano[r][d][t]
                            + s_ano_t2[j][d + 1][t + 1] * arg_ano_r;
                        lo += lcl_j.saturating_sub(u128::from(j == 4)) * t_no[r][d][t]
                            + s_lno[j][d + 1][t + 1].saturating_sub(lcl_j + u128::from(j == 5))
                                * (s_ano[r][d][t] + arg_ano_r);
                    }
                }
                if n >= 12 {
                    for j in 2..=n - 10 {
                        let r = n - 8 - j;
                        let vn = u128::from(j >= 3 && j - 2 <= d && j - 2 != t + 1);
                        let arg_ano_r = u128::from(r >= 5 && r - 4 <= d && r - 4 != t + 1)
                            + if r >= 9 { s_ano[r - 9][d][t] } else { 0 };
                        let arg_lno_r = (if r >= 4 { s_lcl0[r - 2] } else { 0 })
                            + if r >= 9 { s_lno[r - 9][d][t] } else { 0 };
                        an_t2 += vn * s_lno[r][d][t] + t_no[j][d + 1][t + 1] * arg_ano_r;
                        lo += t_no[j][d + 1][t + 1] * arg_lno_r;
                    }
                }
                let an_back = u128::from(t >= 1 && n >= 7 && n - 6 < d && n - 6 != t);
                let an = vt + app_v0 + an_t2 + an_back;
                let lka = if n >= 9 { s_ano[n - 9][d][t] } else { 0 };
                let lkl = if n >= 9 { s_lno[n - 9][d][t] } else { 0 };
                let lki = if n >= 8 { t_no[n - 8][d][t] } else { 0 };
                let ln =
                    s_ano[n - 2][d + 1][t + 1] + s_lno[n - 2][d + 1][t + 1] + lka + lkl + lki + lo;
                debug_assert!(an + ln <= t_no[n][d][t]);
                s_ano[n][d][t] = an;
                s_ano_t2[n][d][t] = an_t2;
                s_lno_o[n][d][t] = lo;
                s_lno[n][d][t] = ln;

                // Pass 2 modes (0=Na, 1=I, 2=K, 3=Ki, 4=Kcomb, 5=One).
                for m in 0..6 {
                    let mut am_t2 = 0u128;
                    let mut app_v0_hu = 0u128;
                    let mut lmo = if n >= 8 { sm_l[m][n - 6][d][t] } else { 0 };
                    let mut vm_t2_app = if n >= t + 15 {
                        let r = n - t - 13;
                        t_no[r][d + 1][t + 1] + t_vt[r][d + 1][t + 1]
                    } else {
                        0
                    };
                    if n >= 6 {
                        for j in 2..=n - 4 {
                            let r = n - 2 - j;
                            let hu_r = sm_a[m][r][d][t]
                                + sm_v[m][r][d][t]
                                + sm_l[m][r][d][t]
                                + u128::from(r == t + 2);
                            let h_all_r = s_ano[r][d][t] + s_lno[r][d][t] + hu_r;
                            let a_all_r = s_ano[r][d][t] + sm_a[m][r][d][t];
                            let is_v0 = u128::from(t >= 1 && j == 2);
                            app_v0_hu += is_v0 * hu_r;
                            am_t2 += (s_ano[j][d][t] - is_v0) * hu_r + sm_a[m][j][d][t] * h_all_r;
                            lmo +=
                                s_lno_o[j][d][t] * sm_a[m][r][d][t] + sm_lo[m][j][d][t] * a_all_r;
                        }
                    }
                    let kt = |l: usize| t_no[l][d][t] + t_vt[l][d][t];
                    let kt_up = |l: usize| t_no[l][d + 1][t + 1] + t_vt[l][d + 1][t + 1];
                    let arg_ano_all = |l: usize| {
                        u128::from(l >= 5 && l - 4 <= d && l - 4 != t + 1)
                            + if l >= 9 {
                                s_ano[l - 9][d][t] + sm_a[m][l - 9][d][t]
                            } else {
                                0
                            }
                    };
                    let kt_no_a = |l: usize| {
                        kt(l).saturating_sub(s_ano[l][d][t] + sm_a[m][l][d][t] + arg_ano_all(l))
                    };
                    if n >= t + 12 {
                        lmo += kt_no_a(n - t - 10);
                    }
                    if n >= t + 15 {
                        lmo += kt_no_a(n - t - 13);
                    }
                    if m == 2 && n >= t + 8 {
                        let j = n - t - 6;
                        lmo += (sm_a[2][j][1][0] + sm_vr[2][j][1][0] + sm_l[2][j][1][0])
                            .saturating_sub(sm_v[0][j][1][0] + sm_l[0][j][1][0]);
                    }
                    if m == 5 && n >= t + 8 {
                        let j = n - t - 6;
                        lmo += (sm_a[5][j][1][0] + sm_v[5][j][1][0] + sm_l[5][j][1][0])
                            .saturating_sub(
                                sm_v[0][j][1][0] + sm_l[0][j][1][0] + u128::from(j == 6),
                            );
                    }
                    if n >= 8 {
                        for j in 2..=n - 6 {
                            let r = n - 4 - j;
                            let vn = u128::from(j >= 3 && j - 2 <= d && j - 2 != t + 1);
                            let lcl_j = s_lcl0[j];
                            let a_all_r = s_ano[r][d][t] + sm_a[m][r][d][t];
                            let arg_ano_m_r = if r >= 9 { sm_a[m][r - 9][d][t] } else { 0 };
                            let arg_ano_all_r = arg_ano_all(r);
                            let hna1_j = (sm_v[0][j][1][0] + sm_l[0][j][1][0])
                                .saturating_sub(u128::from(j == 5));
                            am_t2 += vn * t_vt[r][d][t]
                                + s_ano[j][d + 1][t + 1].saturating_sub(vn) * sm_a[m][r][d][t]
                                + sm_a[m][j][d + 1][t + 1] * a_all_r
                                + s_ano_t2[j][d + 1][t + 1] * arg_ano_m_r
                                + sm_a_t2[m][j][d + 1][t + 1] * arg_ano_all_r;
                            lmo += lcl_j.saturating_sub(u128::from(j == 4)) * t_vt[r][d][t]
                                + s_lno[j][d + 1][t + 1].saturating_sub(lcl_j + u128::from(j == 5))
                                    * (sm_a[m][r][d][t] + arg_ano_m_r)
                                + sm_l[m][j][d + 1][t + 1] * (a_all_r + arg_ano_all_r)
                                + hna1_j
                                    * (sm_l[m][r][d][t].saturating_sub(arg_ano_m_r)
                                        + sm_v[m][r][d][t]
                                        + u128::from(r == t + 2));
                            if m == 1 {
                                let hi1_un_j = (sm_a[1][j][1][0]
                                    + sm_v[1][j][1][0]
                                    + sm_l[1][j][1][0])
                                    .saturating_sub(
                                        sm_v[0][j][1][0] + sm_l[0][j][1][0] + u128::from(j == 6),
                                    );
                                lmo += hi1_un_j * (sm_isub[1][r][d][t] + u128::from(r == t + 2));
                            }
                        }
                    }
                    if n >= 12 {
                        for j in 2..=n - 10 {
                            let r = n - 8 - j;
                            let kvt_u = t_vt[j][d + 1][t + 1];
                            let kt_u = t_no[j][d + 1][t + 1] + kvt_u;
                            let arg_ano_no_r = u128::from(r >= 5 && r - 4 <= d && r - 4 != t + 1)
                                + if r >= 9 { s_ano[r - 9][d][t] } else { 0 };
                            let arg_lno_no_r = (if r >= 4 { s_lcl0[r - 2] } else { 0 })
                                + if r >= 9 { s_lno[r - 9][d][t] } else { 0 };
                            let arg_ano_m_r = if r >= 9 { sm_a[m][r - 9][d][t] } else { 0 };
                            let arg_lno_lm_r = if r >= 9 { sm_l[m][r - 9][d][t] } else { 0 };
                            let arg_lno_vm_r = if r >= 9 {
                                let mr = r - 9;
                                sm_v[m][mr][d][t] + u128::from(mr == t + 2)
                            } else {
                                0
                            };
                            am_t2 += kvt_u * arg_ano_no_r + kt_u * arg_ano_m_r;
                            lmo += kvt_u * arg_lno_no_r + kt_u * arg_lno_lm_r;
                            vm_t2_app += kt_u * arg_lno_vm_r;

                            let r10 = n - 10 - j;
                            let kt_j = t_no[j][d][t] + t_vt[j][d][t];
                            am_t2 += t_vt[j][d][t] * s_ano[r10][d][t] + kt_j * sm_a[m][r10][d][t];
                            lmo += t_vt[j][d][t] * s_lno[r10][d][t] + kt_j * sm_l[m][r10][d][t];
                        }
                    }
                    if n >= 13 {
                        for j in 2..=n - 11 {
                            let r = n - 11 - j;
                            let kt_r = t_no[r][d][t] + t_vt[r][d][t];
                            am_t2 += s_ano[j][d][t] * t_vt[r][d][t] + sm_a[m][j][d][t] * kt_r;
                            lmo += s_lno[j][d][t] * t_vt[r][d][t] + sm_l[m][j][d][t] * kt_r;
                        }
                    }
                    let lm = sm_a[m][n - 2][d + 1][t + 1]
                        + sm_v[m][n - 2][d + 1][t + 1]
                        + sm_l[m][n - 2][d + 1][t + 1]
                        + u128::from(n - 2 == t + 3)
                        + (if n >= 10 { t_vt[n - 8][d][t] } else { 0 })
                        + (if n >= 11 {
                            let r = n - 9;
                            sm_a[m][r][d][t]
                                + sm_v[m][r][d][t]
                                + sm_l[m][r][d][t]
                                + u128::from(r == t + 2)
                        } else {
                            0
                        })
                        + lmo;

                    if m == 1 {
                        let mut ii = (if n >= t + 15 {
                            kt_up(n - t - 13) + kt_no_a(n - t - 13)
                        } else {
                            0
                        }) + (if n >= 2 * t + 14 {
                            kt_no_a(n - 2 * t - 12)
                        } else {
                            0
                        }) + if n >= t + 9 { kt(n - t - 7) } else { 0 };
                        let (mut ea, mut el, mut ki, mut vo) = (0u128, 0u128, 0u128, 0u128);
                        if n >= t + 11 {
                            for j in 2..=n - t - 9 {
                                vo += s_lcl0[j] * kt_no_a(n - t - 9 - j);
                            }
                        }
                        if n >= 8 {
                            let r = n - 6;
                            ii += sm_isub[1][r][d][t] + u128::from(r == t + 2);
                            vo += sm_v[1][r][d][t] - sm_isub[1][r][d][t];
                        }
                        if n >= 12 {
                            let r = n - 10;
                            ii += sm_isub[1][r][d][t] + u128::from(r == t + 2);
                            for j in 2..=n - 10 {
                                let rk = n - 8 - j;
                                let kt_u = t_no[j][d + 1][t + 1] + t_vt[j][d + 1][t + 1];
                                if rk >= 9 {
                                    let mr = rk - 9;
                                    ii += kt_u * (sm_isub[1][mr][d][t] + u128::from(mr == t + 2));
                                    vo += kt_u * (sm_v[1][mr][d][t] - sm_isub[1][mr][d][t]);
                                }
                                let r10 = n - 10 - j;
                                let kt_j = t_no[j][d][t] + t_vt[j][d][t];
                                ii += kt_j * (sm_isub[1][r10][d][t] + u128::from(r10 == t + 2));
                                vo += kt_j * (sm_v[1][r10][d][t] - sm_isub[1][r10][d][t]);
                            }
                        }
                        if n >= 13 {
                            for j in 2..=n - 11 {
                                let kt_r = t_no[n - 11 - j][d][t] + t_vt[n - 11 - j][d][t];
                                ii += (sm_isub[1][j][d][t] + u128::from(j == t + 2)) * kt_r;
                                vo += (sm_v[1][j][d][t] - sm_isub[1][j][d][t]) * kt_r;
                            }
                        }
                        if n >= 6 {
                            for j in 2..=n - 4 {
                                let r = n - 2 - j;
                                let kt_r = t_no[r][d][t] + t_vt[r][d][t];
                                let ip_j = sm_isub[1][j][d][t] + u128::from(j == t + 2);
                                let ea_j = sm_ea[j][d][t];
                                let el_j = sm_el[j][d][t];
                                let ki_j = sm_ki[j][d][t];
                                let vo_j =
                                    sm_v[1][j][d][t] - sm_isub[1][j][d][t] - ea_j - el_j - ki_j;
                                let ip_r = sm_isub[1][r][d][t] + u128::from(r == t + 2);
                                let i_no_r = u128::from(r == 4)
                                    + if r >= 10 { t_no[r - 8][d][t] } else { 0 };
                                let ki_r = u128::from(r == 6);
                                let lcl_no_i_r = if r >= 4 {
                                    s_lcl0[r - 2].saturating_sub(u128::from(r == 6))
                                } else {
                                    0
                                };
                                let arg_ano_no_r =
                                    u128::from(r >= 5 && r - 4 <= d && r - 4 != t + 1)
                                        + if r >= 9 { s_ano[r - 9][d][t] } else { 0 };
                                let arg_ano_m_r = if r >= 9 { sm_a[1][r - 9][d][t] } else { 0 };
                                let k_lno_r = if r >= 9 { s_lno[r - 9][d][t] } else { 0 };
                                let k_lm_vm_r = if r >= 9 {
                                    let mr = r - 9;
                                    sm_l[1][mr][d][t] + sm_v[1][mr][d][t] + u128::from(mr == t + 2)
                                } else {
                                    0
                                };
                                let ln_rest_r = s_lno[r][d][t].saturating_sub(
                                    i_no_r + ki_r + lcl_no_i_r + arg_ano_no_r + k_lno_r,
                                );
                                let lm_rest_r =
                                    sm_l[1][r][d][t].saturating_sub(arg_ano_m_r + k_lm_vm_r);
                                let a_all_r = s_ano[r][d][t] + sm_a[1][r][d][t];
                                am_t2 += ip_j * a_all_r + ea_j * kt_r;
                                ii += ip_j * (ip_r + i_no_r) + ki_j * kt_r;
                                ea += ip_j * (arg_ano_no_r + arg_ano_m_r);
                                ki += ip_j * ki_r;
                                el += ip_j * (lcl_no_i_r + k_lno_r + k_lm_vm_r);
                                vo += ip_j
                                    * ((sm_v[1][r][d][t] - sm_isub[1][r][d][t])
                                        + ln_rest_r
                                        + lm_rest_r)
                                    + el_j * kt_r
                                    + vo_j * a_all_r;
                            }
                        }
                        if n >= 8 {
                            for j in 2..=n - 6 {
                                let r = n - 4 - j;
                                let a_all_r = s_ano[r][d][t] + sm_a[1][r][d][t];
                                let ii_j = sm_isub[1][j][d + 1][t + 1];
                                ii += ii_j * a_all_r;
                                vo += (sm_v[1][j][d + 1][t + 1] - ii_j) * a_all_r
                                    + sm_v[1][j][d + 1][t + 1] * arg_ano_all(r);
                            }
                        }
                        sm_a_t2[1][n][d][t] = am_t2;
                        sm_a[1][n][d][t] = app_v0_hu + am_t2;
                        sm_isub[1][n][d][t] = ii;
                        sm_ea[n][d][t] = ea;
                        sm_el[n][d][t] = el;
                        sm_ki[n][d][t] = ki;
                        sm_v[1][n][d][t] = ii + ea + el + ki + vo;
                        sm_lo[1][n][d][t] = lmo;
                        sm_l[1][n][d][t] = lm;
                        continue;
                    }

                    if m == 3 {
                        let v0_v = if n >= t + 6 { kt(n - t - 4) } else { 0 };
                        let mut ii_r = if n >= t + 12 { kt_up(n - t - 10) } else { 0 };
                        let mut vo = (if n >= t + 15 { kt_up(n - t - 13) } else { 0 })
                            + if n >= t + 9 { kt(n - t - 7) } else { 0 };
                        if n >= 8 {
                            let r = n - 6;
                            ii_r += sm_isub[3][r][d][t];
                            vo += (sm_v[3][r][d][t] - sm_isub[3][r][d][t]) + u128::from(r == t + 2);
                        }
                        if n >= 12 {
                            ii_r += sm_isub[3][n - 10][d][t];
                            for j in 2..=n - 10 {
                                let rk = n - 8 - j;
                                let kt_u = t_no[j][d + 1][t + 1] + t_vt[j][d + 1][t + 1];
                                if rk >= 9 {
                                    let mr = rk - 9;
                                    let ii_mr = sm_isub[3][mr][d][t];
                                    ii_r += kt_u * ii_mr;
                                    vo += kt_u
                                        * ((sm_v[3][mr][d][t] - ii_mr) + u128::from(mr == t + 2));
                                }
                                let r10 = n - 10 - j;
                                let kt_j = t_no[j][d][t] + t_vt[j][d][t];
                                let ii_rr = sm_isub[3][r10][d][t];
                                ii_r += kt_j * ii_rr;
                                vo += kt_j
                                    * ((sm_v[3][r10][d][t] - ii_rr) + u128::from(r10 == t + 2));
                            }
                        }
                        if n >= 13 {
                            for j in 2..=n - 11 {
                                let kt_r = t_no[n - 11 - j][d][t] + t_vt[n - 11 - j][d][t];
                                let ii_j = sm_isub[3][j][d][t];
                                ii_r += ii_j * kt_r;
                                vo += ((sm_v[3][j][d][t] - ii_j) + u128::from(j == t + 2)) * kt_r;
                            }
                        }
                        if n >= 6 {
                            for j in 2..=n - 4 {
                                let r = n - 2 - j;
                                let ii_j = sm_isub[3][j][d][t];
                                let vo_j = sm_v[3][j][d][t] - ii_j;
                                let ii_rr = sm_isub[3][r][d][t];
                                let i_no_r = u128::from(r == 4)
                                    + if r >= 10 { t_no[r - 8][d][t] } else { 0 };
                                let a_all_r = s_ano[r][d][t] + sm_a[3][r][d][t];
                                am_t2 += ii_j * a_all_r;
                                ii_r += ii_j * (ii_rr + i_no_r);
                                vo += ii_j
                                    * ((sm_v[3][r][d][t] - ii_rr)
                                        + u128::from(r == t + 2)
                                        + s_lno[r][d][t].saturating_sub(i_no_r)
                                        + sm_l[3][r][d][t])
                                    + vo_j * a_all_r;
                            }
                        }
                        if n >= 8 {
                            for j in 2..=n - 6 {
                                let r = n - 4 - j;
                                let a_all_r = s_ano[r][d][t] + sm_a[3][r][d][t];
                                let ii_j = sm_isub[3][j][d + 1][t + 1];
                                ii_r += ii_j * a_all_r;
                                vo += (sm_v[3][j][d + 1][t + 1] - ii_j) * a_all_r
                                    + sm_v[3][j][d + 1][t + 1] * arg_ano_all(r);
                            }
                        }
                        sm_a_t2[3][n][d][t] = am_t2;
                        sm_a[3][n][d][t] = app_v0_hu + am_t2;
                        sm_isub[3][n][d][t] = v0_v + ii_r;
                        sm_vr[3][n][d][t] = ii_r + vo;
                        sm_v[3][n][d][t] = v0_v + ii_r + vo;
                        sm_lo[3][n][d][t] = lmo;
                        sm_l[3][n][d][t] = lm;
                        continue;
                    }

                    // Modes 0 (Na), 2 (K), 4 (Kcomb), 5 (One).
                    let mut vr = vm_t2_app
                        + (if m == 2 && n >= t + 12 {
                            kt_up(n - t - 10)
                        } else {
                            0
                        })
                        + u128::from((m == 2 || m == 4 || m == 5) && n == t + 12)
                        + (if (m == 0 || m == 2 || m == 5) && n >= t + 15 {
                            kt_no_a(n - t - 13)
                        } else {
                            0
                        })
                        + (if (m == 2 || m == 5) && n >= 2 * t + 14 {
                            kt_no_a(n - 2 * t - 12)
                        } else {
                            0
                        })
                        + (if n >= 8 {
                            sm_v[m][n - 6][d][t] + u128::from(n - 6 == t + 2)
                        } else {
                            0
                        })
                        + if n >= t + 9 { kt(n - t - 7) } else { 0 };
                    if (m == 2 || m == 5) && n >= t + 11 {
                        for j in 2..=n - t - 9 {
                            vr += s_lcl0[j] * kt_no_a(n - t - 9 - j);
                        }
                    }
                    let mut v0_v = 0u128;
                    let mut ka_v = 0u128;
                    if n >= t + 6 {
                        let r = n - t - 4;
                        let a_all_r = s_ano[r][d][t] + sm_a[m][r][d][t];
                        let rest_r = sm_v[m][r][d][t]
                            + u128::from(r == t + 2)
                            + s_lno[r][d][t]
                            + sm_l[m][r][d][t];
                        ka_v = a_all_r;
                        v0_v = match m {
                            0 => a_all_r,
                            2 => t_no[r][d][t] + t_vt[r][d][t],
                            _ => a_all_r + rest_r,
                        };
                    }
                    if n >= 6 {
                        for j in 2..=n - 4 {
                            let r = n - 2 - j;
                            let a_all_r = s_ano[r][d][t] + sm_a[m][r][d][t];
                            if m == 4 {
                                let kt_r = t_no[r][d][t] + t_vt[r][d][t];
                                let ka_j = sm_isub[4][j][d][t];
                                let kr_j = if j >= t + 6 {
                                    let mr = j - t - 4;
                                    s_lno[mr][d][t]
                                        + sm_v[4][mr][d][t]
                                        + sm_l[4][mr][d][t]
                                        + u128::from(mr == t + 2)
                                } else {
                                    0
                                };
                                am_t2 += ka_j * kt_r;
                                vr += kr_j * kt_r + (sm_v[4][j][d][t] - ka_j - kr_j) * a_all_r;
                            } else {
                                vr += sm_v[m][j][d][t] * a_all_r;
                            }
                        }
                    }
                    if n >= 8 {
                        for j in 2..=n - 6 {
                            let r = n - 4 - j;
                            vr += sm_v[m][j][d + 1][t + 1]
                                * (s_ano[r][d][t] + sm_a[m][r][d][t] + arg_ano_all(r));
                        }
                    }
                    if n >= 13 {
                        for j in 2..=n - 11 {
                            let kt_r = t_no[n - 11 - j][d][t] + t_vt[n - 11 - j][d][t];
                            vr += (sm_v[m][j][d][t] + u128::from(j == t + 2)) * kt_r;
                        }
                    }
                    if n >= 12 {
                        for j in 2..=n - 10 {
                            let r = n - 10 - j;
                            let kt_j = t_no[j][d][t] + t_vt[j][d][t];
                            vr += kt_j * (sm_v[m][r][d][t] + u128::from(r == t + 2));
                        }
                    }
                    sm_a_t2[m][n][d][t] = am_t2;
                    sm_a[m][n][d][t] = app_v0_hu + am_t2;
                    if m == 4 {
                        sm_isub[4][n][d][t] = ka_v;
                    }
                    sm_vr[m][n][d][t] = vr;
                    sm_v[m][n][d][t] = v0_v + vr;
                    sm_lo[m][n][d][t] = lmo;
                    sm_l[m][n][d][t] = lm;
                }
            }
        }

        // Pass 3 at length n.
        for d in 0..=d_lim {
            let arg_ano =
                |l: usize| (if l >= 4 { s_ano[l - 2][d + 1][0] } else { 0 }) + s_l_ano[l][d];
            let arg_lno =
                |l: usize| (if l >= 4 { s_lno[l - 2][d + 1][0] } else { 0 }) + s_l_lno[l][d];
            let arg_i = |l: usize| u128::from(l == 4) + s_l_i[l][d];
            let arg_1 = |l: usize| {
                (if l >= 4 {
                    let b = l - 2;
                    sm_a[0][b][d + 1][0] + sm_v[0][b][d + 1][0] + sm_l[0][b][d + 1][0]
                } else {
                    0
                }) + s_l_1[l][d]
            };
            let l_rest_fn = |l: usize| {
                let lam_un = if l >= 4 {
                    let b = l - 2;
                    let hsf = s_ano[b][d + 1][0]
                        + s_lno[b][d + 1][0]
                        + sm_a[0][b][d + 1][0]
                        + sm_v[0][b][d + 1][0]
                        + sm_l[0][b][d + 1][0]
                        + u128::from(b == 2);
                    (s_a[b][d + 1] + s_l[b][d + 1]).saturating_sub(hsf)
                } else {
                    0
                };
                lam_un + s_lother[l][d]
            };

            let mut l_ano_v = (if n >= 8 { arg_ano(n - 6) } else { 0 })
                + (if n >= 9 { s_a[n - 9][d] } else { 0 })
                + if n >= 15 { arg_ano(n - 13) } else { 0 };
            let l_k_ano = if n >= 9 { arg_ano(n - 9) } else { 0 };
            let l_k_lno = if n >= 9 { arg_lno(n - 9) } else { 0 };
            let l_k_i = if n >= 9 { arg_i(n - 9) } else { 0 };
            let l_k_1 = if n >= 9 { arg_1(n - 9) } else { 0 };
            let mut l_lno_p = (if n >= 8 { arg_lno(n - 6) } else { 0 })
                + (if n >= 9 { l_rest_fn(n - 9) } else { 0 })
                + if n >= 15 { arg_lno(n - 13) } else { 0 };
            let mut l_i_v = (if n >= 8 { arg_i(n - 6) } else { 0 })
                + (if n >= 8 { get_t(n - 8, d) } else { 0 })
                + (if n >= 14 { arg_i(n - 10) } else { 0 })
                + (if n >= 15 { arg_i(n - 13) } else { 0 })
                + if n >= 16 { get_t(n - 14, d + 1) } else { 0 };
            let mut l_1_v = (if n >= 8 { arg_1(n - 6) } else { 0 })
                + if n >= 15 {
                    2 * s_a[n - 13][d] + arg_1(n - 13)
                } else {
                    0
                };

            let mut a_val = u128::from(n - 2 < d);
            let mut l_other = if n >= 15 {
                l_rest_fn(n - 13) + s_l[n - 13][d]
            } else {
                0
            };

            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let h_r = s_a[r][d] + s_l[r][d];
                    let tr = get_t(r, d);
                    let li_j = s_l_i[j][d];
                    l_ano_v += li_j * arg_ano(r);
                    l_lno_p += li_j * arg_lno(r);
                    l_i_v += li_j * arg_i(r);
                    l_1_v += li_j * arg_1(r);
                    if j >= 9 {
                        l_ano_v += arg_ano(j - 9) * tr;
                        l_lno_p += arg_lno(j - 9) * tr;
                        l_i_v += arg_i(j - 9) * tr;
                        l_1_v += arg_1(j - 9) * tr;
                    }
                    a_val += s_a[j][d] * h_r + s_l_ano[j][d] * tr + li_j * s_a[r][d];
                    l_other += s_l_lno_p[j][d] * tr
                        + li_j * l_rest_fn(r)
                        + s_l_1[j][d] * h_r
                        + s_lother[j][d] * s_a[r][d];
                }
            }
            if n >= 8 {
                a_val += s_a[n - 6][d];
                l_other += l_rest_fn(n - 6);
                for j in 2..=n - 6 {
                    let r = n - 4 - j;
                    let h_r = s_a[r][d] + s_l[r][d];
                    let tr = get_t(r, d);
                    let ano_j = s_ano[j][d + 1][0];
                    let lno_j = s_lno[j][d + 1][0];
                    let ana_j = sm_a[0][j][d + 1][0];
                    let vna_j = sm_v[0][j][d + 1][0];
                    let vna_r_j = sm_vr[0][j][d + 1][0];
                    let lna_j = sm_l[0][j][d + 1][0];
                    let hna_no_v0_j = ana_j + vna_j + lna_j;
                    let asf_j = ano_j + ana_j + vna_j + u128::from(j == 2);
                    let vna_v0_j = if j >= 6 {
                        s_ano[j - 4][d + 1][0] + sm_a[0][j - 4][d + 1][0]
                    } else {
                        0
                    };
                    let a_un_j = s_a[j][d + 1].saturating_sub(asf_j);
                    let l_un_j = s_l[j][d + 1].saturating_sub(lno_j + lna_j);
                    let app_v0_un = if j >= 6 {
                        let m = j - 4;
                        (s_a[m][d + 1] + s_l[m][d + 1])
                            .saturating_sub(s_ano[m][d + 1][0] + sm_a[0][m][d + 1][0])
                    } else {
                        0
                    };
                    let h_i_un =
                        (sm_a[1][j][d + 1][0] + sm_v[1][j][d + 1][0] + sm_l[1][j][d + 1][0])
                            .saturating_sub(hna_no_v0_j)
                            .saturating_sub(u128::from(j == 6));
                    let h_k_un =
                        (sm_a[2][j][d + 1][0] + sm_vr[2][j][d + 1][0] + sm_l[2][j][d + 1][0])
                            .saturating_sub(ana_j + vna_r_j + lna_j);
                    let h_1_un =
                        (sm_a[5][j][d + 1][0] + sm_v[5][j][d + 1][0] + sm_l[5][j][d + 1][0])
                            .saturating_sub(hna_no_v0_j);

                    let v_lam2_j = u128::from(d >= 1 && j >= 6 && j <= d + 5);
                    let lno_lcl_j = if j >= 6 { s_lcl0[j - 2] } else { 0 };
                    let lno_ka_j = if j >= 11 { s_ano[j - 9][d + 1][0] } else { 0 };
                    let lno_kl_j = if j >= 11 { s_lno[j - 9][d + 1][0] } else { 0 };
                    let lno_ki_j = if j >= 10 { t_no[j - 8][d + 1][0] } else { 0 };
                    let lno_1c_j = u128::from(j == 7) + 2 * u128::from(j == 11);
                    let lno_ic_j = u128::from(j == 10);
                    let lno_rest_j = lno_j
                        - (u128::from(j == 4)
                            + v_lam2_j
                            + lno_lcl_j
                            + lno_ka_j
                            + lno_kl_j
                            + lno_ki_j
                            + lno_1c_j
                            + lno_ic_j);

                    let lna_ki_j = if j >= 10 { t_vt[j - 8][d + 1][0] } else { 0 };
                    let lna_ka_j = if j >= 11 { sm_a[0][j - 9][d + 1][0] } else { 0 };
                    let lna_kl_j = if j >= 11 {
                        let m = j - 9;
                        sm_v[0][m][d + 1][0] + sm_l[0][m][d + 1][0] + u128::from(m == 2)
                    } else {
                        0
                    };
                    let lna_rest_j = lna_j
                        - (u128::from(j == 5)
                            + lna_ki_j
                            + lna_ka_j
                            + lna_kl_j
                            + 2 * u128::from(j == 9));

                    l_ano_v += (v_lam2_j + lno_ka_j) * tr + lna_ka_j * h_r;
                    l_lno_p += (lno_lcl_j + lno_kl_j) * tr + lna_kl_j * h_r;
                    l_i_v += (lno_ki_j + lna_ki_j + lno_ic_j) * tr;
                    l_1_v += lno_1c_j * tr;

                    let l_cl_ex = s_l[j][0].saturating_sub(s_lno[j][1][0]);
                    let l_cl_app = if d == 0 {
                        l_cl_ex * tr
                    } else {
                        l_cl_ex * (arg_lno(r) + arg_i(r) + arg_1(r) + l_rest_fn(r))
                    };
                    a_val += ano_j * tr
                        + ana_j * h_r
                        + vna_j * s_a[r][d]
                        + a_un_j * s_a[r][d]
                        + a_un_j.saturating_sub(app_v0_un) * arg_ano(r);
                    l_other += lno_rest_j * tr
                        + lna_rest_j * h_r
                        + l_cl_app
                        + vna_r_j * s_l[r][d]
                        + vna_v0_j * (arg_i(r) + arg_1(r) + l_rest_fn(r))
                        + l_un_j * (s_a[r][d] + arg_ano(r))
                        + h_i_un * arg_i(r)
                        + h_k_un * arg_lno(r)
                        + h_1_un * arg_1(r);
                }
            }
            if n >= 12 {
                let b = n - 10;
                let hk_r = sm_a[2][b][d + 1][0] + sm_vr[2][b][d + 1][0] + sm_l[2][b][d + 1][0];
                l_other += (sm_a[3][b][d + 1][0] + sm_vr[3][b][d + 1][0] + sm_l[3][b][d + 1][0])
                    .saturating_sub(hk_r);
                for j in 2..=n - 10 {
                    let r = n - 8 - j;
                    let mc = get_t(j, d + 1);
                    let lno_rr = (if r >= 4 {
                        s_lno[r - 2][d + 1][0].saturating_sub(u128::from(r == 6))
                    } else {
                        0
                    }) + s_l_lno_p[r][d];
                    a_val += mc * arg_ano(r);
                    l_other += mc * lno_rr;
                    if r >= 9 {
                        l_ano_v += mc * arg_ano(r - 9);
                        l_lno_p += mc * arg_lno(r - 9);
                        l_i_v += mc * arg_i(r - 9);
                        l_1_v += mc * arg_1(r - 9);
                    }
                }
            }
            if n >= 13 {
                let b = n - 11;
                let h1 = sm_a[5][b][d + 1][0] + sm_v[5][b][d + 1][0] + sm_l[5][b][d + 1][0];
                l_other += (sm_a[4][b][d + 1][0] + sm_v[4][b][d + 1][0] + sm_l[4][b][d + 1][0])
                    .saturating_sub(h1);
            }
            if n >= 14 {
                for x in 4..=n - 12 {
                    let b = n - 10 - x;
                    let ai0 = u128::from(x == 4) + s_l_i[x][0];
                    let al0 = s_lno[x - 2][1][0] + s_l_lno[x][0];
                    let a10 = sm_a[0][x - 2][1][0]
                        + sm_v[0][x - 2][1][0]
                        + sm_l[0][x - 2][1][0]
                        + s_l_1[x][0];
                    let hna = sm_a[0][b][d + 1][0] + sm_v[0][b][d + 1][0] + sm_l[0][b][d + 1][0];
                    let hi = (sm_a[1][b][d + 1][0] + sm_v[1][b][d + 1][0] + sm_l[1][b][d + 1][0])
                        .saturating_sub(hna);
                    let hk = (sm_a[2][b][d + 1][0] + sm_v[2][b][d + 1][0] + sm_l[2][b][d + 1][0])
                        .saturating_sub(hna);
                    let h1 = (sm_a[5][b][d + 1][0] + sm_v[5][b][d + 1][0] + sm_l[5][b][d + 1][0])
                        .saturating_sub(hna);
                    l_other += ai0 * hi + al0 * hk + a10 * h1;
                }
            }

            let l_lno_v = l_k_ano + l_k_lno + l_k_i + l_k_1 + l_lno_p;
            let l_val =
                s_a[n - 2][d + 1] + s_l[n - 2][d + 1] + l_ano_v + l_lno_v + l_i_v + l_1_v + l_other;
            debug_assert!(a_val + l_val <= get_t(n, d));
            s_a[n][d] = a_val;
            s_l_ano[n][d] = l_ano_v;
            s_l_lno_p[n][d] = l_lno_p;
            s_l_lno[n][d] = l_lno_v;
            s_l_i[n][d] = l_i_v;
            s_l_1[n][d] = l_1_v;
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
            debug_assert!(
                s_ano[n][d][0] + s_a_u0[n][d] <= s_a[n][d],
                "n={n} d={d}: ano={} au0={} a={}",
                s_ano[n][d][0],
                s_a_u0[n][d],
                s_a[n][d]
            );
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
