//! Pass 2 exact integer DP modes (`0..6`) matching `omega_norm_modes::solve_mode_q128`.

use super::Grid3;

pub(super) type Grid4 = Vec<Vec<Vec<Vec<u128>>>>;

pub(super) struct ModeDpTables {
    pub a: Grid4,
    pub a_t2: Grid4,
    pub v: Grid4,
    pub vr: Grid4,
    pub isub: Grid4,
    pub ea: Grid3,
    pub el: Grid3,
    pub ki: Grid3,
    pub lo: Grid4,
    pub l: Grid4,
}

impl ModeDpTables {
    pub(super) fn new(max_bits: usize, d_max: usize) -> Self {
        let g4 = || vec![vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1]; 6];
        let g3 = || vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
        Self {
            a: g4(),
            a_t2: g4(),
            v: g4(),
            vr: g4(),
            isub: g4(),
            ea: g3(),
            el: g3(),
            ki: g3(),
            lo: g4(),
            l: g4(),
        }
    }
}

pub(super) struct Pass1DpRef<'a> {
    pub t_no: &'a Grid3,
    pub t_vt: &'a Grid3,
    pub s_lcl0: &'a [u128],
    pub s_ano: &'a Grid3,
    pub s_ano_t2: &'a Grid3,
    pub s_lno_o: &'a Grid3,
    pub s_lno: &'a Grid3,
}

/// Compute all 6 Pass-2 modes (`0=Na, 1=I, 2=K, 3=Ki, 4=Kcomb, 5=One`) at `(n, d, t)`.
#[allow(clippy::needless_range_loop)]
pub(super) fn dp_pass2_step(
    n: usize,
    d: usize,
    t: usize,
    p1: &Pass1DpRef<'_>,
    sm: &mut ModeDpTables,
) {
    let t_no = p1.t_no;
    let t_vt = p1.t_vt;
    let s_lcl0 = p1.s_lcl0;
    let s_ano = p1.s_ano;
    let s_ano_t2 = p1.s_ano_t2;
    let s_lno_o = p1.s_lno_o;
    let s_lno = p1.s_lno;

    for m in 0..6 {
        let mut am_t2 = 0u128;
        let mut app_v0_hu = 0u128;
        let mut lmo = if n >= 8 { sm.l[m][n - 6][d][t] } else { 0 };
        let mut vm_t2_app = if n >= t + 15 {
            let r = n - t - 13;
            t_no[r][d + 1][t + 1] + t_vt[r][d + 1][t + 1]
        } else {
            0
        };
        if n >= 6 {
            for j in 2..=n - 4 {
                let r = n - 2 - j;
                let hu_r =
                    sm.a[m][r][d][t] + sm.v[m][r][d][t] + sm.l[m][r][d][t] + u128::from(r == t + 2);
                let h_all_r = s_ano[r][d][t] + s_lno[r][d][t] + hu_r;
                let a_all_r = s_ano[r][d][t] + sm.a[m][r][d][t];
                let is_v0 = u128::from(t >= 1 && j == 2);
                app_v0_hu += is_v0 * hu_r;
                am_t2 += (s_ano[j][d][t] - is_v0) * hu_r + sm.a[m][j][d][t] * h_all_r;
                let arg_ano_m_r = if r >= 9 { sm.a[m][r - 9][d][t] } else { 0 };
                let arg_ano_all_r = u128::from(r >= 5 && r - 4 <= d && r - 4 != t + 1)
                    + if r >= 9 {
                        s_ano[r - 9][d][t] + sm.a[m][r - 9][d][t]
                    } else {
                        0
                    };
                lmo += s_lno_o[j][d][t] * (sm.a[m][r][d][t] + arg_ano_m_r)
                    + sm.lo[m][j][d][t] * (a_all_r + arg_ano_all_r);
            }
        }
        let kt = |l: usize| t_no[l][d][t] + t_vt[l][d][t];
        let kt_up = |l: usize| t_no[l][d + 1][t + 1] + t_vt[l][d + 1][t + 1];
        let arg_ano_all = |l: usize| {
            u128::from(l >= 5 && l - 4 <= d && l - 4 != t + 1)
                + if l >= 9 {
                    s_ano[l - 9][d][t] + sm.a[m][l - 9][d][t]
                } else {
                    0
                }
        };
        let kt_no_a =
            |l: usize| kt(l).saturating_sub(s_ano[l][d][t] + sm.a[m][l][d][t] + arg_ano_all(l));
        if n >= t + 12 {
            lmo += kt_no_a(n - t - 10);
        }
        if n >= t + 15 {
            lmo += kt_no_a(n - t - 13);
        }
        if m == 2 && n >= t + 8 {
            let j = n - t - 6;
            lmo += (sm.a[2][j][1][0] + sm.vr[2][j][1][0] + sm.l[2][j][1][0])
                .saturating_sub(sm.v[0][j][1][0] + sm.l[0][j][1][0]);
        }
        if m == 5 && n >= t + 8 {
            let j = n - t - 6;
            lmo += (sm.a[5][j][1][0] + sm.v[5][j][1][0] + sm.l[5][j][1][0])
                .saturating_sub(sm.v[0][j][1][0] + sm.l[0][j][1][0] + u128::from(j == 6));
        }
        if n >= 8 {
            for j in 2..=n - 6 {
                let r = n - 4 - j;
                let vn = u128::from(j >= 3 && j - 2 <= d && j - 2 != t + 1);
                let lcl_j = s_lcl0[j];
                let a_all_r = s_ano[r][d][t] + sm.a[m][r][d][t];
                let arg_ano_m_r = if r >= 9 { sm.a[m][r - 9][d][t] } else { 0 };
                let arg_ano_all_r = arg_ano_all(r);
                let hna1_j =
                    (sm.v[0][j][1][0] + sm.l[0][j][1][0]).saturating_sub(u128::from(j == 5));
                am_t2 += vn * t_vt[r][d][t]
                    + s_ano[j][d + 1][t + 1].saturating_sub(vn) * sm.a[m][r][d][t]
                    + sm.a[m][j][d + 1][t + 1] * a_all_r
                    + s_ano_t2[j][d + 1][t + 1] * arg_ano_m_r
                    + sm.a_t2[m][j][d + 1][t + 1] * arg_ano_all_r;
                lmo += lcl_j.saturating_sub(u128::from(j == 4)) * t_vt[r][d][t]
                    + s_lno[j][d + 1][t + 1].saturating_sub(lcl_j + u128::from(j == 5))
                        * (sm.a[m][r][d][t] + arg_ano_m_r)
                    + sm.l[m][j][d + 1][t + 1] * (a_all_r + arg_ano_all_r)
                    + hna1_j
                        * (sm.l[m][r][d][t].saturating_sub(arg_ano_m_r)
                            + sm.v[m][r][d][t]
                            + u128::from(r == t + 2));
                if m == 1 {
                    let hi1_un_j = (sm.a[1][j][1][0] + sm.v[1][j][1][0] + sm.l[1][j][1][0])
                        .saturating_sub(sm.v[0][j][1][0] + sm.l[0][j][1][0] + u128::from(j == 6));
                    lmo += hi1_un_j * (sm.isub[1][r][d][t] + u128::from(r == t + 2));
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
                let arg_ano_m_r = if r >= 9 { sm.a[m][r - 9][d][t] } else { 0 };
                let arg_lno_lm_r = if r >= 9 { sm.l[m][r - 9][d][t] } else { 0 };
                let arg_lno_vm_r = if r >= 9 {
                    let mr = r - 9;
                    sm.v[m][mr][d][t] + u128::from(mr == t + 2)
                } else {
                    0
                };
                am_t2 += kvt_u * arg_ano_no_r + kt_u * arg_ano_m_r;
                lmo += kvt_u * arg_lno_no_r + kt_u * arg_lno_lm_r;
                vm_t2_app += kt_u * arg_lno_vm_r;

                let r10 = n - 10 - j;
                let kt_j = t_no[j][d][t] + t_vt[j][d][t];
                am_t2 += t_vt[j][d][t] * s_ano[r10][d][t] + kt_j * sm.a[m][r10][d][t];
                lmo += t_vt[j][d][t] * s_lno[r10][d][t] + kt_j * sm.l[m][r10][d][t];
            }
        }
        if n >= 13 {
            for j in 2..=n - 11 {
                let r = n - 11 - j;
                let kt_r = t_no[r][d][t] + t_vt[r][d][t];
                am_t2 += s_ano[j][d][t] * t_vt[r][d][t] + sm.a[m][j][d][t] * kt_r;
                lmo += s_lno[j][d][t] * t_vt[r][d][t] + sm.l[m][j][d][t] * kt_r;
            }
        }
        let lm = sm.a[m][n - 2][d + 1][t + 1]
            + sm.v[m][n - 2][d + 1][t + 1]
            + sm.l[m][n - 2][d + 1][t + 1]
            + u128::from(n - 2 == t + 3)
            + (if n >= 10 { t_vt[n - 8][d][t] } else { 0 })
            + (if n >= 11 {
                let r = n - 9;
                sm.a[m][r][d][t] + sm.v[m][r][d][t] + sm.l[m][r][d][t] + u128::from(r == t + 2)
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
                ii += sm.isub[1][r][d][t] + u128::from(r == t + 2);
                vo += sm.v[1][r][d][t] - sm.isub[1][r][d][t];
            }
            if n >= 12 {
                let r = n - 10;
                ii += sm.isub[1][r][d][t] + u128::from(r == t + 2);
                for j in 2..=n - 10 {
                    let rk = n - 8 - j;
                    let kt_u = t_no[j][d + 1][t + 1] + t_vt[j][d + 1][t + 1];
                    if rk >= 9 {
                        let mr = rk - 9;
                        ii += kt_u * (sm.isub[1][mr][d][t] + u128::from(mr == t + 2));
                        vo += kt_u * (sm.v[1][mr][d][t] - sm.isub[1][mr][d][t]);
                    }
                    let r10 = n - 10 - j;
                    let kt_j = t_no[j][d][t] + t_vt[j][d][t];
                    ii += kt_j * (sm.isub[1][r10][d][t] + u128::from(r10 == t + 2));
                    vo += kt_j * (sm.v[1][r10][d][t] - sm.isub[1][r10][d][t]);
                }
            }
            if n >= 13 {
                for j in 2..=n - 11 {
                    let kt_r = t_no[n - 11 - j][d][t] + t_vt[n - 11 - j][d][t];
                    ii += (sm.isub[1][j][d][t] + u128::from(j == t + 2)) * kt_r;
                    vo += (sm.v[1][j][d][t] - sm.isub[1][j][d][t]) * kt_r;
                }
            }
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let kt_r = t_no[r][d][t] + t_vt[r][d][t];
                    let ip_j = sm.isub[1][j][d][t] + u128::from(j == t + 2);
                    let ea_j = sm.ea[j][d][t];
                    let el_j = sm.el[j][d][t];
                    let ki_j = sm.ki[j][d][t];
                    let vo_j = sm.v[1][j][d][t] - sm.isub[1][j][d][t] - ea_j - el_j - ki_j;
                    let ip_r = sm.isub[1][r][d][t] + u128::from(r == t + 2);
                    let i_no_r = u128::from(r == 4) + if r >= 10 { t_no[r - 8][d][t] } else { 0 };
                    let ki_r = u128::from(r == 6);
                    let lcl_no_i_r = if r >= 4 {
                        s_lcl0[r - 2].saturating_sub(u128::from(r == 6))
                    } else {
                        0
                    };
                    let arg_ano_no_r = u128::from(r >= 5 && r - 4 <= d && r - 4 != t + 1)
                        + if r >= 9 { s_ano[r - 9][d][t] } else { 0 };
                    let arg_ano_m_r = if r >= 9 { sm.a[1][r - 9][d][t] } else { 0 };
                    let k_lno_r = if r >= 9 { s_lno[r - 9][d][t] } else { 0 };
                    let k_lm_vm_r = if r >= 9 {
                        let mr = r - 9;
                        sm.l[1][mr][d][t] + sm.v[1][mr][d][t] + u128::from(mr == t + 2)
                    } else {
                        0
                    };
                    let ln_rest_r = s_lno[r][d][t]
                        .saturating_sub(i_no_r + ki_r + lcl_no_i_r + arg_ano_no_r + k_lno_r);
                    let lm_rest_r = sm.l[1][r][d][t].saturating_sub(arg_ano_m_r + k_lm_vm_r);
                    let a_all_r = s_ano[r][d][t] + sm.a[1][r][d][t];
                    am_t2 += ip_j * a_all_r + ea_j * kt_r;
                    ii += ip_j * (ip_r + i_no_r) + ki_j * kt_r;
                    ea += ip_j * (arg_ano_no_r + arg_ano_m_r);
                    ki += ip_j * ki_r;
                    el += ip_j * (lcl_no_i_r + k_lno_r + k_lm_vm_r);
                    vo += ip_j * ((sm.v[1][r][d][t] - sm.isub[1][r][d][t]) + ln_rest_r + lm_rest_r)
                        + el_j * kt_r
                        + vo_j * (a_all_r + arg_ano_no_r + arg_ano_m_r);
                }
            }
            if n >= 8 {
                for j in 2..=n - 6 {
                    let r = n - 4 - j;
                    let a_all_r = s_ano[r][d][t] + sm.a[1][r][d][t];
                    let ii_j = sm.isub[1][j][d + 1][t + 1];
                    ii += ii_j * a_all_r;
                    vo += (sm.v[1][j][d + 1][t + 1] - ii_j) * a_all_r
                        + sm.v[1][j][d + 1][t + 1] * arg_ano_all(r);
                }
            }
            sm.a_t2[1][n][d][t] = am_t2;
            sm.a[1][n][d][t] = app_v0_hu + am_t2;
            sm.isub[1][n][d][t] = ii;
            sm.ea[n][d][t] = ea;
            sm.el[n][d][t] = el;
            sm.ki[n][d][t] = ki;
            sm.v[1][n][d][t] = ii + ea + el + ki + vo;
            sm.lo[1][n][d][t] = lmo;
            sm.l[1][n][d][t] = lm;
            continue;
        }

        if m == 3 {
            let v0_v = if n >= t + 6 { kt(n - t - 4) } else { 0 };
            let mut ii_r = if n >= t + 12 { kt_up(n - t - 10) } else { 0 };
            let mut vo = (if n >= t + 15 { kt_up(n - t - 13) } else { 0 })
                + if n >= t + 9 { kt(n - t - 7) } else { 0 };
            if n >= 8 {
                let r = n - 6;
                ii_r += sm.isub[3][r][d][t];
                vo += (sm.v[3][r][d][t] - sm.isub[3][r][d][t]) + u128::from(r == t + 2);
            }
            if n >= 12 {
                ii_r += sm.isub[3][n - 10][d][t];
                for j in 2..=n - 10 {
                    let rk = n - 8 - j;
                    let kt_u = t_no[j][d + 1][t + 1] + t_vt[j][d + 1][t + 1];
                    if rk >= 9 {
                        let mr = rk - 9;
                        let ii_mr = sm.isub[3][mr][d][t];
                        ii_r += kt_u * ii_mr;
                        vo += kt_u * ((sm.v[3][mr][d][t] - ii_mr) + u128::from(mr == t + 2));
                    }
                    let r10 = n - 10 - j;
                    let kt_j = t_no[j][d][t] + t_vt[j][d][t];
                    let ii_rr = sm.isub[3][r10][d][t];
                    ii_r += kt_j * ii_rr;
                    vo += kt_j * ((sm.v[3][r10][d][t] - ii_rr) + u128::from(r10 == t + 2));
                }
            }
            if n >= 13 {
                for j in 2..=n - 11 {
                    let kt_r = t_no[n - 11 - j][d][t] + t_vt[n - 11 - j][d][t];
                    let ii_j = sm.isub[3][j][d][t];
                    ii_r += ii_j * kt_r;
                    vo += ((sm.v[3][j][d][t] - ii_j) + u128::from(j == t + 2)) * kt_r;
                }
            }
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let ii_j = sm.isub[3][j][d][t];
                    let vo_j = sm.v[3][j][d][t] - ii_j;
                    let ii_rr = sm.isub[3][r][d][t];
                    let i_no_r = u128::from(r == 4) + if r >= 10 { t_no[r - 8][d][t] } else { 0 };
                    let a_all_r = s_ano[r][d][t] + sm.a[3][r][d][t];
                    am_t2 += ii_j * a_all_r;
                    ii_r += ii_j * (ii_rr + i_no_r);
                    vo += ii_j
                        * ((sm.v[3][r][d][t] - ii_rr)
                            + u128::from(r == t + 2)
                            + s_lno[r][d][t].saturating_sub(i_no_r)
                            + sm.l[3][r][d][t])
                        + vo_j * (a_all_r + arg_ano_all(r));
                }
            }
            if n >= 8 {
                for j in 2..=n - 6 {
                    let r = n - 4 - j;
                    let a_all_r = s_ano[r][d][t] + sm.a[3][r][d][t];
                    let ii_j = sm.isub[3][j][d + 1][t + 1];
                    ii_r += ii_j * a_all_r;
                    vo += (sm.v[3][j][d + 1][t + 1] - ii_j) * a_all_r
                        + sm.v[3][j][d + 1][t + 1] * arg_ano_all(r);
                }
            }
            sm.a_t2[3][n][d][t] = am_t2;
            sm.a[3][n][d][t] = app_v0_hu + am_t2;
            sm.isub[3][n][d][t] = v0_v + ii_r;
            sm.vr[3][n][d][t] = ii_r + vo;
            sm.v[3][n][d][t] = v0_v + ii_r + vo;
            sm.lo[3][n][d][t] = lmo;
            sm.l[3][n][d][t] = lm;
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
                sm.v[m][n - 6][d][t] + u128::from(n - 6 == t + 2)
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
            let a_all_r = s_ano[r][d][t] + sm.a[m][r][d][t];
            let rest_r =
                sm.v[m][r][d][t] + u128::from(r == t + 2) + s_lno[r][d][t] + sm.l[m][r][d][t];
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
                let a_all_r = s_ano[r][d][t] + sm.a[m][r][d][t];
                if m == 4 {
                    let kt_r = t_no[r][d][t] + t_vt[r][d][t];
                    let ka_j = sm.isub[4][j][d][t];
                    let kr_j = if j >= t + 6 {
                        let mr = j - t - 4;
                        s_lno[mr][d][t]
                            + sm.v[4][mr][d][t]
                            + sm.l[4][mr][d][t]
                            + u128::from(mr == t + 2)
                    } else {
                        0
                    };
                    am_t2 += ka_j * kt_r;
                    vr +=
                        kr_j * kt_r + (sm.v[4][j][d][t] - ka_j - kr_j) * (a_all_r + arg_ano_all(r));
                } else {
                    vr += sm.v[m][j][d][t] * (a_all_r + arg_ano_all(r));
                }
            }
        }
        if n >= 8 {
            for j in 2..=n - 6 {
                let r = n - 4 - j;
                vr +=
                    sm.v[m][j][d + 1][t + 1] * (s_ano[r][d][t] + sm.a[m][r][d][t] + arg_ano_all(r));
            }
        }
        if n >= 13 {
            for j in 2..=n - 11 {
                let kt_r = t_no[n - 11 - j][d][t] + t_vt[n - 11 - j][d][t];
                vr += (sm.v[m][j][d][t] + u128::from(j == t + 2)) * kt_r;
            }
        }
        if n >= 12 {
            for j in 2..=n - 10 {
                let r = n - 10 - j;
                let kt_j = t_no[j][d][t] + t_vt[j][d][t];
                vr += kt_j * (sm.v[m][r][d][t] + u128::from(r == t + 2));
            }
        }
        sm.a_t2[m][n][d][t] = am_t2;
        sm.a[m][n][d][t] = app_v0_hu + am_t2;
        if m == 4 {
            sm.isub[4][n][d][t] = ka_v;
        }
        sm.vr[m][n][d][t] = vr;
        sm.v[m][n][d][t] = v0_v + vr;
        sm.lo[m][n][d][t] = lmo;
        sm.l[m][n][d][t] = lm;
    }
}
