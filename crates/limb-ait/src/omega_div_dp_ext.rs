//! Multi-binder DP tables (`X2`, `B2_2v`, `m2_open`, `B2_sh`, `B2_u0`, `B2_top`, `S6_sh`, `S6_u0`, `S7`)
//! for `omega_div_dp` (`R_v7`, `D1..D7`).

use super::super::B2V_D;
use crate::omega_norm::NormDpTables;

pub(super) type Grid2 = Vec<Vec<u128>>;
pub(super) type Grid3 = Vec<Vec<Vec<u128>>>;
pub(super) type Grid4 = Vec<Vec<Vec<Vec<u128>>>>;

pub(super) struct MultiBinderDp {
    pub s_x2: Grid3,
    pub s_b2_sh: Grid3,
    pub s_b2_u0: Grid3,
    pub s_b2_top: Grid3,
    pub s_b2_2v: Grid4,
    pub s_m2_open: Grid3,
    pub s_s6_sh: Grid3,
    pub s_s6_sh_nh: Grid3,
    pub s_s6_u0: Grid3,
    pub s_s7: Grid3,
}

impl MultiBinderDp {
    pub(super) fn new(max_bits: usize, d_max: usize) -> Self {
        let g3 = || vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
        Self {
            s_x2: g3(),
            s_b2_sh: g3(),
            s_b2_u0: g3(),
            s_b2_top: g3(),
            s_b2_2v: vec![vec![vec![vec![0u128; B2V_D + 1]; B2V_D + 1]; B2V_D + 1]; max_bits + 1],
            s_m2_open: g3(),
            s_s6_sh: g3(),
            s_s6_sh_nh: g3(),
            s_s6_u0: g3(),
            s_s7: g3(),
        }
    }
}

pub(super) struct MainDpRef<'a> {
    pub total_t: &'a [Vec<u128>],
    pub s_i17: &'a Grid2,
    pub s_m44: &'a Grid2,
    pub s_m2_sh: &'a Grid2,
    pub s_m2t: &'a Grid2,
    pub s_m3a_sh: &'a Grid2,
    pub s_m3b: &'a Grid2,
    pub s_m3t: &'a Grid2,
    pub s_dh_nf: &'a Grid2,
}

#[inline]
fn get_t(total_t: &[Vec<u128>], l: usize, d: usize) -> u128 {
    total_t.get(l).and_then(|r| r.get(d)).copied().unwrap_or(0)
}

/// Precompute Pass 1 `s_x2[n][d][t]` up to `max_bits`.
#[allow(clippy::needless_range_loop)]
pub(super) fn fill_x2_dp(max_bits: usize, d_max: usize, total_t: &[Vec<u128>], s_x2: &mut Grid3) {
    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);
        for d in 1..=d_lim {
            for t in 0..d {
                let mut x = u128::from(n == t + 2) + if n == t + 9 { 2 } else { 0 };
                if n >= 6 {
                    x += s_x2[n - 6][d][t];
                }
                if n >= t + 7 {
                    x += get_t(total_t, n - (t + 7), d);
                }
                if n >= 13 {
                    x += 2 * s_x2[n - 13][d][t];
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        x += s_x2[j][d][t] * get_t(total_t, n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        x += get_t(total_t, j, d) * s_x2[n - 10 - j][d][t];
                    }
                }
                s_x2[n][d][t] = x;
            }
        }
    }
}

/// Compute all multi-binder `R_v7` tables at length `n` (`1..=d_lim`).
#[allow(clippy::needless_range_loop)]
pub(super) fn step_multibinder_dp(
    n: usize,
    d_lim: usize,
    norm_dp: &NormDpTables,
    main: &MainDpRef<'_>,
    mb: &mut MultiBinderDp,
) {
    let total_t = main.total_t;
    let s_ano = &norm_dp.s_ano;
    let s_hsf1 = &norm_dp.s_hsf1;
    let s_a = &norm_dp.s_a;
    let s_l = &norm_dp.s_l;
    let s_i17 = main.s_i17;
    let s_m44 = main.s_m44;
    let s_m2_sh = main.s_m2_sh;
    let s_m2t = main.s_m2t;
    let s_m3a_sh = main.s_m3a_sh;
    let s_m3b = main.s_m3b;
    let s_m3t = main.s_m3t;
    let s_dh_nf = main.s_dh_nf;

    // D5: 3D B2_2v[n][d][a][b].
    let d2_lim = (B2V_D - 1).min(d_lim);
    for d in 2..=d2_lim {
        for a in 0..d {
            for b in (a + 1)..d {
                let mut c = mb.s_b2_2v[n - 2][d + 1][a + 1][b + 1];
                if n >= 6 {
                    c += mb.s_b2_2v[n - 6][d][a][b];
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let m3b_r =
                            s_m3b[j][d].saturating_sub(u128::from(j == 4) + u128::from(j == 11));
                        c += (mb.s_x2[j][d][a] + mb.s_m2_open[j][d][a])
                            * (mb.s_x2[r][d][b] + mb.s_b2_sh[r][d][b] + mb.s_m2_open[r][d][b]);
                        c += (mb.s_x2[j][d][b] + mb.s_m2_open[j][d][b])
                            * (mb.s_x2[r][d][a] + mb.s_b2_sh[r][d][a] + mb.s_m2_open[r][d][a]);
                        c += (mb.s_x2[j][d][a]
                            + mb.s_x2[j][d][b]
                            + mb.s_m2_open[j][d][a]
                            + mb.s_m2_open[j][d][b]
                            + s_m2_sh[j][d]
                            + s_m3a_sh[j][d]
                            + m3b_r)
                            * mb.s_b2_2v[r][d][a][b];
                        c += mb.s_b2_2v[j][d][a][b] * get_t(total_t, r, d);
                    }
                }
                if n >= 13 {
                    c += mb.s_b2_2v[n - 13][d][a][b];
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        c += mb.s_b2_2v[j][d][a][b] * get_t(total_t, n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        c += get_t(total_t, j, d) * mb.s_b2_2v[n - 10 - j][d][a][b];
                    }
                }
                mb.s_b2_2v[n][d][a][b] = c;
            }
        }
    }

    for d in 1..=d_lim {
        for t in 0..d {
            // D5 + D7: m2_open[n][d][t].
            if d + 1 < B2V_D {
                let mut mo = mb.s_b2_2v[n - 2][d + 1][0][t + 1].saturating_sub(if n - 2 == t + 7 {
                    2
                } else {
                    0
                }) + (if n >= 12 {
                    mb.s_m2_open[n - 12][d][t]
                } else {
                    0
                }) + if n >= 13 {
                    mb.s_m2_open[n - 13][d][t]
                } else {
                    0
                };
                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        mo += mb.s_m2_open[j - 2][d + 1][t + 1] * get_t(total_t, r, d)
                            + s_i17[j][d] * mb.s_m2_open[r][d][t]
                            + s_m44[j][d]
                                * (mb.s_x2[r][d][t] + mb.s_b2_sh[r][d][t] + mb.s_m2_open[r][d][t]);
                    }
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        mo += mb.s_m2_open[j][d][t] * get_t(total_t, n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        mo += get_t(total_t, j, d) * mb.s_m2_open[n - 10 - j][d][t];
                    }
                }
                mb.s_m2_open[n][d][t] = mo;
            }

            // D2 + D5: B2_sh[n][d][t].
            let mut b = mb.s_b2_sh[n - 2][d + 1][t + 1];
            if n >= 6 {
                b += mb.s_b2_sh[n - 6][d][t];
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let m3b_r =
                        s_m3b[j][d].saturating_sub(u128::from(j == 4) + u128::from(j == 11));
                    b += (mb.s_x2[j][d][t] + mb.s_m2_open[j][d][t])
                        * (mb.s_x2[r][d][t]
                            + mb.s_b2_sh[r][d][t]
                            + s_m2_sh[r][d]
                            + mb.s_m2_open[r][d][t]);
                    b += (s_m2_sh[j][d] + s_m3a_sh[j][d] + m3b_r) * mb.s_b2_sh[r][d][t];
                    b += s_m2_sh[j][d] * (mb.s_x2[r][d][t] + mb.s_m2_open[r][d][t]);
                    b += mb.s_b2_sh[j][d][t] * get_t(total_t, r, d);
                }
            }
            if n >= 13 {
                b += mb.s_b2_sh[n - 13][d][t];
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    b += mb.s_b2_sh[j][d][t] * get_t(total_t, n - 11 - j, d);
                }
            }
            if n >= 14 {
                for j in 2..=n - 12 {
                    b += get_t(total_t, j, d) * mb.s_b2_sh[n - 10 - j][d][t];
                }
            }
            mb.s_b2_sh[n][d][t] = b;

            // 2D B2_u0[n][d][t].
            if d >= t + 2 {
                let mut bu = mb.s_b2_u0[n - 2][d + 1][t + 1];
                if n >= 6 {
                    bu += mb.s_b2_u0[n - 6][d][t];
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let a_gt = if t == 0 {
                            s_ano[j][d][0]
                        } else {
                            u128::from(j >= t + 3 && j - 2 < d)
                        };
                        let m3b_r =
                            s_m3b[j][d].saturating_sub(u128::from(j == 4) + u128::from(j == 11));
                        bu += a_gt * (mb.s_b2_sh[r][d][t] + mb.s_b2_u0[r][d][t]);
                        bu += (mb.s_x2[j][d][t]
                            + mb.s_m2_open[j][d][t]
                            + s_m2_sh[j][d]
                            + s_m3a_sh[j][d]
                            + m3b_r)
                            * mb.s_b2_u0[r][d][t];
                        bu += mb.s_b2_u0[j][d][t] * get_t(total_t, r, d);
                    }
                }
                if n >= 13 {
                    bu += mb.s_b2_u0[n - 13][d][t];
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        bu += mb.s_b2_u0[j][d][t] * get_t(total_t, n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        bu += get_t(total_t, j, d) * mb.s_b2_u0[n - 10 - j][d][t];
                    }
                }
                mb.s_b2_u0[n][d][t] = bu;
            }

            // 2D B2_top[n][d][t] + D6.
            let vt_pair = |m: usize| -> u128 {
                let mut v = u128::from(m == 2 * t + 6);
                if m >= t + 4 {
                    v += s_m2_sh[m - (t + 4)][d];
                }
                if m >= 2 * t + 8 {
                    v += s_ano[m - (2 * t + 8)][d][t];
                }
                v
            };
            let mut bt = mb.s_b2_top[n - 2][d + 1][t + 1]
                + (if n >= 9 { vt_pair(n - 9) } else { 0 })
                + (if n >= t + 4 { s_m2t[n - (t + 4)][0] } else { 0 })
                + (if n >= 12 {
                    mb.s_b2_top[n - 12][d][t]
                } else {
                    0
                })
                + if n >= 13 {
                    mb.s_b2_top[n - 13][d][t]
                } else {
                    0
                };
            if n >= 6 {
                bt += mb.s_b2_top[n - 6][d][t];
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    if t >= 1 && j - 2 < t {
                        bt += vt_pair(r);
                    }
                    let m3_top_no_k = s_m3t[j][0].saturating_sub(u128::from(j == 7))
                        + s_m3b[j][d].saturating_sub(u128::from(j == 4));
                    bt += s_ano[j][d][t] * mb.s_b2_top[r][d][t]
                        + mb.s_b2_top[j][d][t] * s_ano[r][d][t]
                        + m3_top_no_k * mb.s_b2_top[r][d][t];
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    bt += mb.s_b2_top[j][d][t] * get_t(total_t, n - 11 - j, d);
                }
            }
            if n >= 14 {
                for j in 2..=n - 12 {
                    bt += get_t(total_t, j, d) * mb.s_b2_top[n - 10 - j][d][t];
                }
            }
            mb.s_b2_top[n][d][t] = bt;

            // D2: Expanded S6_sh[n][d][t] and S6_sh_nh[n][d][t].
            let mut s6_nh = if t == 0 {
                let lam_v1 = if n >= 7 {
                    let r = n - 7;
                    s_ano[r][d + 1][1].saturating_sub(u128::from(r == 2))
                        + (if r >= 2 { s_hsf1[r - 2] } else { 0 })
                        + (if r >= 9 {
                            s_a[r - 9][d + 1] + s_l[r - 9][d + 1]
                        } else {
                            0
                        })
                        + if r >= 8 {
                            get_t(total_t, r - 8, d + 1)
                        } else {
                            0
                        }
                } else {
                    0
                };
                lam_v1 + mb.s_s6_sh_nh[n - 2][d + 1][1]
            } else {
                mb.s_s6_sh[n - 2][d + 1][t + 1]
            };
            if n >= 6 {
                s6_nh += mb.s_s6_sh[n - 6][d][t];
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let m3b_r =
                        s_m3b[j][d].saturating_sub(u128::from(j == 4) + u128::from(j == 11));
                    s6_nh += mb.s_s6_sh[j][d][t] * get_t(total_t, r, d)
                        + (s_m2_sh[j][d] + s_m3a_sh[j][d] + m3b_r + mb.s_m2_open[j][d][t])
                            * mb.s_s6_sh[r][d][t];
                }
            }
            if n >= 13 {
                s6_nh += mb.s_s6_sh[n - 13][d][t];
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    s6_nh += mb.s_s6_sh[j][d][t] * get_t(total_t, n - 11 - j, d);
                }
            }
            if n >= 14 {
                for j in 2..=n - 12 {
                    s6_nh += get_t(total_t, j, d) * mb.s_s6_sh[n - 10 - j][d][t];
                }
            }
            mb.s_s6_sh_nh[n][d][t] = s6_nh;

            let mut s6 = s6_nh;
            if n >= t + 4 {
                let r = n - (t + 4);
                s6 += mb.s_s6_sh[r][d][t] + s_dh_nf[r][d] + if t <= 1 { s_ano[r][d][t] } else { 0 };
                if r >= 2 {
                    s6 += s_hsf1[r - 2];
                }
                if r >= 5 && r - 4 <= d {
                    s6 += 1;
                }
                if r >= 9 {
                    s6 += s_a[r - 9][d] + s_l[r - 9][d];
                }
                if r >= 8 {
                    s6 += get_t(total_t, r - 8, d);
                }
            }
            mb.s_s6_sh[n][d][t] = s6;

            // S7[n][d][t] + D6 (keep s7_vt_app strictly gated on t >= 2).
            let mut s7 = u128::from(t >= 1 && n == t + 2) + mb.s_s7[n - 2][d + 1][t + 1];
            if t >= 2 && n >= t + 4 {
                s7 += s_ano[n - (t + 4)][d][t];
            }
            if n >= 12 {
                s7 += mb.s_s7[n - 12][d][t] + u128::from(t >= 1 && n - 12 == t + 2);
            }
            if n >= 13 {
                s7 += mb.s_s7[n - 13][d][t] + u128::from(t >= 1 && n - 13 == t + 2);
            }
            if n >= 6 {
                s7 += mb.s_s7[n - 6][d][t] + u128::from(t >= 1 && n - 6 == t + 2);
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let s7_r = mb.s_s7[r][d][t] + u128::from(r == t + 2);
                    let s7_r_app = mb.s_s7[r][d][t] + u128::from(t >= 1 && r == t + 2);
                    let m3_no_i = s_m3t[j][0] + s_m3b[j][d].saturating_sub(u128::from(j == 4));
                    s7 += s_ano[j][d][t] * s7_r
                        + mb.s_s7[j][d][t] * s_ano[r][d][t]
                        + m3_no_i * s7_r_app;
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    let s7_j_app = mb.s_s7[j][d][t] + u128::from(t >= 1 && j == t + 2);
                    s7 += s7_j_app * get_t(total_t, n - 11 - j, d);
                }
            }
            if n >= 14 {
                for j in 2..=n - 12 {
                    let r = n - 10 - j;
                    let s7_r_app = mb.s_s7[r][d][t] + u128::from(t >= 1 && r == t + 2);
                    s7 += get_t(total_t, j, d) * s7_r_app;
                }
            }
            mb.s_s7[n][d][t] = s7;

            // D2: 2D S6_u0[n][d][t] (d >= t + 2).
            if d >= t + 2 {
                let mut su = mb.s_s6_u0[n - 2][d + 1][t + 1]
                    + if n >= t + 4 {
                        mb.s_s6_u0[n - (t + 4)][d][t]
                    } else {
                        0
                    };
                if n >= 6 {
                    su += mb.s_s6_u0[n - 6][d][t];
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let a_gt = if t == 0 {
                            s_ano[j][d][0]
                        } else {
                            u128::from(j >= t + 3 && j - 2 < d)
                        };
                        let m3b_r =
                            s_m3b[j][d].saturating_sub(u128::from(j == 4) + u128::from(j == 11));
                        su += a_gt * (mb.s_s6_sh[r][d][t] + mb.s_s6_u0[r][d][t])
                            + mb.s_s6_u0[j][d][t] * get_t(total_t, r, d)
                            + (s_m2_sh[j][d] + s_m3a_sh[j][d] + m3b_r + mb.s_m2_open[j][d][t])
                                * mb.s_s6_u0[r][d][t];
                    }
                }
                if n >= 13 {
                    su += mb.s_s6_u0[n - 13][d][t];
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        su += mb.s_s6_u0[j][d][t] * get_t(total_t, n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        su += get_t(total_t, j, d) * mb.s_s6_u0[n - 10 - j][d][t];
                    }
                }
                mb.s_s6_u0[n][d][t] = su;
            }
        }
    }
}
