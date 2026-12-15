//! Exact integer DP matching `omega_div::solve_div_q128` (`R_v7`, `D1..D7`) term-for-term up to `max_bits`.

#[path = "omega_div_dp_ext.rs"]
mod ext;

use crate::enum_blc::count_table_u128;
use crate::omega::STRUCT_DEPTH;
use crate::omega_norm::NormDpTables;
use ext::{fill_x2_dp, step_multibinder_dp, Grid2, MainDpRef, MultiBinderDp};

/// Standard `I_17`-closed mark table step (`m[n][d]` = base + `Lam(m) T` + `I_17 m` + `L_i_v0`/`L3_xy`/`K`/`KI`).
#[allow(clippy::needless_range_loop)]
fn step_i17_closed(
    n: usize,
    d: usize,
    base: u128,
    tbl: &Grid2,
    s_i17: &Grid2,
    total_t: &[Vec<u128>],
) -> u128 {
    let get_t = |l: usize, dd: usize| total_t.get(l).and_then(|r| r.get(dd)).copied().unwrap_or(0);
    let mut v = base
        + (if n >= 12 { tbl[n - 12][d] } else { 0 })
        + if n >= 13 { tbl[n - 13][d] } else { 0 };
    if n >= 6 {
        for j in 2..=n - 4 {
            let r = n - 2 - j;
            v += tbl[j - 2][d + 1] * get_t(r, d) + s_i17[j][d] * tbl[r][d];
        }
    }
    if n >= 15 {
        for j in 2..=n - 13 {
            v += tbl[j][d] * get_t(n - 11 - j, d);
        }
    }
    if n >= 14 {
        for j in 2..=n - 12 {
            v += get_t(j, d) * tbl[n - 10 - j][d];
        }
    }
    v
}

/// Standard `I`-closed mark table step (`m[n][d]` = base + `Lam(m) T` + `I`/`L_i_v0`/`L3_xy`/`K`/`KI`).
#[allow(clippy::needless_range_loop)]
fn step_i_closed(
    n: usize,
    d: usize,
    base: u128,
    tbl: &Grid2,
    lam_d: usize,
    with_lam: bool,
    total_t: &[Vec<u128>],
) -> u128 {
    let get_t = |l: usize, dd: usize| total_t.get(l).and_then(|r| r.get(dd)).copied().unwrap_or(0);
    let mut v = base
        + (if n >= 6 { tbl[n - 6][d] } else { 0 })
        + (if n >= 12 { tbl[n - 12][d] } else { 0 })
        + if n >= 13 { tbl[n - 13][d] } else { 0 };
    if with_lam && n >= 6 {
        for j in 4..=n - 4 {
            v += tbl[j - 2][lam_d] * get_t(n - 2 - j, d);
        }
    }
    if n >= 15 {
        for j in 2..=n - 13 {
            v += tbl[j][d] * get_t(n - 11 - j, d);
        }
    }
    if n >= 14 {
        for j in 2..=n - 12 {
            v += get_t(j, d) * tbl[n - 10 - j][d];
        }
    }
    v
}

/// Exact integer DP for the `R_v7` divergent grammar up to `max_bits`.
/// Returns `(div_prefix_q128, per_bits_counts)`.
#[allow(clippy::needless_range_loop)]
pub(crate) fn div_prefix_dp(max_bits: usize, norm_dp: &NormDpTables) -> (u128, Vec<u128>) {
    let d_max = STRUCT_DEPTH;
    let total_t = count_table_u128(max_bits);
    let get_t = |l: usize, d: usize| total_t.get(l).and_then(|r| r.get(d)).copied().unwrap_or(0);
    let g2 = || vec![vec![0u128; d_max + 1]; max_bits + 1];

    let mut mb = MultiBinderDp::new(max_bits, d_max);
    let mut s_m2ki = g2();
    let mut s_i17 = g2();
    let mut s_k2_sh = g2();
    let mut s_k2_u0 = g2();
    let mut s_m2_i = g2();
    let mut s_m44 = g2();
    let mut s_m2_sh = g2();
    let mut s_m2_u0 = g2();
    let mut s_m2s = g2();
    let mut s_m38 = g2();
    let mut s_m2_kself = g2();
    let mut s_m63 = g2();
    let mut s_g60 = g2();
    let mut s_g61 = g2();
    let mut s_f62 = g2();
    let mut s_m3d = g2();
    let mut s_m3d_k = g2();
    let mut s_m2t = g2();
    let mut s_m3a_sh = g2();
    let mut s_m3a_u0 = g2();
    let mut s_m3b = g2();
    let mut s_m3t = g2();

    let mut s_dh_nf = g2();
    let mut s_dh_sh = g2();
    let mut s_dh_u0 = g2();
    let mut s_dh = g2();
    let mut s_dtr = g2();
    let mut s_dto = g2();

    let s_ano = &norm_dp.s_ano;
    let s_a_u0 = &norm_dp.s_a_u0;
    let s_a = &norm_dp.s_a;
    let s_l = &norm_dp.s_l;

    // Pass 1: Multi-binder X2[n][d][t].
    fill_x2_dp(max_bits, d_max, &total_t, &mut mb.s_x2);

    // Pass 2: Coupled DP for R_v7.
    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);
        let main_ref = MainDpRef {
            total_t: &total_t,
            s_i17: &s_i17,
            s_m44: &s_m44,
            s_m2_sh: &s_m2_sh,
            s_m2t: &s_m2t,
            s_m3a_sh: &s_m3a_sh,
            s_m3b: &s_m3b,
            s_m3t: &s_m3t,
            s_dh_nf: &s_dh_nf,
        };
        step_multibinder_dp(n, d_lim, norm_dp, &main_ref, &mut mb);

        // Main depth 0..=d_lim.
        for d in 0..=d_lim {
            s_m2ki[n][d] = s_i17[n - 2][d + 1] + if n >= 9 { s_i17[n - 9][d] } else { 0 };
            let mut i17 = u128::from(n == 4)
                + (if n >= 6 { s_i17[n - 6][d] } else { 0 })
                + (if n >= 12 { s_i17[n - 12][d] } else { 0 })
                + if n >= 13 { s_i17[n - 13][d] } else { 0 };
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    i17 += s_m2ki[j][d] * get_t(r, d)
                        + (s_i17[j][d].saturating_sub(u128::from(j == 4)) + s_m2s[j][d])
                            * s_i17[r][d];
                }
            }
            s_i17[n][d] = i17;

            s_k2_sh[n][d] = step_i_closed(
                n,
                d,
                s_m2_sh[n - 2][d + 1] + if n >= 9 { s_m2_sh[n - 9][d] } else { 0 },
                &s_k2_sh,
                d,
                false,
                &total_t,
            );
            s_m2_i[n][d] = step_i17_closed(
                n,
                d,
                if n >= 6 { s_m2_sh[n - 6][d + 1] } else { 0 },
                &s_m2_i,
                &s_i17,
                &total_t,
            );
            s_m44[n][d] = step_i17_closed(
                n,
                d,
                mb.s_m2_open[n - 2][d + 1][0],
                &s_m44,
                &s_i17,
                &total_t,
            );

            let mut m2s =
                mb.s_b2_sh[n - 2][d + 1][0] + if n >= 12 { s_m2_sh[n - 12][d] } else { 0 };
            if n >= 13 {
                m2s += 2 * s_m2_sh[n - 13][d];
            }
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    m2s += s_k2_sh[j][d] * get_t(r, d)
                        + s_i17[j][d] * s_m2_sh[r][d]
                        + s_m2_i[j][d] * s_i17[r][d]
                        + s_m44[j][d] * (s_m2_sh[r][d] + s_dh_nf[r][d]);
                }
            }
            s_m2_sh[n][d] = m2s;

            if d >= 1 {
                s_k2_u0[n][d] = step_i_closed(
                    n,
                    d,
                    if n >= 9 { s_m2_u0[n - 9][d] } else { 0 },
                    &s_k2_u0,
                    d,
                    false,
                    &total_t,
                );
                let mut m2u =
                    mb.s_b2_u0[n - 2][d + 1][0] + if n >= 12 { s_m2_u0[n - 12][d] } else { 0 };
                if n >= 13 {
                    m2u += 2 * s_m2_u0[n - 13][d];
                }
                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        m2u += s_k2_u0[j][d] * get_t(r, d)
                            + s_i17[j][d] * s_m2_u0[r][d]
                            + s_m44[j][d] * (s_m2_u0[r][d] + s_dh_sh[r][d] + s_dh_u0[r][d]);
                    }
                }
                s_m2_u0[n][d] = m2u;
            }

            let mut m2sym_base = 0u128;
            if n >= 8 {
                for j in 2..=n - 6 {
                    m2sym_base += mb.s_x2[j][d + 1][0] * mb.s_x2[n - 4 - j][d + 1][0];
                }
            }
            s_m2s[n][d] = step_i17_closed(n, d, m2sym_base, &s_m2s, &s_i17, &total_t);
            s_m38[n][d] =
                step_i17_closed(n, d, if n == 15 { 2 } else { 0 }, &s_m38, &s_i17, &total_t);
            s_m2_kself[n][d] = step_i17_closed(
                n,
                d,
                if n == 21 { 2 } else { 0 },
                &s_m2_kself,
                &s_i17,
                &total_t,
            );
            s_m63[n][d] =
                step_i17_closed(n, d, if n == 18 { 3 } else { 0 }, &s_m63, &s_i17, &total_t);

            let mut g60_base = 0u128;
            if n >= 12 {
                for a in 2..=n - 10 {
                    g60_base += get_t(a, d + 1) * mb.s_x2[n - 8 - a][d + 1][0];
                }
            }
            s_g60[n][d] = step_i17_closed(n, d, g60_base, &s_g60, &s_i17, &total_t);
            s_g61[n][d] = step_i_closed(
                n,
                d,
                s_g60[n - 2][d + 1] + if n >= 9 { s_g60[n - 9][d] } else { 0 },
                &s_g61,
                d,
                false,
                &total_t,
            );
            s_f62[n][d] = step_i17_closed(n, d, u128::from(n == 11), &s_f62, &s_i17, &total_t);

            let m3d_base = (if n >= 6 { s_dh_nf[n - 6][d + 1] } else { 0 })
                + if n >= 13 { s_dh_nf[n - 13][d] } else { 0 };
            s_m3d[n][d] = step_i_closed(n, d, m3d_base, &s_m3d, d + 1, true, &total_t);
            let m3dk_base = if n >= 13 { s_dh_nf[n - 13][d] } else { 0 };
            s_m3d_k[n][d] = step_i_closed(n, d, m3dk_base, &s_m3d_k, d + 1, true, &total_t);

            s_m2t[n][d] = step_i_closed(
                n,
                d,
                mb.s_b2_top[n - 2][d + 1][0],
                &s_m2t,
                0,
                true,
                &total_t,
            );
            s_m3a_sh[n][d] = step_i_closed(
                n,
                d,
                mb.s_s6_sh[n - 2][d + 1][0],
                &s_m3a_sh,
                d + 1,
                true,
                &total_t,
            );
            if d >= 1 {
                s_m3a_u0[n][d] = step_i_closed(
                    n,
                    d,
                    mb.s_s6_u0[n - 2][d + 1][0],
                    &s_m3a_u0,
                    d,
                    false,
                    &total_t,
                );
            }
            let m3b_base = u128::from(n == 4) + u128::from(n == 10) + u128::from(n == 11);
            s_m3b[n][d] = step_i_closed(n, d, m3b_base, &s_m3b, d + 1, true, &total_t);
            s_m3t[n][d] = step_i_closed(n, d, mb.s_s7[n - 2][d + 1][0], &s_m3t, 0, true, &total_t);

            // Binder helper closures at depth d.
            let f46_at = |j: usize| -> u128 {
                if j < 12 {
                    return 0;
                }
                let mut v = 0u128;
                for a in 2..=j - 10 {
                    let b = j - 8 - a;
                    v += s_m2_sh[a][d + 1] * (s_m2_sh[b][d + 1] + s_dh_nf[b][d + 1]);
                }
                v
            };
            let f48_at = |j: usize| -> u128 {
                let mut v = 0u128;
                if j >= 12 {
                    for a in 2..=j - 10 {
                        let b = j - 8 - a;
                        v += get_t(a, d + 1) * (s_m2_sh[b][d + 1] + s_dh_nf[b][d + 1]);
                    }
                }
                if j >= 16 {
                    for a in 2..=j - 14 {
                        v += get_t(a, d + 1) * get_t(j - 12 - a, d + 1);
                    }
                }
                v
            };
            let f55_at = |j: usize| -> u128 {
                let mut v = if j >= 10 { s_i17[j - 10][d + 1] } else { 0 };
                if j >= 12 {
                    for a in 2..=j - 10 {
                        let b = j - 8 - a;
                        v += s_i17[a][d + 1] * (s_m2_sh[b][d + 1] + s_dh_nf[b][d + 1])
                            + s_m2_sh[a][d + 1] * s_i17[b][d + 1];
                    }
                }
                v
            };
            let m40_at = |j: usize| -> u128 {
                if j < 15 {
                    return 0;
                }
                let tl = j - 13;
                let r_part = u128::from(tl == 8)
                    + u128::from(tl == 9)
                    + s_m2_sh[tl][d + 1]
                    + s_dh_nf[tl][d + 1]
                    + s_m38[tl][d + 1]
                    + s_m2_kself[tl][d + 1];
                let l_part = u128::from(tl == 8)
                    + s_m2s[tl][d + 1]
                    + s_dh_nf[tl][d + 1]
                    + s_m38[tl][d + 1]
                    + s_m2_kself[tl][d + 1];
                r_part + l_part
            };

            // 3-tier D_hered: dh_nf, dh_sh, dh_u0.
            let mut dnf = s_dh_nf[n - 2][d + 1];
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    dnf += s_dh_nf[j][d] * get_t(r, d)
                        + s_m2_sh[j][d] * (s_m2_sh[r][d] + s_dh_nf[r][d])
                        + (s_m3a_sh[j][d] + s_m3b[j][d]) * s_dh_nf[r][d]
                        + s_m3d[j][d] * (s_m2_sh[r][d] + s_m3a_sh[r][d] + s_m3b[r][d])
                        + s_m3d_k[j][d] * s_dh_nf[r][d]
                        + f46_at(j) * s_i17[r][d]
                        + f48_at(j) * s_k2_sh[r][d]
                        + f55_at(j) * s_m2_i[r][d];
                    let m38_j = s_m38[j][d];
                    let m38_r = s_m38[r][d];
                    dnf += (m38_j + m40_at(j) + s_m63[j][d]) * s_m2s[r][d]
                        + (s_m2s[j][d] + m38_j) * m38_r
                        + s_m2_kself[j][d] * (s_m2_kself[r][d] + s_m2s[r][d] + m38_r)
                        + (s_m2s[j][d] + m38_j) * s_m2_kself[r][d]
                        + (s_m2s[j][d] + s_m63[j][d]) * s_m63[r][d]
                        + s_f62[j][d] * s_g60[r][d]
                        + s_g60[j][d] * s_g61[r][d];
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    dnf += s_dh_nf[j][d] * get_t(n - 11 - j, d);
                }
            }
            if n >= 25 {
                let rem = n - 19;
                for a in 2..=rem - 4 {
                    for b in 2..=rem - 2 - a {
                        let c = rem - a - b;
                        dnf += s_m2_sh[a][d + 1]
                            * get_t(b, d + 1)
                            * (s_m2_sh[c][d + 1] + s_dh_nf[c][d + 1]);
                    }
                }
            }

            let dsh = if d >= 2 {
                let mut v = 0u128;
                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        v += s_dh_sh[j][d] * get_t(r, d)
                            + s_ano[j][d][0] * (s_dh_nf[r][d] + s_dh_sh[r][d] + s_dto[r][0])
                            + (s_m2_sh[j][d] + s_m3a_sh[j][d] + s_m3b[j][d] + s_m3d_k[j][d])
                                * s_dh_sh[r][d];
                    }
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        v += s_dh_sh[j][d] * get_t(n - 11 - j, d);
                    }
                }
                v
            } else {
                0
            };

            let du0 = if d >= 1 {
                let mut v = s_dh_sh[n - 2][d + 1];
                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let m2_r = s_m2_sh[r][d] + s_m2_u0[r][d];
                        let dt_r = s_dh[r][d] + s_dto[r][d];
                        let a_rest_j = s_a[j][d].saturating_sub(s_ano[j][d][0] + s_a_u0[j][d]);
                        let dto_rest_r = s_dto[r][d].saturating_sub(s_dto[r][0]);
                        v += s_dh_u0[j][d] * get_t(r, d)
                            + (s_a_u0[j][d] + a_rest_j) * dt_r
                            + s_ano[j][d][0] * (s_dh_u0[r][d] + dto_rest_r)
                            + s_m2_sh[j][d] * (s_m2_u0[r][d] + s_dh_u0[r][d])
                            + s_m2_u0[j][d] * (m2_r + s_dh[r][d])
                            + (s_m3a_sh[j][d] + s_m3b[j][d]) * s_dh_u0[r][d]
                            + s_m3a_u0[j][d] * s_dh[r][d]
                            + s_m3d[j][d] * (s_m2_u0[r][d] + s_m3a_u0[r][d])
                            + s_m3d_k[j][d] * s_dh_u0[r][d]
                            + f48_at(j) * s_k2_u0[r][d];
                        if j >= 12 && r >= 2 {
                            let mut f50 = 0u128;
                            for a in 2..=j - 10 {
                                let b = j - 8 - a;
                                f50 += get_t(a, d + 1) * (s_dh_nf[b][0] + s_dto[b][0]);
                            }
                            v += f50 * s_ano[r - 2][d + 1][0];
                        }
                    }
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        v += s_dh_u0[j][d] * get_t(n - 11 - j, d);
                    }
                }
                if n >= 18 {
                    for a in 2..=n - 16 {
                        let b = n - 14 - a;
                        v += s_ano[a][d + 1][0] * (s_dh_nf[b][0] + s_dto[b][0]);
                    }
                }
                v
            } else {
                0
            };
            s_dh_nf[n][d] = dnf;
            s_dh_sh[n][d] = dsh;
            s_dh_u0[n][d] = du0;
            s_dh[n][d] = dnf + dsh + du0;

            let mut dtr = s_dto[n - 2][d + 1] + s_dh_u0[n - 2][d + 1];
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    let m2_r = s_m2_sh[r][d] + s_m2_u0[r][d];
                    let dt_r = s_dh[r][d] + s_dto[r][d];
                    dtr += s_dtr[j][d] * s_a[r][d];
                    if j >= 4 {
                        dtr += s_dto[j - 2][0] * (s_l[r][d] + dt_r);
                    }
                    if j >= 11 {
                        dtr += s_dto[j - 9][d] * get_t(r, d);
                    }
                    let m3t_no_k = s_m3t[j][d].saturating_sub(u128::from(j == 7));
                    let lam_dto_j = (if j >= 6 { s_dto[j - 6][0] } else { 0 })
                        + if j >= 13 { s_dto[j - 13][d] } else { 0 };
                    dtr += m3t_no_k * dt_r
                        + s_m3b[j][d] * s_dto[r][d]
                        + s_m2t[j][d] * (m2_r + s_m2t[r][d] + s_dh[r][d])
                        + s_m2s[j][d] * s_m2t[r][d]
                        + s_m3d[j][d] * s_m3t[r][d]
                        + lam_dto_j * (s_m3t[r][d] + s_m3b[r][d]);
                }
            }
            s_dtr[n][d] = dtr;
            let dk_h = if n >= 9 { s_dh[n - 9][d] } else { 0 };
            let dk_t = if n >= 9 { s_dto[n - 9][d] } else { 0 };
            s_dto[n][d] = dk_h + dk_t + dtr;
        }
    }

    let mut q = 0u128;
    let mut per_bits = vec![0u128; max_bits + 1];
    for n in 4..=max_bits {
        let cnt = s_dh[n][0] + s_dto[n][0];
        per_bits[n] = cnt;
        q += cnt << (128 - n);
    }
    (q, per_bits)
}
