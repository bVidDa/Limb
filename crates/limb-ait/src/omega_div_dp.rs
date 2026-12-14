//! Exact integer DP matching `omega_div::solve_div_q128` (`R_v6`) term-for-term up to `max_bits`.

use crate::enum_blc::count_table_u128;
use crate::omega::STRUCT_DEPTH;
use crate::omega_norm::NormDpTables;

/// Exact integer DP for the `R_v6` divergent grammar up to `max_bits`.
/// Returns `(div_prefix_q128, per_bits_counts)`.
#[allow(clippy::needless_range_loop)]
pub(crate) fn div_prefix_dp(max_bits: usize, norm_dp: &NormDpTables) -> (u128, Vec<u128>) {
    let d_max = STRUCT_DEPTH;
    let total_t = count_table_u128(max_bits);
    let get_t = |l: usize, d: usize| total_t.get(l).and_then(|r| r.get(d)).copied().unwrap_or(0);

    let mut s_x2 = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_b2_sh = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_b2_u0 = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_b2_top = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_s6_sh = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_s6_sh_nh = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];
    let mut s_s6_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_s7 = vec![vec![vec![0u128; d_max + 1]; d_max + 1]; max_bits + 1];

    let mut s_m2ki = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_i17 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_k2_sh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_k2_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2_i = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2_sh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2s = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2_kself = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m2t = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3a_sh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3a_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3b = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_m3t = vec![vec![0u128; d_max + 1]; max_bits + 1];

    let mut s_dh_nf = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dh_sh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dh_u0 = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dh = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dtr = vec![vec![0u128; d_max + 1]; max_bits + 1];
    let mut s_dto = vec![vec![0u128; d_max + 1]; max_bits + 1];

    let s_ano = &norm_dp.s_ano;
    let s_a_u0 = &norm_dp.s_a_u0;
    let s_hsf1 = &norm_dp.s_hsf1;
    let s_a = &norm_dp.s_a;
    let s_l = &norm_dp.s_l;

    // Pass 1: Multi-binder X2[n][d][t].
    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);
        for d in 1..=d_lim {
            for t in 0..d {
                let mut x = u128::from(n == t + 2) + if n == t + 9 { 2 } else { 0 };
                if n >= 6 {
                    x += s_x2[n - 6][d][t];
                }
                if n >= t + 7 {
                    x += get_t(n - (t + 7), d);
                }
                if n >= 13 {
                    x += 2 * s_x2[n - 13][d][t];
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        x += s_x2[j][d][t] * get_t(n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        x += get_t(j, d) * s_x2[n - 10 - j][d][t];
                    }
                }
                s_x2[n][d][t] = x;
            }
        }
    }

    // Pass 2: Coupled DP for R_v6.
    for n in 2..=max_bits {
        let d_lim = (d_max - 1).min((max_bits - n) / 2 + 1);

        // Multi-binder B2_sh, B2_u0, B2_top, S6_sh, S6_sh_nh, S6_u0, S7.
        for d in 1..=d_lim {
            for t in 0..d {
                let mut b = s_b2_sh[n - 2][d + 1][t + 1];
                if t == 1 && n == 8 {
                    b += 1;
                }
                if n >= 6 {
                    b += s_b2_sh[n - 6][d][t];
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let x_l = if t == 1 {
                            s_x2[j][d][t].saturating_sub(u128::from(j == 3))
                        } else {
                            s_x2[j][d][t]
                        };
                        let m3b_rest_j =
                            s_m3b[j][d].saturating_sub(u128::from(j == 4) + u128::from(j == 11));
                        b += x_l * (s_x2[r][d][t] + s_b2_sh[r][d][t] + s_m2_sh[r][d]);
                        b += (s_m2_sh[j][d] + s_m3a_sh[j][d] + m3b_rest_j) * s_b2_sh[r][d][t];
                        b += s_m2_sh[j][d] * s_x2[r][d][t];
                        b += s_b2_sh[j][d][t] * get_t(r, d);
                    }
                }
                if n >= 13 {
                    b += s_b2_sh[n - 13][d][t];
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        b += s_b2_sh[j][d][t] * get_t(n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        b += get_t(j, d) * s_b2_sh[n - 10 - j][d][t];
                    }
                }
                s_b2_sh[n][d][t] = b;

                if d >= t + 2 {
                    let mut bu = s_b2_u0[n - 2][d + 1][t + 1];
                    if n >= 6 {
                        bu += s_b2_u0[n - 6][d][t];
                        for j in 2..=n - 4 {
                            let r = n - 2 - j;
                            let a_gt = if t == 0 {
                                s_ano[j][d][0]
                            } else {
                                u128::from(j >= t + 3 && j - 2 < d)
                            };
                            let m3b_rest_j = s_m3b[j][d]
                                .saturating_sub(u128::from(j == 4) + u128::from(j == 11));
                            bu += a_gt * (s_b2_sh[r][d][t] + s_b2_u0[r][d][t]);
                            bu += (s_x2[j][d][t] + s_m2_sh[j][d] + s_m3a_sh[j][d] + m3b_rest_j)
                                * s_b2_u0[r][d][t];
                            bu += s_b2_u0[j][d][t] * get_t(r, d);
                        }
                    }
                    if n >= 13 {
                        bu += s_b2_u0[n - 13][d][t];
                    }
                    if n >= 15 {
                        for j in 2..=n - 13 {
                            bu += s_b2_u0[j][d][t] * get_t(n - 11 - j, d);
                        }
                    }
                    if n >= 14 {
                        for j in 2..=n - 12 {
                            bu += get_t(j, d) * s_b2_u0[n - 10 - j][d][t];
                        }
                    }
                    s_b2_u0[n][d][t] = bu;
                }

                // 2D B2_top[n][d][t].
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
                let mut bt = s_b2_top[n - 2][d + 1][t + 1];
                if n >= 9 {
                    bt += vt_pair(n - 9);
                }
                if n >= t + 4 {
                    bt += s_m2t[n - (t + 4)][0];
                }
                if n >= 6 {
                    bt += s_b2_top[n - 6][d][t];
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        if t >= 1 && j - 2 < t {
                            bt += vt_pair(r);
                        }
                        let m3_top_no_k = s_m3t[j][0].saturating_sub(u128::from(j == 7))
                            + s_m3b[j][d].saturating_sub(u128::from(j == 4));
                        bt += s_ano[j][d][t] * s_b2_top[r][d][t];
                        bt += s_b2_top[j][d][t] * s_ano[r][d][t];
                        bt += m3_top_no_k * s_b2_top[r][d][t];
                    }
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        bt += s_b2_top[j][d][t] * get_t(n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        bt += get_t(j, d) * s_b2_top[n - 10 - j][d][t];
                    }
                }
                s_b2_top[n][d][t] = bt;

                // Expanded S6_sh[n][d][t] and S6_sh_nh[n][d][t].
                let mut s6_nh = if t == 0 {
                    let lam_v1 = if n >= 7 {
                        let r = n - 7;
                        get_t(r, d + 1).saturating_sub(u128::from(r == 2) + u128::from(r == 3))
                    } else {
                        0
                    };
                    lam_v1 + s_s6_sh_nh[n - 2][d + 1][1]
                } else {
                    s_s6_sh[n - 2][d + 1][t + 1]
                };
                if n >= 6 {
                    s6_nh += s_s6_sh[n - 6][d][t];
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let m3b_rest_j =
                            s_m3b[j][d].saturating_sub(u128::from(j == 4) + u128::from(j == 11));
                        s6_nh += s_s6_sh[j][d][t] * get_t(r, d);
                        s6_nh += (s_m2_sh[j][d] + s_m3a_sh[j][d] + m3b_rest_j) * s_s6_sh[r][d][t];
                    }
                }
                if n >= 13 {
                    s6_nh += s_s6_sh[n - 13][d][t];
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        s6_nh += s_s6_sh[j][d][t] * get_t(n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        s6_nh += get_t(j, d) * s_s6_sh[n - 10 - j][d][t];
                    }
                }
                s_s6_sh_nh[n][d][t] = s6_nh;

                let mut s6 = s6_nh;
                if n >= t + 4 {
                    let r = n - (t + 4);
                    s6 += s_s6_sh[r][d][t];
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
                        s6 += get_t(r - 8, d);
                    }
                }
                s_s6_sh[n][d][t] = s6;

                // S7[n][d][t].
                let mut s7 = u128::from(t >= 1 && n == t + 2) + s_s7[n - 2][d + 1][t + 1];
                if t >= 2 && n >= t + 4 {
                    s7 += s_ano[n - (t + 4)][d][t];
                }
                if n >= 6 {
                    s7 += s_s7[n - 6][d][t] + u128::from(t >= 1 && n - 6 == t + 2);
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        let s7_r = s_s7[r][d][t] + u128::from(r == t + 2);
                        let s7_r_app = s_s7[r][d][t] + u128::from(t >= 1 && r == t + 2);
                        let m3_no_i = s_m3t[j][0] + s_m3b[j][d].saturating_sub(u128::from(j == 4));
                        s7 += s_ano[j][d][t] * s7_r;
                        s7 += s_s7[j][d][t] * s_ano[r][d][t];
                        s7 += m3_no_i * s7_r_app;
                    }
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        let s7_j_app = s_s7[j][d][t] + u128::from(t >= 1 && j == t + 2);
                        s7 += s7_j_app * get_t(n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        let r = n - 10 - j;
                        let s7_r_app = s_s7[r][d][t] + u128::from(t >= 1 && r == t + 2);
                        s7 += get_t(j, d) * s7_r_app;
                    }
                }
                s_s7[n][d][t] = s7;
            }

            if d >= 2 {
                let mut su = if n >= 4 {
                    s_ano[n - 4][d][0] + s_s6_u0[n - 4][d]
                } else {
                    0
                };
                if n >= 6 {
                    su += s_s6_u0[n - 6][d];
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        su += s_ano[j][d][0] * (s_s6_sh[r][d][0] + s_s6_u0[r][d]);
                        su += s_s6_u0[j][d] * get_t(r, d);
                        let m3b_rest_j =
                            s_m3b[j][d].saturating_sub(u128::from(j == 4) + u128::from(j == 11));
                        su += (s_m2_sh[j][d] + s_m3a_sh[j][d] + m3b_rest_j) * s_s6_u0[r][d];
                    }
                }
                if n >= 13 {
                    su += s_s6_u0[n - 13][d];
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        su += s_s6_u0[j][d] * get_t(n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        su += get_t(j, d) * s_s6_u0[n - 10 - j][d];
                    }
                }
                s_s6_u0[n][d] = su;
            }
        }

        // Main depth 0..=d_lim.
        for d in 0..=d_lim {
            s_m2ki[n][d] = s_i17[n - 2][d + 1] + if n >= 9 { s_i17[n - 9][d] } else { 0 };
            let mut i17 = u128::from(n == 4)
                + (if n >= 6 { s_i17[n - 6][d] } else { 0 })
                + (if n >= 12 { s_i17[n - 12][d] } else { 0 })
                + if n >= 13 { s_i17[n - 13][d] } else { 0 };
            if n >= 6 {
                for j in 2..=n - 4 {
                    i17 += s_m2ki[j][d] * get_t(n - 2 - j, d);
                }
            }
            s_i17[n][d] = i17;

            let mut k2s = s_m2_sh[n - 2][d + 1]
                + (if n >= 9 { s_m2_sh[n - 9][d] } else { 0 })
                + (if n >= 6 { s_k2_sh[n - 6][d] } else { 0 })
                + (if n >= 12 { s_k2_sh[n - 12][d] } else { 0 })
                + if n >= 13 { s_k2_sh[n - 13][d] } else { 0 };
            if n >= 15 {
                for j in 2..=n - 13 {
                    k2s += s_k2_sh[j][d] * get_t(n - 11 - j, d);
                }
            }
            if n >= 14 {
                for j in 2..=n - 12 {
                    k2s += get_t(j, d) * s_k2_sh[n - 10 - j][d];
                }
            }
            s_k2_sh[n][d] = k2s;

            let mut m2i = (if n >= 6 { s_m2_sh[n - 6][d + 1] } else { 0 })
                + (if n >= 12 { s_m2_i[n - 12][d] } else { 0 })
                + if n >= 13 { s_m2_i[n - 13][d] } else { 0 };
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    m2i += s_m2_i[j - 2][d + 1] * get_t(r, d);
                    m2i += s_i17[j][d] * s_m2_i[r][d];
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    m2i += s_m2_i[j][d] * get_t(n - 11 - j, d);
                }
            }
            s_m2_i[n][d] = m2i;

            let mut m2s = s_b2_sh[n - 2][d + 1][0] + if n >= 12 { s_m2_sh[n - 12][d] } else { 0 };
            if n >= 13 {
                m2s += 2 * s_m2_sh[n - 13][d];
            }
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    m2s += s_k2_sh[j][d] * get_t(r, d);
                    m2s += s_i17[j][d] * s_m2_sh[r][d];
                    m2s += s_m2_i[j][d] * s_i17[r][d];
                }
            }
            s_m2_sh[n][d] = m2s;

            if d >= 1 {
                let mut k2u = (if n >= 9 { s_m2_u0[n - 9][d] } else { 0 })
                    + (if n >= 6 { s_k2_u0[n - 6][d] } else { 0 })
                    + (if n >= 12 { s_k2_u0[n - 12][d] } else { 0 })
                    + if n >= 13 { s_k2_u0[n - 13][d] } else { 0 };
                if n >= 15 {
                    for j in 2..=n - 13 {
                        k2u += s_k2_u0[j][d] * get_t(n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        k2u += get_t(j, d) * s_k2_u0[n - 10 - j][d];
                    }
                }
                s_k2_u0[n][d] = k2u;
                let mut m2u =
                    s_b2_u0[n - 2][d + 1][0] + if n >= 12 { s_m2_u0[n - 12][d] } else { 0 };
                if n >= 13 {
                    m2u += 2 * s_m2_u0[n - 13][d];
                }
                if n >= 6 {
                    for j in 2..=n - 4 {
                        let r = n - 2 - j;
                        m2u += s_k2_u0[j][d] * get_t(r, d);
                        m2u += s_i17[j][d] * s_m2_u0[r][d];
                    }
                }
                s_m2_u0[n][d] = m2u;
            }

            let mut m2sym = u128::from(n == 8)
                + (if n >= 12 { s_m2s[n - 12][d] } else { 0 })
                + if n >= 13 { s_m2s[n - 13][d] } else { 0 };
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    m2sym += s_m2s[j - 2][d + 1] * get_t(r, d);
                    m2sym += s_i17[j][d] * s_m2s[r][d];
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    m2sym += s_m2s[j][d] * get_t(n - 11 - j, d);
                }
            }
            s_m2s[n][d] = m2sym;

            let mut m2ks = (if n == 21 { 2 } else { 0 })
                + (if n >= 12 { s_m2_kself[n - 12][d] } else { 0 })
                + if n >= 13 { s_m2_kself[n - 13][d] } else { 0 };
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    m2ks += s_m2_kself[j - 2][d + 1] * get_t(r, d);
                    m2ks += s_i17[j][d] * s_m2_kself[r][d];
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    m2ks += s_m2_kself[j][d] * get_t(n - 11 - j, d);
                }
            }
            s_m2_kself[n][d] = m2ks;

            let mut m2t = s_b2_top[n - 2][d + 1][0]
                + (if n >= 12 { s_m2t[n - 12][d] } else { 0 })
                + if n >= 13 { s_m2t[n - 13][d] } else { 0 };
            if n >= 6 {
                m2t += s_m2t[n - 6][d];
                for j in 4..=n - 4 {
                    m2t += s_m2t[j - 2][0] * get_t(n - 2 - j, d);
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    m2t += s_m2t[j][d] * get_t(n - 11 - j, d);
                }
            }
            if n >= 14 {
                for j in 2..=n - 12 {
                    m2t += get_t(j, d) * s_m2t[n - 10 - j][d];
                }
            }
            s_m2t[n][d] = m2t;

            let mut m3as = s_s6_sh[n - 2][d + 1][0]
                + (if n >= 12 { s_m3a_sh[n - 12][d] } else { 0 })
                + if n >= 13 { s_m3a_sh[n - 13][d] } else { 0 };
            if n >= 6 {
                m3as += s_m3a_sh[n - 6][d];
                for j in 4..=n - 4 {
                    m3as += s_m3a_sh[j - 2][d + 1] * get_t(n - 2 - j, d);
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    m3as += s_m3a_sh[j][d] * get_t(n - 11 - j, d);
                }
            }
            if n >= 14 {
                for j in 2..=n - 12 {
                    m3as += get_t(j, d) * s_m3a_sh[n - 10 - j][d];
                }
            }
            s_m3a_sh[n][d] = m3as;

            if d >= 1 {
                let mut m3au = s_s6_u0[n - 2][d + 1]
                    + (if n >= 12 { s_m3a_u0[n - 12][d] } else { 0 })
                    + if n >= 13 { s_m3a_u0[n - 13][d] } else { 0 };
                if n >= 6 {
                    m3au += s_m3a_u0[n - 6][d];
                }
                if n >= 15 {
                    for j in 2..=n - 13 {
                        m3au += s_m3a_u0[j][d] * get_t(n - 11 - j, d);
                    }
                }
                if n >= 14 {
                    for j in 2..=n - 12 {
                        m3au += get_t(j, d) * s_m3a_u0[n - 10 - j][d];
                    }
                }
                s_m3a_u0[n][d] = m3au;
            }

            let mut m3b = u128::from(n == 4)
                + u128::from(n == 10)
                + u128::from(n == 11)
                + (if n >= 12 { s_m3b[n - 12][d] } else { 0 })
                + if n >= 13 { s_m3b[n - 13][d] } else { 0 };
            if n >= 6 {
                m3b += s_m3b[n - 6][d];
                for j in 4..=n - 4 {
                    m3b += s_m3b[j - 2][d + 1] * get_t(n - 2 - j, d);
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    m3b += s_m3b[j][d] * get_t(n - 11 - j, d);
                }
            }
            if n >= 14 {
                for j in 2..=n - 12 {
                    m3b += get_t(j, d) * s_m3b[n - 10 - j][d];
                }
            }
            s_m3b[n][d] = m3b;

            let mut m3t = s_s7[n - 2][d + 1][0]
                + (if n >= 12 { s_m3t[n - 12][d] } else { 0 })
                + if n >= 13 { s_m3t[n - 13][d] } else { 0 };
            if n >= 6 {
                m3t += s_m3t[n - 6][d];
                for j in 4..=n - 4 {
                    m3t += s_m3t[j - 2][0] * get_t(n - 2 - j, d);
                }
            }
            if n >= 15 {
                for j in 2..=n - 13 {
                    m3t += s_m3t[j][d] * get_t(n - 11 - j, d);
                }
            }
            if n >= 14 {
                for j in 2..=n - 12 {
                    m3t += get_t(j, d) * s_m3t[n - 10 - j][d];
                }
            }
            s_m3t[n][d] = m3t;

            // Binder helper functions at depth d (all Γ_none-valid except f_50/f_51).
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
                        v += s_i17[a][d + 1] * (s_m2_sh[b][d + 1] + s_dh_nf[b][d + 1]);
                        v += s_m2_sh[a][d + 1] * s_i17[b][d + 1];
                    }
                }
                v
            };
            let m40_at = |j: usize| -> u128 {
                if j < 15 {
                    return 0;
                }
                let t_len = j - 13;
                let r_part = u128::from(t_len == 8)
                    + u128::from(t_len == 9)
                    + s_m2_sh[t_len][d + 1]
                    + s_dh_nf[t_len][d + 1]
                    + if t_len == 15 { 2 } else { 0 }
                    + s_m2_kself[t_len][d + 1];
                let l_part = u128::from(t_len == 8)
                    + s_m2s[t_len][d + 1]
                    + s_dh_nf[t_len][d + 1]
                    + if t_len == 15 { 2 } else { 0 }
                    + s_m2_kself[t_len][d + 1];
                r_part + l_part
            };

            // 3-tier D_hered: dh_nf[n][d] (Γ_none), dh_sh[n][d] (Var(0):none, d>=2), dh_u0[n][d] (AllZero, d>=1).
            let mut dnf = s_dh_nf[n - 2][d + 1];
            if n >= 6 {
                for j in 2..=n - 4 {
                    let r = n - 2 - j;
                    dnf += s_dh_nf[j][d] * get_t(r, d);
                    dnf += s_m2_sh[j][d] * (s_m2_sh[r][d] + s_dh_nf[r][d]);
                    dnf += (s_m3a_sh[j][d] + s_m3b[j][d]) * s_dh_nf[r][d];
                    let lam_dh_j = (if j >= 6 { s_dh_nf[j - 6][d + 1] } else { 0 })
                        + if j >= 13 { s_dh_nf[j - 13][d] } else { 0 };
                    dnf +=
                        lam_dh_j * (s_m2_sh[r][d] + s_dh_nf[r][d] + s_m3a_sh[r][d] + s_m3b[r][d]);
                    dnf += f46_at(j) * s_i17[r][d];
                    dnf += f48_at(j) * s_k2_sh[r][d];
                    dnf += f55_at(j) * s_m2_i[r][d];
                    let m38_j = if j == 15 { 2 } else { 0 };
                    let m38_r = if r == 15 { 2 } else { 0 };
                    dnf += (m38_j + m40_at(j)) * s_m2s[r][d];
                    dnf += (s_m2s[j][d] + m38_j) * m38_r;
                    dnf += s_m2_kself[j][d] * (s_m2_kself[r][d] + s_m2s[r][d] + m38_r);
                    dnf += (s_m2s[j][d] + m38_j) * s_m2_kself[r][d];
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
                        v += s_dh_sh[j][d] * get_t(r, d);
                        v += s_ano[j][d][0] * (s_dh_nf[r][d] + s_dh_sh[r][d] + s_dto[r][0]);
                        v += s_m2_sh[j][d] * s_dh_sh[r][d];
                        v += (s_m3a_sh[j][d] + s_m3b[j][d]) * s_dh_sh[r][d];
                        let lam_dh_j = (if j >= 6 { s_dh_nf[j - 6][d + 1] } else { 0 })
                            + if j >= 13 { s_dh_nf[j - 13][d] } else { 0 };
                        v += lam_dh_j * s_dh_sh[r][d];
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
                        v += s_dh_u0[j][d] * get_t(r, d);
                        v += s_a_u0[j][d] * dt_r;
                        v += s_ano[j][d][0] * s_dh_u0[r][d];
                        v += s_m2_sh[j][d] * (s_m2_u0[r][d] + s_dh_u0[r][d]);
                        v += s_m2_u0[j][d] * (m2_r + s_dh[r][d]);
                        v += (s_m3a_sh[j][d] + s_m3b[j][d]) * s_dh_u0[r][d];
                        v += s_m3a_u0[j][d] * s_dh[r][d];
                        let lam_dh_j = (if j >= 6 { s_dh_nf[j - 6][d + 1] } else { 0 })
                            + if j >= 13 { s_dh_nf[j - 13][d] } else { 0 };
                        v += lam_dh_j * (s_m2_u0[r][d] + s_dh_u0[r][d] + s_m3a_u0[r][d]);
                        v += f48_at(j) * s_k2_u0[r][d];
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
                    dtr += m3t_no_k * dt_r;
                    dtr += s_m3b[j][d] * s_dto[r][d];
                    dtr += s_m2t[j][d] * (m2_r + s_m2t[r][d] + s_dh[r][d]);
                    dtr += s_m2s[j][d] * s_m2t[r][d];
                    let lam_dh_j = (if j >= 6 { s_dh_nf[j - 6][d + 1] } else { 0 })
                        + if j >= 13 { s_dh_nf[j - 13][d] } else { 0 };
                    dtr += lam_dh_j * s_m3t[r][d];
                    let lam_dto_j = (if j >= 6 { s_dto[j - 6][0] } else { 0 })
                        + if j >= 13 { s_dto[j - 13][0] } else { 0 };
                    dtr += lam_dto_j * (s_m3t[r][d] + s_m3b[r][d]);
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
