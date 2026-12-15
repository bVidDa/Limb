//! Pass 2 parametric 6-mode solver (`Q0.128` floor) for `omega_norm`.

use super::{Grid, Pass1Grids};
use crate::omega::{q128_mul_floor, q128_pow2_neg};

/// Parametric Pass-2 substitution mode for `Var(t)`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Mode {
    /// Arbitrary normalizing argument `u ∈ H[d]`.
    Na,
    /// Identity combinator `u →* I = Lam(Var(0))`.
    I,
    /// Erasing lambda `u →* Lam(c)` (`¬ FreeIn 0 c`, `c ∈ L_no`).
    K,
    /// `K_I = Lam(Lam(Var(0)))` (`App(K_I, T) →* I`).
    Ki,
    /// `K = Lam(Lam(Var(1)))` (`App(App(K, x), T) →* x`).
    Kcomb,
    /// 1-argument-safe lambda `u →* Lam(b)` (`b ∈ H_na[d+1][0] \ {Var(0)}`).
    One,
}

pub(super) struct ModeGrids {
    pub a: Grid,
    pub v: Grid,
    pub v_rest: Grid,
    pub l: Grid,
}

/// Pass 2: Parametric 6-mode solver `m ∈ {Na, I, K, Ki, Kcomb, One}` with `K_vt` erasing,
/// 2-argument `K`/`K_I`, `App(L_other, A_all)`, and Theorem T2 inside every mode.
pub(super) fn solve_mode_q128(
    d_max: usize,
    mode: Mode,
    k_no: &[Vec<u128>],
    k_vt: &[Vec<u128>],
    p1: &Pass1Grids,
    l_cl0: u128,
    hna1_ext_in: u128,
) -> ModeGrids {
    let mut a_m = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut a_m_t2 = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut v_m = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut v_rest = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut i_sub = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut e_sub = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut ea_sub = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut ki_sub = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_m_other = vec![vec![0u128; d_max + 1]; d_max + 1];
    let mut l_m = vec![vec![0u128; d_max + 1]; d_max + 1];
    let var0 = q128_pow2_neg(2);
    let ki_body = q128_pow2_neg(4);
    let k_body = q128_pow2_neg(5);
    let l_cl_no_i = l_cl0.saturating_sub(ki_body);
    let l_cl_plus_k = l_cl0 + k_body;

    for _ in 0..240 {
        let hna1_ext = if mode == Mode::Na {
            (v_m[1][0] + l_m[1][0]).saturating_sub(k_body)
        } else {
            hna1_ext_in
        };
        for d in (1..d_max).rev() {
            let v_dp1 = (1u128 << 127) - (1u128 << (127 - (d + 1)));
            for t in 0..d {
                let var_t = q128_pow2_neg(t + 2);
                let var_tp1 = q128_pow2_neg(t + 3);
                let v_non0 = v_dp1 - var0 - var_tp1;
                let an_c = p1.a_no[d][t];
                let ln_c = p1.l_no[d][t];
                let lno_o = p1.l_no_other[d][t];
                let kn_c = k_no[d][t];
                let kvt_c = k_vt[d][t];
                let kt_c = kn_c + kvt_c;
                let am_c = a_m[d][t];
                let vm_c = v_m[d][t];
                let lm_c = l_m[d][t];
                let lmo_c = l_m_other[d][t];
                let h_u = am_c + vm_c + lm_c + var_t;
                let h_all = an_c + ln_c + h_u;
                let a_all = an_c + am_c;
                let v_plus_vt = vm_c + var_t;

                let an_u = p1.a_no[d + 1][t + 1];
                let an_u_t2 = p1.a_no_t2[d + 1][t + 1];
                let ln_u = p1.l_no[d + 1][t + 1];
                let kn_u = k_no[d + 1][t + 1];
                let kvt_u = k_vt[d + 1][t + 1];
                let kt_u = kn_u + kvt_u;
                let am_u = a_m[d + 1][t + 1];
                let am_u_t2 = a_m_t2[d + 1][t + 1];
                let vm_u = v_m[d + 1][t + 1];
                let lm_u = l_m[d + 1][t + 1];
                let h_u_up = am_u + vm_u + lm_u + var_tp1;

                // Erasing lambda arguments inside Pass 2 (avoiding Var(t) vs using Var(t)).
                let arg_ano_no = if d + 1 < d_max { v_non0 >> 2 } else { 0 } + (an_c >> 9);
                let arg_lno_no = if d + 1 < d_max { l_cl0 >> 2 } else { 0 } + (ln_c >> 9);
                let arg_ano_m = am_c >> 9;
                let arg_ano_all = arg_ano_no + arg_ano_m;
                let arg_lno_lm = lm_c >> 9;
                let arg_lno_vm = v_plus_vt >> 9;
                let ln_u_t2 = ln_u.saturating_sub(l_cl_plus_k);

                // Split App(A_no, H_u) into App(Var(0), H_u) (excluded from A_m_t2 at t>=1) + rest.
                let an_no_v0 = if t >= 1 {
                    an_c.saturating_sub(var0)
                } else {
                    an_c
                };
                let app_v0_hu = if t >= 1 { h_u >> 4 } else { 0 };
                let app_an_hu_rest = q128_mul_floor(an_no_v0, h_u) >> 2;

                let lm_no_arg = lm_c.saturating_sub(arg_ano_m);
                let kt_no_a = kt_c.saturating_sub(a_all + arg_ano_all);
                let hi1_un = (a_m[1][0] + v_m[1][0] + l_m[1][0])
                    .saturating_sub(hna1_ext_in + k_body + q128_pow2_neg(6));
                let hk1_un =
                    (a_m[1][0] + v_rest[1][0] + l_m[1][0]).saturating_sub(hna1_ext_in + k_body);
                let mode_lmo_extra = if d + 2 <= d_max {
                    match mode {
                        Mode::I => q128_mul_floor(hi1_un, i_sub[d][t] + var_t) >> 4,
                        Mode::K => hk1_un >> (t + 6),
                        Mode::One => hi1_un >> (t + 6),
                        _ => 0,
                    }
                } else {
                    0
                };
                let lmo_next = (lm_c >> 6)
                    + mode_lmo_extra
                    + if d + 1 < d_max {
                        (q128_mul_floor(l_cl_no_i, kvt_c) >> 4)
                            + (q128_mul_floor(ln_u_t2, am_c + arg_ano_m) >> 4)
                            + (q128_mul_floor(lm_u, a_all + arg_ano_all) >> 4)
                            + (q128_mul_floor(hna1_ext, lm_no_arg + v_plus_vt) >> 4)
                            + (q128_mul_floor(kvt_u, arg_lno_no) >> 8)
                            + (q128_mul_floor(kt_u, arg_lno_lm) >> 8)
                            + (if d + 2 <= d_max {
                                kt_no_a >> (t + 10)
                            } else {
                                0
                            })
                            + (if d + 2 <= d_max {
                                kt_no_a >> (t + 13)
                            } else {
                                0
                            })
                    } else {
                        0
                    }
                    + (q128_mul_floor(ln_c, kvt_c) >> 11)
                    + (q128_mul_floor(lm_c, kt_c) >> 11)
                    + (q128_mul_floor(kvt_c, ln_c) >> 10)
                    + (q128_mul_floor(kt_c, lm_c) >> 10)
                    + (q128_mul_floor(lno_o, am_c + arg_ano_m) >> 2)
                    + (q128_mul_floor(lmo_c, a_all + arg_ano_all) >> 2);
                let lm_next = (h_u_up >> 2) + (h_u >> 9) + (kvt_c >> 8) + lmo_next;

                let am_t2_common = app_an_hu_rest
                    + (q128_mul_floor(am_c, h_all) >> 2)
                    + if d + 1 < d_max {
                        (q128_mul_floor(v_non0, kvt_c) >> 4)
                            + (q128_mul_floor(an_u.saturating_sub(v_non0), am_c) >> 4)
                            + (q128_mul_floor(am_u, a_all) >> 4)
                            + (q128_mul_floor(an_u_t2, arg_ano_m) >> 4)
                            + (q128_mul_floor(am_u_t2, arg_ano_all) >> 4)
                            + (q128_mul_floor(kvt_u, arg_ano_no) >> 8)
                            + (q128_mul_floor(kt_u, arg_ano_m) >> 8)
                    } else {
                        0
                    }
                    + (q128_mul_floor(an_c, kvt_c) >> 11)
                    + (q128_mul_floor(am_c, kt_c) >> 11)
                    + (q128_mul_floor(kvt_c, an_c) >> 10)
                    + (q128_mul_floor(kt_c, am_c) >> 10);
                let am_common = app_v0_hu + am_t2_common;

                let vm_t2_extra = if d + 1 < d_max {
                    (q128_mul_floor(kt_u, arg_lno_vm) >> 8) + (kt_u >> (t + 13))
                } else {
                    0
                };

                if mode == Mode::I {
                    let ii_c = i_sub[d][t];
                    let ea_c = ea_sub[d][t];
                    let el_c = e_sub[d][t];
                    let ki_c = ki_sub[d][t];
                    let vo_c = vm_c.saturating_sub(ii_c + ea_c + el_c + ki_c);
                    let ii_u = i_sub[d + 1][t + 1];
                    let vo_u = vm_u.saturating_sub(ii_u);
                    let i_plus_vt = ii_c + var_t;
                    let i_no_c = if d + 1 < d_max { q128_pow2_neg(4) } else { 0 } + (kn_c >> 8);
                    let ki_comb = if d + 2 <= d_max { q128_pow2_neg(6) } else { 0 };
                    let lcl_no_i_lam = if d + 1 < d_max { l_cl_no_i >> 2 } else { 0 };
                    let el_arg = lcl_no_i_lam + ((ln_c + lm_c + v_plus_vt) >> 9);
                    let ea_arg = arg_ano_all;
                    let ln_rest = ln_c
                        .saturating_sub(i_no_c + ki_comb + lcl_no_i_lam + arg_ano_no + (ln_c >> 9));
                    let lm_rest = lm_c.saturating_sub(arg_ano_m + ((lm_c + v_plus_vt) >> 9));

                    let app_ip_a =
                        (q128_mul_floor(i_plus_vt, a_all) >> 2) + (q128_mul_floor(ea_c, kt_c) >> 2);
                    let am_next = app_ip_a + am_common;
                    let am_t2_next = app_ip_a + am_t2_common;
                    let ii_next = (q128_mul_floor(i_plus_vt, i_plus_vt + i_no_c) >> 2)
                        + (q128_mul_floor(ki_c, kt_c) >> 2)
                        + (i_plus_vt >> 6)
                        + if d + 2 <= d_max {
                            (i_plus_vt >> 10) + (kt_no_a >> (t + 13))
                        } else {
                            0
                        }
                        + if d + 1 < d_max {
                            (kt_c >> (t + 7))
                                + (kt_no_a >> (2 * t + 12))
                                + (q128_mul_floor(ii_u, a_all) >> 4)
                                + (q128_mul_floor(kt_u, i_plus_vt >> 9) >> 8)
                                + (kt_u >> (t + 13))
                        } else {
                            0
                        }
                        + (q128_mul_floor(i_plus_vt, kt_c) >> 11)
                        + (q128_mul_floor(kt_c, i_plus_vt) >> 10);
                    let ea_next = q128_mul_floor(i_plus_vt, ea_arg) >> 2;
                    let ki_next = q128_mul_floor(i_plus_vt, ki_comb) >> 2;
                    let el_next = q128_mul_floor(i_plus_vt, el_arg) >> 2;
                    let vo_next =
                        (q128_mul_floor(i_plus_vt, vm_c.saturating_sub(ii_c) + ln_rest + lm_rest)
                            >> 2)
                            + (q128_mul_floor(el_c, kt_c) >> 2)
                            + (q128_mul_floor(vo_c, a_all + arg_ano_all) >> 2)
                            + (vm_c.saturating_sub(ii_c) >> 6)
                            + if d + 1 < d_max {
                                (q128_mul_floor(l_cl0, kt_no_a) >> (t + 9))
                                    + (q128_mul_floor(vo_u, a_all) >> 4)
                                    + (q128_mul_floor(vm_u, arg_ano_all) >> 4)
                                    + (q128_mul_floor(kt_u, vm_c.saturating_sub(ii_c) >> 9) >> 8)
                            } else {
                                0
                            }
                            + (q128_mul_floor(vm_c.saturating_sub(ii_c), kt_c) >> 11)
                            + (q128_mul_floor(kt_c, vm_c.saturating_sub(ii_c)) >> 10);

                    a_m[d][t] = am_next;
                    a_m_t2[d][t] = am_t2_next;
                    i_sub[d][t] = ii_next;
                    ea_sub[d][t] = ea_next;
                    e_sub[d][t] = el_next;
                    ki_sub[d][t] = ki_next;
                    v_m[d][t] = ii_next + ea_next + el_next + ki_next + vo_next;
                    l_m_other[d][t] = lmo_next;
                    l_m[d][t] = lm_next;
                    continue;
                }

                if mode == Mode::Ki {
                    let ii_c = i_sub[d][t];
                    let vo_c = vm_c.saturating_sub(ii_c);
                    let ii_u = i_sub[d + 1][t + 1];
                    let vo_u = vm_u.saturating_sub(ii_u);
                    let i_no_c = if d + 1 < d_max { q128_pow2_neg(4) } else { 0 } + (kn_c >> 8);
                    let ln_no_i = ln_c.saturating_sub(i_no_c);
                    let v0_v = kt_c >> (t + 4);

                    let app_ii_a = q128_mul_floor(ii_c, a_all) >> 2;
                    let am_next = app_ii_a + am_common;
                    let am_t2_next = app_ii_a + am_t2_common;
                    let ii_rest = (q128_mul_floor(ii_c, ii_c + i_no_c) >> 2)
                        + (ii_c >> 6)
                        + if d + 2 <= d_max { ii_c >> 10 } else { 0 }
                        + if d + 1 < d_max {
                            (q128_mul_floor(ii_u, a_all) >> 4)
                                + (q128_mul_floor(kt_u, ii_c >> 9) >> 8)
                                + (kt_u >> (t + 10))
                        } else {
                            0
                        }
                        + (q128_mul_floor(ii_c, kt_c) >> 11)
                        + (q128_mul_floor(kt_c, ii_c) >> 10);
                    let vo_next = (q128_mul_floor(ii_c, vo_c + var_t + ln_no_i + lm_c) >> 2)
                        + (q128_mul_floor(vo_c, a_all + arg_ano_all) >> 2)
                        + ((vo_c + var_t) >> 6)
                        + if d + 1 < d_max {
                            (kt_c >> (t + 7))
                                + (q128_mul_floor(vo_u, a_all) >> 4)
                                + (q128_mul_floor(vm_u, arg_ano_all) >> 4)
                                + (q128_mul_floor(kt_u, (vo_c + var_t) >> 9) >> 8)
                                + (kt_u >> (t + 13))
                        } else {
                            0
                        }
                        + (q128_mul_floor(vo_c + var_t, kt_c) >> 11)
                        + (q128_mul_floor(kt_c, vo_c + var_t) >> 10);

                    a_m[d][t] = am_next;
                    a_m_t2[d][t] = am_t2_next;
                    i_sub[d][t] = v0_v + ii_rest;
                    v_rest[d][t] = ii_rest + vo_next;
                    v_m[d][t] = v0_v + ii_rest + vo_next;
                    l_m_other[d][t] = lmo_next;
                    l_m[d][t] = lm_next;
                    continue;
                }

                if mode == Mode::Kcomb {
                    let ka_c = i_sub[d][t];
                    let kr_c = h_all.saturating_sub(a_all) >> (t + 4);
                    let k_app_all = ka_c + kr_c;
                    let vo_c = vm_c.saturating_sub(k_app_all);
                    let app_ka_t = q128_mul_floor(ka_c, kt_c) >> 2;
                    let am_next = app_ka_t + am_common;
                    let am_t2_next = app_ka_t + am_t2_common;
                    let vr_next = (q128_mul_floor(kr_c, kt_c) >> 2)
                        + (q128_mul_floor(vo_c, a_all + arg_ano_all) >> 2)
                        + (v_plus_vt >> 6)
                        + if d + 2 <= d_max {
                            q128_pow2_neg(t + 12)
                        } else {
                            0
                        }
                        + if d + 1 < d_max {
                            (kt_c >> (t + 7)) + (q128_mul_floor(vm_u, a_all + arg_ano_all) >> 4)
                        } else {
                            0
                        }
                        + vm_t2_extra
                        + (q128_mul_floor(v_plus_vt, kt_c) >> 11)
                        + (q128_mul_floor(kt_c, v_plus_vt) >> 10);
                    let ka_next = a_all >> (t + 4);
                    let v0_v = h_all >> (t + 4);

                    a_m[d][t] = am_next;
                    a_m_t2[d][t] = am_t2_next;
                    i_sub[d][t] = ka_next;
                    v_rest[d][t] = vr_next;
                    v_m[d][t] = v0_v + vr_next;
                    l_m_other[d][t] = lmo_next;
                    l_m[d][t] = lm_next;
                    continue;
                }

                let v0_to_v = match mode {
                    Mode::Na => a_all >> (t + 4),
                    Mode::K => kt_c >> (t + 4),
                    Mode::One => h_all >> (t + 4),
                    Mode::I | Mode::Ki | Mode::Kcomb => unreachable!(),
                };
                let mode_extra_vr = match mode {
                    Mode::Na if d + 2 <= d_max => kt_no_a >> (t + 13),
                    Mode::K if d + 2 <= d_max => {
                        (kt_u >> (t + 10))
                            + q128_pow2_neg(t + 12)
                            + (kt_no_a >> (t + 13))
                            + (kt_no_a >> (2 * t + 12))
                            + (q128_mul_floor(l_cl0, kt_no_a) >> (t + 9))
                    }
                    Mode::K if d + 1 < d_max => kt_u >> (t + 10),
                    Mode::One if d + 2 <= d_max => {
                        q128_pow2_neg(t + 12)
                            + (kt_no_a >> (t + 13))
                            + (kt_no_a >> (2 * t + 12))
                            + (q128_mul_floor(l_cl0, kt_no_a) >> (t + 9))
                    }
                    _ => 0,
                };

                let vr_next = (q128_mul_floor(vm_c, a_all + arg_ano_all) >> 2)
                    + (v_plus_vt >> 6)
                    + mode_extra_vr
                    + if d + 1 < d_max {
                        (kt_c >> (t + 7)) + (q128_mul_floor(vm_u, a_all + arg_ano_all) >> 4)
                    } else {
                        0
                    }
                    + vm_t2_extra
                    + (q128_mul_floor(v_plus_vt, kt_c) >> 11)
                    + (q128_mul_floor(kt_c, v_plus_vt) >> 10);

                a_m[d][t] = am_common;
                a_m_t2[d][t] = am_t2_common;
                v_rest[d][t] = vr_next;
                v_m[d][t] = v0_to_v + vr_next;
                l_m_other[d][t] = lmo_next;
                l_m[d][t] = lm_next;
            }
        }
    }
    ModeGrids {
        a: a_m,
        v: v_m,
        v_rest,
        l: l_m,
    }
}
