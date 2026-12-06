"""
Module 7: E8 Lattice VOA Character j(tau)^(1/3), Ramanujan Differential System,
Self-Dual Fixed Point tau_0 = i, Golden-Pi Modular Perturbation, Rogers-Ramanujan
Continued Fraction, and Arithmetic Modular Congruences.

Proves and verifies symbolically and to 50+ digits via mpmath:
  1. Exact q-series through q^25 for the E8 lattice VOA character
         ch_{V_{E8}}(tau) = E_4(tau)/eta(tau)^8 = q^(-1/3)(1 + 248 q + 4124 q^2 + ...)
     and exact cube identity ch_{V_{E8}}(tau)^3 = E_4(tau)^3 / Delta(tau) = j(tau).
  2. Exact SL(2,Z) transformation laws: S-invariance ch(-1/tau) = ch(tau) and
     T-triality phase ch(tau+1) = exp(-2*pi*i/3) ch(tau) = exp(-16*i*(pi/24)) ch(tau).
  3. 50-digit Chowla-Selberg evaluations at tau = i (E_6(i) = 0, E_2(i) = 3/pi,
     eta(i) = Gamma(1/4)/(2 pi^(3/4)), E_4(i) = 12 eta(i)^8, ch(i) = 12, j(i) = 1728)
     and at tau = rho = exp(2*pi*i/3) (E_4(rho) = ch(rho) = j(rho) = 0).
  4. Exact cancellation of quasi-modular E_2(tau) in the VOA thermal energy
     U(beta) = -d/dbeta ln ch_{V}(i*beta/(2*pi)) = -(1/3) E_6 / E_4, giving
     U(infty) = -1/3, U(2*pi) = 0, and C_V(2*pi) = (2*pi^2/3) E_4(i) = Gamma(1/4)^8/(32 pi^4).
  5. Exact q-series verification of Ramanujan's differential system
     D(E_2) = (E_2^2 - E_4)/12, D(E_4) = (E_2 E_4 - E_6)/3, D(E_6) = (E_2 E_6 - E_4^2)/2,
     exact derivatives at tau_0 = i, and 50-digit audit of the Golden-Pi nome
     q_phi = exp(-2*pi_phi) including logarithmic vs. linear O(delta_phi^2) coefficients.
  6. 50-digit verification of the Rogers-Ramanujan continued fraction
     R(e^(-2*pi)) = sqrt(phi + 2) - phi and R(tau)^(-5) - 11 - R(tau)^5 = (eta(tau)/eta(5*tau))^6.
  7. Exact q-series proof of E_4^3 - E_12 = (432000/691) Delta(tau), Ramanujan's
     congruence tau(n) == sigma_11(n) (mod 691), and partition congruences
     p(5k+4) == 0 (mod 5), p(7k+5) == 0 (mod 7), p(11k+6) == 0 (mod 11).
"""

from __future__ import annotations

from typing import Dict, List

import mpmath as mp
import sympy as sp


def _sigma_k(n: int, k: int) -> int:
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def _poly_mul(a: List[sp.Expr], b: List[sp.Expr], deg: int) -> List[sp.Expr]:
    out = [sp.Integer(0)] * (deg + 1)
    for i in range(deg + 1):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(deg + 1 - i):
            out[i + j] += ai * b[j]
    return out


def _poly_pow(a: List[sp.Expr], p: int, deg: int) -> List[sp.Expr]:
    res = [sp.Integer(1)] + [sp.Integer(0)] * deg
    base = list(a)
    while p > 0:
        if p & 1:
            res = _poly_mul(res, base, deg)
        base = _poly_mul(base, base, deg)
        p >>= 1
    return res


def _poly_inv(a: List[sp.Expr], deg: int) -> List[sp.Expr]:
    inv = [sp.Integer(0)] * (deg + 1)
    inv[0] = sp.Integer(1)
    for n in range(1, deg + 1):
        inv[n] = -sum(a[k] * inv[n - k] for k in range(1, n + 1))
    return inv


def _eval_modular_mp(q: mp.mpc | mp.mpf, terms: int = 80):
    s2 = mp.mpc(1) if isinstance(q, mp.mpc) else mp.mpf(1)
    s4 = s2
    s6 = s2
    prod_e = s2
    for n in range(1, terms + 1):
        qn = q ** n
        denom = 1 - qn
        prod_e *= denom
        s2 -= 24 * n * qn / denom
        s4 += 240 * (n ** 3) * qn / denom
        s6 -= 504 * (n ** 5) * qn / denom
    eta_val = (q ** (mp.mpf(1) / 24)) * prod_e
    delta_val = eta_val ** 24
    ch_val = s4 / (eta_val ** 8)
    j_val = (s4 ** 3) / delta_val
    return s2, s4, s6, eta_val, delta_val, ch_val, j_val


def _rogers_ramanujan_mp(q: mp.mpf, depth: int = 120) -> mp.mpf:
    val = mp.mpf(1)
    for k in range(depth, 0, -1):
        val = 1 + (q ** k) / val
    return (q ** (mp.mpf(1) / 5)) / val


def verify_voa_character_and_fixed_points(order: int = 25) -> Dict:
    """Verify VOA character q-series, cube=j(tau), SL(2,Z) laws, and 50-digit fixed points."""
    N = order
    E2 = [sp.Integer(1)] + [sp.Integer(-24 * _sigma_k(n, 1)) for n in range(1, N + 1)]
    E4 = [sp.Integer(1)] + [sp.Integer(240 * _sigma_k(n, 3)) for n in range(1, N + 1)]
    E6 = [sp.Integer(1)] + [sp.Integer(-504 * _sigma_k(n, 5)) for n in range(1, N + 1)]

    euler = [sp.Integer(1)] + [sp.Integer(0)] * N
    for m in range(1, N + 1):
        for k in range(N, m - 1, -1):
            euler[k] -= euler[k - m]

    eta8_no_q = _poly_pow(euler, 8, N)
    eta24_no_q = _poly_pow(euler, 24, N)
    ch_V = _poly_mul(E4, _poly_inv(eta8_no_q, N), N)
    E4_cubed = _poly_pow(E4, 3, N)
    j_shifted = _poly_mul(E4_cubed, _poly_inv(eta24_no_q, N), N)
    ch_V_cubed_eq_j = _poly_pow(ch_V, 3, N) == j_shifted

    # Exact symbolic quasi-modular E2 cancellation in U(beta) = q d/dq ln(E4 / eta^8)
    E2_s, E4_s, E6_s = sp.symbols("E2 E4 E6")
    # q d/dq ln(E4) = (E2*E4 - E6)/(3*E4); q d/dq ln(eta^8) = 8*(E2/24) = E2/3
    U_sym = sp.simplify((E2_s * E4_s - E6_s) / (3 * E4_s) - E2_s / 3)
    e2_cancels_exact = sp.simplify(U_sym + E6_s / (3 * E4_s)) == 0

    # 50-digit fixed points tau = i and tau = rho = exp(2*pi*i/3)
    mp.mp.dps = 60
    q0 = mp.exp(-2 * mp.pi)
    e2_i, e4_i, e6_i, eta_i, del_i, ch_i, j_i = _eval_modular_mp(q0, terms=80)
    eta_i_cs = mp.gamma(mp.mpf(1) / 4) / (2 * mp.pi ** (mp.mpf(3) / 4))
    e4_i_cs = 3 * (mp.gamma(mp.mpf(1) / 4) ** 8) / (64 * mp.pi ** 6)
    cv_2pi_exact = (mp.gamma(mp.mpf(1) / 4) ** 8) / (32 * mp.pi ** 4)
    cv_2pi_from_e4 = (2 * mp.pi ** 2 / 3) * e4_i

    err_E6_i = float(abs(e6_i))
    err_E2_i = float(abs(e2_i - 3 / mp.pi))
    err_eta_i = float(abs(eta_i - eta_i_cs))
    err_E4_12eta8 = float(abs(e4_i - 12 * eta_i ** 8))
    err_E4_cs = float(abs(e4_i - e4_i_cs))
    err_ch_i = float(abs(ch_i - 12))
    err_j_i = float(abs(j_i - 1728))
    err_cv_2pi = float(abs(cv_2pi_from_e4 - cv_2pi_exact))

    # Triality fixed point tau = rho = exp(2*pi*i/3)
    rho = mp.exp(2 * mp.pi * 1j / 3)
    q_rho = mp.exp(2 * mp.pi * 1j * rho)
    _, e4_rho, _, _, _, ch_rho, j_rho = _eval_modular_mp(q_rho, terms=80)
    err_E4_rho = float(abs(e4_rho))
    err_ch_rho = float(abs(ch_rho))

    # Verify S-invariance and T-triality phase numerically at generic tau = 0.27 + 1.13i
    tau_g = mp.mpc("0.27", "1.13")
    q_g = mp.exp(2 * mp.pi * 1j * tau_g)
    q_Sg = mp.exp(2 * mp.pi * 1j * (-1 / tau_g))
    q_Tg = mp.exp(2 * mp.pi * 1j * (tau_g + 1))
    _, _, _, _, _, ch_g, _ = _eval_modular_mp(q_g, terms=80)
    _, _, _, _, _, ch_Sg, _ = _eval_modular_mp(q_Sg, terms=80)
    # Note: for tau+1, q^{1/24} shifts by exp(2*pi*i/24), so ch_V(tau+1) = exp(-8*2*pi*i/24) * ch_V(tau)
    # Evaluate directly with explicit tau -> tau+1 exponent in eta
    def ch_of_tau(tau_val: mp.mpc, terms: int = 80) -> mp.mpc:
        qv = mp.exp(2 * mp.pi * 1j * tau_val)
        s4v = mp.mpc(1)
        pe = mp.mpc(1)
        for n in range(1, terms + 1):
            qn = qv ** n
            pe *= 1 - qn
            s4v += 240 * (n ** 3) * qn / (1 - qn)
        etav = mp.exp(2 * mp.pi * 1j * tau_val / 24) * pe
        return s4v / (etav ** 8)

    ch_tau = ch_of_tau(tau_g)
    ch_Stau = ch_of_tau(-1 / tau_g)
    ch_Ttau = ch_of_tau(tau_g + 1)
    triality_phase = mp.exp(-2 * mp.pi * 1j / 3)
    err_S_inv = float(abs(ch_Stau - ch_tau) / abs(ch_tau))
    err_T_triality = float(abs(ch_Ttau - triality_phase * ch_tau) / abs(ch_tau))

    first_ch_coeffs = [int(x) for x in ch_V[:8]]
    first_j_coeffs = [int(x) for x in j_shifted[:6]]

    passed = all(
        [
            ch_V_cubed_eq_j,
            first_ch_coeffs[:5] == [1, 248, 4124, 34752, 213126],
            first_j_coeffs[:4] == [1, 744, 196884, 21493760],
            e2_cancels_exact,
            err_E6_i < 1e-50,
            err_E2_i < 1e-50,
            err_eta_i < 1e-50,
            err_E4_12eta8 < 1e-50,
            err_E4_cs < 1e-50,
            err_ch_i < 1e-50,
            err_j_i < 1e-50,
            err_cv_2pi < 1e-50,
            err_E4_rho < 1e-50,
            err_ch_rho < 1e-50,
            err_S_inv < 1e-50,
            err_T_triality < 1e-50,
        ]
    )

    return {
        "passed": passed,
        "q_series_order": N,
        "ch_V_first_8_coeffs": first_ch_coeffs,
        "j_invariant_first_6_coeffs": first_j_coeffs,
        "ch_V_cubed_equals_j_exact": ch_V_cubed_eq_j,
        "e2_quasi_modular_cancellation_exact": e2_cancels_exact,
        "sl2z_S_invariance_rel_error": err_S_inv,
        "sl2z_T_triality_phase_rel_error": err_T_triality,
        "fixed_point_tau_i_50digit": {
            "abs_E6_i": err_E6_i,
            "E2_i_vs_3_over_pi_err": err_E2_i,
            "eta_i_value": float(eta_i),
            "eta_i_chowla_selberg_err": err_eta_i,
            "E4_i_value": float(e4_i),
            "E4_i_vs_12_eta8_err": err_E4_12eta8,
            "E4_i_chowla_selberg_err": err_E4_cs,
            "ch_V_i_vs_12_err": err_ch_i,
            "j_i_vs_1728_err": err_j_i,
            "C_V_2pi_value": float(cv_2pi_exact),
            "C_V_2pi_err": err_cv_2pi,
        },
        "fixed_point_tau_rho_50digit": {
            "abs_E4_rho": err_E4_rho,
            "abs_ch_V_rho": err_ch_rho,
        },
    }


def verify_ramanujan_odes_perturbation_and_arithmetic(order: int = 25) -> Dict:
    """Verify Ramanujan ODEs, Golden-Pi perturbation at tau=i, Rogers-Ramanujan, and congruences."""
    N = order
    E2 = [sp.Integer(1)] + [sp.Integer(-24 * _sigma_k(n, 1)) for n in range(1, N + 1)]
    E4 = [sp.Integer(1)] + [sp.Integer(240 * _sigma_k(n, 3)) for n in range(1, N + 1)]
    E6 = [sp.Integer(1)] + [sp.Integer(-504 * _sigma_k(n, 5)) for n in range(1, N + 1)]
    E12 = [sp.Integer(1)] + [sp.Rational(65520, 691) * _sigma_k(n, 11) for n in range(1, N + 1)]

    # 1. Exact q-series verification of Ramanujan's autonomous differential system
    D_E2 = [n * E2[n] for n in range(N + 1)]
    D_E4 = [n * E4[n] for n in range(N + 1)]
    D_E6 = [n * E6[n] for n in range(N + 1)]
    E2_sq = _poly_mul(E2, E2, N)
    E2_E4 = _poly_mul(E2, E4, N)
    E2_E6 = _poly_mul(E2, E6, N)
    E4_sq = _poly_mul(E4, E4, N)
    ode_E2 = all(D_E2[n] == (E2_sq[n] - E4[n]) / 12 for n in range(N + 1))
    ode_E4 = all(D_E4[n] == (E2_E4[n] - E6[n]) / 3 for n in range(N + 1))
    ode_E6 = all(D_E6[n] == (E2_E6[n] - E4_sq[n]) / 2 for n in range(N + 1))

    # 2. Exact symbolic derivatives at tau_0 = i using Ramanujan ODEs
    E2_s, E4_s, E6_s, pi_s = sp.symbols("E2 E4 E6 pi", positive=True)

    def D_op(expr: sp.Expr) -> sp.Expr:
        return (
            sp.diff(expr, E2_s) * (E2_s ** 2 - E4_s) / 12
            + sp.diff(expr, E4_s) * (E2_s * E4_s - E6_s) / 3
            + sp.diff(expr, E6_s) * (E2_s * E6_s - E4_s ** 2) / 2
        )

    subs_i = {E2_s: 3 / pi_s, E6_s: 0}
    d1_lneta = sp.simplify((E2_s / 24).subs(subs_i))
    d2_lneta = sp.simplify(D_op(E2_s / 24).subs(subs_i))
    d1_E4 = sp.simplify(D_op(E4_s).subs(subs_i))
    d2_E4 = sp.simplify(D_op(D_op(E4_s)).subs(subs_i))
    d1_E6 = sp.simplify(D_op(E6_s).subs(subs_i))
    d2_E6 = sp.simplify(D_op(D_op(E6_s)).subs(subs_i))
    j_s = 1728 * E4_s ** 3 / (E4_s ** 3 - E6_s ** 2)
    d1_j = sp.simplify(D_op(j_s).subs(subs_i))
    d2_j = sp.simplify(D_op(D_op(j_s)).subs(subs_i))
    d3_j = sp.simplify(D_op(D_op(D_op(j_s))).subs(subs_i))

    symbolic_derivs_exact = all(
        [
            sp.simplify(d1_lneta - 1 / (8 * pi_s)) == 0,
            sp.simplify(d2_lneta - (9 - pi_s ** 2 * E4_s) / (288 * pi_s ** 2)) == 0,
            sp.simplify(d1_E4 - E4_s / pi_s) == 0,
            sp.simplify(d2_E4 - 5 * (9 + pi_s ** 2 * E4_s) * E4_s / (36 * pi_s ** 2)) == 0,
            sp.simplify(d1_E6 + E4_s ** 2 / 2) == 0,
            sp.simplify(d2_E6 + 7 * E4_s ** 2 / (4 * pi_s)) == 0,
            d1_j == 0,
            sp.simplify(d2_j - 864 * E4_s) == 0,
            sp.simplify(d3_j - 1296 * E4_s / pi_s) == 0,
        ]
    )

    # 3. 50-digit audit of Golden-Pi perturbation at q_phi = exp(-2*pi_phi)
    mp.mp.dps = 60
    phi_mp = (1 + mp.sqrt(5)) / 2
    pi_phi_mp = 4 / mp.sqrt(phi_mp)
    d_pi = pi_phi_mp - mp.pi
    d_phi = d_pi / mp.pi
    q0 = mp.exp(-2 * mp.pi)
    q_phi = mp.exp(-2 * pi_phi_mp)
    _, e4_i, _, eta_i, del_i, _, _ = _eval_modular_mp(q0, terms=80)
    _, e4_p, e6_p, eta_p, del_p, ch_p, j_p = _eval_modular_mp(q_phi, terms=80)

    # Logarithmic expansions (exact through O(d_phi^2))
    ln_eta_approx = -d_phi / 4 + (9 - mp.pi ** 2 * e4_i) / 144 * d_phi ** 2
    ln_del_approx = -6 * d_phi + (9 - mp.pi ** 2 * e4_i) / 6 * d_phi ** 2
    err_ln_eta = float(abs(mp.log(eta_p / eta_i) - ln_eta_approx))
    err_ln_del = float(abs(mp.log(del_p / del_i) - ln_del_approx))

    # Linear relative shifts (including +1/2*(D ln f)^2 term -> O(d_phi^3) residual!)
    eta_lin_exact = eta_i * (1 - d_phi / 4 + (27 - 2 * mp.pi ** 2 * e4_i) / 288 * d_phi ** 2)
    del_lin_exact = del_i * (1 - 6 * d_phi + (117 - mp.pi ** 2 * e4_i) / 6 * d_phi ** 2)
    e4_lin_exact = e4_i * (1 - 2 * d_phi + 5 * (9 + mp.pi ** 2 * e4_i) / 18 * d_phi ** 2)
    e6_lin_exact = d_pi * (e4_i ** 2) * (1 - mp.mpf(7) / 2 * d_phi)
    j_lin_exact = 1728 * (1 + (d_pi ** 2) * e4_i * (1 - d_phi))

    err_eta_lin = float(abs(eta_p - eta_lin_exact) / eta_p)
    err_del_lin = float(abs(del_p - del_lin_exact) / del_p)
    err_e4_lin = float(abs(e4_p - e4_lin_exact) / e4_p)
    err_e6_lin = float(abs(e6_p - e6_lin_exact) / e6_p)
    err_j_lin = float(abs(j_p - j_lin_exact) / j_p)

    # 4. Rogers-Ramanujan continued fraction R(e^(-2*pi)) = sqrt(phi + 2) - phi
    R_q0 = _rogers_ramanujan_mp(q0, depth=120)
    R_exact = mp.sqrt(phi_mp + 2) - phi_mp
    err_rr_val = float(abs(R_q0 - R_exact))
    _, _, _, eta_5i, _, _, _ = _eval_modular_mp(q0 ** 5, terms=50)
    err_rr_mod = float(abs((R_q0 ** (-5) - 11 - R_q0 ** 5) - (eta_i / eta_5i) ** 6))

    # 5. Weight-12 cusp identity E_4^3 - E_12 = (432000/691) Delta & mod-691 congruence
    euler = [sp.Integer(1)] + [sp.Integer(0)] * N
    for m in range(1, N + 1):
        for k in range(N, m - 1, -1):
            euler[k] -= euler[k - m]
    eta24_no_q = _poly_pow(euler, 24, N)
    tau_n = [0] + [int(eta24_no_q[n - 1]) for n in range(1, N + 1)]
    E4_cubed = _poly_pow(E4, 3, N)
    e4_cubed_minus_e12_exact = all(
        E4_cubed[n] - E12[n] == (sp.Integer(0) if n == 0 else sp.Rational(432000, 691) * tau_n[n])
        for n in range(N + 1)
    )
    tau_mod_691_exact = all((tau_n[n] - _sigma_k(n, 11)) % 691 == 0 for n in range(1, N + 1))

    # 6. Ramanujan partition congruences mod 5, 7, 11 up to n <= 350
    pmax = 350
    p_arr = [0] * (pmax + 1)
    p_arr[0] = 1
    for m in range(1, pmax + 1):
        for k in range(m, pmax + 1):
            p_arr[k] += p_arr[k - m]
    cong_5 = all(p_arr[5 * k + 4] % 5 == 0 for k in range((pmax - 4) // 5 + 1))
    cong_7 = all(p_arr[7 * k + 5] % 7 == 0 for k in range((pmax - 5) // 7 + 1))
    cong_11 = all(p_arr[11 * k + 6] % 11 == 0 for k in range((pmax - 6) // 11 + 1))

    passed = all(
        [
            ode_E2,
            ode_E4,
            ode_E6,
            symbolic_derivs_exact,
            err_ln_eta < 1e-9,
            err_ln_del < 1e-8,
            err_eta_lin < 1e-9,
            err_del_lin < 1e-7,
            err_e4_lin < 1e-7,
            err_e6_lin < 1e-5,
            err_j_lin < 1e-9,
            err_rr_val < 1e-55,
            err_rr_mod < 1e-55,
            e4_cubed_minus_e12_exact,
            tau_mod_691_exact,
            cong_5,
            cong_7,
            cong_11,
        ]
    )

    return {
        "passed": passed,
        "ramanujan_odes_exact_q25": ode_E2 and ode_E4 and ode_E6,
        "symbolic_tau_i_derivatives_exact": symbolic_derivs_exact,
        "golden_pi_perturbation_at_tau_i": {
            "delta_phi": float(d_phi),
            "eta_qphi_exact": float(eta_p),
            "E4_qphi_exact": float(e4_p),
            "E6_qphi_exact": float(e6_p),
            "Delta_qphi_exact": float(del_p),
            "j_qphi_exact": float(j_p),
            "ln_eta_quad_err": err_ln_eta,
            "ln_Delta_quad_err": err_ln_del,
            "eta_linear_corrected_rel_err": err_eta_lin,
            "Delta_linear_corrected_rel_err": err_del_lin,
            "E4_quad_rel_err": err_e4_lin,
            "E6_quad_rel_err": err_e6_lin,
            "j_cubic_rel_err": err_j_lin,
        },
        "rogers_ramanujan_50digit": {
            "R_e_minus_2pi": float(R_q0),
            "R_vs_sqrt_phi_plus_2_minus_phi_err": err_rr_val,
            "modular_eta_quotient_identity_err": err_rr_mod,
        },
        "arithmetic_identities": {
            "E4_cubed_minus_E12_eq_432000_691_Delta": e4_cubed_minus_e12_exact,
            "tau_congruence_mod_691_n1_to_25": tau_mod_691_exact,
            "partition_congruence_mod_5_n350": cong_5,
            "partition_congruence_mod_7_n350": cong_7,
            "partition_congruence_mod_11_n350": cong_11,
        },
    }


def verify_voa_ramanujan_and_modular() -> Dict:
    """Run all Module 7 verifications."""
    voa = verify_voa_character_and_fixed_points()
    ram = verify_ramanujan_odes_perturbation_and_arithmetic()
    return {
        "module": "7_voa_ramanujan_and_modular",
        "passed": bool(voa["passed"] and ram["passed"]),
        "voa_character_and_fixed_points": voa,
        "ramanujan_odes_and_identities": ram,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(verify_voa_ramanujan_and_modular(), indent=2))
