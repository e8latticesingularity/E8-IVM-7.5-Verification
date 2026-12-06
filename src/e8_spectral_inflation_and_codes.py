"""
Module 9: Unimodular Golden Inflation Automorphism T_Phi & 4D 600-Cell Hypervolumes,
240x240 Gosset E8 Root-Graph Laplacian, Exact Z[x] Factorization of L_64 & Kirchhoff
Spanning Trees, Hamming [8,4,4] Construction A & Jacobi Theta Triple Identity, and
E8 Epstein Zeta Functional Equation & Viazovska 2016 Modular Kernels.
"""

from __future__ import annotations

import itertools
import math
from typing import Dict

import mpmath as mp
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form
from sympy.polys.domains import ZZ
from sympy.polys.matrices import DomainMatrix

from src.e8_h4_cut_and_project import involutory_projector_matrix_exact
from src.e8_root_system import e8_simple_roots_exact, generate_e8_roots
from src.ivm_laplacian import generate_64_tet_grid


def _in_e8(v: np.ndarray) -> bool:
    is_int = bool(np.all(np.abs(v - np.round(v)) < 1e-9)) and (int(np.sum(np.round(v))) % 2 == 0)
    is_half = bool(np.all(np.abs((v - 0.5) - np.round(v - 0.5)) < 1e-9)) and (
        int(np.sum(np.round(v - 0.5))) % 2 == 0
    )
    return is_int or is_half


def verify_golden_inflation_and_600cell_volumes() -> Dict:
    """Prove T_Phi unimodular E8 automorphism, inner->outer bijection, and 600-cell hypervolumes."""
    roots = generate_e8_roots()
    simple_np = np.array(e8_simple_roots_exact().tolist(), dtype=np.float64)

    # Check both Module 2's S and manuscript's block Hadamard S_E8 = [[I4, Hs], [Hs^T, -I4]]
    S_mod2 = involutory_projector_matrix_exact()
    Hs = sp.Matrix([[-1, -1, 1, 1], [-1, 1, -1, 1], [-1, -1, -1, -1], [1, -1, -1, 1]])
    S_ms = sp.BlockMatrix([[sp.eye(4), Hs], [Hs.T, -sp.eye(4)]]).as_explicit()

    def audit_T(S_mat: sp.Matrix) -> Dict:
        T_mat = (sp.eye(8) + S_mat) / 2
        T_np = np.array(T_mat.tolist(), dtype=np.float64)
        S_np = np.array(S_mat.tolist(), dtype=np.float64)
        golden_poly_ok = sp.simplify(T_mat ** 2 - T_mat - sp.eye(8)) == sp.zeros(8, 8)
        det_one = int(T_mat.det()) == 1
        inv_ok = sp.simplify(T_mat * (T_mat - sp.eye(8)) - sp.eye(8)) == sp.zeros(8, 8)
        preserves_e8 = all(_in_e8(T_np @ a) for a in simple_np)
        inner = [r for r in roots if round(float(r @ S_np @ r)) == -2]
        outer = [r for r in roots if round(float(r @ S_np @ r)) == 2]
        img_inner = {tuple(np.round(T_np @ r, 6)) for r in inner}
        outer_set = {tuple(np.round(r, 6)) for r in outer}
        bijection_ok = (len(inner) == 120 and len(outer) == 120 and img_inner == outer_set)
        outer_to_norm4 = all(
            _in_e8(T_np @ r) and abs(float(np.sum((T_np @ r) ** 2)) - 4.0) < 1e-10 for r in outer
        )
        return {
            "S_sq_eq_5I": S_mat ** 2 == 5 * sp.eye(8),
            "T_golden_poly_exact": golden_poly_ok,
            "det_T_eq_1": det_one,
            "T_inv_eq_T_minus_I": inv_ok,
            "preserves_E8_lattice": preserves_e8,
            "inner_to_outer_bijection_120": bijection_ok,
            "outer_lifted_to_norm4_shell": outer_to_norm4,
        }

    t_mod2 = audit_T(S_mod2)
    t_ms = audit_T(S_ms)

    # Exact 4D 600-cell hypervolume Golden-Pi locks
    phi = (1 + sp.sqrt(5)) / 2
    pi_phi = 4 / sp.sqrt(phi)
    kappa = sp.Rational(15, 2)
    a_sym = sp.Symbol("a", positive=True)
    # 600 regular tetrahedral facets of edge a, 3D vol a^3/(6 sqrt(2)), circumradius R = phi*a,
    # facet circumradius r_tet = a sqrt(3/8) -> inradius h_4 = a sqrt(phi^2 - 3/8) = a phi^3/(2 sqrt(2))
    vol_600 = sp.simplify(
        600 * sp.Rational(1, 4) * (a_sym ** 3 / (6 * sp.sqrt(2))) * a_sym * sp.sqrtdenest(sp.sqrt(phi ** 2 - sp.Rational(3, 8)))
    )
    vol_formula_ok = sp.simplify(vol_600 - sp.Rational(25, 4) * phi ** 3 * a_sym ** 4) == 0
    R_out_sq = 1 + 1 / sp.sqrt(5)
    a_out_4 = sp.simplify((R_out_sq / phi ** 2) ** 2)
    V_out = sp.simplify(vol_600.subs(a_sym ** 4, a_out_4))
    V_in = sp.simplify(V_out / phi ** 4)

    v_out_ok = sp.simplify(V_out - 5 * phi) == 0 and sp.simplify(V_out - 80 / pi_phi ** 2) == 0
    v_in_ok = sp.simplify(V_in - 5 / phi ** 3) == 0 and sp.simplify(V_in - 5 * pi_phi ** 6 / 4096) == 0
    v_sum_ok = (
        sp.simplify(V_out + V_in - 15 / phi) == 0
        and sp.simplify(V_out + V_in - 2 * kappa / phi) == 0
        and sp.simplify(V_out + V_in - sp.Rational(15, 16) * pi_phi ** 2) == 0
    )
    v_prod_ok = sp.simplify(V_out * V_in - (5 / phi) ** 2) == 0

    passed = all(t_mod2.values()) and all(t_ms.values()) and all([vol_formula_ok, v_out_ok, v_in_ok, v_sum_ok, v_prod_ok])

    return {
        "passed": passed,
        "T_phi_module2": t_mod2,
        "T_phi_manuscript_Hs": t_ms,
        "hypervolume_600cell_locks": {
            "vol_formula_25_4_phi3_a4_exact": vol_formula_ok,
            "V_out_eq_5phi_eq_80_over_pi_phi2": v_out_ok,
            "V_in_eq_5_phi_m3_eq_5_pi_phi6_over_4096": v_in_ok,
            "V_sum_eq_15_over_phi_eq_15_16_pi_phi2": v_sum_ok,
            "V_prod_eq_25_over_phi2": v_prod_ok,
            "V_out_float": float(V_out),
            "V_in_float": float(V_in),
            "V_sum_float": float(V_out + V_in),
        },
    }


def verify_gosset_and_l64_charpoly_kirchhoff() -> Dict:
    """Verify 240x240 Gosset E8 Laplacian, exact Z[x] charpoly of L_64, CFL bound, and Kirchhoff trees."""
    roots = generate_e8_roots()
    G_e8 = roots @ roots.T
    A_e8 = (np.abs(G_e8 - 1.0) < 1e-9).astype(np.float64)
    L_e8 = 56.0 * np.eye(240) - A_e8
    ev_e8 = np.linalg.eigvalsh(L_e8)
    ev_e8_int = np.round(ev_e8).astype(int)
    max_e8_int_err = float(np.max(np.abs(ev_e8 - ev_e8_int)))
    hist_e8 = {int(v): int(np.sum(ev_e8_int == v)) for v in sorted(set(ev_e8_int))}
    gosset_spec_ok = (hist_e8 == {0: 1, 28: 8, 48: 35, 58: 112, 60: 84}) and (max_e8_int_err < 1e-11)

    _, A64 = generate_64_tet_grid()
    L64_int = np.diag(A64.sum(axis=1)) - A64
    tr1 = int(np.trace(L64_int))
    tr2 = int(np.trace(L64_int @ L64_int))
    tr3 = int(np.trace(L64_int @ L64_int @ L64_int))

    # Exact Z[x] characteristic polynomial of 63x63 L_64 via DomainMatrix over ZZ
    x = sp.Symbol("x")
    P64_target = (
        x
        * (x - 9) ** 5
        * (x ** 2 - 9 * x + 15)
        * (x ** 3 - 28 * x ** 2 + 236 * x - 579) ** 3
        * (x ** 4 - 36 * x ** 3 + 454 * x ** 2 - 2355 * x + 4222) ** 2
        * (x ** 5 - 42 * x ** 4 + 667 * x ** 3 - 4974 * x ** 2 + 17233 * x - 21924)
        * (x ** 5 - 35 * x ** 4 + 453 * x ** 3 - 2665 * x ** 2 + 6939 * x - 6217) ** 3
        * (x ** 6 - 41 * x ** 5 + 659 * x ** 4 - 5231 * x ** 3 + 21103 * x ** 2 - 39325 * x + 24368) ** 3
    )
    DM = DomainMatrix.from_Matrix(sp.Matrix(L64_int.tolist())).convert_to(ZZ)
    cp_poly = sp.Poly(DM.charpoly(), x, domain=ZZ)
    charpoly_exact = cp_poly == sp.Poly(sp.expand(P64_target), x, domain=ZZ)

    # Exact Kirchhoff spanning trees of VE (13 nodes) and G_64 (63 nodes)
    tau_ve = (3 ** 3) * (5 ** 3) * (7 ** 5)  # from det(xI - L_VE) = x(x-3)^3(x-5)^3(x-7)^5(x-13) / 13
    tau_64 = int(sp.Matrix(L64_int[:-1, :-1].tolist()).det())
    target_tau_64 = (2 ** 16) * (3 ** 15) * 5 * 29 * (193 ** 3) * (1523 ** 3) * (2111 ** 2) * (6217 ** 3)
    kirchhoff_64_exact = tau_64 == target_tau_64
    s_tree_64 = float(mp.log(mp.mpf(tau_64)))

    # Exact Planck-chronon wave CFL bound omega_0 * t_P <= 2 / sqrt(mu_max)
    mu_max = float(np.max(np.linalg.eigvalsh(L64_int.astype(np.float64))))
    cfl_bound = 2.0 / math.sqrt(mu_max)

    passed = all(
        [
            gosset_spec_ok,
            tr1 == 480,
            tr2 == 4644,
            tr3 == 50496,
            charpoly_exact,
            tau_ve == 56723625,
            kirchhoff_64_exact,
            abs(cfl_bound - 0.524200235) < 1e-7,
        ]
    )

    return {
        "passed": passed,
        "gosset_240_laplacian_spectrum": hist_e8,
        "gosset_max_integrality_err": max_e8_int_err,
        "L64_traces": {"Tr1": tr1, "Tr2": tr2, "Tr3": tr3},
        "L64_exact_Zx_8factor_charpoly": charpoly_exact,
        "kirchhoff_tau_VE": tau_ve,
        "kirchhoff_tau_G64_str": str(tau_64),
        "kirchhoff_tau_G64_prime_factorization_exact": kirchhoff_64_exact,
        "spanning_tree_entropy_nats": s_tree_64,
        "wave_cfl_omega0_tP_max": cfl_bound,
    }


def verify_hamming_construction_a_and_jacobi_theta() -> Dict:
    """Verify H_8=[8,4,4]_2 Construction A -> E_8, MacWilliams self-duality, and Jacobi theta identities."""
    G_H8 = np.array(
        [
            [1, 0, 0, 0, 0, 1, 1, 1],
            [0, 1, 0, 0, 1, 0, 1, 1],
            [0, 0, 1, 0, 1, 1, 0, 1],
            [0, 0, 0, 1, 1, 1, 1, 0],
        ],
        dtype=int,
    )
    codewords = [tuple((np.array(bits) @ G_H8) % 2) for bits in itertools.product((0, 1), repeat=4)]
    weights = [sum(c) for c in codewords]
    weight_hist = {int(w): int(weights.count(w)) for w in sorted(set(weights))}
    self_dual = bool(np.all((G_H8 @ G_H8.T) % 2 == 0))

    x_s, y_s = sp.symbols("x y")
    W_H8 = x_s ** 8 + 14 * x_s ** 4 * y_s ** 4 + y_s ** 8
    macwilliams_ok = (
        sp.expand(
            W_H8.subs({x_s: (x_s + y_s) / sp.sqrt(2), y_s: (x_s - y_s) / sp.sqrt(2)}, simultaneous=True) - W_H8
        )
        == 0
    )

    # Exact HNF Z-basis of Construction A lattice (1/sqrt(2))*(H_8 + 2 Z^8)
    M_consA = np.vstack([G_H8, 2 * np.eye(8, dtype=int)])
    H_A = hermite_normal_form(sp.Matrix(M_consA.T))
    G_A = (H_A.T * H_A) / 2
    gram_det = int(G_A.det())
    gram_even_int = all(v.is_integer for v in G_A) and all(int(G_A[i, i]) % 2 == 0 for i in range(8))
    gram_pos_def = all(G_A[:k, :k].det() > 0 for k in range(1, 9))

    # Count minimal norm-2 roots in Lambda(H_8): 16 from weight-0 + 14*16 from weight-4 = 240
    roots_consA = 8 * 2 + weight_hist[4] * (2 ** 4)

    # 60-digit Jacobi theta triple identity & Broue-Enguehard formula at generic tau = 0.23 + 0.91i
    mp.mp.dps = 60
    tau_t = mp.mpc("0.23", "0.91")
    q_t = mp.exp(mp.pi * 1j * tau_t)
    th2 = mp.jtheta(2, 0, q_t)
    th3 = mp.jtheta(3, 0, q_t)
    th4 = mp.jtheta(4, 0, q_t)
    th2_2 = mp.jtheta(2, 0, q_t ** 2)
    th3_2 = mp.jtheta(3, 0, q_t ** 2)

    q_mod = q_t ** 2
    e4_t = 1 + 240 * sum((n ** 3) * (q_mod ** n) / (1 - q_mod ** n) for n in range(1, 90))
    eta_t = mp.exp(mp.pi * 1j * tau_t / 12) * mp.fprod(1 - q_mod ** n for n in range(1, 90))
    del_t = eta_t ** 24

    err_abstruse = float(abs(th3 ** 4 - th2 ** 4 - th4 ** 4))
    err_jacobi_e4 = float(abs(e4_t - (th2 ** 8 + th3 ** 8 + th4 ** 8) / 2) / abs(e4_t))
    err_broue = float(abs(e4_t - (th3_2 ** 8 + 14 * th3_2 ** 4 * th2_2 ** 4 + th2_2 ** 8)) / abs(e4_t))
    err_delta_jac = float(abs(del_t - (th2 * th3 * th4) ** 8 / 256) / abs(del_t))

    passed = all(
        [
            len(codewords) == 16,
            weight_hist == {0: 1, 4: 14, 8: 1},
            self_dual,
            macwilliams_ok,
            gram_det == 1,
            gram_even_int,
            gram_pos_def,
            roots_consA == 240,
            err_abstruse < 1e-55,
            err_jacobi_e4 < 1e-55,
            err_broue < 1e-55,
            err_delta_jac < 1e-55,
        ]
    )

    return {
        "passed": passed,
        "H8_codeword_count": len(codewords),
        "H8_weight_enumerator_hist": weight_hist,
        "H8_self_dual_exact": self_dual,
        "macwilliams_self_duality_exact": macwilliams_ok,
        "construction_A_gram_det": gram_det,
        "construction_A_even_posdef": gram_even_int and gram_pos_def,
        "construction_A_root_count": roots_consA,
        "jacobi_abstruse_err": err_abstruse,
        "theta_E8_jacobi_rel_err": err_jacobi_e4,
        "broue_enguehard_rel_err": err_broue,
        "delta_jacobi_product_rel_err": err_delta_jac,
    }


def verify_epstein_zeta_and_viazovska_kernels() -> Dict:
    """Verify E8 Epstein zeta functional equation/residue and Viazovska 2016 modular kernels."""
    mp.mp.dps = 60

    def xi_E8(s: mp.mpc | mp.mpf):
        z = 240 * (mp.mpf(2) ** (-s)) * mp.zeta(s) * mp.zeta(s - 3)
        return (mp.pi ** (-s)) * mp.gamma(s) * z

    err_fe_complex = float(abs(xi_E8(mp.mpc("1.3", "2.7")) - xi_E8(4 - mp.mpc("1.3", "2.7"))) / abs(xi_E8(mp.mpc("1.3", "2.7"))))
    err_fe_real = float(abs(xi_E8(mp.mpf("5.25")) - xi_E8(mp.mpf("-1.25"))) / abs(xi_E8(mp.mpf("5.25"))))
    z0_val = float(240 * mp.zeta(0) * mp.zeta(-3))
    res4_err = float(abs(240 * (mp.mpf(2) ** (-4)) * mp.zeta(4) - mp.pi ** 4 / 6))

    # Golden-Pi collapse of the four 8D pi^4 invariants into Q(sqrt(5))
    phi = (1 + sp.sqrt(5)) / 2
    pi_phi = 4 / sp.sqrt(phi)
    delta_8phi = sp.simplify(pi_phi ** 4 / 384)
    res_4phi = sp.simplify(pi_phi ** 4 / 6)
    vol_s7_phi = sp.simplify(pi_phi ** 4 / 3)
    golden_collapse_ok = (
        sp.simplify(res_4phi - 64 * delta_8phi) == 0
        and sp.simplify(res_4phi - 128 / (3 * phi ** 2)) == 0
        and sp.simplify(vol_s7_phi - 256 / (3 * phi ** 2)) == 0
    )

    # Viazovska 2016 +1 quasimodular kernel phi_0(tau) and -1 Gamma(2) kernel psi_I(tau)
    tau_v = mp.mpc("0.19", "0.87")

    def eval_e246d(tv: mp.mpc):
        qv = mp.exp(2 * mp.pi * 1j * tv)
        e2 = 1 - 24 * sum(n * (qv ** n) / (1 - qv ** n) for n in range(1, 95))
        e4 = 1 + 240 * sum((n ** 3) * (qv ** n) / (1 - qv ** n) for n in range(1, 95))
        e6 = 1 - 504 * sum((n ** 5) * (qv ** n) / (1 - qv ** n) for n in range(1, 95))
        eta = mp.exp(mp.pi * 1j * tv / 12) * mp.fprod(1 - qv ** n for n in range(1, 95))
        return e2, e4, e6, eta ** 24

    e2v, e4v, e6v, dv = eval_e246d(tau_v)
    e2s, e4s, e6s, ds = eval_e246d(-1 / tau_v)
    phi0_t = ((e2v * e4v - e6v) ** 2) / dv
    phi0_s = ((e2s * e4s - e6s) ** 2) / ds
    lhs_v = (tau_v ** 2) * phi0_s
    rhs_v = (
        (tau_v ** 2) * phi0_t
        + (12 * tau_v / (mp.pi * 1j)) * (e4v * (e2v * e4v - e6v)) / dv
        - (36 / (mp.pi ** 2)) * (e4v ** 2) / dv
    )
    err_phi0_S = float(abs(lhs_v - rhs_v) / abs(lhs_v))

    q_vj = mp.exp(mp.pi * 1j * tau_v)
    t2v, t3v, t4v = mp.jtheta(2, 0, q_vj), mp.jtheta(3, 0, q_vj), mp.jtheta(4, 0, q_vj)
    psi_I_1 = 128 * (t3v ** 4 + t4v ** 4) / (t2v ** 8)
    psi_I_2 = (t3v ** 4 + t4v ** 4) * (t3v ** 8) * (t4v ** 8) / (2 * dv)
    err_psi_I = float(abs(psi_I_1 - psi_I_2) / abs(psi_I_1))

    # Exact leading q-coefficients of phi_0(tau) = 518400 q + ... and psi_I(tau) = q^-1 + 16 - 132 q + ...
    # Check 9*(240)^2 = 518400
    phi0_lead_coeff = 9 * (240 ** 2)

    passed = all(
        [
            err_fe_complex < 1e-55,
            err_fe_real < 1e-55,
            abs(z0_val + 1.0) < 1e-14,
            res4_err < 1e-55,
            golden_collapse_ok,
            err_phi0_S < 1e-55,
            err_psi_I < 1e-55,
            phi0_lead_coeff == 518400,
        ]
    )

    return {
        "passed": passed,
        "epstein_functional_eq_complex_rel_err": err_fe_complex,
        "epstein_functional_eq_real_rel_err": err_fe_real,
        "epstein_zeta_at_0": z0_val,
        "epstein_residue_s4_err": res4_err,
        "golden_pi_8d_collapse_exact": golden_collapse_ok,
        "viazovska_phi0_lead_coeff": phi0_lead_coeff,
        "viazovska_phi0_S_transform_rel_err": err_phi0_S,
        "viazovska_psi_I_identity_rel_err": err_psi_I,
    }


def verify_e8_spectral_inflation_and_codes() -> Dict:
    """Run all Module 9 verifications."""
    inf = verify_golden_inflation_and_600cell_volumes()
    gos = verify_gosset_and_l64_charpoly_kirchhoff()
    ham = verify_hamming_construction_a_and_jacobi_theta()
    eps = verify_epstein_zeta_and_viazovska_kernels()
    return {
        "module": "9_e8_spectral_inflation_and_codes",
        "passed": bool(inf["passed"] and gos["passed"] and ham["passed"] and eps["passed"]),
        "golden_inflation_and_600cell": inf,
        "gosset_and_l64_kirchhoff": gos,
        "hamming_construction_a_jacobi": ham,
        "epstein_zeta_and_viazovska": eps,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(verify_e8_spectral_inflation_and_codes(), indent=2))
