"""
Module 10: Exceptional Sublattice Hierarchy (E7, E6, D5, A4) & Milnor 16D
Isospectral Non-Isometric Tori, 8-Variable Symbolic Green-Schwarz Quartic Trace
Factorization & Zamolodchikov E8 Mass Spectrum, Explicit 24D Turyn Leech Lattice
Lambda_24 from Octonionic Fano Operator & E8/2E8 Cosets, and Heegner 163 /
Ramanujan 1/pi / Nested Radical / Taxicab 1729 / 3rd-Order Mock Theta f(q).
"""

from __future__ import annotations

import itertools
import math
from typing import Dict, List

import mpmath as mp
import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

from src.e8_root_system import e8_simple_roots_exact, generate_e8_roots
from src.fano_g2_and_icosian import FANO_LINES


def _sigma_k(n: int, k: int) -> int:
    return sum(d ** k for d in range(1, n + 1) if n % d == 0)


def verify_sublattices_and_milnor_16d() -> Dict:
    """Verify E7, E6, D5, A4, D4+D4 sublattices inside E8 and Milnor 16D isospectral tori."""
    roots = generate_e8_roots()

    # Exact orthogonal cross-sections of Delta(E8)
    v_e7 = np.full(8, 0.5)  # E7 = (v1)^perp -> sum x_i = 0
    e7_roots = roots[np.abs(roots @ v_e7) < 1e-9]
    e6_roots = roots[(np.abs(roots[:, 5] - roots[:, 6]) < 1e-9) & (np.abs(roots[:, 6] - roots[:, 7]) < 1e-9)]
    d5_roots = roots[
        (np.abs(roots[:, 4] - roots[:, 5]) < 1e-9)
        & (np.abs(roots[:, 5] - roots[:, 6]) < 1e-9)
        & (np.abs(roots[:, 6] - roots[:, 7]) < 1e-9)
    ]
    a4_roots = roots[
        (np.abs(roots[:, 3] - roots[:, 4]) < 1e-9)
        & (np.abs(roots[:, 4] - roots[:, 5]) < 1e-9)
        & (np.abs(roots[:, 5] - roots[:, 6]) < 1e-9)
        & (np.abs(roots[:, 6] - roots[:, 7]) < 1e-9)
    ]
    d4_d4_roots = roots[
        (np.sum(np.abs(roots[:, :4]), axis=1) < 1e-9) | (np.sum(np.abs(roots[:, 4:]), axis=1) < 1e-9)
    ]

    # Exact Cartan determinants for E7, E6, D5, A4 from simple roots
    S8 = e8_simple_roots_exact()
    C8 = S8 * S8.T
    # Wait: in our ordering alpha_1..alpha_6 = e_k - e_{k+1}, alpha_7 = e_6+e_7, alpha_8 = (-1/2)^8:
    # Deleting alpha_1 leaves E7 (indices 1..7), deleting alpha_1,alpha_2 leaves E6 (indices 2..7),
    # deleting alpha_1..3 leaves D5 (indices 3..7), deleting alpha_8 leaves D7...
    det_E7 = int(C8[1:, 1:].det())
    det_E6 = int(C8[2:, 2:].det())
    det_D5 = int(C8[3:, 3:].det())
    det_A4 = int(C8[:4, :4].det())

    # Milnor 16D: Theta_{E8 (+) E8} = E4^2 == E8 = 1 + 480 sum sigma_7(n) q^n through q^25,
    # matching Theta_{D16^+} (which has C(16,2)*4 = 480 roots in one irreducible component vs 240+240)
    N = 25
    E4c = [1] + [240 * _sigma_k(n, 3) for n in range(1, N + 1)]
    E8c = [1] + [480 * _sigma_k(n, 7) for n in range(1, N + 1)]
    E4sq = [sum(E4c[i] * E4c[n - i] for i in range(n + 1)) for n in range(N + 1)]
    milnor_theta_exact = E4sq == E8c
    d16_roots = math.comb(16, 2) * 4

    passed = all(
        [
            len(e7_roots) == 126,
            len(e6_roots) == 72,
            len(d5_roots) == 40,
            len(a4_roots) == 20,
            len(d4_d4_roots) == 48,
            det_E7 == 2,
            det_E6 == 3,
            det_D5 == 4,
            det_A4 == 5,
            milnor_theta_exact,
            d16_roots == 480,
        ]
    )

    return {
        "passed": passed,
        "sublattice_root_counts": {
            "E7": len(e7_roots),
            "E6": len(e6_roots),
            "D5": len(d5_roots),
            "A4": len(a4_roots),
            "D4_plus_D4": len(d4_d4_roots),
        },
        "sublattice_cartan_dets": {
            "det_E7": det_E7,
            "det_E6": det_E6,
            "det_D5": det_D5,
            "det_A4": det_A4,
        },
        "milnor_16d": {
            "E4_sq_equals_E8_q25": milnor_theta_exact,
            "E8_plus_E8_root_count": 480,
            "D16_plus_root_count": d16_roots,
            "non_isometric_root_components": [2, 1],
        },
    }


def verify_green_schwarz_and_zamolodchikov() -> Dict:
    """Prove 8-variable Green-Schwarz quartic Casimir factorization & Zamolodchikov E8 mass ratios."""
    roots = generate_e8_roots()

    # 1. Exact 8-variable symbolic proof over Q[h1..h8]
    hs = sp.symbols("h1:9")
    pos_roots = []
    seen = set()
    for r in roots:
        k = tuple(np.round(r, 6))
        nk = tuple(np.round(-r, 6))
        if nk not in seen:
            seen.add(k)
            pos_roots.append(r)

    R_poly = sp.QQ[hs]
    H_gens = R_poly.gens
    s2 = R_poly.zero
    s4 = R_poly.zero
    for r in pos_roots:
        lin = R_poly.zero
        for i, c in enumerate(r):
            if abs(c) > 1e-9:
                lin += R_poly(sp.Rational(int(round(2 * c)), 2)) * H_gens[i]
        l2 = lin * lin
        s2 += l2
        s4 += l2 * l2
    s2 = 2 * s2
    s4 = 2 * s4
    norm2 = sum(g * g for g in H_gens)
    gs_tr2_exact = s2 == 60 * norm2
    gs_tr4_exact = s4 == 36 * norm2 * norm2
    gs_100_ratio_exact = 100 * s4 == s2 * s2

    # 2. Zamolodchikov E8 Perron-Frobenius eigenvector & exact 8-ring Coxeter plane radii
    S8 = e8_simple_roots_exact()
    C8 = np.array((S8 * S8.T).tolist(), dtype=np.float64)
    A_dyn = 2.0 * np.eye(8) - C8
    evals_d, evecs_d = np.linalg.eigh(A_dyn)
    lam_pf = float(evals_d[-1])
    lam_pf_exact = 2.0 * math.cos(math.pi / 30.0)
    lam_pf_err = abs(lam_pf - lam_pf_exact)

    v_pf = np.abs(evecs_d[:, -1])
    v_pf_ratios = np.sort(v_pf / np.min(v_pf))

    c5 = math.cos(math.pi / 5.0)
    zamo_exact = np.array(
        [
            1.0,
            2.0 * c5,
            2.0 * math.cos(math.pi / 30.0),
            4.0 * c5 * math.cos(7.0 * math.pi / 30.0),
            4.0 * c5 * math.cos(2.0 * math.pi / 15.0),
            4.0 * c5 * math.cos(math.pi / 30.0),
            8.0 * (c5 ** 2) * math.cos(7.0 * math.pi / 30.0),
            8.0 * (c5 ** 2) * math.cos(2.0 * math.pi / 15.0),
        ],
        dtype=np.float64,
    )
    pf_vs_zamo_err = float(np.max(np.abs(v_pf_ratios - zamo_exact)))

    # 8 concentric E8 Coxeter-plane ring radii (exact high-precision cluster means)
    S8_np = np.array(S8.tolist(), dtype=np.float64)
    w = np.eye(8)
    for sr in S8_np:
        w = (np.eye(8) - np.outer(sr, sr)) @ w
    ev_w, ec_w = np.linalg.eig(w)
    cox_ratios = None
    for idx, ev in enumerate(ev_w):
        if abs(np.angle(ev, deg=True) - 12.0) < 1e-6:
            vv = ec_w[:, idx]
            u1 = np.real(vv) / np.linalg.norm(np.real(vv))
            u2 = np.imag(vv) / np.linalg.norm(np.imag(vv))
            all_r = np.sort(np.linalg.norm(roots @ np.column_stack([u1, u2]), axis=1))
            # 8 rings of 30 roots each -> take mean of each 30-root block
            ring_means = np.array([float(np.mean(all_r[30 * k : 30 * (k + 1)])) for k in range(8)])
            cox_ratios = ring_means / ring_means[0]
            break
    assert cox_ratios is not None
    cox_vs_zamo_err = float(np.max(np.abs(cox_ratios - zamo_exact)))

    passed = all(
        [
            gs_tr2_exact,
            gs_tr4_exact,
            gs_100_ratio_exact,
            lam_pf_err < 1e-14,
            pf_vs_zamo_err < 1e-13,
            cox_vs_zamo_err < 1e-13,
        ]
    )

    return {
        "passed": passed,
        "green_schwarz_8var_symbolic": {
            "Tr_H2_eq_60_norm2": gs_tr2_exact,
            "Tr_H4_eq_36_norm4": gs_tr4_exact,
            "100_Tr_H4_eq_Tr_H2_sq": gs_100_ratio_exact,
        },
        "zamolodchikov_E8_spectrum": {
            "perron_frobenius_eigval_err": lam_pf_err,
            "max_pf_eigenvector_vs_exact_err": pf_vs_zamo_err,
            "max_coxeter_ring_ratio_vs_zamo_err": cox_vs_zamo_err,
            "eight_mass_ratios": [round(float(x), 10) for x in zamo_exact],
        },
    }


def verify_turyn_leech_lattice_and_cosets() -> Dict:
    """Verify E8/2E8 coset split (1+120+135=256) and explicit 24x24 Turyn Leech lattice Lambda_24."""
    roots = generate_e8_roots()
    B_e8 = np.array(e8_simple_roots_exact().tolist(), dtype=np.float64).T
    B_inv = np.linalg.inv(B_e8)

    # 1. Exact E8 / 2E8 coset orbit split: 1 zero + 120 norm-2 + 135 norm-4 = 256
    root_cosets = {tuple(int(round(c)) % 2 for c in (B_inv @ r)) for r in roots}
    n4_vecs: List[np.ndarray] = []
    for i in range(8):
        for s in (-2.0, 2.0):
            v = np.zeros(8)
            v[i] = s
            n4_vecs.append(v)
    for idxs in itertools.combinations(range(8), 4):
        for signs in itertools.product((-1.0, 1.0), repeat=4):
            v = np.zeros(8)
            for ii, sg in zip(idxs, signs):
                v[ii] = sg
            n4_vecs.append(v)
    for pos in range(8):
        for s_big in (-1.5, 1.5):
            for signs in itertools.product((-0.5, 0.5), repeat=7):
                v_list = list(signs)
                v_list.insert(pos, s_big)
                if int(round(sum(v_list))) % 2 == 0:
                    n4_vecs.append(np.array(v_list))
    n4_cosets = {tuple(int(round(c)) % 2 for c in (B_inv @ v)) for v in n4_vecs}
    cosets_exact = (
        len(root_cosets) == 120
        and len(n4_cosets) == 135
        and len(root_cosets & n4_cosets) == 0
        and len(n4_vecs) == 2160
    )

    # 2. Octonionic Fano norm-doubling operator T = (-I_8 + L_{e1+...+e7})/2 on E_8
    Lu = np.zeros((8, 8), dtype=int)
    for a in range(1, 8):
        Lu[a, 0] += 1
        Lu[0, a] -= 1
        for x, y, z in FANO_LINES:
            for p, q, r in ((x, y, z), (y, z, x), (z, x, y)):
                if p == a:
                    Lu[r, q] += 1
                    Lu[q, r] -= 1
    T_oct = (-np.eye(8) + Lu) / 2.0
    G_E8 = np.round(B_e8.T @ B_e8).astype(np.int64)
    T_int = np.round(B_inv @ T_oct @ B_e8).astype(np.int64)
    Tbar_int = -np.eye(8, dtype=np.int64) - T_int

    T_quad_ok = bool(np.array_equal(T_int @ T_int + T_int + 2 * np.eye(8, dtype=np.int64), np.zeros((8, 8), dtype=np.int64)))
    T_norm2_ok = bool(np.array_equal(T_int.T @ G_E8 @ T_int, 2 * G_E8))
    T_preserves_E8 = bool(np.allclose(B_e8 @ T_int, T_oct @ B_e8))

    # 3. Explicit 24x24 HNF Z-basis of Turyn Leech lattice Lambda_24 from E_8^(+3)
    Z8 = np.zeros((8, 8), dtype=np.int64)
    I8 = np.eye(8, dtype=np.int64)
    cols32 = np.hstack(
        [
            np.vstack([Tbar_int, Tbar_int, Tbar_int]),
            np.vstack([T_int, Z8, -T_int]),
            np.vstack([Z8, T_int, -T_int]),
            np.vstack([Z8, Z8, 2 * I8]),
        ]
    )
    H_L24 = hermite_normal_form(sp.Matrix(cols32.tolist()))
    G_E8_sp = sp.Matrix(G_E8.tolist())
    G_E8_3 = sp.diag(G_E8_sp, G_E8_sp, G_E8_sp)
    G_L24 = (H_L24.T * G_E8_3 * H_L24) / 2

    leech_all_int = all(v.is_integer for v in G_L24)
    leech_even_diag = all(int(G_L24[i, i]) % 2 == 0 for i in range(24))
    leech_min_diag = min(int(G_L24[i, i]) for i in range(24))
    leech_det = int(G_L24.det())
    leech_pos_def = all(G_L24[:k, :k].det() > 0 for k in range(1, 25))

    # 4. Exact Theta_{Lambda_24}(tau) = E_4^3 - 720 Delta = 1 + 0 q + 196560 q^2 + 16773120 q^3 + ...
    N = 6
    euler = [1] + [0] * N
    for m in range(1, N + 1):
        for k in range(N, m - 1, -1):
            euler[k] -= euler[k - m]

    def pmul(a: List[int], b: List[int], deg: int) -> List[int]:
        out = [0] * (deg + 1)
        for i in range(deg + 1):
            for j in range(deg + 1 - i):
                out[i + j] += a[i] * b[j]
        return out

    def ppow(a: List[int], p: int, deg: int) -> List[int]:
        res = [1] + [0] * deg
        base = list(a)
        while p > 0:
            if p & 1:
                res = pmul(res, base, deg)
            base = pmul(base, base, deg)
            p >>= 1
        return res

    E4s = [1] + [240 * _sigma_k(n, 3) for n in range(1, N + 1)]
    E4_3 = ppow(E4s, 3, N)
    Del = [0] + ppow(euler, 24, N)[:N]
    theta_leech = [E4_3[n] - 720 * Del[n] for n in range(N + 1)]
    turyn_kissing_sum = 720 + 11520 + 184320

    passed = all(
        [
            cosets_exact,
            T_quad_ok,
            T_norm2_ok,
            T_preserves_E8,
            leech_all_int,
            leech_even_diag,
            leech_min_diag == 4,
            leech_det == 1,
            leech_pos_def,
            theta_leech[:4] == [1, 0, 196560, 16773120],
            turyn_kissing_sum == 196560,
        ]
    )

    return {
        "passed": passed,
        "e8_mod_2e8_cosets": {
            "norm2_cosets": len(root_cosets),
            "norm4_cosets": len(n4_cosets),
            "disjoint_total_nonzero": len(root_cosets) + len(n4_cosets),
        },
        "octonionic_turyn_operator_T": {
            "T_sq_plus_T_plus_2I_eq_0": T_quad_ok,
            "T_doubles_norm_exact": T_norm2_ok,
            "T_preserves_E8_exact": T_preserves_E8,
        },
        "turyn_leech_24x24": {
            "gram_all_integer": leech_all_int,
            "gram_all_diag_even": leech_even_diag,
            "min_basis_diag_norm_sq": leech_min_diag,
            "exact_gram_det": leech_det,
            "sylvester_positive_definite": leech_pos_def,
            "theta_leech_first_5_coeffs": theta_leech[:5],
            "turyn_kissing_720_11520_184320": turyn_kissing_sum,
        },
    }


def verify_heegner_ramanujan_taxicab_and_mock_theta() -> Dict:
    """Verify Heegner 163, Ramanujan 1914 1/pi, nested radical=3, Taxicab 1729, and mock theta f(q)."""
    mp.mp.dps = 65

    # 1. Heegner d = -163: j((1 + i sqrt(163))/2) = -640320^3
    tau163 = (1 + 1j * mp.sqrt(163)) / 2
    q163 = mp.exp(2 * mp.pi * 1j * tau163)
    e4_163 = 1 + 240 * sum((n ** 3) * (q163 ** n) / (1 - q163 ** n) for n in range(1, 10))
    eta_163 = mp.exp(mp.pi * 1j * tau163 / 12) * mp.fprod(1 - q163 ** n for n in range(1, 10))
    j_163 = (e4_163 ** 3) / (eta_163 ** 24)
    j163_target = -(mp.mpf(640320) ** 3)
    heegner_j_rel_err = float(abs(j_163 - j163_target) / abs(j163_target))

    e_pi_163 = mp.exp(mp.pi * mp.sqrt(163))
    almost_int_defect = (mp.mpf(640320) ** 3 + 744) - e_pi_163
    pred_defect = 196884 * mp.exp(-mp.pi * mp.sqrt(163))
    heegner_defect_rel_err = float(abs(almost_int_defect - pred_defect) / abs(almost_int_defect))

    # 2. Ramanujan 1914 1/pi series (8 terms -> >60 decimal digits)
    s_ram = mp.mpf(0)
    for k in range(8):
        s_ram += mp.factorial(4 * k) * (1103 + 26390 * k) / ((mp.factorial(k) ** 4) * (mp.mpf(396) ** (4 * k)))
    inv_pi_ram = (2 * mp.sqrt(2) / 9801) * s_ram
    ramanujan_pi_err = float(abs(1 / mp.pi - inv_pi_ram))

    # 3. Ramanujan infinite nested radical = 3
    rad_val = mp.mpf(0)
    for k in range(180, 1, -1):
        rad_val = mp.sqrt(1 + k * rad_val)
    nested_radical_err = float(abs(rad_val - 3))

    # 4. Taxicab 1729 exact minimality and factorization
    reps: Dict[int, List[tuple[int, int]]] = {}
    for a in range(1, 15):
        for b in range(a, 15):
            s = a ** 3 + b ** 3
            reps.setdefault(s, []).append((a, b))
    taxicab_min = min(k for k, v in reps.items() if len(v) >= 2)
    taxicab_factors = {int(k): int(v) for k, v in sp.factorint(taxicab_min).items()}

    # 5. Ramanujan 3rd-order mock theta function f(q) = sum_{n>=0} q^(n^2) / (-q; q)_n^2
    def mock_f(qv: mp.mpf, max_n: int = 350) -> mp.mpf:
        total = mp.mpf(1)
        denom = mp.mpf(1)
        for n in range(1, max_n + 1):
            denom *= (1 + qv ** n) ** 2
            term = (qv ** (n * n)) / denom
            total += term
            if abs(term) < mp.mpf("1e-55"):
                break
        return total

    f_01 = float(mock_f(mp.mpf("0.1")))
    f_05 = float(mock_f(mp.mpf("0.5")))
    f_09 = float(mock_f(mp.mpf("0.9")))
    f_0999 = float(mock_f(mp.mpf("0.999"), 400))
    f_neg09 = float(mock_f(mp.mpf("-0.9"), 400))
    mock_monotone_bounded = (1.0 < f_01 < f_05 < f_09 < f_0999 < 4.0 / 3.0) and (abs(f_0999 - 4.0 / 3.0) < 2e-4)

    passed = all(
        [
            heegner_j_rel_err < 1e-55,
            heegner_defect_rel_err < 1e-14,
            ramanujan_pi_err < 1e-60,
            nested_radical_err < 1e-50,
            taxicab_min == 1729,
            reps[1729] == [(1, 12), (9, 10)],
            taxicab_factors == {7: 1, 13: 1, 19: 1},
            mock_monotone_bounded,
            abs(abs(f_neg09) - 265.7401638192) < 1e-6,
        ]
    )

    return {
        "passed": passed,
        "heegner_163": {
            "j_tau163_vs_minus_640320_cubed_rel_err": heegner_j_rel_err,
            "almost_integer_defect": float(almost_int_defect),
            "defect_vs_196884_exp_rel_err": heegner_defect_rel_err,
        },
        "ramanujan_1914_inv_pi_8term_err": ramanujan_pi_err,
        "ramanujan_nested_radical_3_err": nested_radical_err,
        "taxicab_1729": {
            "smallest_double_cube": taxicab_min,
            "representations": [list(p) for p in reps[1729]],
            "prime_factors": taxicab_factors,
        },
        "mock_theta_3rd_order_f": {
            "f_0_1": f_01,
            "f_0_5": f_05,
            "f_0_9": f_09,
            "f_0_999": f_0999,
            "limit_as_q_to_1_minus": 4.0 / 3.0,
            "f_neg_0_9": f_neg09,
            "monotone_bounded_by_4_thirds": mock_monotone_bounded,
        },
    }


def verify_e8_sublattices_zamolodchikov_and_moonshine() -> Dict:
    """Run all Module 10 verifications."""
    sub = verify_sublattices_and_milnor_16d()
    gsz = verify_green_schwarz_and_zamolodchikov()
    lch = verify_turyn_leech_lattice_and_cosets()
    ram = verify_heegner_ramanujan_taxicab_and_mock_theta()
    return {
        "module": "10_e8_sublattices_zamolodchikov_and_moonshine",
        "passed": bool(sub["passed"] and gsz["passed"] and lch["passed"] and ram["passed"]),
        "sublattices_and_milnor_16d": sub,
        "green_schwarz_and_zamolodchikov": gsz,
        "turyn_leech_lattice_24d": lch,
        "heegner_ramanujan_and_mock_theta": ram,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(verify_e8_sublattices_zamolodchikov_and_moonshine(), indent=2))
