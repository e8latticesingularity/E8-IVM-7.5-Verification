#!/usr/bin/env python3
"""
Module 1: Exact E8 Root System, Unimodularity, Coxeter Spectrum, and Modular Checks.

Verifies symbolically (SymPy) and numerically (NumPy):
  1. Complete enumeration of the 240 roots of Delta(E8) = Delta(D8) U Delta(S+)
     (112 integer + 128 even-parity half-integer spinor roots), norm^2 = 2,
     inner-product spectrum {-2, -1, 0, 1, 2}, kissing number 56 (6720 edges),
     and closure under all 240 Weyl reflections.
  2. Exact symbolic Cartan matrix C(E8) with det(C) = 1 (unimodular / self-dual)
     and strictly positive leading principal minors.
  3. E8 Coxeter element w = s_1 ... s_8 in W(E8): exact order h(E8) = 30,
     eigen-angles +/- 2*pi*m/30 for exponents m in {1, 7, 11, 13, 17, 19, 23, 29},
     and 8 concentric 30-gons (8 x 30 = 240) in the m=1 Coxeter plane.
  4. Lattice theta series Theta_{Gamma_8}(tau) = E_4(tau) verified by direct
     enumeration at shells n = 0, 1, 2 (N(0)=1, N(2)=240, N(4)=2160),
     Ramanujan discriminant Delta(tau) = eta(tau)^24 = sum tau(n) q^n, and
     modular T-transformation phase eta(tau + 1)/eta(tau) = exp(i*pi/12) = exp(2i * pi/24).
"""

from __future__ import annotations

import itertools
import math
from typing import Any

import numpy as np
import sympy as sp


def generate_e8_roots() -> np.ndarray:
    """Return all 240 E8 root vectors in the standard D8+ basis as shape (240, 8)."""
    roots: list[list[float]] = []

    # 112 D8 integer roots: +/- e_i +/- e_j (1 <= i < j <= 8)
    for i, j in itertools.combinations(range(8), 2):
        for si in (-1.0, 1.0):
            for sj in (-1.0, 1.0):
                vec = [0.0] * 8
                vec[i] = si
                vec[j] = sj
                roots.append(vec)

    # 128 S+ half-integer spinor roots: (+/- 1/2)^8 with even number of minus signs
    for signs in itertools.product((-0.5, 0.5), repeat=8):
        if sum(1 for s in signs if s < 0) % 2 == 0:
            roots.append(list(signs))

    return np.array(roots, dtype=np.float64)


def e8_simple_roots_exact() -> sp.Matrix:
    """Return an 8x8 exact SymPy matrix whose rows are a simple-root basis of E8."""
    half = sp.Rational(1, 2)
    return sp.Matrix(
        [
            [1, -1, 0, 0, 0, 0, 0, 0],
            [0, 1, -1, 0, 0, 0, 0, 0],
            [0, 0, 1, -1, 0, 0, 0, 0],
            [0, 0, 0, 1, -1, 0, 0, 0],
            [0, 0, 0, 0, 1, -1, 0, 0],
            [0, 0, 0, 0, 0, 1, -1, 0],
            [0, 0, 0, 0, 0, 1, 1, 0],
            [-half, -half, -half, -half, -half, -half, -half, -half],
        ]
    )


def enumerate_e8_shell_norm4() -> tuple[int, int, int]:
    """Directly enumerate all E8 lattice vectors with squared Euclidean norm 4."""
    n_int = 0
    # (+/-2, 0^7): sum is +/-2 (even)
    n_int += 8 * 2
    # (+/-1)^4 with four zeros: sum is even for all 16 sign combinations
    for _ in itertools.combinations(range(8), 4):
        for signs in itertools.product((-1, 1), repeat=4):
            if sum(signs) % 2 == 0:
                n_int += 1

    # Half-integer vectors of norm^2 = 4: one +/-3/2 and seven +/-1/2 with even coordinate sum
    n_half = 0
    for _pos3 in range(8):
        for s3 in (-3, 3):  # doubled coordinates (sum mod 4 == 0 <=> sum/2 even)
            for signs7 in itertools.product((-1, 1), repeat=7):
                if (s3 + sum(signs7)) % 4 == 0:
                    n_half += 1

    return n_int, n_half, n_int + n_half


def compute_ramanujan_tau(n_max: int = 8) -> dict[int, int]:
    """Compute exact Ramanujan tau(n) coefficients from q * prod_{m>=1} (1 - q^m)^24."""
    q = sp.Symbol("q")
    # Truncated polynomial expansion up to q^{n_max}
    poly = sp.Integer(1)
    for m in range(1, n_max):
        factor = sp.expand((1 - q**m) ** 24)
        poly = sp.expand(poly * factor)
        # Keep only terms of degree <= n_max - 1
        p = sp.Poly(poly, q)
        poly = sum(c * q**deg for (deg,), c in p.terms() if deg <= n_max - 1)
    p = sp.Poly(poly, q)
    coeffs = {deg + 1: int(c) for (deg,), c in p.terms() if deg + 1 <= n_max}
    return {n: coeffs.get(n, 0) for n in range(1, n_max + 1)}


def verify_e8_root_system() -> dict[str, Any]:
    """Execute all symbolic and numerical verifications for Module 1."""
    roots = generate_e8_roots()
    n_roots = int(roots.shape[0])
    norms_sq = np.sum(roots**2, axis=1)
    max_norm_err = float(np.max(np.abs(norms_sq - 2.0)))

    # Pairwise inner products and kissing graph
    gram = roots @ roots.T
    unique_ip = sorted(set(int(round(x)) for x in np.unique(np.round(gram, 8))))
    max_ip_int_err = float(np.max(np.abs(gram - np.round(gram))))
    adj = np.abs(gram - 1.0) < 1e-9
    degrees = np.sum(adj, axis=1)
    kissing_number = int(degrees[0])
    kissing_uniform = bool(np.all(degrees == 56))
    root_graph_edges = int(np.sum(adj) // 2)

    # Closure under all 240 Weyl reflections s_alpha(beta) = beta - <beta, alpha> alpha
    root_set = {tuple(np.round(r, 8)) for r in roots}
    weyl_closed = True
    for alpha in roots:
        reflected = roots - np.outer(roots @ alpha, alpha)
        for v in reflected:
            if tuple(np.round(v, 8)) not in root_set:
                weyl_closed = False
                break
        if not weyl_closed:
            break

    # Exact SymPy Cartan matrix, determinant, and positive-definiteness
    simple_sym = e8_simple_roots_exact()
    cartan_sym = simple_sym * simple_sym.T
    det_cartan = int(cartan_sym.det())
    leading_minors = [int(cartan_sym[:k, :k].det()) for k in range(1, 9)]
    cartan_pos_def = all(m > 0 for m in leading_minors)

    # Coxeter element w = s_1 s_2 ... s_8 (verify simple roots lie in D8+ and w preserves Delta(E8))
    simple_np = np.array(simple_sym.tolist(), dtype=np.float64)
    simple_in_delta = all(tuple(np.round(s, 8)) in root_set for s in simple_np)
    w = np.eye(8, dtype=np.float64)
    for s in simple_np:
        w = (np.eye(8) - np.outer(s, s)) @ w
    coxeter_preserves_roots = all(tuple(np.round(w @ r, 8)) in root_set for r in roots)
    coxeter_order_30_err = float(np.max(np.abs(np.linalg.matrix_power(w, 30) - np.eye(8))))
    # Confirm no smaller divisor of 30 gives identity
    smaller_divisors_ok = all(
        float(np.max(np.abs(np.linalg.matrix_power(w, d) - np.eye(8)))) > 0.1
        for d in (1, 2, 3, 5, 6, 10, 15)
    )

    evals, evecs = np.linalg.eig(w)
    eigen_angles_deg = sorted(round(float(np.angle(ev, deg=True)), 6) for ev in evals)
    expected_exponents = [1, 7, 11, 13, 17, 19, 23, 29]
    expected_angles = sorted(
        [m * 12.0 if m * 12.0 <= 180.0 else m * 12.0 - 360.0 for m in expected_exponents]
    )
    max_coxeter_angle_err = float(
        np.max(np.abs(np.array(eigen_angles_deg) - np.array(expected_angles)))
    )

    # Project 240 roots onto the m=1 Coxeter plane -> 8 concentric 30-gons
    cox_plane = None
    for idx, ev in enumerate(evals):
        if abs(np.angle(ev, deg=True) - 12.0) < 1e-6:
            v = evecs[:, idx]
            u1 = np.real(v)
            u1 /= np.linalg.norm(u1)
            u2 = np.imag(v)
            u2 /= np.linalg.norm(u2)
            cox_plane = np.column_stack([u1, u2])
            break
    assert cox_plane is not None
    cox_proj = roots @ cox_plane
    cox_radii = np.linalg.norm(cox_proj, axis=1)
    uniq_r, counts_r = np.unique(np.round(cox_radii, 6), return_counts=True)
    eight_30gons = bool(len(uniq_r) == 8 and np.all(counts_r == 30))

    # Theta series N(0)=1, N(2)=240, N(4)=2160 vs E_4(q) = 1 + 240 sum sigma_3(n) q^n
    n4_int, n4_half, n4_total = enumerate_e8_shell_norm4()
    e4_n1 = 240 * (1**3)
    e4_n2 = 240 * (1**3 + 2**3)
    theta_matches_e4 = (n_roots == e4_n1) and (n4_total == e4_n2)

    # Ramanujan tau(n) from Delta(tau) = eta(tau)^24
    tau_coeffs = compute_ramanujan_tau(n_max=6)
    expected_tau = {1: 1, 2: -24, 3: 252, 4: -1472, 5: 4830, 6: -6048}
    tau_exact_match = tau_coeffs == expected_tau

    # Dedekind eta T-transformation phase: eta(tau + 1) / eta(tau) = exp(i * pi / 12) = exp(2i * pi/24)
    # Verified numerically via truncated product at tau = 0.25 + 1.5j
    tau_pt = 0.25 + 1.5j

    def dedekind_eta(z: complex, terms: int = 80) -> complex:
        q_val = np.exp(2j * math.pi * z)
        pref = np.exp(1j * math.pi * z / 12.0)
        prod = 1.0 + 0.0j
        for n in range(1, terms + 1):
            prod *= 1.0 - q_val**n
        return complex(pref * prod)

    eta_ratio = dedekind_eta(tau_pt + 1.0) / dedekind_eta(tau_pt)
    expected_phase = np.exp(2j * (math.pi / 24.0))
    eta_t_phase_err = float(abs(eta_ratio - expected_phase))
    eta_t_angle_deg = float(np.rad2deg(np.angle(eta_ratio)))

    passed = all(
        [
            n_roots == 240,
            max_norm_err < 1e-14,
            unique_ip == [-2, -1, 0, 1, 2],
            max_ip_int_err < 1e-14,
            kissing_uniform,
            root_graph_edges == 6720,
            weyl_closed,
            det_cartan == 1,
            cartan_pos_def,
            simple_in_delta,
            coxeter_preserves_roots,
            coxeter_order_30_err < 1e-13,
            smaller_divisors_ok,
            max_coxeter_angle_err < 1e-5,
            eight_30gons,
            theta_matches_e4,
            tau_exact_match,
            eta_t_phase_err < 1e-14,
        ]
    )

    return {
        "module": "e8_root_system",
        "passed": passed,
        "root_count": n_roots,
        "d8_integer_roots": 112,
        "s_plus_spinor_roots": 128,
        "max_norm_sq_error": max_norm_err,
        "inner_product_spectrum": unique_ip,
        "kissing_number": kissing_number,
        "root_graph_edges": root_graph_edges,
        "weyl_reflection_closed": weyl_closed,
        "cartan_det_exact": det_cartan,
        "cartan_leading_principal_minors": leading_minors,
        "coxeter_number": 30,
        "coxeter_order_30_error": coxeter_order_30_err,
        "coxeter_exponents": expected_exponents,
        "coxeter_eigen_angles_deg": eigen_angles_deg,
        "coxeter_plane_ring_radii": [round(float(r), 8) for r in uniq_r],
        "coxeter_plane_ring_counts": [int(c) for c in counts_r],
        "eight_concentric_30gons": eight_30gons,
        "theta_series_shells": {
            "N(0)": 1,
            "N(2)_enumerated": n_roots,
            "N(2)_E4": e4_n1,
            "N(4)_enumerated": n4_total,
            "N(4)_int": n4_int,
            "N(4)_half": n4_half,
            "N(4)_E4": e4_n2,
            "matches_E4": theta_matches_e4,
        },
        "ramanujan_tau": tau_coeffs,
        "dedekind_eta_T_phase": {
            "angle_deg": round(eta_t_angle_deg, 12),
            "spinor_half_angle_deg": round(eta_t_angle_deg / 2.0, 12),
            "phase_error": eta_t_phase_err,
        },
    }


if __name__ == "__main__":
    import json

    report = verify_e8_root_system()
    print(json.dumps(report, indent=2))
    assert report["passed"], "Module 1 verification failed!"
