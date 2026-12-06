#!/usr/bin/env python3
"""
Module 3: Exact E8 -> F4 Orthogonal Folding, F4 Half-Coxeter 15-Degree / Spin(2)
7.5-Degree (pi/24) Quantization, and 48-Step Coupled E8 <-> IVM Projection Benchmark.

Separates strictly proven Lie-theoretic & algebraic identities from numerical
48-step stroboscopic projection diagnostics:

Part A — Exact Algebraic & Group-Theoretic Proofs (verified symbolically & to < 1e-14):
  1. Orthogonal folding P_fold = (1/sqrt(2)) [I_4; I_4] maps the 240 roots of E8
     onto exactly 48 unique nonzero vectors (24 long of norm^2 = 2 forming C_24,
     24 short of norm^2 = 1 forming dual C_24*), closed under all 48 Weyl reflections
     and satisfying exact crystallographic Cartan integrality (exact F4 root system).
  2. Bipartite F4 Coxeter element w_F4 = w_odd * w_even has exact order h(F4) = 12
     (30 deg Coxeter plane step). All 48 F4 roots project onto the Coxeter plane
     along 24 rays spaced by exactly 15 deg = pi/12.
  3. Exact F4 Dynkin-reversal outer automorphism T_dual in SO(4) maps normalized
     long roots (C_24/sqrt(2)) bijectively onto short roots (C_24*). The composite
     duality half-Coxeter automorphism h_{1/2} = T_dual * w_odd in SO(4) has exact
     order 24 (h_{1/2}^24 = I_4), permutes all 48 normalized F4 roots bijectively,
     and restricts on the F4 Coxeter plane to an exact rotation by
         theta_vec = 2*pi / 24 = pi / 12 = 15.0 deg
     matching both the 15 deg Coxeter-plane ray spacing and the Dedekind eta
     modular T-transformation phase eta(tau + 1)/eta(tau) = exp(i*pi/12).
  4. Lifting the planar SO(2) generator R(pi/12) to its chiral spinor double-cover
     Spin(2) -> SO(2) produces the exact order-48 spinor rotation
         h_tilde = exp(i * (pi/24) * sigma_3)
     with exact spinor eigen-angle theta_spin = +/- pi/24 = +/- 7.5 deg,
     satisfying h_tilde^24 = -I_2 and h_tilde^48 = +I_2 (proven symbolically via SymPy).
  5. Exact dimensionless gear-ratio closure identities:
         kappa = |Delta(E8)| / N_VE = 240 / 32 = (|S_1| / |O_h|) * 3 = 15/2 = 7.5,
         48 * 7.5 deg = 360 deg,  240 mod (32 * 7.5) = 0.

Part B — Reproducible 48-Step Coupled E8 <-> IVM Stroboscopic Projection Benchmark:
  Evaluates the 48-step coupled rotation (theta_8D = k * 1 deg, theta_3D = k * 7.5 deg,
  k = 0..48) using the exact SO(8) E8 -> H4 (+) H4 basis (B_par, B_perp) and the
  63-vertex 64-tetrahedron IVM grid, reporting exact 360 deg IVM closure, constant
  120/240 Acceptance Window membership, bearer handoff (phason flip) counts, and
  unmodified nearest-neighbor tether residuals.
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np
import sympy as sp

from src.e8_h4_cut_and_project import get_so8_h4_basis
from src.e8_root_system import generate_e8_roots
from src.ivm_laplacian import generate_64_tet_grid


def fold_e8_to_f4(e8_roots: np.ndarray) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """
    Apply exact orthogonal folding P_fold = (1/sqrt(2)) [I_4; I_4] to the 240 E8 roots.

    Returns:
        f4_all: (48, 4) unique nonzero folded roots.
        f4_long: (24, 4) roots with squared norm 2 (24-cell C_24).
        f4_short: (24, 4) roots with squared norm 1 (dual 24-cell C_24*).
    """
    p_fold = np.vstack([np.eye(4), np.eye(4)]) / math.sqrt(2.0)
    projected = e8_roots @ p_fold
    uniq: dict[tuple[float, ...], np.ndarray] = {}
    for vec in projected:
        if float(np.linalg.norm(vec)) > 1e-9:
            key = tuple(float(np.round(c, 8)) for c in vec)
            uniq[key] = vec
    f4_all = np.array(list(uniq.values()), dtype=np.float64)
    norms_sq = np.sum(f4_all**2, axis=1)
    f4_long = f4_all[np.abs(norms_sq - 2.0) < 1e-8]
    f4_short = f4_all[np.abs(norms_sq - 1.0) < 1e-8]
    return f4_all, f4_long, f4_short


def build_f4_coxeter_and_duality() -> dict[str, Any]:
    """Construct exact F4 simple roots, Coxeter element w_F4, outer duality T_dual, and h_{1/2}."""
    half = sp.Rational(1, 2)
    f4_simple_sym = sp.Matrix(
        [
            [0, 1, -1, 0],           # alpha_1 (long, norm^2 = 2)
            [0, 0, 1, -1],           # alpha_2 (long, norm^2 = 2)
            [0, 0, 0, 1],            # alpha_3 (short, norm^2 = 1)
            [half, -half, -half, -half],  # alpha_4 (short, norm^2 = 1)
        ]
    )
    # Exact symbolic F4 Cartan matrix C_ij = 2 <a_i, a_j> / <a_j, a_j>
    gram = f4_simple_sym * f4_simple_sym.T
    c_f4 = sp.Matrix(
        4,
        4,
        lambda i, j: 2 * gram[i, j] / gram[j, j],
    )
    det_c_f4 = int(c_f4.det())

    f4_simple = np.array(f4_simple_sym.tolist(), dtype=np.float64)

    def refl(v: np.ndarray) -> np.ndarray:
        return np.eye(4) - 2.0 * np.outer(v, v) / float(np.dot(v, v))

    # Bipartite Coxeter element w_F4 = (s_2 s_4)(s_1 s_3)
    w_odd = refl(f4_simple[1]) @ refl(f4_simple[3])
    w_even = refl(f4_simple[0]) @ refl(f4_simple[2])
    w_f4 = w_odd @ w_even

    # Exact Dynkin-diagram reversal outer automorphism T_dual: unit(a_i) -> unit(a_{3-i})
    u_src = f4_simple / np.linalg.norm(f4_simple, axis=1, keepdims=True)
    u_dst = u_src[::-1]
    t_dual = np.linalg.solve(u_src, u_dst).T

    # Half-Coxeter duality automorphism h_{1/2} = T_dual * w_odd in SO(4)
    h_half = t_dual @ w_odd

    # Extract F4 Coxeter eigenplane (rotation by +30 deg under w_F4)
    evals, evecs = np.linalg.eig(w_f4)
    p_cox = None
    for idx, ev in enumerate(evals):
        if abs(np.angle(ev, deg=True) - 30.0) < 1e-6:
            v = evecs[:, idx]
            u1 = np.real(v)
            u1 /= np.linalg.norm(u1)
            u2 = np.imag(v)
            u2 /= np.linalg.norm(u2)
            p_cox = np.column_stack([u1, u2])
            break
    assert p_cox is not None

    # Ensure positive +30 deg orientation on p_cox
    w_cox_2d = p_cox.T @ w_f4 @ p_cox
    if float(math.degrees(math.atan2(w_cox_2d[1, 0], w_cox_2d[0, 0]))) < 0.0:
        p_cox[:, 1] *= -1.0
        w_cox_2d = p_cox.T @ w_f4 @ p_cox

    h_cox_2d = p_cox.T @ h_half @ p_cox
    return {
        "cartan_det": det_c_f4,
        "w_f4": w_f4,
        "t_dual": t_dual,
        "h_half": h_half,
        "p_cox": p_cox,
        "w_cox_angle_deg": float(math.degrees(math.atan2(w_cox_2d[1, 0], w_cox_2d[0, 0]))),
        "h_cox_angle_deg": float(math.degrees(math.atan2(h_cox_2d[1, 0], h_cox_2d[0, 0]))),
    }


def run_48_step_coupled_projection_benchmark() -> dict[str, Any]:
    """
    Simulate the 48-step coupled E8 <-> IVM projection trajectory (theta_8D = k * 1 deg,
    theta_3D = k * 7.5 deg, k = 0..48) using the exact SO(8) H4 (+) H4 basis.
    """
    roots = generate_e8_roots()
    r_248 = np.vstack([roots, np.eye(8, dtype=np.float64)])
    b_par, b_perp = get_so8_h4_basis()

    tet_pts, _ = generate_64_tet_grid()
    tet_f = tet_pts.astype(np.float64)
    tet_r = float(np.max(np.linalg.norm(tet_f, axis=1)))
    unified_scale = 11.0
    max_e8_theoretic = math.sqrt(2.0 * (1.0 - math.cos(29.0 * math.pi / 30.0)))
    max_e8_radius = max_e8_theoretic * unified_scale
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    r1 = phi * math.sqrt(2.0 / (phi + 2.0))
    e8_node_scale = (max_e8_theoretic / r1) * unified_scale
    tet_scale = max_e8_radius / tet_r
    tpos = tet_f * tet_scale

    p0 = r_248 @ b_par
    q0 = r_248 @ b_perp
    w_bound_sq = 2.0 / (phi * phi)

    prev_bearers: np.ndarray | None = None
    total_flips = 0
    step_records: list[dict[str, Any]] = []

    for step in range(49):
        s8d = float(step)
        a_a = math.radians(s8d)
        a_b = math.radians(s8d * 11.0)
        c_a, s_a = math.cos(a_a), math.sin(a_a)
        c_b, s_b = math.cos(a_b), math.sin(a_b)

        r0 = p0[:, 0] * c_a - p0[:, 1] * s_a
        r1_c = p0[:, 0] * s_a + p0[:, 1] * c_a
        r2_c = p0[:, 2] * c_b - p0[:, 3] * s_b
        e8_3d = np.column_stack([r0, r1_c, r2_c]) * e8_node_scale

        # Perpendicular space rotation preserves ||q||^2 exactly
        q0r = q0[:, 0] * c_a + q0[:, 1] * s_a
        q1r = -q0[:, 0] * s_a + q0[:, 1] * c_a
        q2r = q0[:, 2] * c_b + q0[:, 3] * s_b
        q3r = -q0[:, 2] * s_b + q0[:, 3] * c_b
        perp_sq = q0r**2 + q1r**2 + q2r**2 + q3r**2
        roots_in_window = int(np.sum(perp_sq[:240] <= w_bound_sq))

        th3 = math.radians(s8d * 7.5)
        c3, s3 = math.cos(th3), math.sin(th3)
        rz = np.array([[c3, -s3, 0.0], [s3, c3, 0.0], [0.0, 0.0, 1.0]], dtype=np.float64)
        tet_rot = tpos @ rz.T

        dmat = np.linalg.norm(tet_rot[:, None, :] - e8_3d[None, :, :], axis=-1)
        bearers = np.argmin(dmat, axis=1)
        min_dists = np.min(dmat, axis=1)
        flips = 0 if prev_bearers is None else int(np.sum(bearers != prev_bearers))
        total_flips += flips
        prev_bearers = bearers

        step_records.append(
            {
                "step": step,
                "theta_8d_deg": s8d,
                "theta_3d_deg": s8d * 7.5,
                "roots_in_acceptance_window": roots_in_window,
                "phason_flips": flips,
                "unique_bearers": int(len(np.unique(bearers))),
                "mean_tether_dist": float(np.mean(min_dists)),
                "max_tether_dist": float(np.max(min_dists)),
            }
        )

    # Verify exact 360-degree closure of rigid IVM frame at step 48
    th_48 = math.radians(48.0 * 7.5)
    rz_48 = np.array(
        [[math.cos(th_48), -math.sin(th_48), 0.0], [math.sin(th_48), math.cos(th_48), 0.0], [0.0, 0.0, 1.0]]
    )
    ivm_closure_err = float(np.max(np.abs(rz_48 - np.eye(3))))
    window_constant_120 = all(rec["roots_in_acceptance_window"] == 120 for rec in step_records)

    return {
        "steps": 48,
        "ivm_360_closure_error": ivm_closure_err,
        "acceptance_window_constant_120_roots": window_constant_120,
        "total_phason_handoffs_48_steps": total_flips,
        "mean_tether_dist_over_cycle": float(np.mean([r["mean_tether_dist"] for r in step_records])),
        "min_unique_bearers": int(min(r["unique_bearers"] for r in step_records)),
        "max_unique_bearers": int(max(r["unique_bearers"] for r in step_records)),
        "trajectory": step_records,
    }


def verify_f4_and_7_5_rotation() -> dict[str, Any]:
    """Execute all exact proofs and stroboscopic benchmarks for Module 3."""
    e8_roots = generate_e8_roots()

    # 1. Exact E8 -> F4 orthogonal folding
    p_fold = np.vstack([np.eye(4), np.eye(4)]) / math.sqrt(2.0)
    p_fold_ortho_err = float(np.max(np.abs(p_fold.T @ p_fold - np.eye(4))))
    f4_all, f4_long, f4_short = fold_e8_to_f4(e8_roots)

    gram_f4 = f4_all @ f4_all.T
    cartan_ratios = 2.0 * gram_f4 / np.diag(gram_f4)[None, :]
    f4_crystallographic_err = float(np.max(np.abs(cartan_ratios - np.round(cartan_ratios))))

    f4_set = {tuple(np.round(v, 7)) for v in f4_all}
    f4_weyl_closed = True
    for a in f4_all:
        aa = float(np.dot(a, a))
        for b in f4_all:
            ref = b - (2.0 * float(np.dot(a, b)) / aa) * a
            if tuple(np.round(ref, 7)) not in f4_set:
                f4_weyl_closed = False
                break
        if not f4_weyl_closed:
            break

    # 2. F4 Coxeter element (order 12, 30 deg), outer duality T_dual, and half-Coxeter h_{1/2} (order 24, 15 deg)
    cox_info = build_f4_coxeter_and_duality()
    w_f4 = cox_info["w_f4"]
    t_dual = cox_info["t_dual"]
    h_half = cox_info["h_half"]
    p_cox = cox_info["p_cox"]

    w_order_12_err = float(np.max(np.abs(np.linalg.matrix_power(w_f4, 12) - np.eye(4))))
    w_no_smaller = all(
        float(np.max(np.abs(np.linalg.matrix_power(w_f4, d) - np.eye(4)))) > 0.1
        for d in (1, 2, 3, 4, 6)
    )
    t_dual_ortho_err = float(np.max(np.abs(t_dual.T @ t_dual - np.eye(4))))
    t_dual_sq_err = float(np.max(np.abs(t_dual @ t_dual - np.eye(4))))
    t_dual_det = float(np.linalg.det(t_dual))

    # Build canonical F4 root system matching f4_simple (standard D4 + short roots)
    std_long = []
    for i in range(4):
        for j in range(i + 1, 4):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = [0.0] * 4
                    v[i], v[j] = s1, s2
                    std_long.append(v)
    std_short = []
    for i in range(4):
        for s in (-1.0, 1.0):
            v = [0.0] * 4
            v[i] = s
            std_short.append(v)
    for bits in range(16):
        std_short.append([0.5 if (bits & (1 << b)) else -0.5 for b in range(4)])
    std_long_arr = np.array(std_long, dtype=np.float64)
    std_short_arr = np.array(std_short, dtype=np.float64)
    unit_long = std_long_arr / math.sqrt(2.0)
    unit_short = std_short_arr.copy()
    unit_f4_48 = np.vstack([unit_long, unit_short])

    set_ul = {tuple(np.round(v, 7)) for v in unit_long}
    set_us = {tuple(np.round(v, 7)) for v in unit_short}
    set_u48 = set_ul | set_us

    t_dual_swaps_cells = all(
        tuple(np.round(t_dual @ v, 7)) in set_us for v in unit_long
    ) and all(tuple(np.round(t_dual @ v, 7)) in set_ul for v in unit_short)

    h_order_24_err = float(np.max(np.abs(np.linalg.matrix_power(h_half, 24) - np.eye(4))))
    h_no_smaller = all(
        float(np.max(np.abs(np.linalg.matrix_power(h_half, d) - np.eye(4)))) > 0.1
        for d in (1, 2, 3, 4, 6, 8, 12)
    )
    h_det = float(np.linalg.det(h_half))
    h_preserves_48_roots = all(tuple(np.round(h_half @ v, 7)) in set_u48 for v in unit_f4_48)

    # Coxeter plane ray spacing of all 48 F4 roots -> exact 15 deg = pi/12
    proj_48 = unit_f4_48 @ p_cox
    angles_48 = np.sort(np.mod(np.rad2deg(np.arctan2(proj_48[:, 1], proj_48[:, 0])), 360.0))
    uniq_rays = np.unique(np.round(angles_48, 6))
    # Handle 0 / 360 wrap
    uniq_rays = uniq_rays[uniq_rays < 359.999]
    ray_diffs = np.diff(np.append(uniq_rays, uniq_rays[0] + 360.0))
    max_ray_spacing_err = float(np.max(np.abs(ray_diffs - 15.0)))

    # 3. Exact SymPy Spin(2) double-cover proof of theta_spin = pi/24 = 7.5 deg (order 48)
    theta_vec_sym = sp.pi / 12
    theta_spin_sym = theta_vec_sym / 2  # pi / 24 = 7.5 deg
    u_spin_sym = sp.diag(sp.exp(sp.I * theta_spin_sym), sp.exp(-sp.I * theta_spin_sym))
    spin_24_is_minus_I = sp.simplify(u_spin_sym**24 + sp.eye(2)) == sp.zeros(2, 2)
    spin_48_is_plus_I = sp.simplify(u_spin_sym**48 - sp.eye(2)) == sp.zeros(2, 2)
    # Adjoint action on Pauli basis (sigma_1, sigma_2) rotates vector by 2 * theta_spin = pi/12 = 15 deg
    sigma_1 = sp.Matrix([[0, 1], [1, 0]])
    sigma_2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    rot_s1 = u_spin_sym * sigma_1 * u_spin_sym.H
    expected_rot_s1 = sp.cos(theta_vec_sym) * sigma_1 - sp.sin(theta_vec_sym) * sigma_2
    diff_adj = (rot_s1 - expected_rot_s1).applyfunc(
        lambda expr: sp.simplify(sp.expand_complex(expr))
    )
    double_cover_adjoint_exact = diff_adj == sp.zeros(2, 2)

    # 4. Exact dimensionless gear-ratio identities
    kappa_roots_ve = sp.Rational(240, 32)
    kappa_h4_oh = sp.Rational(120, 48) * 3
    gear_identities_exact = (
        kappa_roots_ve == sp.Rational(15, 2)
        and kappa_h4_oh == sp.Rational(15, 2)
        and (48 * sp.Rational(15, 2) == 360)
        and (240 % int(32 * 7.5) == 0)
    )

    # 5. 48-step coupled E8 <-> IVM projection benchmark
    benchmark = run_48_step_coupled_projection_benchmark()

    passed = all(
        [
            p_fold_ortho_err < 1e-14,
            f4_all.shape == (48, 4),
            f4_long.shape == (24, 4),
            f4_short.shape == (24, 4),
            f4_crystallographic_err < 1e-14,
            f4_weyl_closed,
            cox_info["cartan_det"] == 1,
            w_order_12_err < 1e-13,
            w_no_smaller,
            abs(cox_info["w_cox_angle_deg"] - 30.0) < 1e-11,
            t_dual_ortho_err < 1e-14,
            t_dual_sq_err < 1e-14,
            abs(t_dual_det - 1.0) < 1e-14,
            t_dual_swaps_cells,
            h_order_24_err < 1e-13,
            h_no_smaller,
            abs(h_det - 1.0) < 1e-14,
            h_preserves_48_roots,
            abs(abs(cox_info["h_cox_angle_deg"]) - 15.0) < 1e-11,
            len(uniq_rays) == 24,
            max_ray_spacing_err < 1e-5,
            spin_24_is_minus_I,
            spin_48_is_plus_I,
            double_cover_adjoint_exact,
            gear_identities_exact,
            benchmark["ivm_360_closure_error"] < 1e-14,
            benchmark["acceptance_window_constant_120_roots"],
        ]
    )

    return {
        "module": "f4_7_5_rotation",
        "passed": passed,
        "e8_to_f4_folding": {
            "p_fold_orthonormality_error": p_fold_ortho_err,
            "total_roots": int(f4_all.shape[0]),
            "long_roots_c24": int(f4_long.shape[0]),
            "short_roots_c24_dual": int(f4_short.shape[0]),
            "crystallographic_integrality_error": f4_crystallographic_err,
            "weyl_reflection_closed": f4_weyl_closed,
            "f4_cartan_det_exact": cox_info["cartan_det"],
        },
        "f4_coxeter_and_duality_quantization": {
            "coxeter_number_h_F4": 12,
            "w_F4_order_12_error": w_order_12_err,
            "w_F4_coxeter_plane_angle_deg": cox_info["w_cox_angle_deg"],
            "T_dual_det": t_dual_det,
            "T_dual_swaps_c24_and_dual": t_dual_swaps_cells,
            "h_half_order": 24,
            "h_half_order_24_error": h_order_24_err,
            "h_half_det": h_det,
            "h_half_preserves_48_unit_roots": h_preserves_48_roots,
            "h_half_coxeter_plane_angle_deg": cox_info["h_cox_angle_deg"],
            "coxeter_plane_unique_rays": int(len(uniq_rays)),
            "max_ray_spacing_error_from_15_deg": max_ray_spacing_err,
        },
        "spin2_double_cover_7_5_deg_exact": {
            "theta_vec_rad": "pi/12",
            "theta_vec_deg": 15.0,
            "theta_spin_rad": "pi/24",
            "theta_spin_deg": 7.5,
            "spin_order": 48,
            "h_tilde_pow_24_equals_minus_I": spin_24_is_minus_I,
            "h_tilde_pow_48_equals_plus_I": spin_48_is_plus_I,
            "adjoint_double_cover_exact": double_cover_adjoint_exact,
        },
        "gear_ratio_identities": {
            "kappa_exact": "15/2",
            "kappa_float": 7.5,
            "240_over_32": float(kappa_roots_ve),
            "120_over_48_times_3": float(kappa_h4_oh),
            "48_times_7_5_deg": 360.0,
            "modulo_closure_240_mod_240": 240 % int(32 * 7.5),
            "all_exact": gear_identities_exact,
        },
        "stroboscopic_48_step_benchmark": {
            k: v for k, v in benchmark.items() if k != "trajectory"
        },
        "stroboscopic_48_step_trajectory": benchmark["trajectory"],
    }


if __name__ == "__main__":
    import json

    report = verify_f4_and_7_5_rotation()
    summary = {k: v for k, v in report.items() if k != "stroboscopic_48_step_trajectory"}
    print(json.dumps(summary, indent=2))
    assert report["passed"], "Module 3 verification failed!"
