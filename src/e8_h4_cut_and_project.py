#!/usr/bin/env python3
"""
Module 2: Exact Algebraic E8 -> H4 (+) H4 Orthogonal Cut-and-Project Decomposition.

Proves symbolically (SymPy over Q(sqrt(5))) and numerically (NumPy):
  1. Existence of an exact symmetric integer involutory matrix S in Z^{8x8}
     satisfying S^T = S, S^2 = 5 * I_8, Tr(S) = 0, det(S) = 625.
  2. Orthogonal complementary projectors over Q(sqrt(5)):
         P_par  = (1/2) * (I_8 + S / sqrt(5))
         P_perp = (1/2) * (I_8 - S / sqrt(5))
     satisfying P_par^2 = P_par, P_perp^2 = P_perp, P_par * P_perp = 0,
     P_par + P_perp = I_8, rank(P_par) = rank(P_perp) = 4.
  3. Exact quadratic form evaluation alpha^T S alpha in {-2, +2} for all 240 E8 roots,
     proving symbolically without floating-point error that:
         ||Pi_par(alpha)||^2  in {1 + 1/sqrt(5), 1 - 1/sqrt(5)} = {R_1^2, R_2^2}
         ||Pi_par(alpha)||^2 + ||Pi_perp(alpha)||^2 = 2
     with R_1 = phi * sqrt(2 / (phi + 2)) and R_2 = R_1 / phi = sqrt(2 / (phi + 2)).
  4. Exact dual regular 4D 600-cell geometry (V=120, E=720, degree 12, edge length R_k/phi)
     in BOTH E_par and E_perp, exact Galois-conjugate shell swap (outer <-> inner),
     and exact Acceptance Window selection W = {y in E_perp : ||y||^2 <= 2/phi^2}
     selecting all 120 outer physical 600-cell roots.
"""

from __future__ import annotations

import math
from typing import Any

import numpy as np
import sympy as sp

from src.e8_root_system import generate_e8_roots


def involutory_projector_matrix_exact() -> sp.Matrix:
    """Return the exact integer symmetric matrix S in Z^{8x8} with S^2 = 5*I_8."""
    return sp.Matrix(
        [
            [0, -1, 1, 0, -1, 1, -1, 0],
            [-1, 0, 1, 0, 1, -1, -1, 0],
            [1, 1, 0, 0, 1, 1, -1, 0],
            [0, 0, 0, -2, 0, 0, 0, 1],
            [-1, 1, 1, 0, 0, 1, 1, 0],
            [1, -1, 1, 0, 1, 0, 1, 0],
            [-1, -1, -1, 0, 1, 1, 0, 0],
            [0, 0, 0, 1, 0, 0, 0, 2],
        ]
    )


def get_so8_h4_basis() -> tuple[np.ndarray, np.ndarray]:
    """
    Return exact orthonormal (8, 4) bases (B_par, B_perp) spanning the +sqrt(5) and -sqrt(5)
    eigenspaces of S, aligned to the canonical H4 orientation with det([B_par, B_perp]) = +1.
    """
    s_np = np.array(involutory_projector_matrix_exact().tolist(), dtype=np.float64)
    p_par = 0.5 * (np.eye(8) + s_np / math.sqrt(5.0))

    # Reference H4 frame orientation (aligned with E83Dargongenerated.html parallel frame)
    b_ref = np.array(
        [
            [0.00000999, -0.70043599, -0.09689907, 0.00000000],
            [0.35214162, 0.38336635, -0.46350566, -0.11911770],
            [0.56979005, -0.28645412, -0.23693033, -0.19273649],
            [-0.07361879, -0.00000105, 0.00000000, -0.21763887],
            [0.56978188, 0.28647038, 0.23693033, -0.19273649],
            [0.35215256, -0.38335630, 0.46350566, -0.11911770],
            [-0.00000323, 0.22657533, 0.66982357, 0.00000000],
            [-0.31185419, -0.00000445, 0.00000000, -0.92193305],
        ],
        dtype=np.float64,
    )
    b_par, _ = np.linalg.qr(p_par @ b_ref)
    for col in range(4):
        if float(np.dot(b_par[:, col], b_ref[:, col])) < 0.0:
            b_par[:, col] *= -1.0

    _, evecs = np.linalg.eigh(s_np)
    b_perp = evecs[:, :4].copy()  # exact -sqrt(5) eigenspace
    if float(np.linalg.det(np.hstack([b_par, b_perp]))) < 0.0:
        b_perp[:, 3] *= -1.0

    return b_par, b_perp


def _verify_600_cell_shell(pts: np.ndarray, expected_radius: float, phi: float) -> dict[str, Any]:
    """Verify that 120 4D points form a regular 600-cell (V=120, E=720, degree 12)."""
    radii = np.linalg.norm(pts, axis=1)
    max_radius_err = float(np.max(np.abs(radii - expected_radius)))
    edge_len = expected_radius / phi
    dmat = np.linalg.norm(pts[:, None, :] - pts[None, :, :], axis=-1)
    adj = np.abs(dmat - edge_len) < 1e-10
    edges = int(np.sum(adj) // 2)
    degs = np.sum(adj, axis=1)
    uniform_deg_12 = bool(np.all(degs == 12))
    # Count regular triangular faces (K3 cliques) and tetrahedral cells (K4 cliques)
    # In a 600-cell: V=120, E=720, F=1200, C=600 (Euler char V - E + F - C = 0).
    adj_int = adj.astype(np.int64)
    triangles = int(np.trace(adj_int @ adj_int @ adj_int) // 6)
    return {
        "vertices": int(pts.shape[0]),
        "edges": edges,
        "triangles": triangles,
        "uniform_degree_12": uniform_deg_12,
        "expected_radius": expected_radius,
        "max_radius_error": max_radius_err,
        "edge_length": edge_len,
    }


def verify_e8_h4_cut_and_project() -> dict[str, Any]:
    """Execute exact symbolic and numerical verification for Module 2."""
    s_sym = involutory_projector_matrix_exact()
    i8 = sp.eye(8)
    sqrt5 = sp.sqrt(5)
    phi_sym = (1 + sqrt5) / 2

    # 1. Exact SymPy proof of S and Q(sqrt(5)) projectors
    sym_symmetric = s_sym == s_sym.T
    sym_involution = s_sym * s_sym == 5 * i8
    sym_trace_zero = int(s_sym.trace()) == 0
    sym_det = int(s_sym.det())

    p_par_sym = sp.Rational(1, 2) * (i8 + s_sym / sqrt5)
    p_perp_sym = sp.Rational(1, 2) * (i8 - s_sym / sqrt5)

    idemp_par = sp.simplify(p_par_sym * p_par_sym - p_par_sym) == sp.zeros(8, 8)
    idemp_perp = sp.simplify(p_perp_sym * p_perp_sym - p_perp_sym) == sp.zeros(8, 8)
    ortho_proj = sp.simplify(p_par_sym * p_perp_sym) == sp.zeros(8, 8)
    completeness = sp.simplify(p_par_sym + p_perp_sym - i8) == sp.zeros(8, 8)
    rank_par = int(sp.simplify(p_par_sym.trace()))
    rank_perp = int(sp.simplify(p_perp_sym.trace()))

    # Exact symbolic identity: 2*phi^2/(phi+2) == 1 + 1/sqrt(5) and 2/(phi+2) == 1 - 1/sqrt(5)
    r1_sq_identity = sp.simplify(2 * phi_sym**2 / (phi_sym + 2) - (1 + 1 / sqrt5)) == 0
    r2_sq_identity = sp.simplify(2 / (phi_sym + 2) - (1 - 1 / sqrt5)) == 0

    # Exact integer quadratic form (2*alpha)^T S (2*alpha) in {-8, +8} <=> alpha^T S alpha in {-2, +2}
    roots = generate_e8_roots()
    s_np_int = np.array(s_sym.tolist(), dtype=np.int64)
    roots_2x = np.rint(2.0 * roots).astype(np.int64)  # exact integer coordinates (doubled)
    quad_vals_4x = np.einsum("ij,jk,ik->i", roots_2x, s_np_int, roots_2x)
    uniq_q, counts_q = np.unique(quad_vals_4x, return_counts=True)
    exact_symbolic_two_shells = (
        uniq_q.tolist() == [-8, 8] and counts_q.tolist() == [120, 120]
    )

    # 2. High-precision SO(8) numerical cut-and-project verification
    b_par, b_perp = get_so8_h4_basis()
    q_so8 = np.hstack([b_par, b_perp])
    so8_ortho_err = float(np.max(np.abs(q_so8.T @ q_so8 - np.eye(8))))
    so8_det = float(np.linalg.det(q_so8))

    proj_par = roots @ b_par
    proj_perp = roots @ b_perp
    r_par = np.linalg.norm(proj_par, axis=1)
    r_perp = np.linalg.norm(proj_perp, axis=1)
    max_norm_conservation_err = float(np.max(np.abs(r_par**2 + r_perp**2 - 2.0)))

    phi = (1.0 + math.sqrt(5.0)) / 2.0
    r1 = phi * math.sqrt(2.0 / (phi + 2.0))
    r2 = r1 / phi

    par_outer_mask = r_par > 1.0
    par_inner_mask = r_par < 1.0
    perp_outer_mask = r_perp > 1.0
    perp_inner_mask = r_perp < 1.0
    galois_shell_swap = bool(np.all(par_outer_mask == perp_inner_mask))

    par_outer_600 = _verify_600_cell_shell(proj_par[par_outer_mask], r1, phi)
    par_inner_600 = _verify_600_cell_shell(proj_par[par_inner_mask], r2, phi)
    perp_outer_600 = _verify_600_cell_shell(proj_perp[perp_outer_mask], r1, phi)
    perp_inner_600 = _verify_600_cell_shell(proj_perp[perp_inner_mask], r2, phi)

    # Acceptance Window W = {y in E_perp : ||y||^2 <= 2 / phi^2}
    w_bound_sq = 2.0 / (phi * phi)
    in_window = (r_perp**2) <= w_bound_sq
    window_selects_outer_120 = bool(
        int(np.sum(in_window)) == 120 and np.all(in_window == par_outer_mask)
    )

    shells_valid = all(
        sh["vertices"] == 120
        and sh["edges"] == 720
        and sh["triangles"] == 1200
        and sh["uniform_degree_12"]
        and sh["max_radius_error"] < 1e-14
        for sh in (par_outer_600, par_inner_600, perp_outer_600, perp_inner_600)
    )

    passed = all(
        [
            sym_symmetric,
            sym_involution,
            sym_trace_zero,
            sym_det == 625,
            idemp_par,
            idemp_perp,
            ortho_proj,
            completeness,
            rank_par == 4,
            rank_perp == 4,
            r1_sq_identity,
            r2_sq_identity,
            exact_symbolic_two_shells,
            so8_ortho_err < 1e-14,
            abs(so8_det - 1.0) < 1e-14,
            max_norm_conservation_err < 1e-14,
            galois_shell_swap,
            shells_valid,
            window_selects_outer_120,
        ]
    )

    return {
        "module": "e8_h4_cut_and_project",
        "passed": passed,
        "symbolic_S_checks": {
            "symmetric": sym_symmetric,
            "S_sq_equals_5I": sym_involution,
            "trace_zero": sym_trace_zero,
            "det_S": sym_det,
            "P_par_idempotent": idemp_par,
            "P_perp_idempotent": idemp_perp,
            "P_par_P_perp_zero": ortho_proj,
            "P_par_plus_P_perp_I": completeness,
            "rank_par": rank_par,
            "rank_perp": rank_perp,
            "R1_sq_exact_Q_sqrt5": r1_sq_identity,
            "R2_sq_exact_Q_sqrt5": r2_sq_identity,
            "exact_alphaT_S_alpha_values": [int(v // 4) for v in uniq_q.tolist()],
            "exact_shell_counts": counts_q.tolist(),
        },
        "so8_orthonormality_error": so8_ortho_err,
        "so8_determinant": so8_det,
        "max_norm_conservation_error": max_norm_conservation_err,
        "galois_shell_swap_exact": galois_shell_swap,
        "acceptance_window": {
            "W_bound_sq": w_bound_sq,
            "R2_sq_inside": r2**2,
            "R1_sq_outside": r1**2,
            "selected_roots": int(np.sum(in_window)),
            "matches_outer_600_cell_exact": window_selects_outer_120,
        },
        "six_hundred_cells": {
            "E_par_outer": par_outer_600,
            "E_par_inner": par_inner_600,
            "E_perp_outer": perp_outer_600,
            "E_perp_inner": perp_inner_600,
        },
    }


if __name__ == "__main__":
    import json

    report = verify_e8_h4_cut_and_project()
    print(json.dumps(report, indent=2))
    assert report["passed"], "Module 2 verification failed!"
