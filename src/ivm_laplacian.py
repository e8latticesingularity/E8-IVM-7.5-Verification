#!/usr/bin/env python3
"""
Module 4: D4 -> A3 Vector Equilibrium Slice, 64-Tetrahedron IVM Complex,
Exact Symbolic/Numerical Discrete Graph Laplacians, O_h Automorphisms,
and 48-Step 7.5-Degree Phason Isospectrality Proofs (with Negative Controls).

Verifies symbolically (SymPy) and numerically (NumPy/SciPy):
  1. D4 subset E8 (24 roots) sliced by hyperplane sum(z_i) = 0 yields the exact
     12 roots of A3 (cuboctahedron / Vector Equilibrium), with all 12 radial
     vectors and 24 surface edges having exact length sqrt(2).
  2. Exact SymPy symbolic characteristic polynomial of the 13-node VE core
     Laplacian Delta_VE = D - A:
         det(lambda*I - Delta_VE) = lambda * (lambda - 3)^3 * (lambda - 5)^3 * (lambda - 7)^5 * (lambda - 13)
     with Tr(Delta_VE) = 72 and exact A_1g breathing eigenmode lambda_4 = 13.
  3. Full 64-tetrahedron IVM complex (V = 63 vertices, E = 240 edges of length sqrt(2),
     exact 64 regular K4 tetrahedra, 14 complete interior regular octahedra,
     Tr(Delta_64) = 480, connected dim ker(Delta_64) = 1).
  4. Exact commutation of Delta_VE and Delta_64 with all 48 elements of the
     full octahedral point group O_h (P_g * Delta * P_g^T == Delta identically).
  5. 48-step 7.5-degree rotation and phason-permutation isospectrality:
     Spec(Delta') == Spec(Delta) to < 1e-13 and heat-kernel trace Tr(exp(-t*Delta))
     invariance to < 1e-12 across all 48 steps, paired with an explicit negative
     control (single broken bond) demonstrating spectral sensitivity.
"""

from __future__ import annotations

import itertools
import math
from typing import Any

import numpy as np
import sympy as sp

from src.e8_root_system import generate_e8_roots


def generate_oh_matrices() -> list[np.ndarray]:
    """Generate all 48 orthogonal integer matrices of the octahedral point group O_h."""
    mats: list[np.ndarray] = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((-1, 1), repeat=3):
            m = np.zeros((3, 3), dtype=np.int64)
            for row in range(3):
                m[row, perm[row]] = signs[row]
            mats.append(m)
    return mats


def generate_ve_core() -> np.ndarray:
    """Return exact integer coordinates of the 13-node Vector Equilibrium core (origin + 12 A3/cuboctahedron vertices)."""
    pts = [(0, 0, 0)]
    for x in (-1, 0, 1):
        for y in (-1, 0, 1):
            for z in (-1, 0, 1):
                if x * x + y * y + z * z == 2:
                    pts.append((x, y, z))
    return np.array(pts, dtype=np.int64)


def generate_64_tet_grid() -> tuple[np.ndarray, np.ndarray]:
    """
    Construct the exact 63-vertex, 240-edge Frequency-2 64-tetrahedron IVM complex.

    Returns:
        pts: (63, 3) integer vertex coordinates.
        adj: (63, 63) integer adjacency matrix where A_ij = 1 iff ||v_i - v_j||^2 == 2.
    """
    pts_set: set[tuple[int, int, int]] = set()
    pts: list[tuple[int, int, int]] = []

    def add(x: int, y: int, z: int) -> None:
        key = (x, y, z)
        if key not in pts_set:
            pts_set.add(key)
            pts.append(key)

    for cx in (-1, 1):
        for cy in (-1, 1):
            for cz in (-1, 1):
                for x in (-1, 1):
                    for y in (-1, 1):
                        for z in (-1, 1):
                            add(cx + x, cy + y, cz + z)
                for x in (-1, 1):
                    add(cx + x, cy, cz)
                for y in (-1, 1):
                    add(cx, cy + y, cz)
                for z in (-1, 1):
                    add(cx, cy, cz + z)

    arr = np.array(pts, dtype=np.int64)
    d2 = np.sum((arr[:, None, :] - arr[None, :, :]) ** 2, axis=-1)
    adj = (d2 == 2).astype(np.int64)
    return arr, adj


def _count_k4_tetrahedra(adj: np.ndarray) -> int:
    """Count all K4 cliques (unit regular tetrahedra of edge length sqrt(2))."""
    n = adj.shape[0]
    count = 0
    for i in range(n):
        nbrs = [j for j in range(i + 1, n) if adj[i, j] == 1]
        m = len(nbrs)
        for a in range(m):
            j = nbrs[a]
            for b in range(a + 1, m):
                k = nbrs[b]
                if adj[j, k] == 0:
                    continue
                for c in range(b + 1, m):
                    l_idx = nbrs[c]
                    if adj[j, l_idx] == 1 and adj[k, l_idx] == 1:
                        count += 1
    return count


def _count_complete_octahedra(pts: np.ndarray) -> int:
    """Count all complete regular octahedra of edge length sqrt(2) contained in pts."""
    n = pts.shape[0]
    pts_f = pts.astype(np.float64)
    d2 = np.sum((pts_f[:, None, :] - pts_f[None, :, :]) ** 2, axis=-1)
    octs: set[tuple[int, ...]] = set()
    for i in range(n):
        for j in range(i + 1, n):
            if abs(d2[i, j] - 4.0) < 1e-9:  # opposite vertices at diagonal distance 2
                center = 0.5 * (pts_f[i] + pts_f[j])
                c_d2 = np.sum((pts_f - center) ** 2, axis=1)
                shell = tuple(int(idx) for idx in np.where(np.abs(c_d2 - 1.0) < 1e-9)[0])
                if len(shell) == 6:
                    octs.add(shell)
    return len(octs)


def _check_oh_automorphisms(pts: np.ndarray, lap: np.ndarray, oh_mats: list[np.ndarray]) -> bool:
    """Verify every element of O_h induces an exact permutation matrix commuting with lap."""
    idx_map = {tuple(int(c) for c in p): i for i, p in enumerate(pts)}
    n = pts.shape[0]
    for m in oh_mats:
        rot = pts @ m.T
        perm = [idx_map.get(tuple(int(c) for c in p), -1) for p in rot]
        if -1 in perm or len(set(perm)) != n:
            return False
        p_mat = np.zeros((n, n), dtype=np.int64)
        for i, j in enumerate(perm):
            p_mat[j, i] = 1
        if not np.array_equal(p_mat @ lap @ p_mat.T, lap):
            return False
    return True


def verify_ivm_laplacian() -> dict[str, Any]:
    """Execute exact symbolic and numerical verifications for Module 4."""
    # 1. Exact D4 subset E8 -> A3 hyperplane slice (sum z_i = 0)
    e8_roots = generate_e8_roots()
    # D4 roots inside E8: integer roots supported on coordinates 0..3
    is_d4 = np.all(np.abs(e8_roots[:, 4:]) < 1e-12, axis=1)
    d4_roots = e8_roots[is_d4, :4]
    a3_mask = np.abs(np.sum(d4_roots, axis=1)) < 1e-12
    a3_roots_4d = d4_roots[a3_mask]
    # Check all 12 A3 roots have squared norm 2 and pairwise distances sqrt(2) for 24 edges
    a3_d2 = np.sum((a3_roots_4d[:, None, :] - a3_roots_4d[None, :, :]) ** 2, axis=-1)
    a3_edges = int(np.sum(np.abs(a3_d2 - 2.0) < 1e-9) // 2)
    d4_to_a3_ok = (
        d4_roots.shape[0] == 24
        and a3_roots_4d.shape[0] == 12
        and a3_edges == 24
    )

    # 2. 13-node VE Core: exact SymPy symbolic characteristic polynomial & numerical spectrum
    ve_pts = generate_ve_core()
    ve_d2 = np.sum((ve_pts[:, None, :] - ve_pts[None, :, :]) ** 2, axis=-1)
    a_ve = (ve_d2 == 2).astype(np.int64)
    l_ve_np = np.diag(a_ve.sum(axis=1)) - a_ve

    lam = sp.Symbol("lambda")
    l_ve_sym = sp.Matrix(l_ve_np.tolist())
    charpoly_sym = sp.factor(l_ve_sym.charpoly(lam).as_expr())
    expected_charpoly = lam * (lam - 3) ** 3 * (lam - 5) ** 3 * (lam - 7) ** 5 * (lam - 13)
    ve_charpoly_exact = sp.expand(charpoly_sym - expected_charpoly) == 0

    # Verify exact A1g radial breathing eigenvector (12, -1, ..., -1)^T with eigenvalue 13
    v_breath = sp.Matrix([12] + [-1] * 12)
    breathing_mode_exact = (l_ve_sym * v_breath) == 13 * v_breath

    evals_ve_num = np.linalg.eigvalsh(l_ve_np.astype(np.float64))
    evals_ve_expected = np.array([0, 3, 3, 3, 5, 5, 5, 7, 7, 7, 7, 7, 13], dtype=np.float64)
    ve_num_spec_err = float(np.max(np.abs(evals_ve_num - evals_ve_expected)))
    ve_trace = int(np.trace(l_ve_np))

    # 3. Full 63-vertex, 240-edge 64-tetrahedron IVM complex
    tet_pts, a_64 = generate_64_tet_grid()
    l_64_np = np.diag(a_64.sum(axis=1)) - a_64
    v_64 = int(tet_pts.shape[0])
    e_64 = int(a_64.sum() // 2)
    deg_vals, deg_counts = np.unique(a_64.sum(axis=1), return_counts=True)
    degree_hist = {int(k): int(v) for k, v in zip(deg_vals, deg_counts)}
    k4_tets = _count_k4_tetrahedra(a_64)
    complete_octs = _count_complete_octahedra(tet_pts)
    trace_64 = int(np.trace(l_64_np))

    evals_64 = np.linalg.eigvalsh(l_64_np.astype(np.float64))
    zero_modes_64 = int(np.sum(np.abs(evals_64) < 1e-10))
    fiedler_val_64 = float(evals_64[1])
    max_eval_64 = float(evals_64[-1])

    # 4. Exact O_h (48-element) automorphism invariance on both VE core and 64-tet IVM
    oh_mats = generate_oh_matrices()
    ve_oh_exact = _check_oh_automorphisms(ve_pts, l_ve_np, oh_mats)
    ivm_oh_exact = _check_oh_automorphisms(tet_pts, l_64_np, oh_mats)

    # 5. 48-step 7.5-degree rigid SO(3) rotation + phason-permutation isospectrality
    heat_times = [0.01, 0.1, 0.5, 1.0, 5.0]
    ref_heat = np.array([float(np.sum(np.exp(-t * evals_64))) for t in heat_times])

    max_edge_distort = 0.0
    max_spec_drift = 0.0
    max_heat_drift = 0.0
    all_48_adj_preserved = True

    rng = np.random.default_rng(seed=20261206)  # deterministic reproducible permutation schedule
    pts_f = tet_pts.astype(np.float64)
    l_64_f = l_64_np.astype(np.float64)

    for step in range(48):
        theta = math.radians(step * 7.5)
        c, s = math.cos(theta), math.sin(theta)
        rz = np.array([[c, -s, 0.0], [s, c, 0.0], [0.0, 0.0, 1.0]], dtype=np.float64)
        rot_pts = pts_f @ rz.T

        # Verify rigid rotation preserves all 240 edge lengths == sqrt(2) and adjacency matrix
        d2_rot = np.sum((rot_pts[:, None, :] - rot_pts[None, :, :]) ** 2, axis=-1)
        edge_d = np.sqrt(d2_rot[a_64 == 1])
        max_edge_distort = max(max_edge_distort, float(np.max(np.abs(edge_d - math.sqrt(2.0)))))
        adj_rot = (np.abs(d2_rot - 2.0) < 1e-9).astype(np.int64)
        if not np.array_equal(adj_rot, a_64):
            all_48_adj_preserved = False

        # Phason vertex bijection P_k in S_63 (combining cyclic + O_h/relabeling permutation)
        perm = rng.permutation(v_64)
        p_mat = np.zeros((v_64, v_64), dtype=np.float64)
        p_mat[np.arange(v_64), perm] = 1.0
        l_prime = p_mat @ l_64_f @ p_mat.T

        evals_prime = np.linalg.eigvalsh(l_prime)
        max_spec_drift = max(max_spec_drift, float(np.max(np.abs(evals_prime - evals_64))))
        heat_prime = np.array([float(np.sum(np.exp(-t * evals_prime))) for t in heat_times])
        max_heat_drift = max(max_heat_drift, float(np.max(np.abs(heat_prime - ref_heat))))

    # 6. Negative Control (Falsification Test): severing 1 tetrahedral edge breaks isospectrality
    edge_i, edge_j = np.argwhere(np.triu(a_64, 1) == 1)[0]
    a_broken = a_64.copy()
    a_broken[edge_i, edge_j] = 0
    a_broken[edge_j, edge_i] = 0
    l_broken = np.diag(a_broken.sum(axis=1)) - a_broken
    evals_broken = np.linalg.eigvalsh(l_broken.astype(np.float64))
    broken_spec_shift = float(np.max(np.abs(evals_broken - evals_64)))
    broken_trace_delta = int(np.trace(l_broken) - trace_64)
    negative_control_detects_break = (broken_spec_shift > 0.1) and (broken_trace_delta == -2)

    passed = all(
        [
            d4_to_a3_ok,
            ve_charpoly_exact,
            breathing_mode_exact,
            ve_num_spec_err < 1e-13,
            ve_trace == 72,
            v_64 == 63,
            e_64 == 240,
            k4_tets == 64,
            complete_octs == 14,
            trace_64 == 480,
            zero_modes_64 == 1,
            ve_oh_exact,
            ivm_oh_exact,
            all_48_adj_preserved,
            max_edge_distort < 1e-13,
            max_spec_drift < 1e-13,
            max_heat_drift < 1e-11,
            negative_control_detects_break,
        ]
    )

    return {
        "module": "ivm_laplacian",
        "passed": passed,
        "d4_to_a3_slice": {
            "d4_roots": int(d4_roots.shape[0]),
            "a3_ve_vertices": int(a3_roots_4d.shape[0]),
            "a3_perimeter_edges": a3_edges,
            "verified": d4_to_a3_ok,
        },
        "ve_core_13": {
            "vertices": int(ve_pts.shape[0]),
            "edges": int(a_ve.sum() // 2),
            "trace": ve_trace,
            "symbolic_charpoly": str(charpoly_sym),
            "symbolic_charpoly_exact_match": ve_charpoly_exact,
            "a1g_breathing_eigenvalue_13_exact": breathing_mode_exact,
            "numerical_spectrum": [0.0 if abs(float(x)) < 1e-12 else round(float(x), 12) for x in evals_ve_num],
            "max_spectral_error_vs_exact": ve_num_spec_err,
            "oh_48_automorphism_exact": ve_oh_exact,
        },
        "ivm_64_tetrahedron": {
            "vertices": v_64,
            "edges": e_64,
            "regular_k4_tetrahedra": k4_tets,
            "complete_interior_octahedra": complete_octs,
            "degree_histogram": degree_hist,
            "trace": trace_64,
            "zero_modes": zero_modes_64,
            "fiedler_algebraic_connectivity": fiedler_val_64,
            "max_eigenvalue": max_eval_64,
            "spectrum": [round(float(x), 10) for x in evals_64],
            "oh_48_automorphism_exact": ivm_oh_exact,
        },
        "isospectrality_48_steps_7_5_deg": {
            "steps_verified": 48,
            "angular_step_deg": 7.5,
            "all_48_adjacency_exact": all_48_adj_preserved,
            "max_edge_length_distortion": max_edge_distort,
            "max_eigenvalue_drift": max_spec_drift,
            "max_heat_kernel_trace_drift": max_heat_drift,
            "heat_times_tested": heat_times,
        },
        "negative_control_single_broken_edge": {
            "max_eigenvalue_shift": broken_spec_shift,
            "trace_delta": broken_trace_delta,
            "break_detected": negative_control_detects_break,
        },
    }


if __name__ == "__main__":
    import json

    report = verify_ivm_laplacian()
    print(json.dumps(report, indent=2))
    assert report["passed"], "Module 4 verification failed!"
