#!/usr/bin/env python3
"""
Deterministic exact integer certificate generator for E8-IVM-7.5 Lean 4 formalization.

Generates four pure-integer Lean 4 certificate files under lean/E8IVM/Certificates/:
  1. CertIcosianHamming.lean : C(E8), G_icosian, G_hammingA + lower-triangular LDL^T congruence certs
  2. CertLeech24.lean        : G_E8, T_int, H_L24, M_span (cols32 * M_span = H_L24), G_L24, W_L24
  3. CertIVMSpectra.lean     : VE 13x13 eigenbasis, L64 63x63 companion similarity + nonsingularity cert,
                               reduced 62x62 Kirchhoff congruence cert, and max-flow/min-cut witnesses
  4. CertSimplicialHodge.lean: K_64 simplices, d0/d1/d2 matrices, and cleared-denominator integer
                               chain-homotopy / splitting certificates proving Betti = (1, 0, 14, 0)
"""

from __future__ import annotations

import itertools
import math
import os
import sys
from collections import deque
from fractions import Fraction
from pathlib import Path

REPO_ROOT = Path("/home/nh/Dokumente/E8-IVM-7.5-Verification")
sys.path.insert(0, str(REPO_ROOT))

import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

from src.e8_root_system import e8_simple_roots_exact
from src.fano_g2_and_icosian import FANO_LINES
from src.ivm_laplacian import generate_64_tet_grid, generate_ve_core

OUT_DIR = REPO_ROOT / "lean" / "E8IVM" / "Certificates"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def lcm_list(nums: list[int]) -> int:
    acc = 1
    for n in nums:
        acc = math.lcm(acc, abs(n))
    return acc


def compute_lower_tri_congruence(M_int: list[list[int]]) -> tuple[list[list[int]], list[int]]:
    """
    For symmetric positive-definite integer matrix M (n x n), compute exact lower-triangular
    integer matrix W (W_ii > 0, W_ij = 0 for i < j) and positive integer vector c such that:
        W * M * W^T = diag(c).
    Uses exact rational Gram-Schmidt / Cholesky LDL^T via Fraction (fast and exact).
    """
    n = len(M_int)
    # Use Fraction for speed over large n (e.g. 62x62)
    A = [[Fraction(M_int[i][j]) for j in range(n)] for i in range(n)]
    L = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    D = [Fraction(0) for _ in range(n)]
    for i in range(n):
        L[i][i] = Fraction(1)
        for j in range(i):
            s = A[i][j]
            for k in range(j):
                s -= L[i][k] * L[j][k] * D[k]
            L[i][j] = s / D[j]
        s = A[i][i]
        for k in range(i):
            s -= L[i][k] * L[i][k] * D[k]
        assert s > 0, f"Matrix not positive definite at pivot {i}: {s}"
        D[i] = s

    # Invert unit lower-triangular L -> Linv
    Linv = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        Linv[i][i] = Fraction(1)
        for j in range(i):
            s = Fraction(0)
            for k in range(j, i):
                s -= L[i][k] * Linv[k][j]
            Linv[i][j] = s

    # Scale each row i of Linv by s_i so that W[i] is integral AND c[i] = s_i^2 * D[i] is integral
    W: list[list[int]] = []
    c: list[int] = []
    for i in range(n):
        den_row = lcm_list([x.denominator for x in Linv[i]])
        # Ensure (s_i^2 * D[i]) is also integer: need D[i].denominator | s_i^2
        # Simply multiply den_row by any needed factor from D[i].denominator
        s_i = den_row
        rem = D[i].denominator // math.gcd(D[i].denominator, s_i * s_i)
        if rem > 1:
            # Make rem square-free factor multiply s_i
            s_i *= rem
        row_int = [int(x * s_i) for x in Linv[i]]
        ci_frac = D[i] * s_i * s_i
        assert ci_frac.denominator == 1 and ci_frac.numerator > 0
        W.append(row_int)
        c.append(int(ci_frac.numerator))

    # Double-check exact identity W * M * W^T == diag(c)
    # First compute WM = W * M
    WM = [
        [sum(W[i][k] * M_int[k][j] for k in range(i + 1)) for j in range(n)]
        for i in range(n)
    ]
    for i in range(n):
        for j in range(n):
            val = sum(WM[i][k] * W[j][k] for k in range(j + 1))
            expected = c[i] if i == j else 0
            assert val == expected, f"Congruence mismatch at ({i},{j}): {val} != {expected}"
    return W, c


def fmt_int_list(arr: list[int]) -> str:
    return "#[" + ", ".join(str(x) for x in arr) + "]"


def fmt_int_mat(mat: list[list[int]], indent: str = "  ") -> str:
    lines = ["#["]
    for i, row in enumerate(mat):
        comma = "," if i + 1 < len(mat) else ""
        lines.append(f"{indent}#[{', '.join(str(x) for x in row)}]{comma}")
    lines.append("]")
    return "\n".join(lines)


def gen_cert_icosian_hamming() -> None:
    print("Generating CertIcosianHamming.lean...")
    # 1. C(E8)
    S8 = e8_simple_roots_exact()
    C8_sp = S8 * S8.T
    C8 = [[int(C8_sp[i, j]) for j in range(8)] for i in range(8)]
    C8_inv_sp = C8_sp.inv()
    C8_inv = [[int(C8_inv_sp[i, j]) for j in range(8)] for i in range(8)]
    W_E8, diag_E8 = compute_lower_tri_congruence(C8)

    # 2. Icosian HNF Z-basis & weighted trace Gram G_icosian
    phi = (1 + sp.sqrt(5)) / 2
    phinv = phi - 1
    icosians = []
    for i in range(4):
        for s in (-1, 1):
            v = [sp.Integer(0)] * 4
            v[i] = sp.Integer(s)
            icosians.append(tuple(v))
    for signs in itertools.product((-1, 1), repeat=4):
        icosians.append(tuple(sp.Rational(s, 2) for s in signs))
    even_perms = [
        p
        for p in itertools.permutations(range(4))
        if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0
    ]
    base_vals = [sp.Integer(0), sp.Rational(1, 2), sp.simplify(phinv / 2), sp.simplify(phi / 2)]
    for p in even_perms:
        for s1, s2, s3 in itertools.product((-1, 1), repeat=3):
            vals = [sp.Integer(0), s1 * base_vals[1], s2 * base_vals[2], s3 * base_vals[3]]
            icosians.append(tuple(sp.simplify(vals[p[i]]) for i in range(4)))
    icosians = list(dict.fromkeys(icosians))
    assert len(icosians) == 120

    def weighted_ip(x, y):
        re_xy = sp.expand(sum(a * b for a, b in zip(x, y)))
        term = sp.expand((1 + 1 / sp.sqrt(5)) * re_xy)
        return sp.simplify(term + term.subs(sp.sqrt(5), -sp.sqrt(5)))

    def to_Q8(q):
        coords = []
        for expr in q:
            e = sp.expand(expr)
            b = e.coeff(sp.sqrt(5))
            a = sp.simplify(e - b * sp.sqrt(5))
            coords.extend([sp.Rational(a - b), sp.Rational(2 * b)])
        return coords

    all240 = icosians + [tuple(sp.simplify(phinv * c) for c in q) for q in icosians]
    M_int = [[int(2 * x) for x in to_Q8(q)] for q in all240]
    H_icos = hermite_normal_form(sp.Matrix(M_int).T)
    # Rows of icosian_zbasis_2x are the 8 basis elements as 8-tuples [2u0, 2v0, 2u1, 2v1, 2u2, 2v2, 2u3, 2v3]
    # representing c_k = (2u_k)/2 + (2v_k)/2 * phi = (2u_k + v_k)/2 + (v_k/2)*sqrt(5)
    icos_basis_2x = [[int(H_icos[row, col]) for row in range(8)] for col in range(8)]
    zbasis = [
        tuple(sp.simplify(sp.Rational(icos_basis_2x[i][2 * k], 2) + sp.Rational(icos_basis_2x[i][2 * k + 1], 2) * phi) for k in range(4))
        for i in range(8)
    ]
    G_icos_sp = sp.Matrix([[weighted_ip(zbasis[i], zbasis[j]) for j in range(8)] for i in range(8)])
    assert int(G_icos_sp.det()) == 1
    G_icos = [[int(G_icos_sp[i, j]) for j in range(8)] for i in range(8)]
    W_icos, diag_icos = compute_lower_tri_congruence(G_icos)

    # 3. Hamming [8,4,4] Construction A
    G_H8 = np.array(
        [
            [1, 0, 0, 0, 0, 1, 1, 1],
            [0, 1, 0, 0, 1, 0, 1, 1],
            [0, 0, 1, 0, 1, 1, 0, 1],
            [0, 0, 0, 1, 1, 1, 1, 0],
        ],
        dtype=int,
    )
    M_consA = np.vstack([G_H8, 2 * np.eye(8, dtype=int)])
    H_A_sp = hermite_normal_form(sp.Matrix(M_consA.T))
    G_A_sp = (H_A_sp.T * H_A_sp) / 2
    assert int(G_A_sp.det()) == 1
    H_A = [[int(H_A_sp[i, j]) for j in range(8)] for i in range(8)]
    G_A = [[int(G_A_sp[i, j]) for j in range(8)] for i in range(8)]
    W_A, diag_A = compute_lower_tri_congruence(G_A)

    content = f"""/-
Auto-generated exact integer certificates for E8 Cartan, Icosian HNF, and Hamming Construction A.
Generated deterministically by lean/scripts/gen_certificates.py.
-/
namespace E8IVM.Certs

def C_E8_arr : Array (Array Int) :=
{fmt_int_mat(C8)}

def C_E8_inv_arr : Array (Array Int) :=
{fmt_int_mat(C8_inv)}

def W_E8_arr : Array (Array Int) :=
{fmt_int_mat(W_E8)}

def diag_E8_arr : Array Int := {fmt_int_list(diag_E8)}

def icosian_zbasis_2x_arr : Array (Array Int) :=
{fmt_int_mat(icos_basis_2x)}

def G_icosian_arr : Array (Array Int) :=
{fmt_int_mat(G_icos)}

def W_icosian_arr : Array (Array Int) :=
{fmt_int_mat(W_icos)}

def diag_icosian_arr : Array Int := {fmt_int_list(diag_icos)}

def H_hammingA_arr : Array (Array Int) :=
{fmt_int_mat(H_A)}

def G_hammingA_arr : Array (Array Int) :=
{fmt_int_mat(G_A)}

def W_hammingA_arr : Array (Array Int) :=
{fmt_int_mat(W_A)}

def diag_hammingA_arr : Array Int := {fmt_int_list(diag_A)}

end E8IVM.Certs
"""
    (OUT_DIR / "CertIcosianHamming.lean").write_text(content)
    print("  Wrote CertIcosianHamming.lean")


def gen_cert_leech24() -> None:
    print("Generating CertLeech24.lean...")
    S8 = e8_simple_roots_exact()
    B_e8 = np.array(S8.tolist(), dtype=np.float64).T
    B_inv = np.linalg.inv(B_e8)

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
    G_E8_np = np.round(B_e8.T @ B_e8).astype(np.int64)
    T_int_np = np.round(B_inv @ T_oct @ B_e8).astype(np.int64)
    Tbar_int_np = -np.eye(8, dtype=np.int64) - T_int_np

    Z8 = np.zeros((8, 8), dtype=np.int64)
    I8 = np.eye(8, dtype=np.int64)
    cols32_np = np.hstack(
        [
            np.vstack([Tbar_int_np, Tbar_int_np, Tbar_int_np]),
            np.vstack([T_int_np, Z8, -T_int_np]),
            np.vstack([Z8, T_int_np, -T_int_np]),
            np.vstack([Z8, Z8, 2 * I8]),
        ]
    )
    cols32_sp = sp.Matrix(cols32_np.tolist())
    H_L24_sp = hermite_normal_form(cols32_sp)
    G_E8_sp = sp.Matrix(G_E8_np.tolist())
    G_E8_3 = sp.diag(G_E8_sp, G_E8_sp, G_E8_sp)
    G_L24_sp = (H_L24_sp.T * G_E8_3 * H_L24_sp) / 2
    assert int(G_L24_sp.det()) == 1

    # Also compute exact integer matrix M_span (32 x 24) such that cols32 * M_span = H_L24
    # Using Smith normal form or direct integer right-solve via HNF tracking:
    # Actually: cols32 is 24x32 of rank 24. Find integer solution M_span via unimodular column ops!
    # Even simpler: run integer column HNF manually tracking unimodular 32x32 matrix U so cols32 * U = [H, 0]
    # Or even simpler: for each col j of H_L24, solve cols32 * m = H_L24[:, j] over Z?
    # Let's track column ops on cols32 directly, OR note that cols32 has an explicit 24x24 unimodular-ish subset!
    # Let's check exact integer expressibility of H_L24 in terms of cols32 by elementary row/col ops using SymPy's domain matrix or manual Euclidean column reduction:
    A_work = [[int(cols32_np[r, c]) for c in range(32)] for r in range(24)]
    U_work = [[1 if r == c else 0 for c in range(32)] for r in range(32)]
    # Reduce A_work to column-echelon HNF from top row to bottom row (matching sympy's HNF? Wait: we only need cols32 * U_24 = H_L24_sp!)
    # If we reduce A_work to column HNF H_ours (24x24, nonzero cols 0..23), then H_ours and H_L24_sp generate the SAME Z-lattice,
    # so H_ours^{-1} * H_L24_sp is in GL_24(Z), hence M_span = U_24 * (H_ours^{-1} * H_L24_sp) is EXACT INTEGER!
    piv_col = 0
    for r in range(24):
        # Find nonzero columns in row r at c >= piv_col
        while True:
            nz = [c for c in range(piv_col, 32) if A_work[r][c] != 0]
            assert len(nz) > 0
            # Pick column with smallest |A_work[r][c]|
            best = min(nz, key=lambda c: abs(A_work[r][c]))
            if best != piv_col:
                for row in range(24):
                    A_work[row][piv_col], A_work[row][best] = A_work[row][best], A_work[row][piv_col]
                for row in range(32):
                    U_work[row][piv_col], U_work[row][best] = U_work[row][best], U_work[row][piv_col]
            if A_work[r][piv_col] < 0:
                for row in range(24):
                    A_work[row][piv_col] = -A_work[row][piv_col]
                for row in range(32):
                    U_work[row][piv_col] = -U_work[row][piv_col]
            changed = False
            pv = A_work[r][piv_col]
            for c in range(piv_col + 1, 32):
                if A_work[r][c] != 0:
                    q = A_work[r][c] // pv
                    for row in range(24):
                        A_work[row][c] -= q * A_work[row][piv_col]
                    for row in range(32):
                        U_work[row][c] -= q * U_work[row][piv_col]
                    if A_work[r][c] != 0:
                        changed = True
            if not changed:
                break
        piv_col += 1

    H_ours = sp.Matrix([[A_work[r][c] for c in range(24)] for r in range(24)])
    U_24 = sp.Matrix([[U_work[r][c] for c in range(24)] for r in range(32)])
    assert cols32_sp * U_24 == H_ours
    change_mat = H_ours.inv() * H_L24_sp
    assert all(x.is_integer for x in change_mat)
    M_span_sp = U_24 * change_mat
    assert cols32_sp * M_span_sp == H_L24_sp

    G_L24 = [[int(G_L24_sp[i, j]) for j in range(24)] for i in range(24)]
    G_L24_inv_sp = G_L24_sp.inv()
    G_L24_inv = [[int(G_L24_inv_sp[i, j]) for j in range(24)] for i in range(24)]
    W_L24, diag_L24 = compute_lower_tri_congruence(G_L24)

    H_L24 = [[int(H_L24_sp[i, j]) for j in range(24)] for i in range(24)]
    M_span = [[int(M_span_sp[i, j]) for j in range(24)] for i in range(32)]
    cols32 = [[int(cols32_sp[i, j]) for j in range(32)] for i in range(24)]
    T_int = [[int(T_int_np[i, j]) for j in range(8)] for i in range(8)]
    Tbar_int = [[int(Tbar_int_np[i, j]) for j in range(8)] for i in range(8)]

    content = f"""/-
Auto-generated exact integer certificates for 24D Turyn Leech Lattice Lambda_24.
Generated deterministically by lean/scripts/gen_certificates.py.
-/
namespace E8IVM.Certs

def T_turyn_arr : Array (Array Int) :=
{fmt_int_mat(T_int)}

def Tbar_turyn_arr : Array (Array Int) :=
{fmt_int_mat(Tbar_int)}

def cols32_turyn_arr : Array (Array Int) :=
{fmt_int_mat(cols32)}

def H_L24_arr : Array (Array Int) :=
{fmt_int_mat(H_L24)}

def M_span_L24_arr : Array (Array Int) :=
{fmt_int_mat(M_span)}

def G_L24_arr : Array (Array Int) :=
{fmt_int_mat(G_L24)}

def G_L24_inv_arr : Array (Array Int) :=
{fmt_int_mat(G_L24_inv)}

def W_L24_arr : Array (Array Int) :=
{fmt_int_mat(W_L24)}

def diag_L24_arr : Array Int := {fmt_int_list(diag_L24)}

end E8IVM.Certs
"""
    (OUT_DIR / "CertLeech24.lean").write_text(content)
    print("  Wrote CertLeech24.lean")


def companion_matrix(coeffs_monic: list[int]) -> list[list[int]]:
    """
    For monic polynomial X^d + c_{d-1} X^{d-1} + ... + c_1 X + c_0,
    where coeffs_monic = [c_0, c_1, ..., c_{d-1}], return d x d companion matrix:
      col 0..d-2 have 1 on subdiagonal; last col is [-c_0, -c_1, ..., -c_{d-1}]^T.
    """
    d = len(coeffs_monic)
    M = [[0] * d for _ in range(d)]
    for i in range(d - 1):
        M[i + 1][i] = 1
    for i in range(d):
        M[i][d - 1] = -coeffs_monic[i]
    return M


def compute_companion_similarity(L_int: list[list[int]], factors: list[tuple[list[int], int]]) -> tuple[list[list[int]], list[list[int]], list[list[int]], list[list[int]]]:
    """
    Given symmetric integer matrix L (n x n) and its exact irreducible monic polynomial factors
    [(coeffs_c0_to_cdm1, mult), ...], compute:
      B_int : n x n block-diagonal companion matrix
      Q_int : n x n nonsingular integer matrix satisfying L * Q_int = Q_int * B_int
      W_Q, U_Q : integer matrices with W_Q * Q_int = U_Q where W_Q is lower-triangular (diag > 0)
                 and U_Q is upper-triangular (nonzero diag), or equivalently W_sym * (Q_int^T Q_int) * W_sym^T = diag(c)
                 WAIT: proving det(Q_int) != 0 via lower-triangular congruence on Q_int^T Q_int is EVEN CLEANER!
                 Because Q_int^T Q_int is symmetric positive definite iff det(Q_int) != 0, and
                 W * (Q_int^T Q_int) * W^T = diag(c) proves det(Q_int)^2 > 0 => det(Q_int) != 0!
    """
    n = len(L_int)
    L_sp = sp.Matrix(L_int)
    I_n = sp.eye(n)

    cols_Q: list[list[int]] = []
    blocks: list[list[list[int]]] = []

    for coeffs, mult in factors:
        d = len(coeffs)
        # Evaluate f(L) = L^d + c_{d-1} L^{d-1} + ... + c_0 I
        fL = coeffs[0] * I_n
        Lpow = I_n
        for k in range(1, d):
            Lpow = Lpow * L_sp
            fL = fL + coeffs[k] * Lpow
        Lpow = Lpow * L_sp
        fL = fL + Lpow

        # Compute exact nullspace of f(L) over QQ
        ns = fL.nullspace()
        assert len(ns) == d * mult, f"Expected nullspace dim {d*mult}, got {len(ns)} for {coeffs}"

        # Select `mult` cyclic generators v_1, ..., v_mult in ker(f(L)) such that
        # {v_r, L v_r, ..., L^{d-1} v_r} spans ker(f(L))
        # Clear denominators on each basis vector of ns
        ns_int = []
        for vec in ns:
            den = lcm_list([sp.Rational(x).q for x in vec])
            ns_int.append([int(x * den) for x in vec])

        chosen_space: list[list[Fraction]] = []  # row-echelon basis of spanned cyclic subspaces
        def add_if_indep(vecs: list[list[int]]) -> bool:
            nonlocal chosen_space
            test = [row[:] for row in chosen_space]
            for v in vecs:
                vf = [Fraction(x) for x in v]
                for row in test:
                    # Find first nonzero pivot in row
                    p = next(idx for idx, val in enumerate(row) if val != 0)
                    if vf[p] != 0:
                        fac = vf[p] / row[p]
                        vf = [vf[k] - fac * row[k] for k in range(n)]
                if all(val == 0 for val in vf):
                    return False
                test.append(vf)
            chosen_space = test
            return True

        found_gens = 0
        for cand in ns_int:
            if found_gens == mult:
                break
            orbit = [cand]
            cur = cand
            for _ in range(d - 1):
                cur = [sum(L_int[r][k] * cur[k] for k in range(n)) for r in range(n)]
                orbit.append(cur)
            if add_if_indep(orbit):
                cols_Q.extend(orbit)
                blocks.append(companion_matrix(coeffs))
                found_gens += 1
        assert found_gens == mult, f"Could not find {mult} independent cyclic generators for {coeffs}"

    assert len(cols_Q) == n
    # Transpose cols_Q into n x n matrix Q_int
    Q_int = [[cols_Q[c][r] for c in range(n)] for r in range(n)]

    # Build block diagonal B_int
    B_int = [[0] * n for _ in range(n)]
    off = 0
    for blk in blocks:
        sz = len(blk)
        for i in range(sz):
            for j in range(sz):
                B_int[off + i][off + j] = blk[i][j]
        off += sz
    assert off == n

    # Verify exact L * Q_int == Q_int * B_int
    LQ = [[sum(L_int[i][k] * Q_int[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    QB = [[sum(Q_int[i][k] * B_int[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    assert LQ == QB, "Similarity L * Q = Q * B failed!"

    # Also compute exact cleared-denominator integer inverse of Q_int (or P*Q_int = L*U, or simpler: Q_int^T Q_int congruence!)
    # Check bit size of Q_int^T Q_int vs direct integer inverse D_Q * Q_inv = Q_int^{-1}!
    # Actually: computing an integer matrix Q_adj and positive integer d_Q such that Q_adj * Q_int = d_Q * I_n
    # OR even better: if Q_int is nonsingular, W_Q * Q_int = U_Q where W_Q is integer? No, Q_adj * Q_int = d_Q * I_n
    # directly proves Q_int is invertible over Q (with inverse (1/d_Q) * Q_adj) in ONE matrix multiply!!
    # Let's check bit size of Q_int^{-1} * d_Q!
    Q_sp = sp.Matrix(Q_int)
    Q_inv_sp = Q_sp.inv()
    # Clear denominator per row: D_diag * I = Q_inv_scaled * Q_int!
    # Wait: even better, if R_Q * Q_int = diag(s_0, ..., s_{n-1}) with all s_i > 0, then
    # det(R_Q) * det(Q_int) = prod(s_i) > 0 => det(Q_int) != 0 => IsUnit Q_int over QQ, AND
    # row-wise denominator clearing keeps entries MUCH smaller than global LCM!
    R_Q = []
    s_Q = []
    for i in range(n):
        row_q = [sp.Rational(Q_inv_sp[i, j]) for j in range(n)]
        den = lcm_list([x.q for x in row_q])
        R_Q.append([int(x * den) for x in row_q])
        s_Q.append(den)
    # Verify R_Q * Q_int == diag(s_Q)
    for i in range(n):
        for j in range(n):
            v = sum(R_Q[i][k] * Q_int[k][j] for k in range(n))
            exp = s_Q[i] if i == j else 0
            assert v == exp, f"R_Q * Q_int failed at ({i},{j})"
    max_bits_Q = max(abs(x).bit_length() for row in Q_int for x in row)
    max_bits_R = max(abs(x).bit_length() for row in R_Q for x in row)
    print(f"    Similarity ({n}x{n}): max Q bits = {max_bits_Q}, max R_Q bits = {max_bits_R}")
    return B_int, Q_int, R_Q, s_Q


def edmonds_karp_flow_matrix(adj: np.ndarray, src_nodes: list[int], snk_nodes: list[int]) -> tuple[int, list[list[int]], list[int]]:
    """
    Run Edmonds-Karp on undirected unit-capacity graph adj (n x n) with super-source and super-sink.
    Returns:
      val      : exact integer max flow = min cut
      flow_mat : n x n skew-symmetric integer matrix f[u][v] in {-1, 0, 1} on G_64 edges
      cut_mask : length-n 0/1 list where 1 = source side S (containing src_nodes, disjoint from snk_nodes)
    """
    n = adj.shape[0]
    SRC, SNK = n, n + 1
    cap: dict[int, dict[int, int]] = {i: {} for i in range(n + 2)}
    for i in range(n):
        for j in range(n):
            if adj[i, j]:
                cap[i][j] = 1
    INF = 1000
    for u in src_nodes:
        cap[SRC][u] = INF
    for v in snk_nodes:
        cap[v][SNK] = INF

    res = {u: dict(nbrs) for u, nbrs in cap.items()}
    total = 0
    while True:
        parent: dict[int, int | None] = {SRC: None}
        q = deque([SRC])
        while q and SNK not in parent:
            u = q.popleft()
            for v, c in res.get(u, {}).items():
                if c > 0 and v not in parent:
                    parent[v] = u
                    q.append(v)
        if SNK not in parent:
            break
        bn = 10**9
        v = SNK
        while v != SRC:
            u = parent[v]
            assert u is not None
            bn = min(bn, res[u][v])
            v = u
        v = SNK
        while v != SRC:
            u = parent[v]
            assert u is not None
            res[u][v] -= bn
            res.setdefault(v, {})[u] = res.get(v, {}).get(u, 0) + bn
            v = u
        total += bn

    visited = {SRC}
    q = deque([SRC])
    while q:
        u = q.popleft()
        for v, c in res.get(u, {}).items():
            if c > 0 and v not in visited:
                visited.add(v)
                q.append(v)

    flow_mat = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if adj[u, v]:
                # Net flow from u to v = cap[u][v] - res[u][v] = 1 - res[u][v]
                # Wait: since undirected edge has cap 1 both ways, net flow = (res[v][u] - res[u][v]) // 2
                f_uv = (res[v][u] - res[u][v]) // 2
                assert f_uv in (-1, 0, 1)
                flow_mat[u][v] = f_uv

    cut_mask = [1 if i in visited else 0 for i in range(n)]
    # Verify cut capacity == total and flow conservation on internal nodes
    src_set, snk_set = set(src_nodes), set(snk_nodes)
    assert all(cut_mask[u] == 1 for u in src_set)
    assert all(cut_mask[v] == 0 for v in snk_set)
    cut_edges = sum(1 for u in range(n) for v in range(n) if adj[u, v] and cut_mask[u] == 1 and cut_mask[v] == 0)
    assert cut_edges == total
    net_out_src = sum(sum(flow_mat[u]) for u in src_set)
    assert net_out_src == total
    for u in range(n):
        if u not in src_set and u not in snk_set:
            assert sum(flow_mat[u]) == 0
    return total, flow_mat, cut_mask


def gen_cert_ivm_spectra() -> None:
    print("Generating CertIVMSpectra.lean...")
    # 1. VE 13x13 Laplacian & companion/diagonal similarity
    ve_pts = generate_ve_core()
    ve_d2 = np.sum((ve_pts[:, None, :] - ve_pts[None, :, :]) ** 2, axis=-1)
    a_ve = (ve_d2 == 2).astype(np.int64)
    l_ve = (np.diag(a_ve.sum(axis=1)) - a_ve).tolist()
    ve_factors = [([0], 1), ([-3], 3), ([-5], 3), ([-7], 5), ([-13], 1)]
    B_ve, Q_ve, R_ve, s_ve = compute_companion_similarity(l_ve, ve_factors)

    # 2. L_64 (63x63) Laplacian in canonical sorted coordinate order!
    # Wait: check whether canonical sorted pts63 gives identical spectrum & tau_64!
    pts63_raw, _ = generate_64_tet_grid()
    pts63 = sorted(tuple(int(c) for c in p) for p in pts63_raw)
    assert len(pts63) == 63
    pts63_arr = np.array(pts63, dtype=np.int64)
    d2_64 = np.sum((pts63_arr[:, None, :] - pts63_arr[None, :, :]) ** 2, axis=-1)
    A64 = (d2_64 == 2).astype(np.int64)
    L64 = (np.diag(A64.sum(axis=1)) - A64).tolist()

    p64_factors = [
        ([0], 1),
        ([-9], 5),
        ([15, -9], 1),
        ([-579, 236, -28], 3),
        ([4222, -2355, 454, -36], 2),
        ([-21924, 17233, -4974, 667, -42], 1),
        ([-6217, 6939, -2665, 453, -35], 3),
        ([24368, -39325, 21103, -5231, 659, -41], 3),
    ]
    B_64, Q_64, R_64, s_64 = compute_companion_similarity(L64, p64_factors)

    # 3. 62x62 reduced Laplacian cofactor for Kirchhoff tau(G_64)
    L64_red = [row[:62] for row in L64[:62]]
    W_62, diag_62 = compute_lower_tri_congruence(L64_red)
    prod_w = math.prod(W_62[i][i] for i in range(62))
    prod_c = math.prod(diag_62)
    tau_64 = (2**16) * (3**15) * 5 * 29 * (193**3) * (1523**3) * (2111**2) * (6217**3)
    assert prod_w * prod_w * tau_64 == prod_c
    print(f"    62x62 Kirchhoff congruence verified! max W_62 bits = {max(abs(x).bit_length() for r in W_62 for x in r)}")

    # 4. VE 12x12 reduced Laplacian cofactor for Kirchhoff tau(VE) = 56723625
    Lve_red = [row[:12] for row in l_ve[:12]]
    W_ve12, diag_ve12 = compute_lower_tri_congruence(Lve_red)
    assert math.prod(W_ve12[i][i] for i in range(12)) ** 2 * 56723625 == math.prod(diag_ve12)

    # 5. Exact max-flow / min-cut witnesses on G_64 (in sorted pts63 indexing)
    r2 = [x * x + y * y + z * z for (x, y, z) in pts63]
    s0 = [i for i in range(63) if r2[i] == 0]
    src_ve = [i for i in range(63) if r2[i] <= 2]
    s_r4 = [i for i in range(63) if r2[i] <= 4]
    outer_high = [i for i in range(63) if r2[i] >= 8]
    corners = [i for i in range(63) if r2[i] == 12]

    f_c, flow_c, cut_c = edmonds_karp_flow_matrix(A64, s0, outer_high)
    f_v, flow_v, cut_v = edmonds_karp_flow_matrix(A64, src_ve, outer_high)
    f_k, flow_k, cut_k = edmonds_karp_flow_matrix(A64, s_r4, corners)
    print(f"    G_64 Max-Flow/Min-Cut values: center={f_c}, ve={f_v}, corners={f_k}")
    assert f_c == 12 and f_k == 24

    # Split into two files if huge, to keep compilation super fast!
    # Check size of Q_64, R_64, W_62
    content_ve = f"""/-
Auto-generated exact integer spectral certificates for VE_13 and G_64 flows/Kirchhoff.
Generated deterministically by lean/scripts/gen_certificates.py.
-/
namespace E8IVM.Certs

def pts63_sorted_arr : Array (Int × Int × Int) :=
#[{", ".join(f"({x}, {y}, {z})" for (x, y, z) in pts63)}]

def L_VE_arr : Array (Array Int) :=
{fmt_int_mat(l_ve)}

def B_VE_arr : Array (Array Int) :=
{fmt_int_mat(B_ve)}

def Q_VE_arr : Array (Array Int) :=
{fmt_int_mat(Q_ve)}

def R_VE_arr : Array (Array Int) :=
{fmt_int_mat(R_ve)}

def s_VE_arr : Array Int := {fmt_int_list(s_ve)}

def W_VE12_arr : Array (Array Int) :=
{fmt_int_mat(W_ve12)}

def diag_VE12_arr : Array Int := {fmt_int_list(diag_ve12)}

def L64_arr : Array (Array Int) :=
{fmt_int_mat(L64)}

def L64_red62_arr : Array (Array Int) :=
{fmt_int_mat(L64_red)}

def flow_center_val : Int := {f_c}
def flow_center_arr : Array (Array Int) :=
{fmt_int_mat(flow_c)}
def cut_center_arr : Array Int := {fmt_int_list(cut_c)}

def flow_ve_val : Int := {f_v}
def flow_ve_arr : Array (Array Int) :=
{fmt_int_mat(flow_v)}
def cut_ve_arr : Array Int := {fmt_int_list(cut_v)}

def flow_corners_val : Int := {f_k}
def flow_corners_arr : Array (Array Int) :=
{fmt_int_mat(flow_k)}
def cut_corners_arr : Array Int := {fmt_int_list(cut_k)}

end E8IVM.Certs
"""
    (OUT_DIR / "CertIVMSpectra.lean").write_text(content_ve)

    content_l64_cp = f"""/-
Auto-generated exact 63x63 companion-similarity certificate for L64 charpoly P64(X).
Generated deterministically by lean/scripts/gen_certificates.py.
-/
namespace E8IVM.Certs

def B_L64_arr : Array (Array Int) :=
{fmt_int_mat(B_64)}

def Q_L64_arr : Array (Array Int) :=
{fmt_int_mat(Q_64)}

def R_L64_arr : Array (Array Int) :=
{fmt_int_mat(R_64)}

def s_L64_arr : Array Int := {fmt_int_list(s_64)}

end E8IVM.Certs
"""
    (OUT_DIR / "CertL64Charpoly.lean").write_text(content_l64_cp)

    content_kirchhoff = f"""/-
Auto-generated exact 62x62 lower-triangular congruence certificate for Kirchhoff tau(G_64).
Generated deterministically by lean/scripts/gen_certificates.py.
-/
namespace E8IVM.Certs

def W_L64_62_arr : Array (Array Int) :=
{fmt_int_mat(W_62)}

def diag_L64_62_arr : Array Int := {fmt_int_list(diag_62)}

end E8IVM.Certs
"""
    (OUT_DIR / "CertL64Kirchhoff.lean").write_text(content_kirchhoff)
    print("  Wrote CertIVMSpectra.lean, CertL64Charpoly.lean, CertL64Kirchhoff.lean")


def gen_cert_simplicial_hodge() -> None:
    print("Generating CertSimplicialHodge.lean...")
    pts63_raw, _ = generate_64_tet_grid()
    pts63 = sorted(tuple(int(c) for c in p) for p in pts63_raw)
    pts63_arr = np.array(pts63, dtype=np.int64)
    d2_64 = np.sum((pts63_arr[:, None, :] - pts63_arr[None, :, :]) ** 2, axis=-1)
    adj = (d2_64 == 2).astype(np.int64)
    n = 63

    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if adj[i, j]]
    tris = []
    tets = []
    for i in range(n):
        nbrs = [j for j in range(i + 1, n) if adj[i, j]]
        for a in range(len(nbrs)):
            j = nbrs[a]
            for b in range(a + 1, len(nbrs)):
                k = nbrs[b]
                if adj[j, k]:
                    tris.append((i, j, k))
                    for c in range(b + 1, len(nbrs)):
                        l_idx = nbrs[c]
                        if adj[j, l_idx] and adj[k, l_idx]:
                            tets.append((i, j, k, l_idx))
    assert (len(edges), len(tris), len(tets)) == (240, 256, 64)
    edge_idx = {e: idx for idx, e in enumerate(edges)}
    tri_idx = {t: idx for idx, t in enumerate(tris)}

    # Sparse entry lists for d0 (240x63), d1 (256x240), d2 (64x256)
    d0 = np.zeros((240, 63), dtype=np.int64)
    for idx, (i, j) in enumerate(edges):
        d0[idx, i] = -1
        d0[idx, j] = 1
    d1 = np.zeros((256, 240), dtype=np.int64)
    for idx, (i, j, k) in enumerate(tris):
        d1[idx, edge_idx[(j, k)]] = 1
        d1[idx, edge_idx[(i, k)]] = -1
        d1[idx, edge_idx[(i, j)]] = 1
    d2 = np.zeros((64, 256), dtype=np.int64)
    for idx, (i, j, k, l_idx) in enumerate(tets):
        d2[idx, tri_idx[(j, k, l_idx)]] = 1
        d2[idx, tri_idx[(i, k, l_idx)]] = -1
        d2[idx, tri_idx[(i, j, l_idx)]] = 1
        d2[idx, tri_idx[(i, j, k)]] = -1

    assert np.all(d1 @ d0 == 0) and np.all(d2 @ d1 == 0)

    # IMPORTANT: Rather than storing dense 240x256 integer matrices with huge bits from L1^{-1},
    # use SPARSE / TREE-BASED integer chain homotopies!
    # Wait: let's think!
    # 1. H^0 = Q (dim 1): Pick a spanning tree T of G_64 rooted at 0 (62 edges)!
    #    For every vertex v, path from 0 to v gives a {0, ±1} vector H0[v, e] (63 x 240)
    #    satisfying: (H0 * d0)[v, w] = delta_{v,w} - delta_{0,w}, i.e., H0 * d0 + u0 * p0 = I_63!
    #    ZERO denominators (D0 = 1) and ALL entries in {-1, 0, 1}!!
    parent = [-1] * n
    parent[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for v in range(n):
            if adj[u, v] and parent[v] == -1:
                parent[v] = u
                q.append(v)
    assert all(p != -1 for p in parent)
    H0 = [[0] * 240 for _ in range(63)]
    for v in range(1, 63):
        cur = v
        while cur != 0:
            p = parent[cur]
            if p < cur:
                H0[v][edge_idx[(p, cur)]] = 1
            else:
                H0[v][edge_idx[(cur, p)]] = -1
            cur = p
    # Check: (H0 @ d0) + ones_col0 == I_63
    H0_np = np.array(H0, dtype=np.int64)
    u0p0 = np.zeros((63, 63), dtype=np.int64)
    u0p0[:, 0] = 1
    assert np.array_equal(H0_np @ d0 + u0p0, np.eye(63, dtype=np.int64))

    # 2. H^3 = 0 (d2 is surjective over Q, in fact over Z! Each tetrahedron has a free face? Let's check integer right-inverse!)
    # Check if d2 (64 x 256) has an integer right-inverse S3 (256 x 64) with d2 * S3 = I_64 (or D3 * I_64)!
    # Actually, EVERY one of the 64 tetrahedra is interior/boundary; let's compute exact right inverse via rational solve or greedy pivot!
    def sparse_rational_right_inverse(A_np: np.ndarray) -> tuple[int, list[list[int]]]:
        """Find small integer D > 0 and matrix X such that A * X = D * I_m using exact column pivots."""
        m, k = A_np.shape
        # Pick m linearly independent columns of A_np greedily via floating QR/pivoting then exact SymPy invert!
        A_sp = sp.Matrix(A_np.tolist())
        _, pivots = A_sp.rref()
        assert len(pivots) == m, f"Matrix not full row rank: {len(pivots)} < {m}"
        sub = A_sp[:, list(pivots)]
        sub_inv = sub.inv()
        D = lcm_list([sp.Rational(x).q for x in sub_inv])
        X = [[0] * m for _ in range(k)]
        for r_idx, col_orig in enumerate(pivots):
            for c in range(m):
                X[col_orig][c] = int(sub_inv[r_idx, c] * D)
        X_np = np.array(X, dtype=np.int64)
        assert np.array_equal(A_np @ X_np, D * np.eye(m, dtype=np.int64))
        return D, X

    D3, S3 = sparse_rational_right_inverse(d2)
    print(f"    H^3 right inverse S3: D3 = {D3}, max entry = {max(abs(x) for r in S3 for x in r)}")

    # 3. H^1 = 0: d0 has rank 62, d1 has rank 178 (62 + 178 = 240)!
    #    Let's stack M1 = [d0_62 | d1_178^T] — wait: even simpler!
    #    We want H1 (63 x 240) and H2 (240 x 256) and small D1 > 0 such that:
    #        d0 * H1 + H2 * d1 = D1 * I_240!
    #    Notice: Pick 62 independent columns of d0 (actually cols 1..62 of d0!) and 178 independent rows of d1!
    #    Then stacking the 62 columns of d0 (cols 1..62) and the 178 rows of d1 gives:
    #    Actually: if we take the 240 x 240 square block matrix:
    #        K = [ d0[:, 1:] (240x62)  |  E_178 (240x178) ] where E_178 is any 178 columns?
    #    Even simpler! By d1 * d0 = 0, pick 178 linearly independent rows of d1 (`piv_d1_rows`), let d1_sub = d1[piv_d1_rows, :] (178 x 240).
    #    Pick 62 linearly independent columns of d0 (namely 1..62), let d0_sub = d0[:, 1:] (240 x 62).
    #    Wait: we want X (62 x 240) and Y (240 x 178) such that d0_sub * X + Y * d1_sub = I_240!
    #    Look how easy that is: pick 178 linearly independent columns of d1_sub (`piv_cols`, size 178); then the remaining 62 columns of d0_sub are automatically invertible!
    #    Specifically: let B = d1_sub[:, piv_cols] (178x178 invertible!).
    #    Wait: set Y to have rows at `piv_cols` equal to B^{-1} (178x178) and 0 elsewhere!
    #    Then (Y * d1_sub) is a projection onto `piv_cols` with (Y * d1_sub)[piv_cols, piv_cols] = I_178!
    #    Look at R = I_240 - Y * d1_sub! Since d1_sub * (I_240 - Y * d1_sub) = d1_sub - d1_sub = 0,
    #    EVERY column of R lies in ker(d1_sub) = ker(d1) = im(d0) = im(d0_sub)!!
    #    So d0_sub * X = R has a UNIQUE exact rational solution X = (d0_sub[comp_cols, :])^{-1} * R[comp_cols, :]!!
    #    AND Y only has 178 nonzero columns (at `piv_d1_rows`) and 178 nonzero rows (at `piv_cols`)!
    #    AND what is the denominator D1? Just det(B) and det(d0_sub[comp_cols]) — usually 1 or 2!!
    d1_sp = sp.Matrix(d1.tolist())
    _, piv_d1_cols = d1_sp.rref()
    _, piv_d1_rows = d1_sp.T.rref()
    assert len(piv_d1_cols) == 178 and len(piv_d1_rows) == 178
    B1 = d1_sp[list(piv_d1_rows), list(piv_d1_cols)]
    B1_inv = B1.inv()
    D_B1 = lcm_list([sp.Rational(x).q for x in B1_inv])
    print(f"    H^1: det(B1) = {B1.det()}, D_B1 = {D_B1}")

    Y1_sp = sp.zeros(240, 256)
    for ii, e_row in enumerate(piv_d1_cols):
        for jj, f_col in enumerate(piv_d1_rows):
            Y1_sp[e_row, f_col] = B1_inv[ii, jj]
    R1_sp = sp.eye(240) - Y1_sp * d1_sp
    assert d1_sp * R1_sp == sp.zeros(256, 240)

    # Solve d0[:, 1:] * X_sub = R1_sp using H0_np!
    # WAIT A SECOND! Recall H0 * d0 = I_63 - u0p0, so for any column r = d0 * x in im(d0),
    # setting x = H0 * r satisfies d0 * x = d0 * H0 * d0 * x0 = d0 * (x0 - x0[0]*1) = d0 * x0 = r!!
    # SO X = H0 * R1_sp AUTOMATICALLY!! ZERO EXTRA INVERSION!!
    H0_sp = sp.Matrix(H0)
    H1_sp = H0_sp * R1_sp
    d0_sp = sp.Matrix(d0.tolist())
    assert d0_sp * H1_sp + Y1_sp * d1_sp == sp.eye(240)
    D1 = lcm_list([sp.Rational(x).q for x in H1_sp] + [sp.Rational(x).q for x in Y1_sp])
    H1 = [[int(H1_sp[i, j] * D1) for j in range(240)] for i in range(63)]
    H2 = [[int(Y1_sp[i, j] * D1) for j in range(256)] for i in range(240)]
    assert np.array_equal(d0 @ np.array(H1, dtype=np.int64) + np.array(H2, dtype=np.int64) @ d1, D1 * np.eye(240, dtype=np.int64))
    print(f"    H^1 homotopy verified! D1 = {D1}, max H1 = {max(abs(x) for r in H1 for x in r)}, max H2 = {max(abs(x) for r in H2 for x in r)}")

    # 4. H^2 = Q^14 (14 interior octahedral voids!):
    #    We want integer matrices H2p (240x256), S3p (256x64), Z14 (256x14), P14 (14x256) and small D2 > 0:
    #      d1 * H2p + S3p * d2 + Z14 * P14 = D2 * I_256
    #      d2 * Z14 = 0,  P14 * d1 = 0,  P14 * Z14 = D2 * I_14!
    #    Construction:
    #    (a) S3p_q = S3 / D3 satisfies d2 * S3p_q = I_64, so P_ker2 = I_256 - S3p_q * d2 projects onto ker(d2) (dim 192)!
    #    (b) On im(d1) (dim 178), use the 178-dim pivot rows `piv_d1_rows` & cols `piv_d1_cols`!
    #        Specifically, set H2p_q = Y1_sp (240 x 256)!!
    #        WAIT A SECOND! Check d1 * Y1_sp on `piv_d1_rows`:
    #        (d1 * Y1_sp)[piv_d1_rows, piv_d1_rows] = B1 * B1^{-1} = I_178!
    #        Wait: does (S3p_q * d2) interfere with (d1 * Y1_sp)?
    #        Let's compose them cleanly!
    #        First project off im(d2^T) using Q_ker2 = I_256 - S3p_q * d2 (so d2 * Q_ker2 = 0, AND Q_ker2 * d1 = d1 since d2 * d1 = 0!).
    #        Next project off im(d1) inside ker(d2) using P_im1 = d1 * Y1_sp:
    #        Note: P_im1 * d1 = d1 * (Y1_sp * d1) = d1 * (I - d0 * H1_sp) = d1!
    #        AND d2 * P_im1 = (d2 * d1) * Y1_sp = 0!
    #        Now form:
    #          R_harm = (I_256 - P_im1) * Q_ker2
    #                 = I_256 - S3p_q * d2 - d1 * Y1_sp * (I_256 - S3p_q * d2)!
    #        CHECK THE IDENTITIES OF R_harm:
    #        - d2 * R_harm = d2 * (I - P_im1) * Q_ker2 = d2 * Q_ker2 = 0!
    #        - R_harm * d1 = (I - P_im1) * (Q_ker2 * d1) = (I - P_im1) * d1 = 0!
    #        - R_harm^2 = R_harm (it is an EXACT rank-14 projection onto a 14-dim complement of im(d1) inside ker(d2)!)
    #        Factor rank-14 R_harm = Z14_q * P14_q using 14 linearly independent columns of R_harm (`piv_h2`)!
    #        Specifically, Z14_q = R_harm[:, piv_h2] (256 x 14), and since R_harm * Z14_q = Z14_q,
    #        taking the 14x14 invertible subblock or rref gives P14_q (14 x 256) with Z14_q * P14_q = R_harm and P14_q * Z14_q = I_14!
    #        AND P14_q * d1 = 0, d2 * Z14_q = 0!
    d2_sp = sp.Matrix(d2.tolist())
    S3_q = sp.Matrix(S3) / D3
    Q_ker2 = sp.eye(256) - S3_q * d2_sp
    H2p_q = Y1_sp * Q_ker2
    R_harm = sp.eye(256) - d1_sp * H2p_q - S3_q * d2_sp
    assert d2_sp * R_harm == sp.zeros(64, 256)
    assert R_harm * d1_sp == sp.zeros(256, 240)
    assert R_harm * R_harm == R_harm
    _, piv_h2 = R_harm.rref()
    assert len(piv_h2) == 14, f"Expected rank 14 for H^2, got {len(piv_h2)}"
    Z14_q = R_harm[:, list(piv_h2)]
    # Find P14_q: since R_harm = Z14_q * P14_q, pick 14 independent rows of Z14_q (`piv_z_rows`)
    _, piv_z_rows = Z14_q.T.rref()
    assert len(piv_z_rows) == 14
    P14_q = Z14_q[list(piv_z_rows), :].inv() * R_harm[list(piv_z_rows), :]
    assert Z14_q * P14_q == R_harm
    assert P14_q * Z14_q == sp.eye(14)
    assert d2_sp * Z14_q == sp.zeros(64, 14)
    assert P14_q * d1_sp == sp.zeros(14, 240)

    D2 = lcm_list(
        [sp.Rational(x).q for x in H2p_q]
        + [sp.Rational(x).q for x in S3_q]
        + [sp.Rational(x).q for x in Z14_q]
        + [sp.Rational(x).q for x in P14_q]
    )
    # Wait: if Z14_q and P14_q are both scaled by D2, Z14*P14 has D2^2; better: scale Z14 by d_z, P14 by d_p, set D2 = lcm(d_h2, d_s3, d_z * d_p)!
    d_z = lcm_list([sp.Rational(x).q for x in Z14_q])
    d_p = lcm_list([sp.Rational(x).q for x in P14_q])
    d_h2 = lcm_list([sp.Rational(x).q for x in H2p_q])
    d_s3 = lcm_list([sp.Rational(x).q for x in S3_q])
    D2 = math.lcm(d_h2, d_s3, d_z * d_p)
    # Scale P14 by (D2 // d_z) so Z14_int * P14_int = D2 * R_harm and P14_int * Z14_int = D2 * I_14!
    p_scale = D2 // d_z
    assert p_scale % d_p == 0
    Z14_int = [[int(Z14_q[i, j] * d_z) for j in range(14)] for i in range(256)]
    P14_int = [[int(P14_q[i, j] * p_scale) for j in range(256)] for i in range(14)]
    H2p_int = [[int(H2p_q[i, j] * D2) for j in range(256)] for i in range(240)]
    S3p_int = [[int(S3_q[i, j] * D2) for j in range(64)] for i in range(256)]

    # Verify all integer identities with NumPy
    Z14_np = np.array(Z14_int, dtype=np.int64)
    P14_np = np.array(P14_int, dtype=np.int64)
    H2p_np = np.array(H2p_int, dtype=np.int64)
    S3p_np = np.array(S3p_int, dtype=np.int64)
    assert np.array_equal(d1 @ H2p_np + S3p_np @ d2 + Z14_np @ P14_np, D2 * np.eye(256, dtype=np.int64))
    assert np.array_equal(d2 @ Z14_np, np.zeros((64, 14), dtype=np.int64))
    assert np.array_equal(P14_np @ d1, np.zeros((14, 240), dtype=np.int64))
    assert np.array_equal(P14_np @ Z14_np, D2 * np.eye(14, dtype=np.int64))
    print(f"    H^2 homotopy verified! D2 = {D2} (d_z={d_z}, d_p={d_p}), max Z14={max(abs(x) for r in Z14_int for x in r)}, max P14={max(abs(x) for r in P14_int for x in r)}, max H2p={max(abs(x) for r in H2p_int for x in r)}")

    # Store matrices sparsely as Array (Array (Nat × Int)) for FAST Lean elaboration & multiplication!
    def to_sparse_rows(M: list[list[int]]) -> str:
        lines = ["#["]
        for i, row in enumerate(M):
            nz = [(j, v) for j, v in enumerate(row) if v != 0]
            comma = "," if i + 1 < len(M) else ""
            lines.append(f"  #[{', '.join(f'({j}, {v})' for j, v in nz)}]{comma}")
        lines.append("]")
        return "\n".join(lines)

    nnz_H0 = sum(1 for r in H0 for x in r if x != 0)
    nnz_H1 = sum(1 for r in H1 for x in r if x != 0)
    nnz_H2 = sum(1 for r in H2 for x in r if x != 0)
    nnz_S3 = sum(1 for r in S3 for x in r if x != 0)
    nnz_H2p = sum(1 for r in H2p_int for x in r if x != 0)
    nnz_S3p = sum(1 for r in S3p_int for x in r if x != 0)
    nnz_Z14 = sum(1 for r in Z14_int for x in r if x != 0)
    nnz_P14 = sum(1 for r in P14_int for x in r if x != 0)
    print(f"    Sparse NNZ: H0={nnz_H0}, H1={nnz_H1}, H2={nnz_H2}, S3={nnz_S3}, H2p={nnz_H2p}, S3p={nnz_S3p}, Z14={nnz_Z14}, P14={nnz_P14}")

    content = f"""/-
Auto-generated sparse exact integer simplicial cochain & homotopy certificates for K_64.
Proves exact Betti numbers beta = (1, 0, 14, 0) and chi(K_64) = 15 with zero floats.
Generated deterministically by lean/scripts/gen_certificates.py.
-/
namespace E8IVM.Certs

def k64_edges_arr : Array (Nat × Nat) :=
#[{", ".join(f"({i}, {j})" for (i, j) in edges)}]

def k64_tris_arr : Array (Nat × Nat × Nat) :=
#[{", ".join(f"({i}, {j}, {k})" for (i, j, k) in tris)}]

def k64_tets_arr : Array (Nat × Nat × Nat × Nat) :=
#[{", ".join(f"({i}, {j}, {k}, {l})" for (i, j, k, l) in tets)}]

def d0_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(d0.tolist())}

def d1_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(d1.tolist())}

def d2_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(d2.tolist())}

def H0_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(H0)}

def D1_hodge : Int := {D1}
def H1_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(H1)}

def H2_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(H2)}

def D3_hodge : Int := {D3}
def S3_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(S3)}

def D2_hodge : Int := {D2}
def H2p_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(H2p_int)}

def S3p_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(S3p_int)}

def Z14_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(Z14_int)}

def P14_sparse : Array (Array (Nat × Int)) :=
{to_sparse_rows(P14_int)}

end E8IVM.Certs
"""
    (OUT_DIR / "CertSimplicialHodge.lean").write_text(content)
    print("  Wrote CertSimplicialHodge.lean")


if __name__ == "__main__":
    gen_cert_icosian_hamming()
    gen_cert_leech24()
    gen_cert_ivm_spectra()
    gen_cert_simplicial_hodge()
    print("ALL CERTIFICATES GENERATED AND PRE-VERIFIED!")
