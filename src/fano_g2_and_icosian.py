"""
Module 6: Octonionic G2 Calibration 3-Form, Fano Plane Spectral & 4+3 Selection
Theorems, and Binary Icosian Group I_120 / Isometric Ring Isomorphism I ~= E8.

Proves and verifies symbolically and computationally:
  1. Cayley-Dickson octonion multiplication over the 7 oriented Fano lines F_7,
     total skew-symmetry of the associator [x, y, z] on Im(O), and the exact
     21-variable polynomial identity in SymPy:
         ||[x, y, z]||^2 = 4 * (||x ^ y ^ z||^2 - |phi(x, y, z)|^2)
     where phi(x, y, z) = <x, y * z> is the G2-invariant associative 3-form.
  2. Enumeration of all C(7, 3) = 35 imaginary triads: 7 associative Fano lines
     (||[.]||^2 = 0) and 28 non-associative anti-lines (||[.]||^2 = 4), yielding
     sum ||[e_i, e_j, e_k]||^2 = 112 = |Phi(D_8)|.
  3. Fano incidence matrix M_F in {0,1}^{7x7}: M_F M_F^T = 2 I_7 + J_7, exact
     spectrum {9^1, 2^6}, Tr(M_F M_F^T) = 21 = dim so(7), |det(M_F)| = 24 =
     |Phi(D_4)|, and exact enumeration |Aut(PG(2,2))| = |GL_3(F_2)| = 168.
  4. Exact 4+3 partition (M_4 = {e_1..e_4}, H_3 = {e_5..e_7}): sector breakdown
     of lines/anti-lines/associator sum, e_1 e_4 = e_5, e_2 e_4 = e_6,
     e_3 e_4 = e_7, and [e_5, e_6, e_7] = +2 e_4.
  5. Exact binary icosian group I_120 ~= 2I subset H(Q(sqrt(5))): closure under
     quaternion multiplication, center {+-1}, element-order histogram, and exact
     Hermite Normal Form Z-basis proof that the Icosian ring I equipped with the
     Conway-Sloane / Moody-Patera weighted trace inner product
         <x, y>_E = tr_{Q(sqrt5)/Q}((1 + 1/sqrt(5)) Re(x y_bar))
     is an even unimodular positive-definite rank-8 lattice (det G = 1), hence
     isometrically isomorphic to Gamma_8 = E_8 with 240 roots = I_120 U phi^-1 I_120.
"""

from __future__ import annotations

import itertools
from typing import Dict, List, Tuple

import numpy as np
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

# Standard Cayley-Dickson oriented Fano lines F_7
FANO_LINES: Tuple[Tuple[int, int, int], ...] = (
    (1, 2, 3),
    (1, 4, 5),
    (1, 7, 6),
    (2, 4, 6),
    (2, 5, 7),
    (3, 4, 7),
    (3, 6, 5),
)


def build_octonion_table() -> Tuple[List[List[int]], List[List[int]]]:
    """Build exact 8x8 Cayley-Dickson multiplication tables (index, sign)."""
    mul_idx = [[0] * 8 for _ in range(8)]
    mul_sgn = [[0] * 8 for _ in range(8)]
    for i in range(8):
        mul_idx[0][i] = i
        mul_sgn[0][i] = 1
        mul_idx[i][0] = i
        mul_sgn[i][0] = 1
    for i in range(1, 8):
        mul_idx[i][i] = 0
        mul_sgn[i][i] = -1
    for a, b, c in FANO_LINES:
        for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
            mul_idx[x][y] = z
            mul_sgn[x][y] = 1
            mul_idx[y][x] = z
            mul_sgn[y][x] = -1
    return mul_idx, mul_sgn


def verify_fano_and_g2_calibration() -> Dict:
    """Prove Fano spectral, automorphism, 4+3 selection, and 21-var G2 norm theorems."""
    mul_idx, mul_sgn = build_octonion_table()

    def assoc_basis(i: int, j: int, k: int) -> List[int]:
        v = [0] * 8
        ij_idx, ij_sgn = mul_idx[i][j], mul_sgn[i][j]
        a_idx, a_sgn = mul_idx[ij_idx][k], mul_sgn[ij_idx][k]
        v[a_idx] += ij_sgn * a_sgn
        jk_idx, jk_sgn = mul_idx[j][k], mul_sgn[j][k]
        b_idx, b_sgn = mul_idx[i][jk_idx], mul_sgn[i][jk_idx]
        v[b_idx] -= jk_sgn * b_sgn
        return v

    # 1. Total skew-symmetry & pure-imaginary image across all 7^3 = 343 basis triples
    skew_ok = True
    pure_im_ok = True
    for i in range(1, 8):
        for j in range(1, 8):
            for k in range(1, 8):
                a_ijk = assoc_basis(i, j, k)
                if a_ijk[0] != 0:
                    pure_im_ok = False
                a_jik = assoc_basis(j, i, k)
                a_ikj = assoc_basis(i, k, j)
                if any(a_ijk[m] != -a_jik[m] or a_ijk[m] != -a_ikj[m] for m in range(8)):
                    skew_ok = False

    # 2. Exact 21-variable symbolic proof on Im(O)^3 via Plucker coordinates of Lambda^3(R^7)
    triads = list(itertools.combinations(range(1, 8), 3))
    A_mat = sp.zeros(7, 35)
    phi_vec = sp.zeros(1, 35)
    for col, (i, j, k) in enumerate(triads):
        v = assoc_basis(i, j, k)
        for row in range(7):
            A_mat[row, col] = v[row + 1]
        jk_idx, jk_sgn = mul_idx[j][k], mul_sgn[j][k]
        phi_vec[0, col] = jk_sgn if jk_idx == i else 0

    diff_35 = A_mat.T * A_mat - 4 * (sp.eye(35) - phi_vec.T * phi_vec)
    xs = sp.symbols("x1:8")
    ys = sp.symbols("y1:8")
    zs = sp.symbols("z1:8")
    p_vec = sp.Matrix(
        [
            xs[i - 1] * (ys[j - 1] * zs[k - 1] - ys[k - 1] * zs[j - 1])
            - xs[j - 1] * (ys[i - 1] * zs[k - 1] - ys[k - 1] * zs[i - 1])
            + xs[k - 1] * (ys[i - 1] * zs[j - 1] - ys[j - 1] * zs[i - 1])
            for (i, j, k) in triads
        ]
    )
    g2_symbolic_21var_exact = sp.expand((p_vec.T * diff_35 * p_vec)[0, 0]) == 0

    # 3. 35 basis triads & 4+3 partition selection
    fano_sets = {frozenset(line) for line in FANO_LINES}
    M4 = {1, 2, 3, 4}
    H3 = {5, 6, 7}
    assoc_lines = 0
    anti_lines = 0
    total_norm_sq = 0
    sectors: Dict[str, Dict[str, int]] = {}
    for i, j, k in triads:
        v = assoc_basis(i, j, k)
        n2 = sum(c * c for c in v)
        total_norm_sq += n2
        is_line = frozenset((i, j, k)) in fano_sets
        if is_line:
            assoc_lines += 1
            assert n2 == 0
        else:
            anti_lines += 1
            assert n2 == 4
        key = f"({sum(1 for c in (i,j,k) if c in M4)},{sum(1 for c in (i,j,k) if c in H3)})"
        if key not in sectors:
            sectors[key] = {"fano_lines": 0, "anti_lines": 0, "associator_norm_sq_sum": 0}
        if is_line:
            sectors[key]["fano_lines"] += 1
        else:
            sectors[key]["anti_lines"] += 1
        sectors[key]["associator_norm_sq_sum"] += n2

    e1_e4_eq_e5 = (mul_idx[1][4] == 5 and mul_sgn[1][4] == 1)
    e2_e4_eq_e6 = (mul_idx[2][4] == 6 and mul_sgn[2][4] == 1)
    e3_e4_eq_e7 = (mul_idx[3][4] == 7 and mul_sgn[3][4] == 1)
    a567 = assoc_basis(5, 6, 7)
    assoc_567_eq_2e4 = (a567 == [0, 0, 0, 0, 2, 0, 0, 0])

    # 4. Fano incidence matrix M_F & Aut(PG(2,2)) ~= GL_3(F_2)
    MF = sp.zeros(7, 7)
    for col, line in enumerate(FANO_LINES):
        for p in line:
            MF[p - 1, col] = 1
    gram_MF = MF * MF.T
    gram_is_2I_plus_J = (gram_MF == 2 * sp.eye(7) + sp.ones(7, 7))
    abs_det_MF = int(abs(MF.det()))
    tr_gram_MF = int(gram_MF.trace())
    eigs_gram_MF = {int(k): int(v) for k, v in gram_MF.eigenvals().items()}

    aut_count = 0
    for perm in itertools.permutations(range(1, 8)):
        mapped = {frozenset(perm[p - 1] for p in line) for line in FANO_LINES}
        if mapped == fano_sets:
            aut_count += 1

    passed = all(
        [
            skew_ok,
            pure_im_ok,
            g2_symbolic_21var_exact,
            assoc_lines == 7,
            anti_lines == 28,
            total_norm_sq == 112,
            e1_e4_eq_e5,
            e2_e4_eq_e6,
            e3_e4_eq_e7,
            assoc_567_eq_2e4,
            gram_is_2I_plus_J,
            abs_det_MF == 24,
            tr_gram_MF == 21,
            eigs_gram_MF == {9: 1, 2: 6},
            aut_count == 168,
            sectors["(3,0)"] == {"fano_lines": 1, "anti_lines": 3, "associator_norm_sq_sum": 12},
            sectors["(2,1)"] == {"fano_lines": 3, "anti_lines": 15, "associator_norm_sq_sum": 60},
            sectors["(1,2)"] == {"fano_lines": 3, "anti_lines": 9, "associator_norm_sq_sum": 36},
            sectors["(0,3)"] == {"fano_lines": 0, "anti_lines": 1, "associator_norm_sq_sum": 4},
        ]
    )

    return {
        "passed": passed,
        "associator_totally_alternating_343_triples": skew_ok and pure_im_ok,
        "g2_calibration_21var_symbolic_exact": g2_symbolic_21var_exact,
        "fano_lines_count": assoc_lines,
        "non_associative_anti_lines_count": anti_lines,
        "total_associator_norm_sq_sum": total_norm_sq,
        "fano_incidence_M_MT_eq_2I_plus_J": gram_is_2I_plus_J,
        "fano_incidence_abs_det": abs_det_MF,
        "fano_incidence_gram_trace": tr_gram_MF,
        "fano_incidence_gram_eigenvals": eigs_gram_MF,
        "aut_pg22_order": aut_count,
        "four_plus_three_sectors": sectors,
        "gravity_bridge_products_exact": e1_e4_eq_e5 and e2_e4_eq_e6 and e3_e4_eq_e7,
        "assoc_e5_e6_e7_eq_plus_2e4": assoc_567_eq_2e4,
    }


def _qmul_np(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    return np.array(
        [
            a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
            a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
            a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
            a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0],
        ],
        dtype=np.float64,
    )


def verify_icosian_group_and_e8_isomorphism() -> Dict:
    """Prove binary icosian group I_120 closure and exact isometric isomorphism I ~= E_8."""
    phi = (1 + sp.sqrt(5)) / 2
    phinv = phi - 1

    icosians: List[Tuple[sp.Expr, sp.Expr, sp.Expr, sp.Expr]] = []
    # 8 signed unit axes (+-1, 0, 0, 0)
    for i in range(4):
        for s in (-1, 1):
            v = [sp.Integer(0)] * 4
            v[i] = sp.Integer(s)
            icosians.append(tuple(v))  # type: ignore[arg-type]
    # 16 half-integer vertices (+-1/2)^4
    for signs in itertools.product((-1, 1), repeat=4):
        icosians.append(tuple(sp.Rational(s, 2) for s in signs))  # type: ignore[arg-type]
    # 96 even permutations of 1/2(0, +-1, +-phi^-1, +-phi)
    even_perms = [
        p
        for p in itertools.permutations(range(4))
        if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0
    ]
    base_vals = [sp.Integer(0), sp.Rational(1, 2), sp.simplify(phinv / 2), sp.simplify(phi / 2)]
    for p in even_perms:
        for s1, s2, s3 in itertools.product((-1, 1), repeat=3):
            vals = [sp.Integer(0), s1 * base_vals[1], s2 * base_vals[2], s3 * base_vals[3]]
            icosians.append(tuple(sp.simplify(vals[p[i]]) for i in range(4)))  # type: ignore[arg-type]

    icosians = list(dict.fromkeys(icosians))
    n_icosians = len(icosians)

    # Exact unit quaternionic norm N_H(q) = 1 for all 120 elements
    all_unit_norm = all(sp.simplify(sum(c * c for c in q)) == 1 for q in icosians)

    # Group closure, center, and exact element-order histogram via float64 + exact verification
    icos_np = np.array([[float(c) for c in q] for q in icosians], dtype=np.float64)
    key = lambda v: tuple(np.round(v, 9))
    imap = {key(v): idx for idx, v in enumerate(icos_np)}

    closed = True
    max_closure_err = 0.0
    for a in icos_np:
        for b in icos_np:
            prod = _qmul_np(a, b)
            k = key(prod)
            if k not in imap:
                closed = False
                break
            err = float(np.linalg.norm(prod - icos_np[imap[k]]))
            if err > max_closure_err:
                max_closure_err = err
        if not closed:
            break

    # Center and element order histogram
    ident = np.array([1.0, 0.0, 0.0, 0.0])
    center_count = 0
    order_hist: Dict[int, int] = {}
    for a in icos_np:
        if all(np.linalg.norm(_qmul_np(a, b) - _qmul_np(b, a)) < 1e-10 for b in icos_np):
            center_count += 1
        cur = a.copy()
        for k_ord in range(1, 13):
            if np.linalg.norm(cur - ident) < 1e-10:
                order_hist[k_ord] = order_hist.get(k_ord, 0) + 1
                break
            cur = _qmul_np(cur, a)

    # Weighted Conway-Sloane / Moody-Patera Euclidean trace inner product on Q(sqrt(5))^4:
    #   <x, y>_E = tr_{Q(sqrt5)/Q}((1 + 1/sqrt(5)) * Re(x * y_bar))
    #            = (2*phi^2/(phi+2)) * Re(x*y_bar) + (2/(phi+2)) * sigma(Re(x*y_bar))
    def weighted_ip(x: Tuple[sp.Expr, ...], y: Tuple[sp.Expr, ...]) -> sp.Expr:
        re_xy = sp.expand(sum(a * b for a, b in zip(x, y)))
        term = sp.expand((1 + 1 / sp.sqrt(5)) * re_xy)
        return sp.simplify(term + term.subs(sp.sqrt(5), -sp.sqrt(5)))

    # Express c = u + v*phi in Q^2 so q in Q(sqrt5)^4 maps to Q^8
    def to_Q8(q: Tuple[sp.Expr, ...]) -> List[sp.Rational]:
        coords: List[sp.Rational] = []
        for expr in q:
            e = sp.expand(expr)
            b = e.coeff(sp.sqrt(5))
            a = sp.simplify(e - b * sp.sqrt(5))
            coords.extend([sp.Rational(a - b), sp.Rational(2 * b)])
        return coords

    all240 = icosians + [tuple(sp.simplify(phinv * c) for c in q) for q in icosians]
    # Multiply by 2 -> exact integer coordinates in Z^8, compute Hermite Normal Form Z-basis of I
    M_int = np.array([[int(2 * x) for x in to_Q8(q)] for q in all240], dtype=np.int64)
    H = hermite_normal_form(sp.Matrix(M_int.T))
    zbasis = []
    for col in range(8):
        vec = [sp.Rational(int(H[row, col]), 2) for row in range(8)]
        q = tuple(sp.simplify(vec[2 * k] + vec[2 * k + 1] * phi) for k in range(4))
        zbasis.append(q)

    G_exact = sp.Matrix([[weighted_ip(zbasis[i], zbasis[j]) for j in range(8)] for i in range(8)])
    gram_det = int(G_exact.det())
    gram_all_int = all(x.is_integer for x in G_exact)
    gram_even_diag = all(int(G_exact[i, i]) % 2 == 0 for i in range(8))
    gram_pos_def = all(G_exact[:k, :k].det() > 0 for k in range(1, 9))

    # Verify the 240 roots I_120 U phi^-1 I_120 in R^8 under weighted embedding
    phi_f = float(phi)
    c1 = float(np.sqrt(1.0 + 1.0 / np.sqrt(5.0)))
    c2 = float(np.sqrt(1.0 - 1.0 / np.sqrt(5.0)))
    vecs8 = []
    for q in icosians:
        q_f = [float(x) for x in q]
        qs_f = [float(sp.simplify(x.subs(sp.sqrt(5), -sp.sqrt(5)))) for x in q]
        vecs8.append(np.array([c1 * x for x in q_f] + [c2 * x for x in qs_f]))
        vecs8.append(np.array([c1 * (x / phi_f) for x in q_f] + [c2 * (-phi_f * x) for x in qs_f]))
    V240 = np.array(vecs8, dtype=np.float64)
    norms2 = np.sum(V240 ** 2, axis=1)
    max_norm_err = float(np.max(np.abs(norms2 - 2.0)))
    G240 = V240 @ V240.T
    unique_ips = sorted({int(round(x)) for x in G240.ravel()})
    ip_int_err = float(np.max(np.abs(G240 - np.round(G240))))
    distinct_roots = len({tuple(np.round(v, 7)) for v in V240})

    # Verify remark: unweighted trace tr(Re(q*q_bar)) gives norm 2 on I_120 but 3 on phi^-1 I_120
    q_sample = icosians[0]
    q_scaled = tuple(sp.simplify(phinv * c) for c in q_sample)
    unweighted_norm_I120 = int(sp.simplify(sum(c * c for c in q_sample) * 2))
    re_scaled = sp.expand(sum(c * c for c in q_scaled))
    unweighted_norm_phinv = int(sp.simplify(re_scaled + re_scaled.subs(sp.sqrt(5), -sp.sqrt(5))))
    weighted_norm_phinv = int(weighted_ip(q_scaled, q_scaled))

    # Symbolic equality of weight factors with Elser-Sloane 600-cell squared radii R_1^2, R_2^2
    c1_sq_eq_R1_sq = sp.simplify((1 + 1 / sp.sqrt(5)) - 2 * phi ** 2 / (phi + 2)) == 0
    c2_sq_eq_R2_sq = sp.simplify((1 - 1 / sp.sqrt(5)) - 2 / (phi + 2)) == 0

    expected_orders = {1: 1, 2: 1, 3: 20, 4: 30, 5: 24, 6: 20, 10: 24}

    passed = all(
        [
            n_icosians == 120,
            all_unit_norm,
            closed,
            max_closure_err < 1e-13,
            center_count == 2,
            order_hist == expected_orders,
            gram_det == 1,
            gram_all_int,
            gram_even_diag,
            gram_pos_def,
            distinct_roots == 240,
            max_norm_err < 1e-13,
            ip_int_err < 1e-13,
            unique_ips == [-2, -1, 0, 1, 2],
            c1_sq_eq_R1_sq,
            c2_sq_eq_R2_sq,
            unweighted_norm_I120 == 2,
            unweighted_norm_phinv == 3,
            weighted_norm_phinv == 2,
        ]
    )

    return {
        "passed": passed,
        "icosian_group_order": n_icosians,
        "all_unit_quaternion_norm_exact": all_unit_norm,
        "group_closure_verified": closed,
        "max_multiplication_closure_error": max_closure_err,
        "center_order": center_count,
        "quotient_A5_order": n_icosians // center_count,
        "element_order_histogram": order_hist,
        "hnf_zbasis_gram_det": gram_det,
        "hnf_zbasis_even_integer": gram_all_int and gram_even_diag,
        "hnf_zbasis_positive_definite": gram_pos_def,
        "icosian_e8_root_count": distinct_roots,
        "max_root_norm_sq_error": max_norm_err,
        "max_pairwise_ip_integrality_error": ip_int_err,
        "pairwise_inner_products": unique_ips,
        "weight_factors_match_600cell_radii_exact": c1_sq_eq_R1_sq and c2_sq_eq_R2_sq,
        "unweighted_vs_weighted_trace_audit": {
            "unweighted_norm_on_I120": unweighted_norm_I120,
            "unweighted_norm_on_phinv_I120": unweighted_norm_phinv,
            "weighted_norm_on_phinv_I120": weighted_norm_phinv,
        },
    }


def verify_fano_g2_and_icosian() -> Dict:
    """Run all Module 6 verifications."""
    fano = verify_fano_and_g2_calibration()
    icos = verify_icosian_group_and_e8_isomorphism()
    return {
        "module": "6_fano_g2_and_icosian",
        "passed": bool(fano["passed"] and icos["passed"]),
        "fano_g2_calibration": fano,
        "icosian_group_and_e8_ring": icos,
    }


if __name__ == "__main__":
    import json

    print(json.dumps(verify_fano_g2_and_icosian(), indent=2))
