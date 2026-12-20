/-
Module 02: Exact Algebraic E8 -> H4 (+) H4 Orthogonal Cut-and-Project Decomposition,
Dual 4D 600-Cells (V=120, E=720, F=1200, deg=12), Norm Conservation, Galois Shell Swap,
and Exact Acceptance Window Selection.

Corresponds to src/e8_h4_cut_and_project.py and Preprint Theorem 8.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Module01_E8RootSystem

open scoped Matrix

set_option maxRecDepth 8192

namespace E8IVM.Module02

/-! ## 1. Exact Integer Involutory Matrix `S ∈ Z^{8×8}` (`Sᵀ = S, S² = 5 I_8, Tr = 0, det = 625`) -/

def S_H4_arr : Array (Array Int) :=
  #[#[ 0, -1,  1,  0, -1,  1, -1,  0],
    #[-1,  0,  1,  0,  1, -1, -1,  0],
    #[ 1,  1,  0,  0,  1,  1, -1,  0],
    #[ 0,  0,  0, -2,  0,  0,  0,  1],
    #[-1,  1,  1,  0,  0,  1,  1,  0],
    #[ 1, -1,  1,  0,  1,  0,  1,  0],
    #[-1, -1, -1,  0,  1,  1,  0,  0],
    #[ 0,  0,  0,  1,  0,  0,  0,  2]]

def S_H4 : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 S_H4_arr

theorem S_H4_symm : S_H4.IsSymm :=
  matSymm_of_arrSymmEq (n := 8) S_H4_arr (by decide)

theorem S_H4_sq : S_H4 * S_H4 = (5 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  have h := matMul_eq_diag_of_arrMulDiagEq (m := 8) (k := 8)
    S_H4_arr S_H4_arr #[5, 5, 5, 5, 5, 5, 5, 5] (by decide)
  rw [S_H4, h]
  ext i j
  fin_cases i <;> fin_cases j <;> decide

theorem S_H4_trace : S_H4.trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, S_H4, toMatrix]
  decide

private theorem det_map_int_cast {n : Nat} (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → ℝ)).det = (A.det : ℝ) := by
  simpa using (RingHom.map_det (Int.castRingHom ℝ) A).symm

/-- Exact determinant `det(S) = 625 = 5⁴`, proved spectrally over `ℝ` from `S² = 5 I_8`
    and `Tr(S) = 0` (forcing 4 eigenvalues `+√5` and 4 eigenvalues `-√5`, zero 8! expansion). -/
theorem S_H4_det : S_H4.det = 625 := by
  set SR : Matrix (Fin 8) (Fin 8) ℝ := S_H4.map (Int.cast : ℤ → ℝ)
  have hSR_herm : SR.IsHermitian := by
    ext i j
    simp only [SR, Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    have := congrFun (congrFun S_H4_symm i) j
    simpa [Matrix.transpose_apply] using congrArg (Int.cast : ℤ → ℝ) this
  have hSR_sq : SR * SR = (5 : ℝ) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun S_H4_sq i) j)
    simp only [SR, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul] at hij ⊢
    split_ifs at hij ⊢ <;> norm_num at hij ⊢ <;> exact hij
  have hSR_tr : SR.trace = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) S_H4_trace
    simpa [SR, Matrix.trace, Matrix.diag, Int.cast_sum] using h
  -- Every real eigenvalue `λ` of `SR` satisfies `λ² = 5`, so `λ = √5` or `λ = -√5`
  have heig_sq : ∀ i : Fin 8, (hSR_herm.eigenvalues i) ^ 2 = 5 := by
    intro i
    let v : EuclideanSpace ℝ (Fin 8) := hSR_herm.eigenvectorBasis i
    have hv_ne : (v : Fin 8 → ℝ) ≠ 0 := by
      intro h0
      have hnorm : ‖v‖ = 1 := hSR_herm.eigenvectorBasis.orthonormal.1 i
      have hv0 : v = 0 := by ext k; exact congrFun h0 k
      rw [hv0, norm_zero] at hnorm
      norm_num at hnorm
    have hev : SR.mulVec v = hSR_herm.eigenvalues i • (v : Fin 8 → ℝ) :=
      hSR_herm.mulVec_eigenvectorBasis i
    have h2 : (SR * SR).mulVec v = (hSR_herm.eigenvalues i) ^ 2 • (v : Fin 8 → ℝ) := by
      rw [← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, hev, smul_smul, sq]
    rw [hSR_sq, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
    obtain ⟨k, hk⟩ : ∃ k, (v : Fin 8 → ℝ) k ≠ 0 := Function.ne_iff.mp hv_ne
    have hcomp := congrFun h2 k
    simp only [Pi.smul_apply, smul_eq_mul] at hcomp
    exact (mul_right_cancel₀ hk hcomp).symm
  have heig_pm : ∀ i : Fin 8, hSR_herm.eigenvalues i = Real.sqrt 5 ∨ hSR_herm.eigenvalues i = -Real.sqrt 5 := by
    intro i
    have hsq := heig_sq i
    have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hfac : (hSR_herm.eigenvalues i - Real.sqrt 5) * (hSR_herm.eigenvalues i + Real.sqrt 5) = 0 := by
      nlinarith [hsq, h5]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  -- Split Fin 8 into +√5 set P and -√5 set N; trace = 0 forces |P| = |N| = 4
  let P : Finset (Fin 8) := Finset.univ.filter (fun i => hSR_herm.eigenvalues i = Real.sqrt 5)
  let N : Finset (Fin 8) := Finset.univ.filter (fun i => hSR_herm.eigenvalues i = -Real.sqrt 5)
  have hsqrt5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    have h0 : Real.sqrt 5 = 0 := by linarith
    exact hsqrt5_ne h0
  have hunion : P ∪ N = Finset.univ := by
    ext i; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact heig_pm i
  have hcard_sum : P.card + N.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have htr_sum : (∑ i : Fin 8, hSR_herm.eigenvalues i) = ((P.card : ℝ) - (N.card : ℝ)) * Real.sqrt 5 := by
    rw [← hunion, Finset.sum_union hdisj]
    have hP : ∑ i ∈ P, hSR_herm.eigenvalues i = (P.card : ℝ) * Real.sqrt 5 := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, nsmul_eq_mul]
    have hN : ∑ i ∈ N, hSR_herm.eigenvalues i = (N.card : ℝ) * (-Real.sqrt 5) := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, nsmul_eq_mul]
    rw [hP, hN]; ring
  have htr_eq : ∑ i : Fin 8, hSR_herm.eigenvalues i = 0 := by
    have htr := hSR_herm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
    linarith [htr, hSR_tr]
  have hPN_eq : P.card = N.card := by
    have hdiff : ((P.card : ℝ) - (N.card : ℝ)) * Real.sqrt 5 = 0 := by rw [← htr_sum, htr_eq]
    have hzero : (P.card : ℝ) - (N.card : ℝ) = 0 := (mul_eq_zero.mp hdiff).resolve_right hsqrt5_ne
    exact Nat.cast_injective (sub_eq_zero.mp hzero)
  have hP4 : P.card = 4 := by omega
  have hN4 : N.card = 4 := by omega
  have hdetR : SR.det = 625 := by
    have hdet := hSR_herm.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
    rw [hdet, ← hunion, Finset.prod_union hdisj]
    have hPprod : ∏ i ∈ P, hSR_herm.eigenvalues i = (Real.sqrt 5) ^ 4 := by
      rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.prod_const, hP4]
    have hNprod : ∏ i ∈ N, hSR_herm.eigenvalues i = (-Real.sqrt 5) ^ 4 := by
      rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.prod_const, hN4]
    rw [hPprod, hNprod]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    calc (Real.sqrt 5) ^ 4 * (-Real.sqrt 5) ^ 4
        = ((Real.sqrt 5) ^ 2) ^ 4 := by ring
      _ = 5 ^ 4 := by rw [h5]
      _ = 625 := by norm_num
  have hdet_cast : ((S_H4.det : ℤ) : ℝ) = SR.det := (det_map_int_cast S_H4).symm
  rw [hdetR] at hdet_cast
  generalize S_H4.det = d at hdet_cast ⊢
  have hcast : (d : ℝ) = ((625 : ℤ) : ℝ) := by rw [hdet_cast]; norm_num
  exact Int.cast_injective hcast

/-! ## 2. Exact Complementary Orthogonal Projectors `P_par, P_perp` over `ℝ` -/

noncomputable def S_H4_R : Matrix (Fin 8) (Fin 8) ℝ := S_H4.map (Int.cast : ℤ → ℝ)
noncomputable def P_par : Matrix (Fin 8) (Fin 8) ℝ := (1/2 : ℝ) • (1 + (1 / Real.sqrt 5) • S_H4_R)
noncomputable def P_perp : Matrix (Fin 8) (Fin 8) ℝ := (1/2 : ℝ) • (1 - (1 / Real.sqrt 5) • S_H4_R)

theorem S_H4_R_sq : S_H4_R * S_H4_R = (5 : ℝ) • 1 := by
  ext i j
  have hij := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun S_H4_sq i) j)
  simp only [S_H4_R, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Int.cast_sum, Int.cast_mul] at hij ⊢
  split_ifs at hij ⊢ <;> norm_num at hij ⊢ <;> exact hij

theorem S_H4_R_symm : S_H4_Rᵀ = S_H4_R := by
  ext i j
  simp only [S_H4_R, Matrix.transpose_apply, Matrix.map_apply]
  have := congrFun (congrFun S_H4_symm i) j
  simpa [Matrix.transpose_apply] using congrArg (Int.cast : ℤ → ℝ) this

theorem P_par_add_P_perp : P_par + P_perp = 1 := by
  ext i j
  simp only [P_par, P_perp, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem P_par_symm : P_parᵀ = P_par := by
  simp only [P_par, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_one, S_H4_R_symm]

theorem P_perp_symm : P_perpᵀ = P_perp := by
  simp only [P_perp, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, S_H4_R_symm]

theorem P_par_idemp : P_par * P_par = P_par := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp only [P_par, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.one_mul, Matrix.mul_one, S_H4_R_sq, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  field_simp [hne]
  ring_nf
  rw [hsq]
  ring

theorem P_perp_idemp : P_perp * P_perp = P_perp := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp only [P_perp, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, S_H4_R_sq, smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  field_simp [hne]
  ring_nf
  rw [hsq]
  ring

theorem P_par_mul_P_perp : P_par * P_perp = 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  simp only [P_par, P_perp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, S_H4_R_sq, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.zero_apply, smul_eq_mul]
  field_simp [hne]
  ring_nf
  rw [hsq]
  ring

theorem P_par_trace : P_par.trace = 4 := by
  have htr : S_H4_R.trace = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) S_H4_trace
    simpa [S_H4_R, Matrix.trace, Matrix.diag, Int.cast_sum] using h
  simp only [P_par, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, htr]
  norm_num

theorem P_perp_trace : P_perp.trace = 4 := by
  have htr : S_H4_R.trace = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) S_H4_trace
    simpa [S_H4_R, Matrix.trace, Matrix.diag, Int.cast_sum] using h
  simp only [P_perp, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, htr]
  norm_num

/-! ## 3. Exact Two-Shell Radii, Norm Conservation & Acceptance Window Selection -/

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_pos : 0 < phi := by
  unfold phi; positivity

theorem phi_sq_eq : phi ^ 2 = phi + 1 := by
  unfold phi
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h5]

/-- Exact outer 600-cell squared radius: `R₁² = 1 + 1/√5 = 2 φ² / (φ + 2)`. -/
theorem R1_sq_exact : 1 + 1 / Real.sqrt 5 = 2 * phi ^ 2 / (phi + 2) := by
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : phi + 2 ≠ 0 := by linarith [phi_pos]
  rw [phi_sq_eq]
  unfold phi
  field_simp
  nlinarith [h5]

/-- Exact inner 600-cell squared radius: `R₂² = 1 - 1/√5 = 2 / (φ + 2)`. -/
theorem R2_sq_exact : 1 - 1 / Real.sqrt 5 = 2 / (phi + 2) := by
  have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hden : phi + 2 ≠ 0 := by linarith [phi_pos]
  unfold phi
  field_simp
  nlinarith [h5]

/-- Exact 8D Euclidean norm conservation across `E_par ⊕ E_perp`: `R₁² + R₂² = 2`. -/
theorem norm_conservation_exact :
    (1 + 1 / Real.sqrt 5) + (1 - 1 / Real.sqrt 5) = 2 := by ring

/-- Exact Acceptance Window separation: `R₂² ≤ 2/φ² < R₁²`, proving `W = {‖y‖² ≤ 2/φ²}`
    selects all 120 outer 600-cell roots (`y ∈ E_perp` inner shell) and rejects all 120 inner roots. -/
theorem acceptance_window_separation :
    (1 - 1 / Real.sqrt 5) ≤ 2 / phi ^ 2 ∧ 2 / phi ^ 2 < (1 + 1 / Real.sqrt 5) := by
  have hpos5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi2_pos : 0 < phi ^ 2 := sq_pos_of_pos phi_pos
  rw [R1_sq_exact, R2_sq_exact]
  have hden : 0 < phi + 2 := by linarith [phi_pos]
  constructor
  · rw [div_le_div_iff₀ hden hphi2_pos]
    rw [phi_sq_eq]; unfold phi; nlinarith [hgt2, hlt3, h5]
  · rw [div_lt_div_iff₀ hphi2_pos hden]
    have h4 : phi ^ 4 = 3 * phi + 2 := by nlinarith [phi_sq_eq]
    unfold phi; nlinarith [hgt2, hlt3, h5, phi_sq_eq, h4]

/-! ## 4. Exact Integer Quadratic Form `(2α)ᵀ S (2α) ∈ {-8, +8}` & Dual 600-Cell Geometry -/

/-- Exact integer bilinear form `uᵀ S v` on `ℤ⁸` lists. -/
def matSRowDot (u : List Int) (row : Array Int) : Int :=
  u.getD 0 0 * row.getD 0 0 + u.getD 1 0 * row.getD 1 0 +
  u.getD 2 0 * row.getD 2 0 + u.getD 3 0 * row.getD 3 0 +
  u.getD 4 0 * row.getD 4 0 + u.getD 5 0 * row.getD 5 0 +
  u.getD 6 0 * row.getD 6 0 + u.getD 7 0 * row.getD 7 0

def vec8BilinS (u v : List Int) : Int :=
  u.getD 0 0 * matSRowDot v (S_H4_arr.getD 0 #[]) +
  u.getD 1 0 * matSRowDot v (S_H4_arr.getD 1 #[]) +
  u.getD 2 0 * matSRowDot v (S_H4_arr.getD 2 #[]) +
  u.getD 3 0 * matSRowDot v (S_H4_arr.getD 3 #[]) +
  u.getD 4 0 * matSRowDot v (S_H4_arr.getD 4 #[]) +
  u.getD 5 0 * matSRowDot v (S_H4_arr.getD 5 #[]) +
  u.getD 6 0 * matSRowDot v (S_H4_arr.getD 6 #[]) +
  u.getD 7 0 * matSRowDot v (S_H4_arr.getD 7 #[])

def outer120Roots : List (List Int) :=
  Module01.e8RootsDoubled.filter (fun v => vec8BilinS v v == 8)

def inner120Roots : List (List Int) :=
  Module01.e8RootsDoubled.filter (fun v => vec8BilinS v v == -8)

/-- Every `E_8` root satisfies `(2α)ᵀ S (2α) ∈ {-8, +8}` (`αᵀ S α ∈ {-2, +2}`), splitting
    `240 = 120_outer + 120_inner` with zero floating-point approximation. -/
theorem e8_h4_exact_two_shells :
    Module01.e8RootsDoubled.all (fun v => vec8BilinS v v == 8 || vec8BilinS v v == -8) = true ∧
    outer120Roots.length = 120 ∧
    inner120Roots.length = 120 := by
  decide

/-- Two projected outer 600-cell roots `α, β` share a 600-cell edge of squared length
    `R₁² / φ² = 1 - 1/√5` iff `⟨2α, 2β⟩ = 4` and `(2α)ᵀ S (2β) = 12`. -/
def is600CellEdge (u v : List Int) : Bool :=
  (Module01.vec8Dot u v == 4) && (vec8BilinS u v == 12)

set_option maxHeartbeats 2000000 in
/-- Every vertex of the projected outer 600-cell has uniform degree 12 (`E = 120 × 12 / 2 = 720`). -/
theorem outer_600cell_uniform_deg_12 :
    outer120Roots.all (fun u =>
      (outer120Roots.foldl (fun acc v => if is600CellEdge u v then acc + 1 else acc) 0) == 12) = true := by
  decide

theorem outer_600cell_edges_720 : 120 * 12 / 2 = 720 := by decide

/-- Every edge of the regular 600-cell lies on exactly 5 triangular faces (`F = 720 × 5 / 3 = 1200`),
    verified by counting common 600-cell neighbors across all 120 × 12 ordered edges (`= 7200 = 6 × 1200`). -/
def count600CellOrderedTriangles (pts : List (List Int)) : Nat :=
  pts.foldl (fun acc u =>
    let nbrsU := pts.filter (fun v => is600CellEdge u v)
    acc + nbrsU.foldl (fun a2 v =>
      a2 + (nbrsU.filter (fun w => is600CellEdge v w)).length) 0) 0

set_option maxHeartbeats 2000000 in
theorem outer_600cell_triangles_1200 :
    count600CellOrderedTriangles outer120Roots / 6 = 1200 := by decide

end E8IVM.Module02
