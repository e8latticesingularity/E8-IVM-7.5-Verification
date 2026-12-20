/-
Foundations.lean: Core kernel-verified algebra, matrix congruence certificates,
sparse cochain checkers, exact quadratic rings Q(sqrt 5) & Q(sqrt 2),
Hamilton quaternions Quat R, Cayley-Dickson Fano octonions Octonion R,
companion matrix characteristic polynomials, and truncated q-series arithmetic.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import Mathlib

open scoped Matrix

namespace E8IVM

/-! ## 1. Dense Integer Array-Backed Matrices & Soundness Bridges -/

def arrGet (A : Array (Array Int)) (i j : Nat) : Int :=
  (A.getD i #[]).getD j 0

def toMatrix (m n : Nat) (A : Array (Array Int)) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => arrGet A i.1 j.1

def arrAll (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | n' + 1 => arrAll n' p && p n'

theorem arrAll_true_iff (n : Nat) (p : Nat → Bool) :
    arrAll n p = true ↔ ∀ i : Fin n, p i.1 = true := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ n' ih =>
    simp only [arrAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i
      rcases Fin.lastCases (motive := fun x => p x.1 = true) h2 (fun j => h1 j) i with h
      exact h
    · intro h
      exact ⟨fun j => h j.castSucc, h (Fin.last n')⟩

def arrDot (A B : Array (Array Int)) (i l k : Nat) : Int :=
  match k with
  | 0 => 0
  | k' + 1 => arrDot A B i l k' + arrGet A i k' * arrGet B k' l

theorem arrDot_eq_sum (A B : Array (Array Int)) (i l k : Nat) :
    arrDot A B i l k = ∑ j : Fin k, arrGet A i j.1 * arrGet B j.1 l := by
  induction k with
  | zero => simp [arrDot]
  | succ k' ih =>
    rw [arrDot, ih, Fin.sum_univ_castSucc]
    rfl

def arrDotTrans (A B : Array (Array Int)) (i l k : Nat) : Int :=
  match k with
  | 0 => 0
  | k' + 1 => arrDotTrans A B i l k' + arrGet A i k' * arrGet B l k'

theorem arrDotTrans_eq_sum (A B : Array (Array Int)) (i l k : Nat) :
    arrDotTrans A B i l k = ∑ j : Fin k, arrGet A i j.1 * arrGet B l j.1 := by
  induction k with
  | zero => simp [arrDotTrans]
  | succ k' ih =>
    rw [arrDotTrans, ih, Fin.sum_univ_castSucc]
    rfl

def arrMulVal (A B : Array (Array Int)) (m k n : Nat) : Array (Array Int) :=
  Array.ofFn (fun i : Fin m => Array.ofFn (fun l : Fin n => arrDot A B i.1 l.1 k))

def arrMulEq (A B C : Array (Array Int)) (m k n : Nat) : Bool :=
  arrAll m (fun i => arrAll n (fun l => arrDot A B i l k == arrGet C i l))

theorem matMul_eq_of_arrMulEq {m k n : Nat} (A B C : Array (Array Int))
    (h : arrMulEq A B C m k n = true) :
    toMatrix m k A * toMatrix k n B = toMatrix m n C := by
  ext i l
  have hi := (arrAll_true_iff m _).mp h i
  have hl := (arrAll_true_iff n _).mp hi l
  simp only [beq_iff_eq] at hl
  simp only [Matrix.mul_apply, toMatrix]
  rw [← arrDot_eq_sum A B i.1 l.1 k]
  exact hl

def arrMulIdEq (A B : Array (Array Int)) (m k : Nat) : Bool :=
  arrAll m (fun i => arrAll m (fun l => arrDot A B i l k == (if i == l then 1 else 0)))

theorem matMul_eq_one_of_arrMulIdEq {m k : Nat} (A B : Array (Array Int))
    (h : arrMulIdEq A B m k = true) :
    toMatrix m k A * toMatrix k m B = (1 : Matrix (Fin m) (Fin m) ℤ) := by
  ext i l
  have hi := (arrAll_true_iff m _).mp h i
  have hl := (arrAll_true_iff m _).mp hi l
  simp only [beq_iff_eq] at hl
  simp only [Matrix.mul_apply, Matrix.one_apply, toMatrix]
  rw [← arrDot_eq_sum A B i.1 l.1 k, hl]
  by_cases hil : i = l
  · subst hil; simp
  · have hne : i.1 ≠ l.1 := Fin.val_ne_of_ne hil
    simp [hil, hne]

def arrMulDiagEq (A B : Array (Array Int)) (c : Array Int) (m k : Nat) : Bool :=
  arrAll m (fun i => arrAll m (fun l => arrDot A B i l k == (if i == l then c.getD i 0 else 0)))

theorem matMul_eq_diag_of_arrMulDiagEq {m k : Nat} (A B : Array (Array Int)) (c : Array Int)
    (h : arrMulDiagEq A B c m k = true) :
    toMatrix m k A * toMatrix k m B = Matrix.diagonal (fun i : Fin m => c.getD i.1 0) := by
  ext i l
  have hi := (arrAll_true_iff m _).mp h i
  have hl := (arrAll_true_iff m _).mp hi l
  simp only [beq_iff_eq] at hl
  simp only [Matrix.mul_apply, Matrix.diagonal, toMatrix]
  rw [← arrDot_eq_sum A B i.1 l.1 k, hl]
  by_cases hil : i = l
  · subst hil; simp
  · have hne : i.1 ≠ l.1 := Fin.val_ne_of_ne hil
    simp [hil, hne]

def arrMulTransDiagEq (A B : Array (Array Int)) (c : Array Int) (m k : Nat) : Bool :=
  arrAll m (fun i => arrAll m (fun l => arrDotTrans A B i l k == (if i == l then c.getD i 0 else 0)))

theorem matMulTrans_eq_diag_of_arr {m k : Nat} (A B : Array (Array Int)) (c : Array Int)
    (h : arrMulTransDiagEq A B c m k = true) :
    toMatrix m k A * (toMatrix m k B)ᵀ = Matrix.diagonal (fun i : Fin m => c.getD i.1 0) := by
  ext i l
  have hi := (arrAll_true_iff m _).mp h i
  have hl := (arrAll_true_iff m _).mp hi l
  simp only [beq_iff_eq] at hl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal, toMatrix]
  rw [← arrDotTrans_eq_sum A B i.1 l.1 k, hl]
  by_cases hil : i = l
  · subst hil; simp
  · have hne : i.1 ≠ l.1 := Fin.val_ne_of_ne hil
    simp [hil, hne]

theorem matCongDiag_of_check {n : Nat} (W M : Array (Array Int)) (c : Array Int)
    (WM : Array (Array Int))
    (h1 : arrMulEq W M WM n n n = true)
    (h2 : arrMulTransDiagEq WM W c n n = true) :
    toMatrix n n W * toMatrix n n M * (toMatrix n n W)ᵀ =
      Matrix.diagonal (fun i : Fin n => c.getD i.1 0) := by
  rw [matMul_eq_of_arrMulEq W M WM h1]
  exact matMulTrans_eq_diag_of_arr WM W c h2

def arrSymmEq (M : Array (Array Int)) (n : Nat) : Bool :=
  arrAll n (fun i => arrAll n (fun j => arrGet M i j == arrGet M j i))

theorem matSymm_of_arrSymmEq {n : Nat} (M : Array (Array Int)) (h : arrSymmEq M n = true) :
    (toMatrix n n M).IsSymm := by
  ext i j
  have hi := (arrAll_true_iff n _).mp h i
  have hj := (arrAll_true_iff n _).mp hi j
  simp only [beq_iff_eq] at hj
  simp only [Matrix.transpose_apply, toMatrix]
  exact hj.symm

def arrLowerTriPosEq (W : Array (Array Int)) (n : Nat) : Bool :=
  arrAll n (fun i => decide (0 < arrGet W i i) &&
    arrAll n (fun j => !(decide (i < j)) || (arrGet W i j == 0)))

theorem lowerTri_of_arrLowerTriPosEq {n : Nat} (W : Array (Array Int))
    (h : arrLowerTriPosEq W n = true) :
    (∀ i : Fin n, 0 < toMatrix n n W i i) ∧
    (∀ i j : Fin n, i < j → toMatrix n n W i j = 0) := by
  constructor
  · intro i
    have hi := (arrAll_true_iff n _).mp h i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi.1
  · intro i j hij
    have hi := (arrAll_true_iff n _).mp h i
    simp only [Bool.and_eq_true] at hi
    have hj := (arrAll_true_iff n _).mp hi.2 j
    have hlt : decide (i.1 < j.1) = true := decide_eq_true hij
    rw [hlt] at hj
    simpa [toMatrix] using hj

def arrDiagPosEq (c : Array Int) (n : Nat) : Bool :=
  arrAll n (fun i => decide (0 < c.getD i 0))

theorem diagPos_of_arrDiagPosEq {n : Nat} (c : Array Int) (h : arrDiagPosEq c n = true) :
    ∀ i : Fin n, 0 < c.getD i.1 0 := by
  intro i
  have hi := (arrAll_true_iff n _).mp h i
  simpa using hi

def arrEvenDiagEq (M : Array (Array Int)) (n : Nat) : Bool :=
  arrAll n (fun i => (arrGet M i i) % 2 == 0)

theorem evenDiag_of_arrEvenDiagEq {n : Nat} (M : Array (Array Int))
    (h : arrEvenDiagEq M n = true) :
    ∀ i : Fin n, (2 : ℤ) ∣ toMatrix n n M i i := by
  intro i
  have hi := (arrAll_true_iff n _).mp h i
  simp only [beq_iff_eq] at hi
  exact Int.dvd_of_emod_eq_zero hi

def arrProdDiag (W : Array (Array Int)) (n : Nat) : Int :=
  match n with
  | 0 => 1
  | n' + 1 => arrProdDiag W n' * arrGet W n' n'

theorem arrProdDiag_eq_prod (W : Array (Array Int)) (n : Nat) :
    arrProdDiag W n = ∏ i : Fin n, toMatrix n n W i i := by
  induction n with
  | zero => simp [arrProdDiag]
  | succ n' ih =>
    rw [arrProdDiag, Fin.prod_univ_castSucc, ih]
    rfl

def arrProdVec (c : Array Int) (n : Nat) : Int :=
  match n with
  | 0 => 1
  | n' + 1 => arrProdVec c n' * c.getD n' 0

theorem arrProdVec_eq_prod (c : Array Int) (n : Nat) :
    arrProdVec c n = ∏ i : Fin n, c.getD i.1 0 := by
  induction n with
  | zero => simp [arrProdVec]
  | succ n' ih =>
    rw [arrProdVec, Fin.prod_univ_castSucc, ih]
    rfl

/-! ## 2. Lower-Triangular Integer Congruence: Exact Determinant & Positive Definiteness -/

/-- A symmetric integer matrix with even diagonal has an even quadratic form over `ℤ`. -/
theorem even_quadForm_of_symm_evenDiag {n : Nat} (M : Matrix (Fin n) (Fin n) ℤ)
    (hsym : M.IsSymm) (heven : ∀ i, (2 : ℤ) ∣ M i i) (x : Fin n → ℤ) :
    (2 : ℤ) ∣ x ⬝ᵥ M.mulVec x := by
  have h_expand : x ⬝ᵥ M.mulVec x =
      (∑ i : Fin n, M i i * (x i * x i)) +
      ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then x i * M i j * x j else 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsplit : ∑ j : Fin n, x i * (M i j * x j) =
        x i * (M i i * x i) + ∑ j : Fin n, if i ≠ j then x i * M i j * x j else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine Finset.sum_congr ?_ (fun j _ => by ring)
      ext j; simp [ne_comm]
    rw [hsplit]
    ring
  rw [h_expand]
  apply dvd_add
  · refine Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (heven i) _
  · have hpair :
        (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then x i * M i j * x j else 0) =
        2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then x i * M i j * x j else 0 := by
      have hdecomp : ∀ i j : Fin n,
          (if i ≠ j then x i * M i j * x j else 0) =
          (if i < j then x i * M i j * x j else 0) +
          (if j < i then x i * M i j * x j else 0) := by
        intro i j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [ne_of_lt hlt, hlt, not_lt.mpr (le_of_lt hlt)]
        · simp
        · simp [ne_of_gt hgt, hgt, not_lt.mpr (le_of_lt hgt)]
      simp_rw [hdecomp, Finset.sum_add_distrib]
      have hswap :
          (∑ i : Fin n, ∑ j : Fin n, if j < i then x i * M i j * x j else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i < j then x i * M i j * x j else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hM : M j i = M i j := by
          have := congrFun (congrFun hsym i) j
          simpa [Matrix.transpose_apply] using this
        rw [hM]; split_ifs <;> ring
      rw [hswap, two_mul]
    rw [hpair]
    exact dvd_mul_right 2 _

/-- Exact determinant from a lower-triangular integer congruence `W * M * Wᵀ = diagonal c`. -/
theorem det_of_lowerTri_congruence {n : Nat}
    (M W : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) (d : ℤ)
    (hW_lt : ∀ i j : Fin n, i < j → W i j = 0)
    (hW_pos : ∀ i : Fin n, 0 < W i i)
    (hcong : W * M * Wᵀ = Matrix.diagonal c)
    (hprod : (∏ i : Fin n, W i i) ^ 2 * d = ∏ i : Fin n, c i) :
    M.det = d := by
  have hdet := congrArg Matrix.det hcong
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hdet
  have hW_bt : W.BlockTriangular OrderDual.toDual := by
    intro i j hij
    exact hW_lt i j hij
  rw [Matrix.det_of_isLowerTriangular W hW_bt] at hdet
  have hP_pos : 0 < ∏ i : Fin n, W i i := Finset.prod_pos fun i _ => hW_pos i
  have hP2_ne : (∏ i : Fin n, W i i) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hP_pos)
  have heq : (∏ i : Fin n, W i i) ^ 2 * M.det = (∏ i : Fin n, W i i) ^ 2 * d := by
    rw [hprod]
    calc (∏ i : Fin n, W i i) ^ 2 * M.det
        = (∏ i : Fin n, W i i) * M.det * (∏ i : Fin n, W i i) := by ring
      _ = ∏ i : Fin n, c i := hdet
  exact mul_left_cancel₀ hP2_ne heq

/-- Positive definiteness over `ℝ` from a lower-triangular integer congruence `W * M * Wᵀ = diagonal c`. -/
theorem posDef_of_lowerTri_congruence {n : Nat}
    (M W : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ)
    (hM_sym : M.IsSymm)
    (hW_lt : ∀ i j : Fin n, i < j → W i j = 0)
    (hW_pos : ∀ i : Fin n, 0 < W i i)
    (hc_pos : ∀ i : Fin n, 0 < c i)
    (hcong : W * M * Wᵀ = Matrix.diagonal c) :
    (M.map (Int.cast : ℤ → ℝ)).PosDef := by
  set MR : Matrix (Fin n) (Fin n) ℝ := M.map (Int.cast : ℤ → ℝ)
  set WR : Matrix (Fin n) (Fin n) ℝ := W.map (Int.cast : ℤ → ℝ)
  have hMR_herm : MR.IsHermitian := by
    ext i j
    simp only [MR, Matrix.conjTranspose_apply, Matrix.map_apply, star_trivial]
    have := congrFun (congrFun hM_sym i) j
    simpa [Matrix.transpose_apply] using congrArg (Int.cast : ℤ → ℝ) this
  have hcongR : WR * MR * WRᵀ = Matrix.diagonal (fun i => (c i : ℝ)) := by
    have h1 : (W * M * Wᵀ).map (Int.cast : ℤ → ℝ) = (Matrix.diagonal c).map (Int.cast : ℤ → ℝ) :=
      congrArg (Matrix.map · (Int.cast : ℤ → ℝ)) hcong
    have hmul : ∀ A B : Matrix (Fin n) (Fin n) ℤ,
        (A * B).map (Int.cast : ℤ → ℝ) = A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) := by
      intro A B; ext i j
      simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
    rw [hmul, hmul] at h1
    calc WR * MR * WRᵀ
        = W.map (Int.cast : ℤ → ℝ) * M.map (Int.cast : ℤ → ℝ) * (Wᵀ).map (Int.cast : ℤ → ℝ) := rfl
      _ = (Matrix.diagonal c).map (Int.cast : ℤ → ℝ) := h1
      _ = Matrix.diagonal (fun i => (c i : ℝ)) := by
          ext i j; simp [Matrix.diagonal]
  have hWR_bt : WR.BlockTriangular OrderDual.toDual := by
    intro i j hij
    simp [WR, hW_lt i j hij]
  have hWR_det_pos : 0 < WR.det := by
    rw [Matrix.det_of_isLowerTriangular WR hWR_bt]
    exact Finset.prod_pos fun i _ => by
      simp only [WR, Matrix.map_apply]
      exact Int.cast_pos.mpr (hW_pos i)
  have hWR_unit : IsUnit WR.det := isUnit_iff_ne_zero.mpr (ne_of_gt hWR_det_pos)
  have hWRT_mul : WRᵀ * (WR⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul WR hWR_unit, Matrix.transpose_one]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hMR_herm, fun x hx => ?_⟩
  set y : Fin n → ℝ := (WR⁻¹)ᵀ.mulVec x
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hx
    calc x = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec x := (Matrix.one_mulVec x).symm
      _ = (WRᵀ * (WR⁻¹)ᵀ).mulVec x := by rw [hWRT_mul]
      _ = WRᵀ.mulVec y := by rw [Matrix.mulVec_mulVec]
      _ = WRᵀ.mulVec 0 := by rw [hy0]
      _ = 0 := Matrix.mulVec_zero _
  have hx_eq : x = WRᵀ.mulVec y := by
    calc x = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec x := (Matrix.one_mulVec x).symm
      _ = (WRᵀ * (WR⁻¹)ᵀ).mulVec x := by rw [hWRT_mul]
      _ = WRᵀ.mulVec y := by rw [Matrix.mulVec_mulVec]
  have hquad : star x ⬝ᵥ MR.mulVec x = ∑ i : Fin n, (c i : ℝ) * (y i) ^ 2 := by
    calc star x ⬝ᵥ MR.mulVec x
        = x ⬝ᵥ MR.mulVec x := by simp
      _ = (WRᵀ.mulVec y) ⬝ᵥ (MR.mulVec (WRᵀ.mulVec y)) := by rw [hx_eq]
      _ = (y ᵥ* WR) ⬝ᵥ (MR.mulVec (WRᵀ.mulVec y)) := by
          congr 1; exact Matrix.mulVec_transpose WR y
      _ = y ⬝ᵥ (WR.mulVec (MR.mulVec (WRᵀ.mulVec y))) :=
          (Matrix.dotProduct_mulVec y WR (MR.mulVec (WRᵀ.mulVec y))).symm
      _ = y ⬝ᵥ (WR * MR * WRᵀ).mulVec y := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = y ⬝ᵥ (Matrix.diagonal (fun i => (c i : ℝ))).mulVec y := by rw [hcongR]
      _ = ∑ i : Fin n, (c i : ℝ) * (y i) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec_diagonal]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [hquad]
  obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, y i0 ≠ 0 := Function.ne_iff.mp hy_ne
  have hterm_pos : 0 < (c i0 : ℝ) * (y i0) ^ 2 :=
    mul_pos (Int.cast_pos.mpr (hc_pos i0)) (sq_pos_of_ne_zero hi0)
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (c i : ℝ) * (y i) ^ 2 :=
    fun i _ => mul_nonneg (le_of_lt (Int.cast_pos.mpr (hc_pos i))) (sq_nonneg (y i))
  exact Finset.sum_pos' hnonneg ⟨i0, Finset.mem_univ i0, hterm_pos⟩

/-- Integer strict positivity corollary for any nonzero vector in `ℤⁿ`. -/
theorem quadForm_pos_of_posDef {n : Nat} (M : Matrix (Fin n) (Fin n) ℤ)
    (hpd : (M.map (Int.cast : ℤ → ℝ)).PosDef) (x : Fin n → ℤ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ M.mulVec x := by
  have hxR : (fun i : Fin n => (x i : ℝ)) ≠ 0 := by
    intro h0
    apply hx
    ext i
    have := congrFun h0 i
    exact Int.cast_eq_zero.mp this
  have hpos : 0 < star (fun i : Fin n => (x i : ℝ)) ⬝ᵥ
      (M.map (Int.cast : ℤ → ℝ)).mulVec (fun i : Fin n => (x i : ℝ)) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hxR
  have hcast : ((x ⬝ᵥ M.mulVec x : ℤ) : ℝ) =
      star (fun i : Fin n => (x i : ℝ)) ⬝ᵥ
      (M.map (Int.cast : ℤ → ℝ)).mulVec (fun i : Fin n => (x i : ℝ)) := by
    simp [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul]
  rw [← hcast] at hpos
  exact Int.cast_pos.mp hpos

/-! ## 3. Sparse Integer Row Matrices & Soundness Bridges (for `K_64` Simplicial Hodge) -/

def sparseRowLookup (row : List (Nat × Int)) (j : Nat) : Int :=
  match row with
  | [] => 0
  | (c, v) :: rest => (if c == j then v else 0) + sparseRowLookup rest j

def toSparseMatrix (m n : Nat) (A : Array (Array (Nat × Int))) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => sparseRowLookup (A.getD i.1 #[]).toList j.1

def sparseRowDot (row : List (Nat × Int)) (B : Array (Array (Nat × Int))) (l : Nat) : Int :=
  match row with
  | [] => 0
  | (k, v) :: rest => v * sparseRowLookup (B.getD k #[]).toList l + sparseRowDot rest B l

def sparseRowInBounds (row : List (Nat × Int)) (k : Nat) : Bool :=
  match row with
  | [] => true
  | (c, _) :: rest => decide (c < k) && sparseRowInBounds rest k

theorem sparseRowDot_eq_sum {k : Nat} (row : List (Nat × Int))
    (hbd : sparseRowInBounds row k = true) (f : Fin k → ℤ) :
    (∑ j : Fin k, sparseRowLookup row j.1 * f j) =
      row.foldr (fun (cv : Nat × Int) acc =>
        if h : cv.1 < k then cv.2 * f ⟨cv.1, h⟩ + acc else acc) 0 := by
  induction row with
  | nil => simp [sparseRowLookup]
  | cons cv rest ih =>
    rcases cv with ⟨c, v⟩
    simp only [sparseRowInBounds, Bool.and_eq_true, decide_eq_true_eq] at hbd
    rcases hbd with ⟨hc, hrest⟩
    simp only [sparseRowLookup, add_mul, Finset.sum_add_distrib, ih hrest, List.foldr_cons,
      dite_eq_left, hc]
    congr 1
    have : (∑ j : Fin k, (if c == j.1 then v else 0) * f j) =
        ∑ j : Fin k, if j = ⟨c, hc⟩ then v * f j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = ⟨c, hc⟩
      · subst hj; simp
      · have hne : (c == j.1) = false := by
          simp only [beq_eq_false_iff_ne]
          intro h; exact hj (Fin.ext h.symm)
        simp [hj, hne]
    rw [this, Finset.sum_ite_eq']
    simp

theorem sparseRowDot_eq_foldr {k : Nat} (row : List (Nat × Int))
    (hbd : sparseRowInBounds row k = true) (B : Array (Array (Nat × Int))) (l : Nat) :
    sparseRowDot row B l =
      row.foldr (fun (cv : Nat × Int) acc =>
        if _h : cv.1 < k then cv.2 * sparseRowLookup (B.getD cv.1 #[]).toList l + acc else acc) 0 := by
  induction row with
  | nil => rfl
  | cons cv rest ih =>
    rcases cv with ⟨c, v⟩
    simp only [sparseRowInBounds, Bool.and_eq_true, decide_eq_true_eq] at hbd
    simp only [sparseRowDot, List.foldr_cons, dite_eq_left, hbd.1, ih hbd.2]

theorem sparseRowDot_eq_matMul_entry {m k n : Nat}
    (A B : Array (Array (Nat × Int))) (i : Fin m) (l : Fin n)
    (hbd : sparseRowInBounds (A.getD i.1 #[]).toList k = true) :
    sparseRowDot (A.getD i.1 #[]).toList B l.1 =
      (toSparseMatrix m k A * toSparseMatrix k n B) i l := by
  rw [Matrix.mul_apply]
  have h1 := sparseRowDot_eq_sum (A.getD i.1 #[]).toList hbd (fun j => toSparseMatrix k n B j l)
  have h2 := sparseRowDot_eq_foldr (A.getD i.1 #[]).toList hbd B l.1
  calc sparseRowDot (A.getD i.1 #[]).toList B l.1
      = (A.getD i.1 #[]).toList.foldr (fun (cv : Nat × Int) acc =>
          if h : cv.1 < k then cv.2 * toSparseMatrix k n B ⟨cv.1, h⟩ l + acc else acc) 0 := h2
    _ = ∑ j : Fin k, sparseRowLookup (A.getD i.1 #[]).toList j.1 * toSparseMatrix k n B j l := h1.symm
    _ = ∑ j : Fin k, toSparseMatrix m k A i j * toSparseMatrix k n B j l := rfl

def sparseMulZeroCheck (A B : Array (Array (Nat × Int))) (m k n : Nat) : Bool :=
  arrAll m (fun i =>
    let row := (A.getD i #[]).toList
    sparseRowInBounds row k && arrAll n (fun l => sparseRowDot row B l == 0))

theorem sparseMul_eq_zero_of_check {m k n : Nat} (A B : Array (Array (Nat × Int)))
    (h : sparseMulZeroCheck A B m k n = true) :
    toSparseMatrix m k A * toSparseMatrix k n B = 0 := by
  ext i l
  have hi := (arrAll_true_iff m _).mp h i
  simp only [Bool.and_eq_true] at hi
  have hl := (arrAll_true_iff n _).mp hi.2 l
  simp only [beq_iff_eq] at hl
  rw [← sparseRowDot_eq_matMul_entry A B i l hi.1]
  exact hl

def sparseMulIdCheck (A B : Array (Array (Nat × Int))) (m k : Nat) : Bool :=
  arrAll m (fun i =>
    let row := (A.getD i #[]).toList
    sparseRowInBounds row k &&
      arrAll m (fun l => sparseRowDot row B l == (if i == l then 1 else 0)))

theorem sparseMul_eq_one_of_check {m k : Nat} (A B : Array (Array (Nat × Int)))
    (h : sparseMulIdCheck A B m k = true) :
    toSparseMatrix m k A * toSparseMatrix k m B = 1 := by
  ext i l
  have hi := (arrAll_true_iff m _).mp h i
  simp only [Bool.and_eq_true] at hi
  have hl := (arrAll_true_iff m _).mp hi.2 l
  simp only [beq_iff_eq] at hl
  rw [← sparseRowDot_eq_matMul_entry A B i l hi.1, hl]
  simp only [Matrix.one_apply]
  by_cases hil : i = l
  · subst hil; simp
  · have hne : i.1 ≠ l.1 := Fin.val_ne_of_ne hil
    simp [hil, hne]

def sparseHomotopy2IdCheck (A1 B1 A2 B2 : Array (Array (Nat × Int))) (m k1 k2 : Nat) : Bool :=
  arrAll m (fun i =>
    let r1 := (A1.getD i #[]).toList
    let r2 := (A2.getD i #[]).toList
    sparseRowInBounds r1 k1 && sparseRowInBounds r2 k2 &&
      arrAll m (fun l => sparseRowDot r1 B1 l + sparseRowDot r2 B2 l == (if i == l then 1 else 0)))

theorem sparseHomotopy2_eq_one_of_check {m k1 k2 : Nat}
    (A1 B1 A2 B2 : Array (Array (Nat × Int)))
    (h : sparseHomotopy2IdCheck A1 B1 A2 B2 m k1 k2 = true) :
    toSparseMatrix m k1 A1 * toSparseMatrix k1 m B1 +
      toSparseMatrix m k2 A2 * toSparseMatrix k2 m B2 = 1 := by
  ext i l
  have hi := (arrAll_true_iff m _).mp h i
  simp only [Bool.and_eq_true] at hi
  have hl := (arrAll_true_iff m _).mp hi.2 l
  simp only [beq_iff_eq] at hl
  simp only [Matrix.add_apply, Matrix.one_apply]
  rw [← sparseRowDot_eq_matMul_entry A1 B1 i l hi.1.1,
      ← sparseRowDot_eq_matMul_entry A2 B2 i l hi.1.2, hl]
  by_cases hil : i = l
  · subst hil; simp
  · have hne : i.1 ≠ l.1 := Fin.val_ne_of_ne hil
    simp [hil, hne]

def sparseHomotopy3IdCheck (A1 B1 A2 B2 A3 B3 : Array (Array (Nat × Int))) (m k1 k2 k3 : Nat) : Bool :=
  arrAll m (fun i =>
    let r1 := (A1.getD i #[]).toList
    let r2 := (A2.getD i #[]).toList
    let r3 := (A3.getD i #[]).toList
    sparseRowInBounds r1 k1 && sparseRowInBounds r2 k2 && sparseRowInBounds r3 k3 &&
      arrAll m (fun l =>
        sparseRowDot r1 B1 l + sparseRowDot r2 B2 l + sparseRowDot r3 B3 l == (if i == l then 1 else 0)))

theorem sparseHomotopy3_eq_one_of_check {m k1 k2 k3 : Nat}
    (A1 B1 A2 B2 A3 B3 : Array (Array (Nat × Int)))
    (h : sparseHomotopy3IdCheck A1 B1 A2 B2 A3 B3 m k1 k2 k3 = true) :
    toSparseMatrix m k1 A1 * toSparseMatrix k1 m B1 +
      toSparseMatrix m k2 A2 * toSparseMatrix k2 m B2 +
      toSparseMatrix m k3 A3 * toSparseMatrix k3 m B3 = 1 := by
  ext i l
  have hi := (arrAll_true_iff m _).mp h i
  simp only [Bool.and_eq_true] at hi
  have hl := (arrAll_true_iff m _).mp hi.2 l
  simp only [beq_iff_eq] at hl
  simp only [Matrix.add_apply, Matrix.one_apply]
  rw [← sparseRowDot_eq_matMul_entry A1 B1 i l hi.1.1.1,
      ← sparseRowDot_eq_matMul_entry A2 B2 i l hi.1.1.2,
      ← sparseRowDot_eq_matMul_entry A3 B3 i l hi.1.2, hl]
  by_cases hil : i = l
  · subst hil; simp
  · have hne : i.1 ≠ l.1 := Fin.val_ne_of_ne hil
    simp [hil, hne]

/-! ## 4. Exact Quadratic Rings `QSqrt5` = `ℚ(√5)` and `QSqrt2` = `ℚ(√2)` -/

@[ext]
structure QSqrt5 where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr

namespace QSqrt5

def sqrt5 : QSqrt5 := ⟨0, 1⟩
def phi : QSqrt5 := ⟨1/2, 1/2⟩
def phiInv : QSqrt5 := ⟨-1/2, 1/2⟩
def conj (x : QSqrt5) : QSqrt5 := ⟨x.re, -x.im⟩
def tr (x : QSqrt5) : ℚ := 2 * x.re

instance : Zero QSqrt5 := ⟨⟨0, 0⟩⟩
instance : One QSqrt5 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt5 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QSqrt5 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub QSqrt5 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul QSqrt5 := ⟨fun x y => ⟨x.re * y.re + 5 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : NatCast QSqrt5 := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast QSqrt5 := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : QSqrt5).re = 0 := rfl
@[simp] lemma zero_im : (0 : QSqrt5).im = 0 := rfl
@[simp] lemma one_re : (1 : QSqrt5).re = 1 := rfl
@[simp] lemma one_im : (1 : QSqrt5).im = 0 := rfl
@[simp] lemma add_re (x y : QSqrt5) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QSqrt5) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QSqrt5) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QSqrt5) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QSqrt5) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QSqrt5) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QSqrt5) : (x * y).re = x.re * y.re + 5 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QSqrt5) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QSqrt5).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QSqrt5).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : QSqrt5).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : QSqrt5).im = 0 := rfl

instance : CommRing QSqrt5 where
  add_assoc := fun a b c => by ext <;> simp <;> ring
  zero_add := fun a => by ext <;> simp
  add_zero := fun a => by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := fun a b => by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun a => by ext <;> simp
  add_comm := fun a b => by ext <;> simp <;> ring
  left_distrib := fun a b c => by ext <;> simp <;> ring
  right_distrib := fun a b c => by ext <;> simp <;> ring
  zero_mul := fun a => by ext <;> simp
  mul_zero := fun a => by ext <;> simp
  mul_assoc := fun a b c => by ext <;> simp <;> ring
  one_mul := fun a => by ext <;> simp
  mul_one := fun a => by ext <;> simp
  mul_comm := fun a b => by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ := fun n => by ext <;> simp
  intCast_ofNat := fun n => by ext <;> simp
  intCast_negSucc := fun n => by ext <;> simp

theorem sqrt5_sq : sqrt5 * sqrt5 = (5 : QSqrt5) := by
  show (⟨0 * 0 + 5 * 1 * 1, 0 * 1 + 1 * 0⟩ : QSqrt5) = ⟨5, 0⟩
  ext <;> norm_num

theorem phi_sq : phi * phi = phi + 1 := by
  ext <;> norm_num [phi]

theorem phi_mul_phiInv : phi * phiInv = 1 := by
  ext <;> norm_num [phi, phiInv]

noncomputable def toReal : QSqrt5 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 5
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc (x.re : ℝ) * y.re + 5 * x.im * y.im + (x.re * y.im + x.im * y.re) * Real.sqrt 5
        = (x.re : ℝ) * y.re + (x.im * y.im) * (Real.sqrt 5 * Real.sqrt 5) +
          (x.re * y.im + x.im * y.re) * Real.sqrt 5 := by rw [h5]; ring
      _ = ((x.re : ℝ) + x.im * Real.sqrt 5) * ((y.re : ℝ) + y.im * Real.sqrt 5) := by ring
  map_zero' := by simp
  map_add' x y := by
    simp only [add_re, add_im, Rat.cast_add]
    ring

end QSqrt5

@[ext]
structure QSqrt2 where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr

namespace QSqrt2

def sqrt2 : QSqrt2 := ⟨0, 1⟩

instance : Zero QSqrt2 := ⟨⟨0, 0⟩⟩
instance : One QSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add QSqrt2 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QSqrt2 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub QSqrt2 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul QSqrt2 := ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩
instance : NatCast QSqrt2 := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast QSqrt2 := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : QSqrt2).re = 0 := rfl
@[simp] lemma zero_im : (0 : QSqrt2).im = 0 := rfl
@[simp] lemma one_re : (1 : QSqrt2).re = 1 := rfl
@[simp] lemma one_im : (1 : QSqrt2).im = 0 := rfl
@[simp] lemma add_re (x y : QSqrt2) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QSqrt2) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QSqrt2) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QSqrt2) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QSqrt2) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QSqrt2) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QSqrt2) : (x * y).re = x.re * y.re + 2 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QSqrt2) : (x * y).im = x.re * y.im + x.im * y.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QSqrt2).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QSqrt2).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : QSqrt2).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : QSqrt2).im = 0 := rfl

instance : CommRing QSqrt2 where
  add_assoc := fun a b c => by ext <;> simp <;> ring
  zero_add := fun a => by ext <;> simp
  add_zero := fun a => by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := fun a b => by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun a => by ext <;> simp
  add_comm := fun a b => by ext <;> simp <;> ring
  left_distrib := fun a b c => by ext <;> simp <;> ring
  right_distrib := fun a b c => by ext <;> simp <;> ring
  zero_mul := fun a => by ext <;> simp
  mul_zero := fun a => by ext <;> simp
  mul_assoc := fun a b c => by ext <;> simp <;> ring
  one_mul := fun a => by ext <;> simp
  mul_one := fun a => by ext <;> simp
  mul_comm := fun a b => by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ := fun n => by ext <;> simp
  intCast_ofNat := fun n => by ext <;> simp
  intCast_negSucc := fun n => by ext <;> simp

theorem sqrt2_sq : sqrt2 * sqrt2 = (2 : QSqrt2) := by
  show (⟨0 * 0 + 2 * 1 * 1, 0 * 1 + 1 * 0⟩ : QSqrt2) = ⟨2, 0⟩
  ext <;> norm_num

noncomputable def toReal : QSqrt2 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (x.re : ℝ) * y.re + 2 * x.im * y.im + (x.re * y.im + x.im * y.re) * Real.sqrt 2
        = (x.re : ℝ) * y.re + (x.im * y.im) * (Real.sqrt 2 * Real.sqrt 2) +
          (x.re * y.im + x.im * y.re) * Real.sqrt 2 := by rw [h2]; ring
      _ = ((x.re : ℝ) + x.im * Real.sqrt 2) * ((y.re : ℝ) + y.im * Real.sqrt 2) := by ring
  map_zero' := by simp
  map_add' x y := by
    simp only [add_re, add_im, Rat.cast_add]
    ring

end QSqrt2

/-! ## 5. Exact Quaternions `Quat R` & Cayley-Dickson Fano Octonions `Octonion R` -/

@[ext]
structure Quat (R : Type*) where
  w : R
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

namespace Quat

variable {R : Type*} [CommRing R]

instance : Zero (Quat R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Quat R) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Quat R) := ⟨fun a b => ⟨a.w + b.w, a.x + b.x, a.y + b.y, a.z + b.z⟩⟩
instance : Neg (Quat R) := ⟨fun a => ⟨-a.w, -a.x, -a.y, -a.z⟩⟩
instance : Sub (Quat R) := ⟨fun a b => ⟨a.w - b.w, a.x - b.x, a.y - b.y, a.z - b.z⟩⟩
instance : Mul (Quat R) := ⟨fun a b =>
  ⟨a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z,
   a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y,
   a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x,
   a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w⟩⟩
instance : NatCast (Quat R) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast (Quat R) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩

def conj (a : Quat R) : Quat R := ⟨a.w, -a.x, -a.y, -a.z⟩
def normSq (a : Quat R) : R := a.w * a.w + a.x * a.x + a.y * a.y + a.z * a.z

@[simp] lemma zero_w : (0 : Quat R).w = 0 := rfl
@[simp] lemma zero_x : (0 : Quat R).x = 0 := rfl
@[simp] lemma zero_y : (0 : Quat R).y = 0 := rfl
@[simp] lemma zero_z : (0 : Quat R).z = 0 := rfl
@[simp] lemma one_w : (1 : Quat R).w = 1 := rfl
@[simp] lemma one_x : (1 : Quat R).x = 0 := rfl
@[simp] lemma one_y : (1 : Quat R).y = 0 := rfl
@[simp] lemma one_z : (1 : Quat R).z = 0 := rfl
@[simp] lemma add_w (a b : Quat R) : (a + b).w = a.w + b.w := rfl
@[simp] lemma add_x (a b : Quat R) : (a + b).x = a.x + b.x := rfl
@[simp] lemma add_y (a b : Quat R) : (a + b).y = a.y + b.y := rfl
@[simp] lemma add_z (a b : Quat R) : (a + b).z = a.z + b.z := rfl
@[simp] lemma neg_w (a : Quat R) : (-a).w = -a.w := rfl
@[simp] lemma neg_x (a : Quat R) : (-a).x = -a.x := rfl
@[simp] lemma neg_y (a : Quat R) : (-a).y = -a.y := rfl
@[simp] lemma neg_z (a : Quat R) : (-a).z = -a.z := rfl
@[simp] lemma sub_w (a b : Quat R) : (a - b).w = a.w - b.w := rfl
@[simp] lemma sub_x (a b : Quat R) : (a - b).x = a.x - b.x := rfl
@[simp] lemma sub_y (a b : Quat R) : (a - b).y = a.y - b.y := rfl
@[simp] lemma sub_z (a b : Quat R) : (a - b).z = a.z - b.z := rfl
@[simp] lemma mul_w (a b : Quat R) : (a * b).w = a.w * b.w - a.x * b.x - a.y * b.y - a.z * b.z := rfl
@[simp] lemma mul_x (a b : Quat R) : (a * b).x = a.w * b.x + a.x * b.w + a.y * b.z - a.z * b.y := rfl
@[simp] lemma mul_y (a b : Quat R) : (a * b).y = a.w * b.y - a.x * b.z + a.y * b.w + a.z * b.x := rfl
@[simp] lemma mul_z (a b : Quat R) : (a * b).z = a.w * b.z + a.x * b.y - a.y * b.x + a.z * b.w := rfl
@[simp] lemma natCast_w (n : ℕ) : (n : Quat R).w = n := rfl
@[simp] lemma natCast_x (n : ℕ) : (n : Quat R).x = 0 := rfl
@[simp] lemma natCast_y (n : ℕ) : (n : Quat R).y = 0 := rfl
@[simp] lemma natCast_z (n : ℕ) : (n : Quat R).z = 0 := rfl
@[simp] lemma intCast_w (n : ℤ) : (n : Quat R).w = n := rfl
@[simp] lemma intCast_x (n : ℤ) : (n : Quat R).x = 0 := rfl
@[simp] lemma intCast_y (n : ℤ) : (n : Quat R).y = 0 := rfl
@[simp] lemma intCast_z (n : ℤ) : (n : Quat R).z = 0 := rfl

instance : Ring (Quat R) where
  add_assoc := fun a b c => by ext <;> simp <;> ring
  zero_add := fun a => by ext <;> simp
  add_zero := fun a => by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  sub_eq_add_neg := fun a b => by ext <;> simp [sub_eq_add_neg]
  neg_add_cancel := fun a => by ext <;> simp
  add_comm := fun a b => by ext <;> simp <;> ring
  left_distrib := fun a b c => by ext <;> simp <;> ring
  right_distrib := fun a b c => by ext <;> simp <;> ring
  zero_mul := fun a => by ext <;> simp
  mul_zero := fun a => by ext <;> simp
  mul_assoc := fun a b c => by ext <;> simp <;> ring
  one_mul := fun a => by ext <;> simp
  mul_one := fun a => by ext <;> simp
  natCast_zero := by ext <;> simp
  natCast_succ := fun n => by ext <;> simp
  intCast_ofNat := fun n => by ext <;> simp
  intCast_negSucc := fun n => by ext <;> simp

theorem mul_conj (a : Quat R) : a * a.conj = ⟨a.normSq, 0, 0, 0⟩ := by
  ext <;> simp [conj, normSq] <;> ring

theorem conj_mul_self (a : Quat R) : a.conj * a = ⟨a.normSq, 0, 0, 0⟩ := by
  ext <;> simp [conj, normSq] <;> ring

theorem conj_mul (a b : Quat R) : (a * b).conj = b.conj * a.conj := by
  ext <;> simp [conj] <;> ring

theorem normSq_mul (a b : Quat R) : (a * b).normSq = a.normSq * b.normSq := by
  simp only [normSq, mul_w, mul_x, mul_y, mul_z]; ring

theorem re_mul_comm (a b : Quat R) : (a * b).w = (b * a).w := by
  simp only [mul_w]; ring

end Quat

/-- Cayley-Dickson octonions with the exact 7 oriented Fano triples of Module 5 & 6:
    `(1,2,3), (1,4,5), (1,7,6), (2,4,6), (2,5,7), (3,4,7), (3,6,5)`. -/
@[ext]
structure Octonion (R : Type*) where
  c0 : R
  c1 : R
  c2 : R
  c3 : R
  c4 : R
  c5 : R
  c6 : R
  c7 : R
  deriving DecidableEq, Repr

namespace Octonion

variable {R : Type*} [CommRing R]

def zero : Octonion R := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def add (a b : Octonion R) : Octonion R :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3,
   a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6, a.c7 + b.c7⟩
def sub (a b : Octonion R) : Octonion R :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3,
   a.c4 - b.c4, a.c5 - b.c5, a.c6 - b.c6, a.c7 - b.c7⟩
def neg (a : Octonion R) : Octonion R :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7⟩

def mul (a b : Octonion R) : Octonion R :=
  ⟨a.c0*b.c0 - a.c1*b.c1 - a.c2*b.c2 - a.c3*b.c3 - a.c4*b.c4 - a.c5*b.c5 - a.c6*b.c6 - a.c7*b.c7,
   a.c0*b.c1 + a.c1*b.c0 + a.c2*b.c3 - a.c3*b.c2 + a.c4*b.c5 - a.c5*b.c4 + a.c7*b.c6 - a.c6*b.c7,
   a.c0*b.c2 + a.c2*b.c0 + a.c3*b.c1 - a.c1*b.c3 + a.c4*b.c6 - a.c6*b.c4 + a.c5*b.c7 - a.c7*b.c5,
   a.c0*b.c3 + a.c3*b.c0 + a.c1*b.c2 - a.c2*b.c1 + a.c4*b.c7 - a.c7*b.c4 + a.c6*b.c5 - a.c5*b.c6,
   a.c0*b.c4 + a.c4*b.c0 + a.c5*b.c1 - a.c1*b.c5 + a.c6*b.c2 - a.c2*b.c6 + a.c7*b.c3 - a.c3*b.c7,
   a.c0*b.c5 + a.c5*b.c0 + a.c1*b.c4 - a.c4*b.c1 + a.c7*b.c2 - a.c2*b.c7 + a.c3*b.c6 - a.c6*b.c3,
   a.c0*b.c6 + a.c6*b.c0 + a.c1*b.c7 - a.c7*b.c1 + a.c2*b.c4 - a.c4*b.c2 + a.c5*b.c3 - a.c3*b.c5,
   a.c0*b.c7 + a.c7*b.c0 + a.c6*b.c1 - a.c1*b.c6 + a.c2*b.c5 - a.c5*b.c2 + a.c3*b.c4 - a.c4*b.c3⟩

def assoc (x y z : Octonion R) : Octonion R :=
  sub (mul (mul x y) z) (mul x (mul y z))

def inner (x y : Octonion R) : R :=
  x.c0*y.c0 + x.c1*y.c1 + x.c2*y.c2 + x.c3*y.c3 +
  x.c4*y.c4 + x.c5*y.c5 + x.c6*y.c6 + x.c7*y.c7

def normSq (x : Octonion R) : R := inner x x

def imVec (x1 x2 x3 x4 x5 x6 x7 : R) : Octonion R :=
  ⟨0, x1, x2, x3, x4, x5, x6, x7⟩

/-- Composition algebra identity (Degen 8-square identity): `‖a * b‖² = ‖a‖² * ‖b‖²`. -/
theorem normSq_mul (a b : Octonion R) : normSq (mul a b) = normSq a * normSq b := by
  simp only [normSq, inner, mul]
  ring

end Octonion

/-! ## 6. Universal Companion Matrix Characteristic Polynomial (All Degrees `d`) -/

/-- Exact symbolic companion matrix of monic polynomial `X^d + c_{d-1} X^{d-1} + ... + c_0`. -/
def companionMat {R : Type*} [CommRing R] {d : Nat} (c : Fin d → R) : Matrix (Fin d) (Fin d) R :=
  fun i j =>
    if j.1 + 1 = d then -c i
    else if i.1 = j.1 + 1 then 1
    else 0

/-- Universal induction proving the characteristic polynomial of any `d × d` companion matrix
    over any commutative ring `R`: `charpoly (companionMat c) = X^d + ∑ i : Fin d, C (c i) * X^i`. -/
theorem charpoly_companionMat {R : Type*} [CommRing R] :
    ∀ (d : Nat) (c : Fin d → R),
      (companionMat c).charpoly = Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.1
  | 0, c => by
    simp [Matrix.charpoly, Matrix.charmatrix]
  | d + 1, c => by
    rw [Matrix.charpoly, Matrix.det_succ_row_zero]
    -- In row 0 of `charmatrix (companionMat c)`, only columns `0` and `Fin.last d` can be nonzero!
    set M := (companionMat c).charmatrix
    have hM0 : ∀ j : Fin (d + 1),
        M 0 j = (if j = 0 then Polynomial.X else 0) + (if j = Fin.last d then Polynomial.C (c 0) else 0) := by
      intro j
      by_cases hj0 : j = 0 <;> by_cases hjl : j = Fin.last d
      · subst hj0
        have hd0 : d = 0 := by
          have := congrArg Fin.val hjl
          simpa using this.symm
        subst hd0
        simp [M, Matrix.charmatrix_apply_eq, companionMat, sub_neg_eq_add]
      · subst hj0
        have hne : d ≠ 0 := by
          intro h; apply hjl; ext; simp [h]
        simp [M, Matrix.charmatrix_apply_eq, companionMat, hjl, hne]
      · subst hjl
        have h0ne : (0 : Fin (d + 1)) ≠ Fin.last d := fun h => hj0 h.symm
        simp [M, Matrix.charmatrix_apply_ne _ _ _ h0ne, companionMat, hj0]
      · have h0ne : (0 : Fin (d + 1)) ≠ j := fun h => hj0 h.symm
        have hne1 : j.1 ≠ d := by
          intro h; apply hjl; ext; exact h
        simp [M, Matrix.charmatrix_apply_ne _ _ _ h0ne, companionMat, hj0, hjl, hne1]
    have hsum_split :
        (∑ j : Fin (d + 1), (-1 : Polynomial R) ^ (j : ℕ) * M 0 j *
          (M.submatrix Fin.succ j.succAbove).det) =
        Polynomial.X * (M.submatrix Fin.succ (Fin.succAbove 0)).det +
        (-1 : Polynomial R) ^ d * Polynomial.C (c 0) * (M.submatrix Fin.succ (Fin.last d).succAbove).det := by
      simp_rw [hM0, mul_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (0 : Fin (d + 1))]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single (Fin.last d)]
        · simp
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_split]
    -- Term 1: submatrix deleting row 0 and col 0 is `charmatrix (companionMat (c ∘ Fin.succ))`!
    have hsub0 : M.submatrix Fin.succ (Fin.succAbove 0) = (companionMat (fun i : Fin d => c i.succ)).charmatrix := by
      ext i j
      simp only [M, Matrix.submatrix_apply, Fin.succAbove_zero]
      by_cases hij : i = j
      · subst hij
        simp [Matrix.charmatrix_apply_eq, companionMat]
      · have hsne : i.succ ≠ j.succ := fun h => hij (Fin.succ_inj.mp h)
        simp [Matrix.charmatrix_apply_ne _ _ _ hsne, Matrix.charmatrix_apply_ne _ _ _ hij,
          companionMat]
    -- Term 2: submatrix deleting row 0 and col `last d` is upper-triangular with `-1` on diagonal!
    set U := M.submatrix Fin.succ (Fin.last d).succAbove
    have hU_upper : U.BlockTriangular id := by
      intro i j hij
      change j.1 < i.1 at hij
      have h1 : i.succ ≠ j.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have h2 : j.1 ≠ d := ne_of_lt j.2
      have h3 : i.1 ≠ j.1 := ne_of_gt hij
      simp [U, M, Matrix.submatrix_apply, Fin.succAbove_last, Matrix.charmatrix_apply_ne _ _ _ h1,
        companionMat, h2, h3]
    have hU_diag : ∀ i : Fin d, U i i = -1 := by
      intro i
      have h1 : i.succ ≠ i.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this
      have h2 : i.1 ≠ d := ne_of_lt i.2
      simp [U, M, Matrix.submatrix_apply, Fin.succAbove_last, Matrix.charmatrix_apply_ne _ _ _ h1,
        companionMat, h2]
    have hU_det : U.det = (-1 : Polynomial R) ^ d := by
      rw [Matrix.det_of_isUpperTriangular hU_upper]
      simp [hU_diag]
    rw [hsub0, hU_det]
    have ih := charpoly_companionMat d (fun i : Fin d => c i.succ)
    rw [Matrix.charpoly] at ih
    rw [ih]
    have hsign : (-1 : Polynomial R) ^ d * Polynomial.C (c 0) * (-1 : Polynomial R) ^ d = Polynomial.C (c 0) := by
      calc (-1 : Polynomial R) ^ d * Polynomial.C (c 0) * (-1 : Polynomial R) ^ d
          = Polynomial.C (c 0) * ((-1 : Polynomial R) * (-1)) ^ d := by rw [mul_pow]; ring
        _ = Polynomial.C (c 0) := by simp
    rw [hsign, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, mul_add, Finset.mul_sum]
    have hshift :
        (∑ x : Fin d, Polynomial.X * (Polynomial.C (c x.succ) * Polynomial.X ^ x.1)) =
        ∑ x : Fin d, Polynomial.C (c x.succ) * Polynomial.X ^ (x.1 + 1) := by
      refine Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
    rw [hshift, pow_succ]
    ring

/-- Similarity preserves characteristic polynomial over `ℚ`, given an integer witness
    `R * Q = diagonal s` (`s_i ≠ 0`) proving `Q` is invertible over `ℚ`. -/
theorem charpoly_eq_of_int_similarity {n : Nat}
    (L B Q R : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ)
    (hs : ∀ i, s i ≠ 0)
    (hsim : L * Q = Q * B)
    (hinv : R * Q = Matrix.diagonal s) :
    (L.map (Int.cast : ℤ → ℚ)).charpoly = (B.map (Int.cast : ℤ → ℚ)).charpoly := by
  set LQ : Matrix (Fin n) (Fin n) ℚ := L.map (Int.cast : ℤ → ℚ)
  set BQ : Matrix (Fin n) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  set QQ : Matrix (Fin n) (Fin n) ℚ := Q.map (Int.cast : ℤ → ℚ)
  set RQ : Matrix (Fin n) (Fin n) ℚ := R.map (Int.cast : ℤ → ℚ)
  have hmulQ : ∀ A C : Matrix (Fin n) (Fin n) ℤ,
      (A * C).map (Int.cast : ℤ → ℚ) = A.map (Int.cast : ℤ → ℚ) * C.map (Int.cast : ℤ → ℚ) := by
    intro A C; ext i j
    simp [Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  have hsimQ : LQ * QQ = QQ * BQ := by
    have h := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hsim
    rw [hmulQ, hmulQ] at h
    exact h
  have hinvQ : RQ * QQ = Matrix.diagonal (fun i => (s i : ℚ)) := by
    have h := congrArg (Matrix.map · (Int.cast : ℤ → ℚ)) hinv
    rw [hmulQ] at h
    calc RQ * QQ = (Matrix.diagonal s).map (Int.cast : ℤ → ℚ) := h
      _ = Matrix.diagonal (fun i => (s i : ℚ)) := by
          ext i j; simp [Matrix.diagonal]
  have hdetQ_ne : QQ.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hinvQ
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_diagonal] at hd
    have hne : (∏ i : Fin n, (s i : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Int.cast_ne_zero.mpr (hs i)
    exact hne hd.symm
  have hunitQ : IsUnit QQ := (Matrix.isUnit_iff_isUnit_det QQ).mpr (isUnit_iff_ne_zero.mpr hdetQ_ne)
  obtain ⟨u, hu⟩ := hunitQ
  have hconj : LQ = ((u : Matrix (Fin n) (Fin n) ℚ) * BQ) * (↑(u⁻¹) : Matrix (Fin n) (Fin n) ℚ) := by
    calc LQ = LQ * ((u : Matrix (Fin n) (Fin n) ℚ) * ↑(u⁻¹)) := by rw [Units.mul_inv, Matrix.mul_one]
      _ = (LQ * QQ) * ↑(u⁻¹) := by rw [← Matrix.mul_assoc, hu]
      _ = (QQ * BQ) * ↑(u⁻¹) := by rw [hsimQ]
      _ = ((u : Matrix (Fin n) (Fin n) ℚ) * BQ) * ↑(u⁻¹) := by rw [hu]
  rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

/-- Splitting the characteristic polynomial of a block-lower-triangular matrix `B` along `k + r = n`
    whenever the top-right `k × r` block is zero. -/
theorem charpoly_blockUpperZero_split {R : Type*} [CommRing R] {n : Nat} (k r : Nat) (hkr : k + r = n)
    (B : Matrix (Fin n) (Fin n) R)
    (hzero : ∀ (i : Fin k) (j : Fin r), B ⟨i.1, by omega⟩ ⟨k + j.1, by omega⟩ = 0) :
    B.charpoly =
      (Matrix.of fun (i j : Fin k) => B ⟨i.1, by omega⟩ ⟨j.1, by omega⟩).charpoly *
      (Matrix.of fun (i j : Fin r) => B ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩).charpoly := by
  subst hkr
  let e : Fin (k + r) ≃ Fin k ⊕ Fin r := finSumFinEquiv.symm
  have hreidx : B.charpoly = (Matrix.reindex e e B).charpoly := (Matrix.charpoly_reindex e B).symm
  rw [hreidx]
  set A11 : Matrix (Fin k) (Fin k) R := Matrix.of fun i j => B ⟨i.1, by omega⟩ ⟨j.1, by omega⟩
  set A21 : Matrix (Fin r) (Fin k) R := Matrix.of fun i j => B ⟨k + i.1, by omega⟩ ⟨j.1, by omega⟩
  set A22 : Matrix (Fin r) (Fin r) R := Matrix.of fun i j => B ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩
  have hblk : Matrix.reindex e e B = Matrix.fromBlocks A11 0 A21 A22 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · simp [e, A11, Matrix.reindex_apply, finSumFinEquiv_apply_left, Fin.castAdd, Fin.castLE]
    · simp [e, Matrix.reindex_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.castAdd, Fin.castLE, Fin.natAdd]
      exact hzero i j
    · simp [e, A21, Matrix.reindex_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.castAdd, Fin.castLE, Fin.natAdd]
    · simp [e, A22, Matrix.reindex_apply, finSumFinEquiv_apply_right, Fin.natAdd]
  rw [hblk, Matrix.charpoly_fromBlocks_zero₁₂]

/-! ## 7. Fast Truncated Power Series Arithmetic over `ℤ` (mod `q^(N+1)`) -/

def polyMulZ (a b : Array Int) (deg : Nat) : Array Int :=
  Array.ofFn (fun k : Fin (deg + 1) =>
    (List.range (k.1 + 1)).foldl (fun acc i => acc + a.getD i 0 * b.getD (k.1 - i) 0) 0)

def polyPowZ (a : Array Int) (p deg : Nat) : Array Int :=
  match p with
  | 0 => Array.ofFn (fun k : Fin (deg + 1) => if k.1 == 0 then 1 else 0)
  | p' + 1 => polyMulZ (polyPowZ a p' deg) a deg

def sigmaK (n k : Nat) : Int :=
  ((List.range n).map (· + 1)).foldl (fun acc d => if n % d == 0 then acc + (d : Int) ^ k else acc) 0

end E8IVM
