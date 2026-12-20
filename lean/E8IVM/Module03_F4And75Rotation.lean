/-
Module 03: Exact E8 -> F4 Orthogonal Folding (48 = 24 + 24 Roots), F4 Cartan Unimodularity,
Order-12 Coxeter Element w_F4, Exact Q(sqrt 2) Outer Duality T_dual & Order-24 Half-Coxeter
h_{1/2} (15 deg), Spin(2) Double-Cover 7.5 deg (pi/24, Order 48), and Gear-Ratio Identities.

Corresponds to src/f4_7_5_rotation.py and Preprint Theorem 13.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Module01_E8RootSystem

open scoped Matrix

set_option maxRecDepth 8192

namespace E8IVM.Module03

/-! ## 1. Exact `E_8 → F_4` Orthogonal Folding (`240 → 48 = 24_long + 24_short`) -/

/-- Scaled orthogonal folding `√2 · P_fold(2α) = (2α_0 + 2α_4, 2α_1 + 2α_5, 2α_2 + 2α_6, 2α_3 + 2α_7) ∈ ℤ⁴`,
    which multiplies true folded `F_4` roots by `2√2`, giving squared norms `16` (long, `C_24`) and `8` (short, `C_24*`). -/
def foldVec8 (v : List Int) : List Int :=
  [v.getD 0 0 + v.getD 4 0, v.getD 1 0 + v.getD 5 0,
   v.getD 2 0 + v.getD 6 0, v.getD 3 0 + v.getD 7 0]

def vec4Dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + vec4Dot as bs
  | _, _ => 0

def dedupList : List (List Int) → List (List Int)
  | [] => []
  | x :: xs =>
    let rest := dedupList xs
    if rest.contains x then rest else x :: rest

def f4FoldedRoots : List (List Int) :=
  dedupList ((Module01.e8RootsDoubled.map foldVec8).filter (fun u => vec4Dot u u != 0))

def f4LongRoots : List (List Int) := f4FoldedRoots.filter (fun u => vec4Dot u u == 16)
def f4ShortRoots : List (List Int) := f4FoldedRoots.filter (fun u => vec4Dot u u == 8)

theorem e8_to_f4_root_counts :
    f4FoldedRoots.length = 48 ∧ f4LongRoots.length = 24 ∧ f4ShortRoots.length = 24 := by
  decide

/-- Exact crystallographic Cartan integrality `2 ⟨α, β⟩ / ⟨β, β⟩ ∈ ℤ` and Weyl reflection closure
    across all `48 × 48 = 2304` pairs of folded `F_4` roots. -/
def checkF4CrystallographicAndWeyl (roots : List (List Int)) : Bool :=
  roots.all fun a =>
    let aa := vec4Dot a a
    roots.all fun b =>
      let ab2 := 2 * vec4Dot a b
      if ab2 % aa != 0 then false
      else
        let q := ab2 / aa
        let refl := [b.getD 0 0 - q * a.getD 0 0, b.getD 1 0 - q * a.getD 1 0,
                     b.getD 2 0 - q * a.getD 2 0, b.getD 3 0 - q * a.getD 3 0]
        roots.contains refl

set_option maxHeartbeats 2000000 in
theorem f4_crystallographic_and_weyl_closed :
    checkF4CrystallographicAndWeyl f4FoldedRoots = true := by decide

/-! ## 2. Exact `F_4` Cartan Matrix (`det = 1`), Coxeter Element `w_F4` (Order 12),
    Outer Duality `T_dual` & Half-Coxeter `h_{1/2}` (Order 24) over `QSqrt2` -/

def C_F4 : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1,  0,  0;
     -1,  2, -2,  0;
      0, -1,  2, -1;
      0,  0, -1,  2]

theorem C_F4_det_one : C_F4.det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [C_F4, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove]

/-- Exact bipartite `F_4` Coxeter element `w_{F_4} = w_odd · w_even` over `ℚ`. -/
def wF4 : Matrix (Fin 4) (Fin 4) ℚ :=
  !![ 1/2,  1/2,  1/2, -1/2;
      1/2, -1/2,  1/2,  1/2;
      1/2, -1/2, -1/2, -1/2;
      1/2,  1/2, -1/2,  1/2]

theorem wF4_ortho : wF4ᵀ * wF4 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wF4, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

def wF4_sq : Matrix (Fin 4) (Fin 4) ℚ :=
  !![ 1/2, -1/2,  1/2, -1/2;
      1/2,  1/2, -1/2, -1/2;
     -1/2,  1/2,  1/2, -1/2;
      1/2,  1/2,  1/2,  1/2]

theorem wF4_sq_eq : wF4 ^ 2 = wF4_sq := by
  rw [sq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wF4, wF4_sq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem wF4_pow6_neg_one : wF4 ^ 6 = -1 := by
  change wF4 ^ (2 + 2 + 2) = -1
  rw [pow_add, pow_add, wF4_sq_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wF4_sq, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Exact `F_4` Coxeter number `h(F_4) = 12`: `w_{F_4}^{12} = I_4`, while `w_{F_4}^4 ≠ I_4` and `w_{F_4}^6 = -I_4 ≠ I_4`. -/
theorem wF4_order_12 : wF4 ^ 12 = 1 ∧ wF4 ^ 6 ≠ 1 ∧ wF4 ^ 4 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change wF4 ^ (6 + 6) = 1
    rw [pow_add, wF4_pow6_neg_one]; simp
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [wF4_pow6_neg_one] at h00
    norm_num at h00
  · intro h
    have h4 : wF4 ^ 4 = wF4_sq * wF4_sq := by
      change wF4 ^ (2 + 2) = _; rw [pow_add, wF4_sq_eq]
    have h00 := congrFun (congrFun h 0) 0
    rw [h4] at h00
    simp [wF4_sq, Matrix.mul_apply, Fin.sum_univ_four] at h00
    norm_num at h00

/-- Exact `F_4` Dynkin-reversal outer automorphism `T_dual ∈ SO(4)` over exact `QSqrt2`. -/
def invSqrt2 : QSqrt2 := ⟨0, 1/2⟩

theorem invSqrt2_sq : invSqrt2 * invSqrt2 = ⟨1/2, 0⟩ := by
  ext <;> norm_num [invSqrt2]

def T_dual : Matrix (Fin 4) (Fin 4) QSqrt2 :=
  !![invSqrt2,  invSqrt2, 0,         0;
     invSqrt2, -invSqrt2, 0,         0;
     0,         0,        invSqrt2,  invSqrt2;
     0,         0,        invSqrt2, -invSqrt2]

/-- Exact half-Coxeter duality automorphism `h_{1/2} = T_dual · w_odd ∈ SO(4)` over `QSqrt2`. -/
def h_half : Matrix (Fin 4) (Fin 4) QSqrt2 :=
  !![invSqrt2,  invSqrt2,  0,         0;
     0,         0,         invSqrt2,  invSqrt2;
     invSqrt2, -invSqrt2,  0,         0;
     0,         0,        -invSqrt2,  invSqrt2]

theorem T_dual_involution : T_dual * T_dual = 1 := by
  ext i j <;> (fin_cases i <;> fin_cases j <;>
    simp [T_dual, Matrix.mul_apply, Fin.sum_univ_four, invSqrt2] <;> norm_num)

theorem T_dual_det_one : T_dual.det = 1 := by
  rw [Matrix.det_succ_row_zero]
  apply QSqrt2.ext <;>
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, T_dual, invSqrt2] <;>
    norm_num

theorem h_half_ortho : h_halfᵀ * h_half = 1 := by
  ext i j <;> (fin_cases i <;> fin_cases j <;>
    simp [h_half, Matrix.mul_apply, Fin.sum_univ_four, invSqrt2] <;> norm_num)

theorem h_half_det_one : h_half.det = 1 := by
  rw [Matrix.det_succ_row_zero]
  apply QSqrt2.ext <;>
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, h_half, invSqrt2] <;>
    norm_num

/-- Exact square of `h_{1/2}` (rational matrix of order 12, conjugate to `w_{F_4}`). -/
def h_half_sq_mat : Matrix (Fin 4) (Fin 4) QSqrt2 :=
  !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩;
     ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩;
     ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩;
     ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩]

theorem h_half_sq_eq : h_half ^ 2 = h_half_sq_mat := by
  rw [sq]
  ext i j <;> (fin_cases i <;> fin_cases j <;>
    simp [h_half, h_half_sq_mat, Matrix.mul_apply, Fin.sum_univ_four, invSqrt2] <;> norm_num)

def h_half_4_mat : Matrix (Fin 4) (Fin 4) QSqrt2 :=
  !![⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩;
     ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩;
     ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩;
     ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩]

theorem h_half_pow4_eq : h_half ^ 4 = h_half_4_mat := by
  change h_half ^ (2 + 2) = _; rw [pow_add, h_half_sq_eq]
  ext i j <;> (fin_cases i <;> fin_cases j <;>
    simp [h_half_sq_mat, h_half_4_mat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num)

theorem h_half_pow12_neg_one : h_half ^ 12 = -1 := by
  change h_half ^ (4 + 4 + 4) = -1
  rw [pow_add, pow_add, h_half_pow4_eq]
  ext i j <;> (fin_cases i <;> fin_cases j <;>
    simp [h_half_4_mat, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num)

/-- Exact order-24 quantization of the `F_4` half-Coxeter duality automorphism (`15° = π/12` per tick):
    `h_{1/2}^{24} = I_4`, while `h_{1/2}^{12} = -I_4 ≠ I_4` and `h_{1/2}^8 ≠ I_4`. -/
theorem h_half_order_24 : h_half ^ 24 = 1 ∧ h_half ^ 12 ≠ 1 ∧ h_half ^ 8 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change h_half ^ (12 + 12) = 1
    rw [pow_add, h_half_pow12_neg_one]; simp
  · intro h
    have h00 := congrArg QSqrt2.re (congrFun (congrFun h 0) 0)
    rw [h_half_pow12_neg_one] at h00
    norm_num at h00
  · intro h
    have h00 := congrArg QSqrt2.re (congrFun (congrFun h 0) 0)
    have h8 : h_half ^ 8 = h_half_4_mat * h_half_4_mat := by
      change h_half ^ (4 + 4) = _; rw [pow_add, h_half_pow4_eq]
    rw [h8] at h00
    simp [h_half_4_mat, Matrix.mul_apply, Fin.sum_univ_four] at h00
    norm_num at h00

/-! ## 3. Exact `Spin(2) → SO(2)` Double Cover (`7.5° = π/24`, Order 48) & Gear-Ratio Identities -/

noncomputable def uSpin : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * (Real.pi / 24)), 0;
     0, Complex.exp (-Complex.I * (Real.pi / 24))]

theorem uSpin_pow (n : ℕ) :
    uSpin ^ n = !![Complex.exp ((n : ℂ) * (Complex.I * (Real.pi / 24))), 0;
                   0, Complex.exp ((n : ℂ) * (-Complex.I * (Real.pi / 24)))] := by
  induction n with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [uSpin, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
    · congr 1; ring
    · congr 1; ring

/-- Exact fermionic `2π` sign flip at 24 ticks: `ũ^{24} = -I_2`. -/
theorem spin2_pow24_neg_one : uSpin ^ 24 = -1 := by
  rw [uSpin_pow]
  have hpos : Complex.exp ((24 : ℂ) * (Complex.I * (Real.pi / 24))) = -1 := by
    have : (24 : ℂ) * (Complex.I * (Real.pi / 24)) = Real.pi * Complex.I := by ring
    rw [this]; exact Complex.exp_pi_mul_I
  have hneg : Complex.exp (-(24 * (Complex.I * (Real.pi / 24)))) = -1 := by
    rw [Complex.exp_neg, hpos]; norm_num
  ext i j; fin_cases i <;> fin_cases j <;> simp [hpos, hneg]

/-- Exact 48-tick `7.5°` spinor closure: `ũ^{48} = +I_2`. -/
theorem spin2_pow48_one : uSpin ^ 48 = 1 := by
  have h48 : (48 : ℕ) = 24 + 24 := rfl
  rw [h48, pow_add, spin2_pow24_neg_one]; simp

/-- Exact adjoint double-cover action `ũ · σ_1 · ũ† = cos(π/12) σ_1 - sin(π/12) σ_2`
    (`2 × 7.5° = 15° = π/12` vector rotation). -/
theorem spin2_adjoint_double_cover :
    let σ1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let σ2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let uDag : Matrix (Fin 2) (Fin 2) ℂ :=
      !![Complex.exp (-Complex.I * (Real.pi / 24)), 0;
         0, Complex.exp (Complex.I * (Real.pi / 24))]
    uSpin * σ1 * uDag = (Complex.cos (Real.pi / 12)) • σ1 - (Complex.sin (Real.pi / 12)) • σ2 := by
  intro σ1 σ2 uDag
  ext i j; fin_cases i <;> fin_cases j
  · simp [uSpin, σ1, σ2, uDag, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [uSpin, σ1, σ2, uDag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← Complex.exp_add]
    have harg : Complex.I * (Real.pi / 24) + Complex.I * (Real.pi / 24) = (Real.pi / 12) * Complex.I := by ring
    rw [harg, Complex.exp_mul_I]
  · simp [uSpin, σ1, σ2, uDag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [← Complex.exp_add]
    have harg : -(Complex.I * (Real.pi / 24)) + -(Complex.I * (Real.pi / 24)) = (-(Real.pi / 12 : ℂ)) * Complex.I := by ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  · simp [uSpin, σ1, σ2, uDag, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact dimensionless gear-ratio closure identities: `κ = 240/32 = (120/48)·3 = 15/2`, `48·(15/2) = 360`. -/
theorem gear_ratio_identities :
    (240 : ℚ) / 32 = 15 / 2 ∧
    (120 : ℚ) / 48 * 3 = 15 / 2 ∧
    (48 : ℚ) * (15 / 2) = 360 ∧
    240 % (32 * 15 / 2) = 0 := by
  norm_num

end E8IVM.Module03
