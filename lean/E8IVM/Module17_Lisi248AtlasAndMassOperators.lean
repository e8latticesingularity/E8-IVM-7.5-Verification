/-
Module 17: Lisi 226 + 22 = 248 E_8 Atlas, Exact 240-Root Charge-Trace Sum Rules (Zero U(1)_Y-U(1)_X
Kinetic Mixing), Bare Weinberg Step-Down (3/8 × 16/27 = 2/9), Modular S-Duality Scale Hierarchy,
Coleman-Weinberg Stationary Shift, 3×3 Spin(8) Triality Circulant Lepton Operator (Universal Koide
Q = 2/3), Universal 3×3 Unitary CKM/PMNS Matrix & Closed-Form Jarlskog Invariant, and Type-I Seesaw
Right-Handed D_R Hierarchy Cancellation.

Corresponds to Part IV (§4.1–4.3) & Appendix E of `E8_Lattice_Singularity_v20`.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Module01_E8RootSystem
import E8IVM.Module02_H4CutAndProject

open scoped Matrix

set_option maxRecDepth 8192

namespace E8IVM.Module17

/-! ## 1. Lisi `226 + 22 = 248` Atlas, Bare Weinberg Step-Down & Exact 240-Root Charge Traces -/

theorem lisi_248_accounting_and_weinberg_stepdown :
    -- 226 known (220 roots + 6 Cartan) + 22 unknown (20 roots + 2 Cartan) = 248; + 32 = 280
    (6 + 4 + 8 + 16 + 3 * 64 = 226) ∧
    (2 + 1 + 1 + 18 = 22) ∧
    (226 + 22 = 248) ∧
    (248 + 32 = 280) ∧
    -- Unbroken E_8 Weinberg angle 3/8 and Belt-4 bare step-down 16/27 = 2^4 / 3^3 -> 2/9
    (((1 / 2 : ℚ) / (1 / 2 + 5 / 6)) = 3 / 8) ∧
    ((3 / 8 : ℚ) * (16 / 27) = 2 / 9) ∧
    ((2 / 9 : ℚ) = 16 / 72) := by
  norm_num

/-- Exact 20 hidden root states (`B_1^±` (2) + `x_1 Φ` (6) + `x_2 Φ` (6) + `x_3 Φ` (6)) in
    doubled Lisi coordinates `v = 2 (ω_T, ω_S, U_3, V_3, w, x, y, z) ∈ Module01.e8RootsDoubled`. -/
def isHiddenRoot20 (v : List Int) : Bool :=
  let v0 := v.getD 0 0; let v1 := v.getD 1 0; let v2 := v.getD 2 0; let v3 := v.getD 3 0
  let v4 := v.getD 4 0; let v5 := v.getD 5 0; let v6 := v.getD 6 0; let v7 := v.getD 7 0
  let isB1 := (v0 == 0) && (v1 == 0) && (v4 == 0) && (v5 == 0) && (v6 == 0) && (v7 == 0) &&
              ((v2 == 2 && v3 == -2) || (v2 == -2 && v3 == 2))
  let isX12 := (v0 == 0) && (v1 == 0) && (v2 == 0) && (v3 == 0) && (v4 == 2 || v4 == -2)
  let isX3  := (v0 == 0) && (v1 == 0) && (v2 == 0) && (v3 == 0) && (v4 == 0) &&
               (v5 + v6 + v7 == 4 || v5 + v6 + v7 == -4)
  isB1 || isX12 || isX3

/-- Integer-scaled Lisi physical charges on doubled roots `v = 2c`:
    - `6 Q = 3 v_2 + (v_5 + v_6 + v_7)` (`Q = U_3 + (x+y+z)/3`)
    - `6 Y = 3 (v_2 - v_3) + 2 (v_5 + v_6 + v_7)` (`Y = (U_3 - V_3) + (2/3)(x+y+z)`)
    - `2 Q_X = (v_2 - v_3) - (v_5 + v_6 + v_7)` (`Q_X = (U_3 - V_3) - (x+y+z)`). -/
def charge6Q (v : List Int) : Int :=
  3 * v.getD 2 0 + (v.getD 5 0 + v.getD 6 0 + v.getD 7 0)

def charge6Y (v : List Int) : Int :=
  3 * (v.getD 2 0 - v.getD 3 0) + 2 * (v.getD 5 0 + v.getD 6 0 + v.getD 7 0)

def charge2QX (v : List Int) : Int :=
  (v.getD 2 0 - v.getD 3 0) - (v.getD 5 0 + v.getD 6 0 + v.getD 7 0)

/-- **Exact 240-Root Lisi Charge-Trace Sum Rules (Part IV §4.1 Table):**
    Verified directly over `Module01.e8RootsDoubled = 220 known + 20 hidden`:
    - `Tr_20(Q) = Tr_20(Q_X) = Tr_20(Q³) = Tr_20(Q_X³) = 0` (anomaly-free hidden sector),
    - `Tr(Y Q_X) = (+16) + (-16) = 0` (zero tree-level `U(1)_Y–U(1)_X` kinetic mixing!),
    - `Tr(Q Q_X) = (+8) + (-8) = 0` (exact photon–`X` orthogonality!),
    - `Tr(Q²) = 74 + 6 = 80`, `Tr(Y²) = 176 + 24 = 200`, `Tr(Q_X²) = 256 + 44 = 300`. -/
theorem lisi_240_root_charge_trace_sum_rules :
    let all240 := Module01.e8RootsDoubled
    let hid20  := all240.filter isHiddenRoot20
    let kn220  := all240.filter (fun v => !(isHiddenRoot20 v))
    hid20.length = 20 ∧ kn220.length = 220 ∧
    (hid20.foldl (fun a v => a + charge6Q v) 0 = 0) ∧
    (hid20.foldl (fun a v => a + charge2QX v) 0 = 0) ∧
    (hid20.foldl (fun a v => a + (charge6Q v) ^ 3) 0 = 0) ∧
    (hid20.foldl (fun a v => a + (charge2QX v) ^ 3) 0 = 0) ∧
    -- 12 * Tr(Y Q_X): +12*16 = +192 (known), -192 (hidden), 0 (total)
    (kn220.foldl (fun a v => a + charge6Y v * charge2QX v) 0 = 12 * 16) ∧
    (hid20.foldl (fun a v => a + charge6Y v * charge2QX v) 0 = -12 * 16) ∧
    (all240.foldl (fun a v => a + charge6Y v * charge2QX v) 0 = 0) ∧
    -- 12 * Tr(Q Q_X): +12*8 = +96 (known), -96 (hidden), 0 (total)
    (kn220.foldl (fun a v => a + charge6Q v * charge2QX v) 0 = 12 * 8) ∧
    (hid20.foldl (fun a v => a + charge6Q v * charge2QX v) 0 = -12 * 8) ∧
    (all240.foldl (fun a v => a + charge6Q v * charge2QX v) 0 = 0) ∧
    -- 36 * Tr(Q²): 36*74 (known) + 36*6 (hidden) = 36*80
    (kn220.foldl (fun a v => a + (charge6Q v) ^ 2) 0 = 36 * 74) ∧
    (hid20.foldl (fun a v => a + (charge6Q v) ^ 2) 0 = 36 * 6) ∧
    (all240.foldl (fun a v => a + (charge6Q v) ^ 2) 0 = 36 * 80) ∧
    -- 36 * Tr(Y²): 36*176 (known) + 36*24 (hidden) = 36*200
    (kn220.foldl (fun a v => a + (charge6Y v) ^ 2) 0 = 36 * 176) ∧
    (hid20.foldl (fun a v => a + (charge6Y v) ^ 2) 0 = 36 * 24) ∧
    (all240.foldl (fun a v => a + (charge6Y v) ^ 2) 0 = 36 * 200) ∧
    -- 4 * Tr(Q_X²): 4*256 (known) + 4*44 (hidden) = 4*300
    (kn220.foldl (fun a v => a + (charge2QX v) ^ 2) 0 = 4 * 256) ∧
    (hid20.foldl (fun a v => a + (charge2QX v) ^ 2) 0 = 4 * 44) ∧
    (all240.foldl (fun a v => a + (charge2QX v) ^ 2) 0 = 4 * 300) := by
  decide

/-! ## 2. Modular S-Duality Scale Hierarchy & Coleman-Weinberg Stationary Shift -/

/-- Exact modular S-duality geometric-mean identity `f_a² = M_P · M_mod` for `f_a = M_P q̃^{1/4}`
    and `M_mod = M_P q̃^{1/2}` (`q̃ > 0`). -/
theorem modular_s_duality_scale_hierarchy {MP qtilde : ℝ} (hq : 0 < qtilde) :
    let fa := MP * qtilde ^ ((1 : ℝ) / 4)
    let Mmod := MP * qtilde ^ ((1 : ℝ) / 2)
    fa ^ 2 = MP * Mmod := by
  dsimp only
  have h1 : (qtilde ^ ((1 : ℝ) / 4)) ^ 2 = qtilde ^ ((1 : ℝ) / 2) := by
    rw [sq, ← Real.rpow_add hq]
    norm_num
  calc (MP * qtilde ^ ((1 : ℝ) / 4)) ^ 2
      = MP ^ 2 * (qtilde ^ ((1 : ℝ) / 4)) ^ 2 := mul_pow _ _ 2
    _ = MP ^ 2 * qtilde ^ ((1 : ℝ) / 2) := by rw [h1]
    _ = MP * (MP * qtilde ^ ((1 : ℝ) / 2)) := by ring

/-- **Coleman-Weinberg 1-Loop Effective Potential Stationary Point:**
    For `V_CW(x) = x⁴ (ln(x²/v²) - ½)` (`v > 0`), `V_CW'(x) = 4 x³ ln(x²/v²)`, which vanishes
    strictly at the electroweak VEV `x = v`. -/
theorem coleman_weinberg_stationary {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x : ℝ => x ^ 4 * (Real.log (x ^ 2 / v ^ 2) - 1 / 2)) 0 v := by
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hv)
  have h1 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * v ^ 3) v := by
    simpa using hasDerivAt_pow 4 v
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / v ^ 2) ((2 * v) / v ^ 2) v := by
    simpa using (hasDerivAt_pow 2 v).div_const (v ^ 2)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 / v ^ 2)) (((2 * v) / v ^ 2) / (v ^ 2 / v ^ 2)) v :=
    hsq.log (div_ne_zero hv2 hv2)
  have h2 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 / v ^ 2) - 1 / 2)
      (((2 * v) / v ^ 2) / (v ^ 2 / v ^ 2)) v := hlog.sub_const (1 / 2)
  have hmul := h1.mul h2
  convert hmul using 1
  rw [div_self hv2, Real.log_one]
  field_simp [ne_of_gt hv]
  ring

/-! ## 3. `3 × 3` Complex Hermitian `Spin(8)` Triality Circulant Lepton Operator (Koide `Q = 2/3`) -/

/-- Explicit `3 × 3` complex Hermitian `Spin(8)` triality circulant square-root lepton operator
    `𝒮_ℓ(φ)`: diagonal entries `1`, super-cyclic off-diagonals `(1/√2) e^{iφ}`, sub-cyclic
    `(1/√2) e^{-iφ}`. (Epistemic note: locking `φ = 2/9 rad` from the `E_8` VOA ground state
    remains one of the treatise's three explicitly flagged open foundational problems.) -/
noncomputable def S_lepton (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ
  | 0, 0 => 1
  | 1, 1 => 1
  | 2, 2 => 1
  | 0, 1 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  | 1, 2 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  | 2, 0 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
  | 1, 0 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))
  | 2, 1 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))
  | 0, 2 => ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))

theorem S_lepton_isHermitian (φ : ℝ) : (S_lepton φ).IsHermitian := by
  have hstar_pos : star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have hstar_neg : star (Complex.exp (-(Complex.I * (φ : ℂ)))) = Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  ext i j
  rw [Matrix.conjTranspose_apply]
  fin_cases i <;> fin_cases j <;>
  simp [S_lepton, hstar_pos, hstar_neg]

theorem S_lepton_traces_and_universal_koide (φ : ℝ) {s0 : ℂ} (hs0 : s0 ≠ 0) :
    (S_lepton φ).trace = 3 ∧
    (S_lepton φ * S_lepton φ).trace = 6 ∧
    ((s0 ^ 2 • (S_lepton φ * S_lepton φ)).trace) / ((s0 • S_lepton φ).trace) ^ 2 = (2 / 3 : ℂ) := by
  have htr1 : (S_lepton φ).trace = 3 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, S_lepton]; norm_num
  have hexp_mul : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hinv2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    have hR : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = (1 / 2 : ℝ) := by
      rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num)]
    rw [← Complex.ofReal_mul, hR]; norm_num
  have hprod :
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
      (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ)))) = (1 / 2 : ℂ) := by
    calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
         (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ : ℂ))))
        = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-(Complex.I * (φ : ℂ)))) := by ring
      _ = (1 / 2 : ℂ) * 1 := by rw [hinv2, hexp_mul]
      _ = 1 / 2 := mul_one _
  have htr2 : (S_lepton φ * S_lepton φ).trace = 6 := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply, S_lepton]
    linear_combination 6 * hprod
  refine ⟨htr1, htr2, ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_smul, htr1, htr2, smul_eq_mul, smul_eq_mul]
  field_simp [hs0]
  ring

/-! ## 4. Universal `3 × 3` Unitary CKM/PMNS Matrix, Closed-Form Jarlskog Invariant & Seesaw `D_R` -/

noncomputable def rot23 (θ23 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ
  | 0, 0 => 1
  | 1, 1 => (Real.cos θ23 : ℂ)
  | 1, 2 => (Real.sin θ23 : ℂ)
  | 2, 1 => -(Real.sin θ23 : ℂ)
  | 2, 2 => (Real.cos θ23 : ℂ)
  | _, _ => 0

noncomputable def rot13 (θ13 δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ
  | 0, 0 => (Real.cos θ13 : ℂ)
  | 0, 2 => (Real.sin θ13 : ℂ) * Complex.exp (-(Complex.I * (δ : ℂ)))
  | 1, 1 => 1
  | 2, 0 => -(Real.sin θ13 : ℂ) * Complex.exp (Complex.I * (δ : ℂ))
  | 2, 2 => (Real.cos θ13 : ℂ)
  | _, _ => 0

noncomputable def rot12 (θ12 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ
  | 0, 0 => (Real.cos θ12 : ℂ)
  | 0, 1 => (Real.sin θ12 : ℂ)
  | 1, 0 => -(Real.sin θ12 : ℂ)
  | 1, 1 => (Real.cos θ12 : ℂ)
  | 2, 2 => 1
  | _, _ => 0

/-- Standard PDG `3 × 3` CKM/PMNS unitary mixing matrix `U = R₂₃(θ₂₃) U₁₃(θ₁₃, δ) R₁₂(θ₁₂)`. -/
noncomputable def ckmMatrix (θ12 θ23 θ13 δ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  rot23 θ23 * rot13 θ13 δ * rot12 θ12

private theorem rot23_unitary (θ : ℝ) : (rot23 θ)ᴴ * rot23 θ = 1 := by
  have hsc : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
  simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, rot23, ↓reduceIte, Fin.reduceEq,
    star_zero, star_one, star_neg, Complex.star_def, Complex.conj_ofReal,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;>
  first | (ring; done) | linear_combination hsc

private theorem rot12_unitary (θ : ℝ) : (rot12 θ)ᴴ * rot12 θ = 1 := by
  have hsc : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
  simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, rot12, ↓reduceIte, Fin.reduceEq,
    star_zero, star_one, star_neg, Complex.star_def, Complex.conj_ofReal,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;>
  first | (ring; done) | linear_combination hsc

private theorem rot13_unitary (θ δ : ℝ) : (rot13 θ δ)ᴴ * rot13 θ δ = 1 := by
  have hsc : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hstar_p : star (Complex.exp (Complex.I * (δ : ℂ))) = Complex.exp (-(Complex.I * (δ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have hstar_m : star (Complex.exp (-(Complex.I * (δ : ℂ)))) = Complex.exp (Complex.I * (δ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have hexp : Complex.exp (Complex.I * (δ : ℂ)) * Complex.exp (-(Complex.I * (δ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.conjTranspose_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
  simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, rot13, ↓reduceIte, Fin.reduceEq,
    star_zero, star_one, star_mul', star_neg,
    hstar_p, hstar_m, Complex.star_def, Complex.conj_ofReal,
    mul_zero, zero_mul, add_zero, zero_add, one_mul, mul_one] <;>
  first | (ring; done) | linear_combination hsc + (Real.sin θ : ℂ) ^ 2 * hexp

/-- **Universal `3 × 3` CKM / PMNS Unitarity Theorem** for ALL real mixing angles `θ₁₂, θ₂₃, θ₁₃, δ`. -/
theorem ckmMatrix_unitary (θ12 θ23 θ13 δ : ℝ) :
    (ckmMatrix θ12 θ23 θ13 δ)ᴴ * ckmMatrix θ12 θ23 θ13 δ = 1 := by
  unfold ckmMatrix
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc (rot12 θ12)ᴴ * ((rot13 θ13 δ)ᴴ * (rot23 θ23)ᴴ) * (rot23 θ23 * rot13 θ13 δ * rot12 θ12)
      = (rot12 θ12)ᴴ * ((rot13 θ13 δ)ᴴ * (((rot23 θ23)ᴴ * rot23 θ23) * rot13 θ13 δ) * rot12 θ12) := by
          simp only [Matrix.mul_assoc]
    _ = (rot12 θ12)ᴴ * (((rot13 θ13 δ)ᴴ * rot13 θ13 δ) * rot12 θ12) := by
          rw [rot23_unitary, Matrix.one_mul]
    _ = (rot12 θ12)ᴴ * rot12 θ12 := by rw [rot13_unitary, Matrix.one_mul]
    _ = 1 := rot12_unitary θ12

/-- **Closed-Form Jarlskog CP-Violation Invariant Theorem** for ALL real angles `θ₁₂, θ₂₃, θ₁₃, δ`:
    `J = Im(U_{01} U_{12} U_{02}^* U_{11}^*) = c₁₂ s₁₂ c₂₃ s₂₃ c₁₃² s₁₃ sin δ`. -/
theorem jarlskog_closed_form (θ12 θ23 θ13 δ : ℝ) :
    ((ckmMatrix θ12 θ23 θ13 δ 0 1) * (ckmMatrix θ12 θ23 θ13 δ 1 2) *
     star (ckmMatrix θ12 θ23 θ13 δ 0 2) * star (ckmMatrix θ12 θ23 θ13 δ 1 1)).im =
      Real.cos θ12 * Real.sin θ12 * Real.cos θ23 * Real.sin θ23 *
      (Real.cos θ13) ^ 2 * Real.sin θ13 * Real.sin δ := by
  have hstar_m : star (Complex.exp (-(Complex.I * (δ : ℂ)))) = Complex.exp (Complex.I * (δ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have hstar_p : star (Complex.exp (Complex.I * (δ : ℂ))) = Complex.exp (-(Complex.I * (δ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp
  have h01 : ckmMatrix θ12 θ23 θ13 δ 0 1 = (Real.sin θ12 : ℂ) * (Real.cos θ13 : ℂ) := by
    unfold ckmMatrix
    simp only [Matrix.mul_apply, Fin.sum_univ_three, rot23, rot13, rot12]
    ring
  have h12 : ckmMatrix θ12 θ23 θ13 δ 1 2 = (Real.sin θ23 : ℂ) * (Real.cos θ13 : ℂ) := by
    unfold ckmMatrix
    simp only [Matrix.mul_apply, Fin.sum_univ_three, rot23, rot13, rot12]
    ring
  have h02 : star (ckmMatrix θ12 θ23 θ13 δ 0 2) = (Real.sin θ13 : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) := by
    have he : ckmMatrix θ12 θ23 θ13 δ 0 2 = (Real.sin θ13 : ℂ) * Complex.exp (-(Complex.I * (δ : ℂ))) := by
      unfold ckmMatrix
      simp only [Matrix.mul_apply, Fin.sum_univ_three, rot23, rot13, rot12]
      ring
    rw [he, star_mul', hstar_m, Complex.star_def, Complex.conj_ofReal]
  have h11 : star (ckmMatrix θ12 θ23 θ13 δ 1 1) =
      (Real.cos θ12 : ℂ) * (Real.cos θ23 : ℂ) -
      (Real.sin θ12 : ℂ) * (Real.sin θ23 : ℂ) * (Real.sin θ13 : ℂ) * Complex.exp (-(Complex.I * (δ : ℂ))) := by
    have he : ckmMatrix θ12 θ23 θ13 δ 1 1 =
        (Real.cos θ12 : ℂ) * (Real.cos θ23 : ℂ) -
        (Real.sin θ12 : ℂ) * (Real.sin θ23 : ℂ) * (Real.sin θ13 : ℂ) * Complex.exp (Complex.I * (δ : ℂ)) := by
      unfold ckmMatrix
      simp only [Matrix.mul_apply, Fin.sum_univ_three, rot23, rot13, rot12]
      ring
    rw [he]
    simp only [star_sub, star_mul', hstar_p, Complex.star_def, Complex.conj_ofReal]
  rw [h01, h12, h02, h11]
  have hexp : Complex.exp (Complex.I * (δ : ℂ)) * Complex.exp (-(Complex.I * (δ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hexp_im : (Complex.exp (Complex.I * (δ : ℂ))).im = Real.sin δ := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
  have hprod :
      ((Real.sin θ12 : ℂ) * (Real.cos θ13 : ℂ)) * ((Real.sin θ23 : ℂ) * (Real.cos θ13 : ℂ)) *
      ((Real.sin θ13 : ℂ) * Complex.exp (Complex.I * (δ : ℂ))) *
      ((Real.cos θ12 : ℂ) * (Real.cos θ23 : ℂ) -
        (Real.sin θ12 : ℂ) * (Real.sin θ23 : ℂ) * (Real.sin θ13 : ℂ) * Complex.exp (-(Complex.I * (δ : ℂ)))) =
      ((Real.cos θ12 * Real.sin θ12 * Real.cos θ23 * Real.sin θ23 * (Real.cos θ13) ^ 2 * Real.sin θ13 : ℝ) : ℂ) *
        Complex.exp (Complex.I * (δ : ℂ)) -
      (((Real.sin θ12) ^ 2 * (Real.sin θ23) ^ 2 * (Real.cos θ13) ^ 2 * (Real.sin θ13) ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination -((Real.sin θ12 : ℂ) ^ 2 * (Real.sin θ23 : ℂ) ^ 2 *
      (Real.cos θ13 : ℂ) ^ 2 * (Real.sin θ13 : ℂ) ^ 2) * hexp
  rw [hprod]
  simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hexp_im,
    zero_mul, add_zero, sub_zero]

/-- **Type-I Seesaw Right-Handed Hierarchy Cancellation Theorem:**
    When right-handed heavy neutrino localization scales as `D_R` (`D_Rᵀ = D_R`, invertible),
    the Type-I Seesaw light neutrino mass operator `m_ν = -v² (D_R Y_ν D_L)ᵀ (D_R M₀ D_R)⁻¹ (D_R Y_ν D_L)`
    cancels `D_R` identically, leaving `D_Lᵀ Y_νᵀ M₀⁻¹ Y_ν D_L` governed solely by left-handed overlaps. -/
theorem seesaw_DR_cancellation {R : Type*} [CommRing R] {n : ℕ}
    (Ynu M0inv DL DR DRinv : Matrix (Fin n) (Fin n) R)
    (hDR_symm : DRᵀ = DR) (hDR_l : DRinv * DR = 1) (hDR_r : DR * DRinv = 1) :
    (DR * Ynu * DL)ᵀ * (DRinv * M0inv * DRinv) * (DR * Ynu * DL) =
      DLᵀ * Ynuᵀ * M0inv * Ynu * DL := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hDR_symm]
  calc DLᵀ * (Ynuᵀ * DR) * (DRinv * M0inv * DRinv) * (DR * Ynu * DL)
      = DLᵀ * Ynuᵀ * (DR * DRinv) * M0inv * (DRinv * DR) * Ynu * DL := by
          simp only [Matrix.mul_assoc]
    _ = DLᵀ * Ynuᵀ * M0inv * Ynu * DL := by
          rw [hDR_r, hDR_l, Matrix.mul_one, Matrix.mul_one]

/-- Exact `A_5 ⊂ H_4` golden-icosahedral reactor mixing rational identity `sin² θ₁₃ = 16 / 729`
    (`= (4/27)²`) and 1-loop QED running rational ledger from `137.0360 → 127.9510`. -/
theorem pmns_reactor_and_qed_1loop_ledger :
    ((4 / 27 : ℚ) ^ 2 = 16 / 729) ∧
    ((0.0219 : ℚ) < 16 / 729 ∧ (16 / 729 : ℚ) < 0.0220) ∧
    ((137.0360 : ℚ) - (4.3163 + 3.7837 + 0.9850) = 127.9510) := by
  norm_num

end E8IVM.Module17
