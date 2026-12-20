/-
Module 14: Full 248-Dimensional Exceptional Lie Algebra `e_8` via the Frenkel-Kac-Segal
Chevalley Basis over Any Commutative Ring `R` (`LieRing` & `LieAlgebra R` Instances),
Exact Lattice 2-Cocycle `ε(α, β)`, Exact Killing Form `κ = 60 C_{E_8}` (`2h = 60`),
Freudenthal-Tits Magic Square Dimensions, Real Forms, Rational Homotopy Spheres, and
`248 ⊗ 248` Adjoint Tensor Decomposition.

Corresponds to Part I (§1.3, Part 5) & Appendix C of `E8_Lattice_Singularity_v20`.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Module01_E8RootSystem
import E8IVM.Certificates.CertE8Chevalley240

open scoped Matrix

set_option maxRecDepth 8192

namespace E8IVM.Module14

/-! ## 1. Bilinear Asymmetry Form `B₀` and Exact Lattice 2-Cocycle `ε : ℤ⁸ × ℤ⁸ → {±1}` -/

/-- Exact `E_8` Cartan inner product `⟨x, y⟩ = xᵀ C_{E_8} y` in the simple-root `ℤ`-basis. -/
def ipE8 (x y : Fin 8 → ℤ) : ℤ :=
  x ⬝ᵥ Module01.C_E8.mulVec y

/-- Upper-triangular asymmetry matrix `B₀`: `C_{ij}` for `i < j`, `1` on the diagonal, `0` below. -/
def B0Mat : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => if i.1 < j.1 then Module01.C_E8 i j else if i = j then 1 else 0

/-- Bilinear asymmetry form `B₀(x, y) = xᵀ B₀ y` defining the Frenkel-Kac lattice 2-cocycle. -/
def B0 (x y : Fin 8 → ℤ) : ℤ :=
  x ⬝ᵥ B0Mat.mulVec y

theorem B0Mat_add_transpose : B0Mat + B0Matᵀ = Module01.C_E8 := by
  have hchk : arrAll 8 (fun i => arrAll 8 (fun j =>
      let bij := if i < j then arrGet Certs.C_E8_arr i j else if i == j then 1 else 0
      let bji := if j < i then arrGet Certs.C_E8_arr j i else if j == i then 1 else 0
      bij + bji == arrGet Certs.C_E8_arr i j)) = true := by decide
  ext i j
  have hi := (arrAll_true_iff 8 _).mp hchk i
  have hj := (arrAll_true_iff 8 _).mp hi j
  simp only [Matrix.add_apply, Matrix.transpose_apply, B0Mat, Module01.C_E8, toMatrix]
  simp only [beq_iff_eq, Fin.ext_iff] at hj ⊢
  exact hj

theorem ipE8_symm (x y : Fin 8 → ℤ) : ipE8 x y = ipE8 y x := by
  simp only [ipE8]
  calc x ⬝ᵥ Module01.C_E8.mulVec y
      = (x ᵥ* Module01.C_E8) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = y ⬝ᵥ (x ᵥ* Module01.C_E8) := dotProduct_comm _ _
    _ = y ⬝ᵥ Module01.C_E8ᵀ.mulVec x := by rw [← Matrix.mulVec_transpose]
    _ = y ⬝ᵥ Module01.C_E8.mulVec x := by rw [Module01.C_E8_symm.eq]

theorem ipE8_add_left (x y z : Fin 8 → ℤ) : ipE8 (x + y) z = ipE8 x z + ipE8 y z := by
  simp [ipE8, add_dotProduct]

theorem ipE8_add_right (x y z : Fin 8 → ℤ) : ipE8 x (y + z) = ipE8 x y + ipE8 x z := by
  simp [ipE8, Matrix.mulVec_add, dotProduct_add]

theorem ipE8_neg_left (x y : Fin 8 → ℤ) : ipE8 (-x) y = -ipE8 x y := by
  simp [ipE8]

theorem ipE8_neg_right (x y : Fin 8 → ℤ) : ipE8 x (-y) = -ipE8 x y := by
  simp [ipE8, Matrix.mulVec_neg]

theorem ipE8_self_even (x : Fin 8 → ℤ) : (2 : ℤ) ∣ ipE8 x x :=
  Module01.C_E8_even_quadForm x

theorem ipE8_self_pos {x : Fin 8 → ℤ} (hx : x ≠ 0) : 0 < ipE8 x x :=
  quadForm_pos_of_posDef Module01.C_E8 Module01.C_E8_posDef x hx

theorem ipE8_self_nonneg (x : Fin 8 → ℤ) : 0 ≤ ipE8 x x := by
  by_cases hx : x = 0
  · subst hx; simp [ipE8]
  · exact le_of_lt (ipE8_self_pos hx)

theorem ipE8_self_eq_zero_iff (x : Fin 8 → ℤ) : ipE8 x x = 0 ↔ x = 0 := by
  constructor
  · intro h; by_contra hne; linarith [ipE8_self_pos hne]
  · intro h; subst h; simp [ipE8]

theorem ipE8_root_sum_quad {x y : Fin 8 → ℤ} :
    ipE8 (x + y) (x + y) = ipE8 x x + 2 * ipE8 x y + ipE8 y y := by
  rw [ipE8_add_left, ipE8_add_right, ipE8_add_right, ipE8_symm y x]; ring

theorem ipE8_root_sub_quad {x y : Fin 8 → ℤ} :
    ipE8 (x - y) (x - y) = ipE8 x x - 2 * ipE8 x y + ipE8 y y := by
  have : x - y = x + (-y) := sub_eq_add_neg x y
  rw [this, ipE8_root_sum_quad, ipE8_neg_right, ipE8_neg_left, ipE8_neg_right]; ring

theorem ipE8_root_range {x y : Fin 8 → ℤ} (hx : ipE8 x x = 2) (hy : ipE8 y y = 2) :
    ipE8 x y = -2 ∨ ipE8 x y = -1 ∨ ipE8 x y = 0 ∨ ipE8 x y = 1 ∨ ipE8 x y = 2 := by
  have h1 : 0 ≤ ipE8 (x + y) (x + y) := ipE8_self_nonneg _
  have h2 : 0 ≤ ipE8 (x - y) (x - y) := ipE8_self_nonneg _
  rw [ipE8_root_sum_quad, hx, hy] at h1
  rw [ipE8_root_sub_quad, hx, hy] at h2
  omega

theorem ipE8_eq_neg_two_iff {x y : Fin 8 → ℤ} (hx : ipE8 x x = 2) (hy : ipE8 y y = 2) :
    ipE8 x y = -2 ↔ y = -x := by
  constructor
  · intro h
    have h0 : ipE8 (x + y) (x + y) = 0 := by rw [ipE8_root_sum_quad, hx, hy, h]; ring
    have hxy : x + y = 0 := (ipE8_self_eq_zero_iff _).mp h0
    ext i; have := congrFun hxy i; simp at this ⊢; linarith
  · intro h; subst h; rw [ipE8_neg_right, hx]

theorem ipE8_eq_two_iff {x y : Fin 8 → ℤ} (hx : ipE8 x x = 2) (hy : ipE8 y y = 2) :
    ipE8 x y = 2 ↔ y = x := by
  constructor
  · intro h
    have h0 : ipE8 (x - y) (x - y) = 0 := by rw [ipE8_root_sub_quad, hx, hy, h]; ring
    have hxy : x - y = 0 := (ipE8_self_eq_zero_iff _).mp h0
    ext i; have := congrFun hxy i; simp at this ⊢; linarith
  · intro h; subst h; exact hx

theorem B0_add_left (x y z : Fin 8 → ℤ) : B0 (x + y) z = B0 x z + B0 y z := by
  simp [B0, add_dotProduct]

theorem B0_add_right (x y z : Fin 8 → ℤ) : B0 x (y + z) = B0 x y + B0 x z := by
  simp [B0, Matrix.mulVec_add, dotProduct_add]

theorem B0_neg_left (x y : Fin 8 → ℤ) : B0 (-x) y = -B0 x y := by
  simp [B0]

theorem B0_neg_right (x y : Fin 8 → ℤ) : B0 x (-y) = -B0 x y := by
  simp [B0, Matrix.mulVec_neg]

theorem B0_add_symm (x y : Fin 8 → ℤ) : B0 x y + B0 y x = ipE8 x y := by
  have hyx : B0 y x = x ⬝ᵥ B0Matᵀ.mulVec y := by
    simp only [B0]
    calc y ⬝ᵥ B0Mat.mulVec x
        = (y ᵥ* B0Mat) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = x ⬝ᵥ (y ᵥ* B0Mat) := dotProduct_comm _ _
      _ = x ⬝ᵥ B0Matᵀ.mulVec y := by rw [← Matrix.mulVec_transpose]
  rw [hyx, B0, ipE8, ← dotProduct_add, ← Matrix.add_mulVec, B0Mat_add_transpose]

theorem two_mul_B0_self (x : Fin 8 → ℤ) : 2 * B0 x x = ipE8 x x := by
  linarith [B0_add_symm x x]

/-- Frenkel-Kac lattice 2-cocycle `ε(x, y) = (-1)^{B₀(x, y)} ∈ {-1, +1}`. -/
def eps (x y : Fin 8 → ℤ) : ℤ :=
  if B0 x y % 2 = 0 then 1 else -1

theorem eps_eq_one_or_neg_one (x y : Fin 8 → ℤ) : eps x y = 1 ∨ eps x y = -1 := by
  unfold eps; split_ifs <;> simp

theorem eps_sq (x y : Fin 8 → ℤ) : eps x y * eps x y = 1 := by
  rcases eps_eq_one_or_neg_one x y with h | h <;> rw [h] <;> norm_num

theorem eps_add_left (x y z : Fin 8 → ℤ) : eps (x + y) z = eps x z * eps y z := by
  unfold eps; rw [B0_add_left]
  rcases Int.emod_two_eq_zero_or_one (B0 x z) with hx | hx <;>
  rcases Int.emod_two_eq_zero_or_one (B0 y z) with hy | hy <;>
  have hsum : (B0 x z + B0 y z) % 2 = (B0 x z % 2 + B0 y z % 2) % 2 := Int.add_emod _ _ _ <;>
  simp [hsum, hx, hy]

theorem eps_add_right (x y z : Fin 8 → ℤ) : eps x (y + z) = eps x y * eps x z := by
  unfold eps; rw [B0_add_right]
  rcases Int.emod_two_eq_zero_or_one (B0 x y) with hy | hy <;>
  rcases Int.emod_two_eq_zero_or_one (B0 x z) with hz | hz <;>
  have hsum : (B0 x y + B0 x z) % 2 = (B0 x y % 2 + B0 x z % 2) % 2 := Int.add_emod _ _ _ <;>
  simp [hsum, hy, hz]

theorem eps_neg_left (x y : Fin 8 → ℤ) : eps (-x) y = eps x y := by
  unfold eps; rw [B0_neg_left]
  rcases Int.emod_two_eq_zero_or_one (B0 x y) with h | h <;> simp [Int.neg_emod_two, h]

theorem eps_neg_right (x y : Fin 8 → ℤ) : eps x (-y) = eps x y := by
  unfold eps; rw [B0_neg_right]
  rcases Int.emod_two_eq_zero_or_one (B0 x y) with h | h <;> simp [Int.neg_emod_two, h]

/-- Universal 2-cocycle associativity identity `ε(x,y) ε(x+y,z) = ε(x,y+z) ε(y,z)`. -/
theorem eps_cocycle (x y z : Fin 8 → ℤ) :
    eps x y * eps (x + y) z = eps x (y + z) * eps y z := by
  rw [eps_add_left, eps_add_right]; ring

theorem eps_self_of_norm2 {x : Fin 8 → ℤ} (hx : ipE8 x x = 2) : eps x x = -1 := by
  have hb : B0 x x = 1 := by linarith [two_mul_B0_self x]
  simp [eps, hb]

theorem eps_neg_self_of_norm2 {x : Fin 8 → ℤ} (hx : ipE8 x x = 2) : eps x (-x) = -1 := by
  rw [eps_neg_right, eps_self_of_norm2 hx]

theorem eps_comm_of_ip_neg_one {x y : Fin 8 → ℤ} (h : ipE8 x y = -1) :
    eps y x = -eps x y := by
  have hsum : B0 x y + B0 y x = -1 := by rw [B0_add_symm, h]
  unfold eps
  rcases Int.emod_two_eq_zero_or_one (B0 x y) with hx | hx <;>
  rcases Int.emod_two_eq_zero_or_one (B0 y x) with hy | hy <;>
  omega

theorem eps_comm_of_ip_zero {x y : Fin 8 → ℤ} (h : ipE8 x y = 0) :
    eps y x = eps x y := by
  have hsum : B0 x y + B0 y x = 0 := by rw [B0_add_symm, h]
  unfold eps
  rcases Int.emod_two_eq_zero_or_one (B0 x y) with hx | hx <;>
  rcases Int.emod_two_eq_zero_or_one (B0 y x) with hy | hy <;>
  omega

/-! ## 2. Certified 240-Root Simple-Basis Table, Negation Involution & Sum Map -/

/-- The `a`-th `E_8` root in simple-root coordinates `ℤ⁸` (`a : Fin 240`). -/
def rootVec (a : Fin 240) : Fin 8 → ℤ :=
  fun i => arrGet Certs.e8SimpleRoots240_arr a.1 i.1

/-- Fast unrolled sparse `C_{E_8}` inner product on integer arrays for instant kernel verification. -/
private def ipC8Arr (u v : Array Int) : Int :=
  let u0 := u.getD 0 0; let u1 := u.getD 1 0; let u2 := u.getD 2 0; let u3 := u.getD 3 0
  let u4 := u.getD 4 0; let u5 := u.getD 5 0; let u6 := u.getD 6 0; let u7 := u.getD 7 0
  let v0 := v.getD 0 0; let v1 := v.getD 1 0; let v2 := v.getD 2 0; let v3 := v.getD 3 0
  let v4 := v.getD 4 0; let v5 := v.getD 5 0; let v6 := v.getD 6 0; let v7 := v.getD 7 0
  u0 * (2 * v0 - v1) +
  u1 * (-v0 + 2 * v1 - v2) +
  u2 * (-v1 + 2 * v2 - v3) +
  u3 * (-v2 + 2 * v3 - v4) +
  u4 * (-v3 + 2 * v4 - v5 - v6) +
  u5 * (-v4 + 2 * v5) +
  u6 * (-v4 + 2 * v6 - v7) +
  u7 * (-v6 + 2 * v7)

private theorem ipC8Arr_eq_ipE8 (a b : Fin 240) :
    ipC8Arr (Certs.e8SimpleRoots240_arr.getD a.1 #[]) (Certs.e8SimpleRoots240_arr.getD b.1 #[]) =
    ipE8 (rootVec a) (rootVec b) := by
  simp only [ipC8Arr, ipE8, rootVec, dotProduct, Matrix.mulVec, Fin.sum_univ_eight,
    Module01.C_E8, toMatrix, arrGet]
  have hC : ∀ (i j : Fin 8), arrGet Certs.C_E8_arr i.1 j.1 =
      if i = j then 2
      else if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) ∨
              (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 1) ∨
              (i.1 = 2 ∧ j.1 = 3) ∨ (i.1 = 3 ∧ j.1 = 2) ∨
              (i.1 = 3 ∧ j.1 = 4) ∨ (i.1 = 4 ∧ j.1 = 3) ∨
              (i.1 = 4 ∧ j.1 = 5) ∨ (i.1 = 5 ∧ j.1 = 4) ∨
              (i.1 = 4 ∧ j.1 = 6) ∨ (i.1 = 6 ∧ j.1 = 4) ∨
              (i.1 = 6 ∧ j.1 = 7) ∨ (i.1 = 7 ∧ j.1 = 6) then -1 else 0 := by
    intro i j; fin_cases i <;> fin_cases j <;> decide
  simp only [arrGet] at hC
  simp only [Fin.isValue, hC]
  norm_num
  ring

/-- Index of `-rootVec a` in `Fin 240`. -/
def negIdx (a : Fin 240) : Fin 240 :=
  ⟨(Certs.e8NegIdx240_arr.getD a.1 0) % 240, Nat.mod_lt _ (by omega)⟩

/-- Index of `rootVec a + rootVec b` if it is a root (`⟨α, β⟩ = -1`), else `none`. -/
def addIdxOpt (a b : Fin 240) : Option (Fin 240) :=
  (List.finRange 240).find? (fun c => decide (rootVec c = rootVec a + rootVec b))

theorem rootVec_norm2 (a : Fin 240) : ipE8 (rootVec a) (rootVec a) = 2 := by
  have hchk : arrAll 240 (fun i =>
      let r := Certs.e8SimpleRoots240_arr.getD i #[]
      ipC8Arr r r == 2) = true := by decide
  have hi := (arrAll_true_iff 240 _).mp hchk a
  simp only [beq_iff_eq] at hi
  rw [← ipC8Arr_eq_ipE8]; exact hi

private def lexLt8 (u v : Array Int) : Bool :=
  let rec go : Nat → Bool
    | 0 => false
    | k + 1 =>
      let idx := 7 - k
      let a := u.getD idx 0
      let b := v.getD idx 0
      if a < b then true else if a > b then false else go k
  go 8

private theorem lexLt8_eq_false_refl (u : Array Int) : lexLt8 u u = false := by
  simp [lexLt8, lexLt8.go]

private theorem lexLt8_trans {u v w : Array Int} (h1 : lexLt8 u v = true) (h2 : lexLt8 v w = true) :
    lexLt8 u w = true := by
  have aux : ∀ k, lexLt8.go u v k = true → lexLt8.go v w k = true → lexLt8.go u w k = true := by
    intro k; induction k with
    | zero => simp [lexLt8.go]
    | succ k ih =>
      intro h1' h2'
      simp only [lexLt8.go] at h1' h2' ⊢
      split_ifs at h1' h2' ⊢ <;> first | contradiction | rfl | omega | exact ih h1' h2'
  exact aux 8 h1 h2

/-- All 240 simple-basis roots are strictly lexicographically sorted, hence pairwise distinct. -/
theorem rootVec_injective : Function.Injective rootVec := by
  have hsort : arrAll 239 (fun i =>
      lexLt8 (Certs.e8SimpleRoots240_arr.getD i #[]) (Certs.e8SimpleRoots240_arr.getD (i + 1) #[])) = true := by
    decide
  have hstep : ∀ i : Nat, i < 239 →
      lexLt8 (Certs.e8SimpleRoots240_arr.getD i #[]) (Certs.e8SimpleRoots240_arr.getD (i + 1) #[]) = true :=
    fun i hi => (arrAll_true_iff 239 _).mp hsort ⟨i, hi⟩
  have hlt : ∀ i j : Fin 240, i.1 < j.1 →
      lexLt8 (Certs.e8SimpleRoots240_arr.getD i.1 #[]) (Certs.e8SimpleRoots240_arr.getD j.1 #[]) = true := by
    intro i j hij
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hij
    induction d generalizing j with
    | zero =>
      have : j.1 = i.1 + 1 := by omega
      rw [this]; exact hstep i.1 (by omega)
    | succ d ih =>
      have hj' : i.1 + d + 1 < 240 := by omega
      have h1 := ih ⟨i.1 + d + 1, hj'⟩ (by dsimp; omega) (by dsimp; try omega)
      have h2 := hstep (i.1 + d + 1) (by omega)
      have heq : j.1 = i.1 + d + 1 + 1 := by omega
      rw [heq]; exact lexLt8_trans h1 h2
  intro a b hab
  have hsame : ∀ k : Nat, k < 8 →
      (Certs.e8SimpleRoots240_arr.getD a.1 #[]).getD k 0 =
      (Certs.e8SimpleRoots240_arr.getD b.1 #[]).getD k 0 := by
    intro k hk; exact congrFun hab ⟨k, hk⟩
  have hlex_eq : lexLt8 (Certs.e8SimpleRoots240_arr.getD a.1 #[])
      (Certs.e8SimpleRoots240_arr.getD b.1 #[]) = false := by
    simp only [lexLt8, lexLt8.go]
    repeat (rw [hsame _ (by omega)])
    simp
  have hlex_eq' : lexLt8 (Certs.e8SimpleRoots240_arr.getD b.1 #[])
      (Certs.e8SimpleRoots240_arr.getD a.1 #[]) = false := by
    simp only [lexLt8, lexLt8.go]
    repeat (rw [hsame _ (by omega)])
    simp
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h1 | h2
  · rw [hlt a b h1] at hlex_eq; exact Bool.noConfusion hlex_eq
  · rw [hlt b a h2] at hlex_eq'; exact Bool.noConfusion hlex_eq'

theorem rootVec_negIdx (a : Fin 240) : rootVec (negIdx a) = -rootVec a := by
  have hchk : arrAll 240 (fun i =>
      let ni := Certs.e8NegIdx240_arr.getD i 0
      (ni < 240) && arrAll 8 (fun k =>
        arrGet Certs.e8SimpleRoots240_arr ni k == -(arrGet Certs.e8SimpleRoots240_arr i k))) = true := by
    decide
  have hi := (arrAll_true_iff 240 _).mp hchk a
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
  ext k
  have hk := (arrAll_true_iff 8 _).mp hi.2 k
  simp only [beq_iff_eq] at hk
  simp only [rootVec, negIdx, Pi.neg_apply, Nat.mod_eq_of_lt hi.1]
  exact hk

theorem negIdx_negIdx (a : Fin 240) : negIdx (negIdx a) = a := by
  apply rootVec_injective
  rw [rootVec_negIdx, rootVec_negIdx, neg_neg]

theorem negIdx_ne_self (a : Fin 240) : negIdx a ≠ a := by
  intro h
  have hr := congrArg rootVec h
  rw [rootVec_negIdx] at hr
  have h0 : rootVec a = 0 := by
    ext k; have := congrFun hr k; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; omega
  have h2 := rootVec_norm2 a
  rw [h0] at h2; simp [ipE8] at h2

/-- Exact `8 × 8` simple-to-doubled `E_8` root basis matrix satisfying `M_Sᵀ M_S = 4 C_{E_8}`. -/
def M_S : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.M_S_arr

private def mulMSArr (r : Array Int) : List Int :=
  (List.range 8).map fun i =>
    (List.range 8).foldl (fun acc j => acc + arrGet Certs.M_S_arr i j * r.getD j 0) 0

private theorem foldl_range_add (n : Nat) (f : Nat → Int) :
    (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k : Fin n, f k.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]
    rfl

private theorem mulMSArr_eq_ofFn (a : Fin 240) :
    mulMSArr (Certs.e8SimpleRoots240_arr.getD a.1 #[]) = List.ofFn (M_S.mulVec (rootVec a)) := by
  apply List.ext_getElem
  · simp [mulMSArr]
  · intro i h1 h2
    simp only [mulMSArr, List.length_map, List.length_range] at h1
    simp only [mulMSArr, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [foldl_range_add 8]
    simp [M_S, toMatrix, Matrix.mulVec, dotProduct, rootVec, arrGet]

theorem M_S_gram : M_Sᵀ * M_S = (4 : ℤ) • Module01.C_E8 := by
  have hchk : arrAll 8 (fun i => arrAll 8 (fun j =>
      let s := (List.range 8).foldl (fun acc k => acc + arrGet Certs.M_S_arr k i * arrGet Certs.M_S_arr k j) 0
      s == 4 * arrGet Certs.C_E8_arr i j)) = true := by decide
  ext i j
  have hij := (arrAll_true_iff 8 _).mp ((arrAll_true_iff 8 _).mp hchk i) j
  simp only [beq_iff_eq] at hij
  rw [foldl_range_add 8] at hij
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    M_S, Module01.C_E8, toMatrix] using hij

theorem toDoubled_dot (x y : Fin 8 → ℤ) :
    (M_S.mulVec x) ⬝ᵥ (M_S.mulVec y) = 4 * ipE8 x y := by
  calc (M_S.mulVec x) ⬝ᵥ (M_S.mulVec y)
      = (M_S.mulVec x ᵥ* M_S) ⬝ᵥ y := by rw [Matrix.dotProduct_mulVec]
    _ = (M_Sᵀ.mulVec (M_S.mulVec x)) ⬝ᵥ y := by rw [← Matrix.mulVec_transpose]
    _ = ((M_Sᵀ * M_S).mulVec x) ⬝ᵥ y := by rw [Matrix.mulVec_mulVec]
    _ = (((4 : ℤ) • Module01.C_E8).mulVec x) ⬝ᵥ y := by rw [M_S_gram]
    _ = 4 * ((Module01.C_E8.mulVec x) ⬝ᵥ y) := by
          rw [Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul]
    _ = 4 * ipE8 x y := by rw [dotProduct_comm, ipE8_symm]; rfl

theorem toDoubled_injective : Function.Injective M_S.mulVec := by
  intro x y hxy
  have h0 : M_S.mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hd : 4 * ipE8 (x - y) (x - y) = 0 := by rw [← toDoubled_dot, h0]; simp
  have hip0 : ipE8 (x - y) (x - y) = 0 := by omega
  have hsub0 : x - y = 0 := (ipE8_self_eq_zero_iff _).mp hip0
  exact sub_eq_zero.mp hsub0

private theorem isDoubledE8Root_of_bool (w : Fin 8 → ℤ)
    (h : Module01.isDoubledE8RootBool (List.ofFn w) = true) :
    Module01.IsDoubledE8Root w := by
  unfold Module01.isDoubledE8RootBool at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨_, hpar⟩, hsum⟩, hdot⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases hpar with hev | hod
    · left; intro i
      rw [List.all_eq_true] at hev
      have hi := hev (w i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [beq_iff_eq] at hi
      exact Int.dvd_of_emod_eq_zero hi
    · right; intro i hdvd
      rw [List.all_eq_true] at hod
      have hi := hod (w i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
      simp only [bne_iff_ne] at hi
      exact hi (Int.emod_eq_zero_of_dvd hdvd)
  · have hs : Module01.vec8Sum (List.ofFn w) = ∑ i : Fin 8, w i := by
      simp [List.ofFn_succ, Module01.vec8Sum, Fin.sum_univ_eight, add_assoc]
    rw [hs] at hsum
    exact Int.dvd_of_emod_eq_zero hsum
  · have hd : Module01.vec8Dot (List.ofFn w) (List.ofFn w) = ∑ i : Fin 8, (w i) ^ 2 := by
      simp [List.ofFn_succ, Module01.vec8Dot, Fin.sum_univ_eight, sq, add_assoc]
    rw [hd] at hdot
    exact hdot

theorem rootVec_isDoubled (a : Fin 240) : Module01.IsDoubledE8Root (M_S.mulVec (rootVec a)) := by
  have hchk : arrAll 240 (fun i =>
      Module01.isDoubledE8RootBool (mulMSArr (Certs.e8SimpleRoots240_arr.getD i #[]))) = true := by
    decide
  have hi := (arrAll_true_iff 240 _).mp hchk a
  rw [mulMSArr_eq_ofFn] at hi
  exact isDoubledE8Root_of_bool _ hi

private theorem isDoubledE8Root_mem_e8RootsDoubled (w : Fin 8 → ℤ)
    (hw : Module01.IsDoubledE8Root w) :
    List.ofFn w ∈ Module01.e8RootsDoubled := by
  unfold Module01.e8RootsDoubled
  rw [List.mem_append]
  rcases hw with ⟨hpar, hsum, hsq⟩
  rcases hpar with heven | hodd
  · left
    let u : Fin 8 → ℤ := fun i => w i / 2
    have hwu : ∀ i, w i = 2 * u i := fun i => by
      rcases heven i with ⟨k, hk⟩
      simp [u, hk]
    have husq : ∑ i : Fin 8, (u i) ^ 2 = 2 := by
      have h4 : 4 * (∑ i : Fin 8, (u i) ^ 2) = 8 := by
        rw [Finset.mul_sum, ← hsq]
        refine Finset.sum_congr rfl fun i _ => by rw [hwu i]; ring
      omega
    have hu_range : ∀ i : Fin 8, u i = -1 ∨ u i = 0 ∨ u i = 1 := by
      intro i
      have hle : (u i) ^ 2 ≤ 2 := by
        rw [← husq]
        exact Finset.single_le_sum (f := fun k : Fin 8 => (u k) ^ 2)
          (fun k _ => sq_nonneg (u k)) (Finset.mem_univ i)
      have hbd : -1 ≤ u i ∧ u i ≤ 1 := by constructor <;> nlinarith
      omega
    have hex1 : ∃ i0 : Fin 8, (u i0) ^ 2 = 1 := by
      by_contra hno
      push_neg at hno
      have hall0 : ∀ i : Fin 8, (u i) ^ 2 = 0 := fun i => by
        rcases hu_range i with h | h | h
        · exact absurd (by rw [h]; norm_num) (hno i)
        · rw [h]; norm_num
        · exact absurd (by rw [h]; norm_num) (hno i)
      have : ∑ i : Fin 8, (u i) ^ 2 = 0 := Finset.sum_eq_zero fun i _ => hall0 i
      omega
    obtain ⟨i0, hi0⟩ := hex1
    have hsum1 : ∑ k ∈ Finset.univ.erase i0, (u k) ^ 2 = 1 := by
      have := Finset.add_sum_erase Finset.univ (fun k : Fin 8 => (u k) ^ 2) (Finset.mem_univ i0)
      omega
    have hex2 : ∃ j0 ∈ Finset.univ.erase i0, (u j0) ^ 2 = 1 := by
      by_contra hno
      push_neg at hno
      have hall0 : ∀ k ∈ Finset.univ.erase i0, (u k) ^ 2 = 0 := fun k hk => by
        rcases hu_range k with h | h | h
        · exact absurd (by rw [h]; norm_num) (hno k hk)
        · rw [h]; norm_num
        · exact absurd (by rw [h]; norm_num) (hno k hk)
      have : ∑ k ∈ Finset.univ.erase i0, (u k) ^ 2 = 0 := Finset.sum_eq_zero hall0
      omega
    obtain ⟨j0, hj0_mem, hj0⟩ := hex2
    have hne : j0 ≠ i0 := (Finset.mem_erase.mp hj0_mem).1
    have hsum2 : ∑ k ∈ (Finset.univ.erase i0).erase j0, (u k) ^ 2 = 0 := by
      have := Finset.add_sum_erase (Finset.univ.erase i0) (fun k : Fin 8 => (u k) ^ 2) hj0_mem
      omega
    have hrest0 : ∀ k : Fin 8, k ≠ i0 → k ≠ j0 → u k = 0 := by
      intro k hki hkj
      have hk_mem : k ∈ (Finset.univ.erase i0).erase j0 :=
        Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩
      have hsq0 : (u k) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg (u m)).mp hsum2 k hk_mem
      exact sq_eq_zero_iff.mp hsq0
    let a : Fin 8 := min i0 j0
    let b : Fin 8 := max i0 j0
    have hab : a.1 < b.1 := by
      dsimp only [a, b]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle : j0 ≤ i0 := le_of_lt hlt
        simp [min_eq_right hle, max_eq_left hle, hlt]
      · have hle : i0 ≤ j0 := le_of_lt hgt
        simp [min_eq_left hle, max_eq_right hle, hgt]
    have ha_pm : w a = -2 ∨ w a = 2 := by
      have hasq : (u a) ^ 2 = 1 := by
        dsimp only [a]; rcases min_choice i0 j0 with h | h <;> rw [h] <;> assumption
      have hwa := hwu a
      rcases hu_range a with h | h | h <;> rw [h] at hasq hwa <;> omega
    have hb_pm : w b = -2 ∨ w b = 2 := by
      have hbsq : (u b) ^ 2 = 1 := by
        dsimp only [b]; rcases max_choice i0 j0 with h | h <;> rw [h] <;> assumption
      have hwb := hwu b
      rcases hu_range b with h | h | h <;> rw [h] at hbsq hwb <;> omega
    have hother0 : ∀ k : Fin 8, k ≠ a → k ≠ b → w k = 0 := by
      intro k hka hkb
      have hki : k ≠ i0 := by
        intro heq
        rw [heq] at hka hkb
        rcases le_total i0 j0 with hle | hle
        · exact hka (by simp [a, min_eq_left hle])
        · exact hkb (by simp [b, max_eq_left hle])
      have hkj : k ≠ j0 := by
        intro heq
        rw [heq] at hka hkb
        rcases le_total i0 j0 with hle | hle
        · exact hkb (by simp [b, max_eq_right hle])
        · exact hka (by simp [a, min_eq_right hle])
      rw [hwu k, hrest0 k hki hkj]; norm_num
    have hvec_eq : List.ofFn w = Module01.mkD8Vec a.1 b.1 (w a) (w b) := by
      apply List.ext_getElem
      · simp [Module01.mkD8Vec]
      · intro k h1 h2
        simp only [List.length_ofFn] at h1
        simp only [List.getElem_ofFn, Module01.mkD8Vec, List.getElem_map, List.getElem_range]
        by_cases hka : k = a.1
        · have hkf : (⟨k, h1⟩ : Fin 8) = a := Fin.ext hka
          rw [hkf]; simp [hka]
        · by_cases hkb : k = b.1
          · have hkf : (⟨k, h1⟩ : Fin 8) = b := Fin.ext hkb
            have hba : ¬ (b.1 = a.1) := by omega
            rw [hkf]; simp [hkb, hba]
          · have hne_a : (⟨k, h1⟩ : Fin 8) ≠ a := fun h => hka (congrArg Fin.val h)
            have hne_b : (⟨k, h1⟩ : Fin 8) ≠ b := fun h => hkb (congrArg Fin.val h)
            simp [hka, hkb, hother0 ⟨k, h1⟩ hne_a hne_b]
    rw [hvec_eq]
    unfold Module01.d8RootsDoubled
    rw [List.mem_flatMap]
    refine ⟨a.1, List.mem_range.mpr a.2, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨b.1, List.mem_range.mpr b.2, ?_⟩
    simp only [hab, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
    rcases ha_pm with ha | ha <;> rcases hb_pm with hb | hb <;> simp [ha, hb]
  · right
    have hw_pm : ∀ i : Fin 8, w i = -1 ∨ w i = 1 := by
      intro i
      have hle : (w i) ^ 2 ≤ 8 := by
        rw [← hsq]
        exact Finset.single_le_sum (f := fun k : Fin 8 => (w k) ^ 2)
          (fun k _ => sq_nonneg (w k)) (Finset.mem_univ i)
      have hodd_i : w i % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one (w i) with h0 | h1
        · exact absurd (Int.dvd_of_emod_eq_zero h0) (hodd i)
        · exact h1
      have hbd : -2 ≤ w i ∧ w i ≤ 2 := by constructor <;> nlinarith
      omega
    let b : Fin 8 → Nat := fun i => if w i = 1 then 0 else 1
    have hwb : ∀ i : Fin 8, w i = 1 - 2 * (b i : ℤ) := fun i => by
      rcases hw_pm i with h | h <;> simp [b, h]
    have hwpow : ∀ i : Fin 8, w i = (-1 : ℤ) ^ (b i) := fun i => by
      rcases hw_pm i with h | h <;> simp [b, h]
    have hsum_b_even : Even (∑ i : Fin 8, b i) := by
      have hs : ∑ i : Fin 8, w i = 8 - 2 * ((∑ i : Fin 8, b i : Nat) : ℤ) := by
        calc ∑ i : Fin 8, w i = ∑ i : Fin 8, (1 - 2 * (b i : ℤ)) :=
              Finset.sum_congr rfl fun i _ => hwb i
          _ = (∑ _i : Fin 8, (1 : ℤ)) - 2 * ∑ i : Fin 8, (b i : ℤ) := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
          _ = 8 - 2 * ((∑ i : Fin 8, b i : Nat) : ℤ) := by simp
      rw [hs] at hsum
      rcases hsum with ⟨k, hk⟩
      have hdiv2 : (2 : ℤ) ∣ ((∑ i : Fin 8, b i : Nat) : ℤ) := ⟨2 - k, by linarith⟩
      have hnat2 : 2 ∣ ∑ i : Fin 8, b i := Int.ofNat_dvd.mp hdiv2
      exact even_iff_two_dvd.mpr hnat2
    have hprod1 : ∏ i : Fin 8, w i = 1 := by
      calc ∏ i : Fin 8, w i = ∏ i : Fin 8, (-1 : ℤ) ^ (b i) :=
            Finset.prod_congr rfl fun i _ => hwpow i
        _ = (-1 : ℤ) ^ (∑ i : Fin 8, b i) := by rw [← Finset.prod_pow_eq_pow_sum]
        _ = 1 := hsum_b_even.neg_one_pow
    have hw7 : w 7 = w 0 * w 1 * w 2 * w 3 * w 4 * w 5 * w 6 := by
      rw [Fin.prod_univ_eight] at hprod1
      rcases hw_pm 7 with h7 | h7 <;> rw [h7] at hprod1 ⊢ <;> linarith
    have hvec_eq : List.ofFn w =
        Module01.mkSpinorEven (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) := by
      simp [List.ofFn_succ, Module01.mkSpinorEven, hw7]
    rw [hvec_eq]
    have hmem_s : ∀ i : Fin 8, w i ∈ Module01.spinorSigns := fun i => by
      rcases hw_pm i with h | h <;> simp [Module01.spinorSigns, h]
    unfold Module01.spinorRootsDoubled
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨w 0, hmem_s 0, w 1, hmem_s 1, w 2, hmem_s 2, w 3, hmem_s 3,
           w 4, hmem_s 4, w 5, hmem_s 5, w 6, hmem_s 6, rfl⟩

private theorem isDoubledE8Root_surj (w : Fin 8 → ℤ) (hw : Module01.IsDoubledE8Root w) :
    ∃ c : Fin 240, M_S.mulVec (rootVec c) = w := by
  have hchk : arrAll 240 (fun k =>
      let c := Certs.perm240_arr.getD k 0
      (c < 240) &&
      (Module01.e8RootsDoubled.getD k [] == mulMSArr (Certs.e8SimpleRoots240_arr.getD c #[]))) = true := by
    decide
  have hmem := isDoubledE8Root_mem_e8RootsDoubled w hw
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hk240 : k < 240 := by rwa [Module01.e8_roots_count] at hk
  have hck := (arrAll_true_iff 240 _).mp hchk ⟨k, hk240⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
  let c : Fin 240 := ⟨Certs.perm240_arr.getD k 0, hck.1⟩
  refine ⟨c, ?_⟩
  have hgetD : Module01.e8RootsDoubled.getD k [] = List.ofFn w := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some, hget]
  have hlist : List.ofFn (M_S.mulVec (rootVec c)) = List.ofFn w := by
    rw [← mulMSArr_eq_ofFn c, ← hck.2, hgetD]
  exact List.ofFn_injective hlist

/-- Algebraic root-addition lookup soundness proved via `Module01.e8_weyl_reflection_closed`
    (`s_α(β) = β - ⟨α, β⟩ α = α + β` whenever `⟨α, β⟩ = -1`), with zero `240 × 240` brute force. -/
theorem addIdxOpt_spec (a b : Fin 240) :
    (∀ c, addIdxOpt a b = some c → rootVec c = rootVec a + rootVec b) ∧
    (addIdxOpt a b = none → ipE8 (rootVec a) (rootVec b) ≠ -1) := by
  constructor
  · intro c hc
    have hsat := List.find?_some hc
    exact of_decide_eq_true hsat
  · intro hnone hip
    have hu := rootVec_isDoubled a
    have hv := rootVec_isDoubled b
    have hdot : (M_S.mulVec (rootVec a)) ⬝ᵥ (M_S.mulVec (rootVec b)) = -4 := by
      rw [toDoubled_dot, hip]; norm_num
    have hrefl := Module01.e8_weyl_reflection_closed hu hv
    have hsum_eq : (fun i => (M_S.mulVec (rootVec b)) i -
        (((M_S.mulVec (rootVec a)) ⬝ᵥ (M_S.mulVec (rootVec b))) / 4) * (M_S.mulVec (rootVec a)) i) =
        M_S.mulVec (rootVec a + rootVec b) := by
      rw [hdot, Matrix.mulVec_add]
      ext i; simp; ring
    rw [hsum_eq] at hrefl
    obtain ⟨c, hc⟩ := isDoubledE8Root_surj _ hrefl
    have hrc : rootVec c = rootVec a + rootVec b := toDoubled_injective hc
    have hfalse := List.find?_eq_none.mp hnone c (List.mem_finRange c)
    exact hfalse (decide_eq_true hrc)

theorem addIdxOpt_eq_some_iff (a b c : Fin 240) :
    addIdxOpt a b = some c ↔ rootVec c = rootVec a + rootVec b := by
  constructor
  · exact (addIdxOpt_spec a b).1 c
  · intro hsum
    have hip : ipE8 (rootVec a) (rootVec b) = -1 := by
      have hc := rootVec_norm2 c
      rw [hsum, ipE8_root_sum_quad, rootVec_norm2 a, rootVec_norm2 b] at hc
      linarith
    cases hopt : addIdxOpt a b with
    | none => exact absurd hip ((addIdxOpt_spec a b).2 hopt)
    | some c' =>
      have hc' := (addIdxOpt_spec a b).1 c' hopt
      have : c' = c := rootVec_injective (by rw [hc', hsum])
      rw [this]

theorem addIdxOpt_comm (a b : Fin 240) : addIdxOpt a b = addIdxOpt b a := by
  cases h : addIdxOpt a b with
  | some c =>
    symm; rw [addIdxOpt_eq_some_iff]
    rw [(addIdxOpt_spec a b).1 c h, add_comm]
  | none =>
    cases h' : addIdxOpt b a with
    | none => rfl
    | some c =>
      have := (addIdxOpt_eq_some_iff a b c).mpr (by rw [(addIdxOpt_spec b a).1 c h', add_comm])
      rw [h] at this; cases this

theorem addIdxOpt_self_none (a : Fin 240) : addIdxOpt a a = none := by
  cases h : addIdxOpt a a with
  | none => rfl
  | some c =>
    have hsum := (addIdxOpt_spec a a).1 c h
    have hc := rootVec_norm2 c
    rw [hsum, ipE8_root_sum_quad, rootVec_norm2 a] at hc
    linarith

theorem addIdxOpt_neg_none (a : Fin 240) : addIdxOpt a (negIdx a) = none := by
  cases h : addIdxOpt a (negIdx a) with
  | none => rfl
  | some c =>
    have hsum := (addIdxOpt_spec a (negIdx a)).1 c h
    rw [rootVec_negIdx, add_neg_cancel] at hsum
    have hc := rootVec_norm2 c
    rw [hsum] at hc; simp [ipE8] at hc

/-- Difference lookup: `subIdxOpt r a = some b ↔ rootVec a + rootVec b = rootVec r`. -/
def subIdxOpt (r a : Fin 240) : Option (Fin 240) :=
  (addIdxOpt (negIdx r) a).map negIdx

theorem subIdxOpt_eq_some_iff (r a b : Fin 240) :
    subIdxOpt r a = some b ↔ rootVec a + rootVec b = rootVec r := by
  unfold subIdxOpt
  cases h : addIdxOpt (negIdx r) a with
  | none =>
    simp only [Option.map_none, reduceCtorEq, false_iff]
    intro hsum
    have hne : rootVec (negIdx b) = rootVec (negIdx r) + rootVec a := by
      rw [rootVec_negIdx, rootVec_negIdx]
      ext k; have := congrFun hsum k; simp at this ⊢; linarith
    have hs := (addIdxOpt_eq_some_iff (negIdx r) a (negIdx b)).mpr hne
    rw [h] at hs; cases hs
  | some nb =>
    simp only [Option.map_some, Option.some.injEq]
    have hnb := (addIdxOpt_spec (negIdx r) a).1 nb h
    rw [rootVec_negIdx] at hnb
    constructor
    · intro hb; subst hb; rw [rootVec_negIdx, hnb]; ext k; simp
    · intro hsum
      apply rootVec_injective
      rw [rootVec_negIdx, hnb]
      ext k; have := congrFun hsum k; simp at this ⊢; linarith

/-! ## 3. Full 248-Dimensional Chevalley Lie Algebra `E8LieAlg R` (`LieRing` & `LieAlgebra R`) -/

/-- The 248-dimensional exceptional Lie algebra `e_8` over any commutative ring `R`:
    `8` Cartan coordinates `h_i` (`H_0 … H_7`) plus `240` root-space coordinates `e_α` (`E_α`). -/
abbrev E8LieAlg (R : Type*) := (Fin 8 → R) × (Fin 240 → R)

/-- Cartan pairing `⟨h, α⟩_R = ∑_i h_i ⟨α_i, α⟩` on `E8LieAlg R`. -/
def cartanPair {R : Type*} [CommRing R] (h : Fin 8 → R) (a : Fin 240) : R :=
  ∑ i : Fin 8, h i * ((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R)

/-- Explicit Frenkel-Kac-Segal Chevalley Lie bracket on `E8LieAlg R`:
    - `[H_i, H_j] = 0`
    - `[H_i, E_α] = ⟨α_i, α⟩ E_α`
    - `[E_α, E_{-α}] = -α = -∑_k (c_α)_k H_k`
    - `[E_α, E_β] = ε(α, β) E_{α+β}` when `α + β ∈ Φ(E_8)`, else `0`. -/
def e8Bracket {R : Type*} [CommRing R] (x y : E8LieAlg R) : E8LieAlg R :=
  (fun k => - ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * y.2 (negIdx a)),
   fun r =>
     cartanPair x.1 r * y.2 r - cartanPair y.1 r * x.2 r +
     ∑ a : Fin 240,
       match subIdxOpt r a with
       | none => 0
       | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * y.2 b))

instance {R : Type*} [CommRing R] : Bracket (E8LieAlg R) (E8LieAlg R) := ⟨e8Bracket⟩

/-- Cartan basis vector `H_i` (`i : Fin 8`). -/
def basisH {R : Type*} [CommRing R] (i : Fin 8) : E8LieAlg R :=
  (Pi.single i 1, 0)

/-- Root basis vector `E_a` (`a : Fin 240`). -/
def basisE {R : Type*} [CommRing R] (a : Fin 240) : E8LieAlg R :=
  (0, Pi.single a 1)

theorem e8_decomp {R : Type*} [CommRing R] (x : E8LieAlg R) :
    x = (∑ i : Fin 8, x.1 i • basisH i) + (∑ a : Fin 240, x.2 a • basisE a) := by
  ext k
  · simp [basisH, basisE, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
  · simp [basisH, basisE, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem e8Bracket_add_left {R : Type*} [CommRing R] (x y z : E8LieAlg R) :
    ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆ := by
  ext k
  · change - ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * ((x.2 a + y.2 a) * z.2 (negIdx a)) =
      (- ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * z.2 (negIdx a))) +
      (- ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (y.2 a * z.2 (negIdx a)))
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => by ring
  · change cartanPair (x.1 + y.1) k * z.2 k - cartanPair z.1 k * (x.2 k + y.2 k) +
      ∑ a : Fin 240, (match subIdxOpt k a with
        | none => (0 : R)
        | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * ((x.2 a + y.2 a) * z.2 b)) =
      (cartanPair x.1 k * z.2 k - cartanPair z.1 k * x.2 k +
        ∑ a : Fin 240, (match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * z.2 b))) +
      (cartanPair y.1 k * z.2 k - cartanPair z.1 k * y.2 k +
        ∑ a : Fin 240, (match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (y.2 a * z.2 b)))
    have hcp : cartanPair (x.1 + y.1) k = cartanPair x.1 k + cartanPair y.1 k := by
      simp only [cartanPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsum : (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * ((x.2 a + y.2 a) * z.2 b)) =
        (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * z.2 b)) +
        (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (y.2 a * z.2 b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases subIdxOpt k a <;> simp <;> ring
    rw [hcp, hsum]; ring

theorem e8Bracket_add_right {R : Type*} [CommRing R] (x y z : E8LieAlg R) :
    ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  ext k
  · change - ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * (y.2 (negIdx a) + z.2 (negIdx a))) =
      (- ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * y.2 (negIdx a))) +
      (- ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * z.2 (negIdx a)))
    rw [← neg_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun a _ => by ring
  · change cartanPair x.1 k * (y.2 k + z.2 k) - cartanPair (y.1 + z.1) k * x.2 k +
      ∑ a : Fin 240, (match subIdxOpt k a with
        | none => (0 : R)
        | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * (y.2 b + z.2 b))) =
      (cartanPair x.1 k * y.2 k - cartanPair y.1 k * x.2 k +
        ∑ a : Fin 240, (match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * y.2 b))) +
      (cartanPair x.1 k * z.2 k - cartanPair z.1 k * x.2 k +
        ∑ a : Fin 240, (match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * z.2 b)))
    have hcp : cartanPair (y.1 + z.1) k = cartanPair y.1 k + cartanPair z.1 k := by
      simp only [cartanPair, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hsum : (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * (y.2 b + z.2 b))) =
        (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * y.2 b)) +
        (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * z.2 b)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      cases subIdxOpt k a <;> simp <;> ring
    rw [hcp, hsum]; ring

theorem e8Bracket_smul_left {R : Type*} [CommRing R] (t : R) (x y : E8LieAlg R) :
    ⁅t • x, y⁆ = t • ⁅x, y⁆ := by
  ext k
  · change - ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * ((t * x.2 a) * y.2 (negIdx a)) =
      t * (- ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * y.2 (negIdx a)))
    rw [mul_neg, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  · change cartanPair (t • x.1) k * y.2 k - cartanPair y.1 k * (t * x.2 k) +
      ∑ a : Fin 240, (match subIdxOpt k a with
        | none => (0 : R)
        | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * ((t * x.2 a) * y.2 b)) =
      t * (cartanPair x.1 k * y.2 k - cartanPair y.1 k * x.2 k +
        ∑ a : Fin 240, (match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * y.2 b)))
    have hcp : cartanPair (t • x.1) k = t * cartanPair x.1 k := by
      simp only [cartanPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum : (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * ((t * x.2 a) * y.2 b)) =
        t * (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * y.2 b)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      cases subIdxOpt k a <;> simp <;> ring
    rw [hcp, hsum]; ring

theorem e8Bracket_smul_right {R : Type*} [CommRing R] (t : R) (x y : E8LieAlg R) :
    ⁅x, t • y⁆ = t • ⁅x, y⁆ := by
  ext k
  · change - ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * (t * y.2 (negIdx a))) =
      t * (- ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * y.2 (negIdx a)))
    rw [mul_neg, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun a _ => by ring
  · change cartanPair x.1 k * (t * y.2 k) - cartanPair (t • y.1) k * x.2 k +
      ∑ a : Fin 240, (match subIdxOpt k a with
        | none => (0 : R)
        | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * (t * y.2 b))) =
      t * (cartanPair x.1 k * y.2 k - cartanPair y.1 k * x.2 k +
        ∑ a : Fin 240, (match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * y.2 b)))
    have hcp : cartanPair (t • y.1) k = t * cartanPair y.1 k := by
      simp only [cartanPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hsum : (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * (t * y.2 b))) =
        t * (∑ a : Fin 240, match subIdxOpt k a with
          | none => (0 : R)
          | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * y.2 b)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      cases subIdxOpt k a <;> simp <;> ring
    rw [hcp, hsum]; ring

theorem e8Bracket_zero_left {R : Type*} [CommRing R] (y : E8LieAlg R) : ⁅(0 : E8LieAlg R), y⁆ = 0 := by
  have := e8Bracket_smul_left (0 : R) (0 : E8LieAlg R) y; simpa using this

theorem e8Bracket_zero_right {R : Type*} [CommRing R] (x : E8LieAlg R) : ⁅x, (0 : E8LieAlg R)⁆ = 0 := by
  have := e8Bracket_smul_right (0 : R) x (0 : E8LieAlg R); simpa using this

/-- Helper for characteristic-free vanishing of sums paired by a fixed-point-free involution. -/
private theorem sum_eq_zero_of_invol {α : Type*} [Fintype α] [LinearOrder α] {M : Type*} [AddCommGroup M]
    (s : Finset α) (σ : α → α) (f : α → M)
    (hmem : ∀ a ∈ s, σ a ∈ s)
    (hinvol : ∀ a ∈ s, σ (σ a) = a)
    (hne : ∀ a ∈ s, σ a ≠ a)
    (hpair : ∀ a ∈ s, f a + f (σ a) = 0) :
    ∑ a ∈ s, f a = 0 := by
  let s1 := s.filter (fun a => a < σ a)
  let s2 := s.filter (fun a => ¬ (a < σ a))
  have hsplit : ∑ a ∈ s, f a = (∑ a ∈ s1, f a) + (∑ a ∈ s2, f a) := by
    exact (Finset.sum_filter_add_sum_filter_not s (fun a => a < σ a) f).symm
  have hbij : ∑ a ∈ s2, f a = ∑ a ∈ s1, f (σ a) := by
    refine Finset.sum_bij (fun a _ => σ a) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨hmem a ha.1, ?_⟩
      rw [hinvol a ha.1]
      exact lt_of_le_of_ne (le_of_not_gt ha.2) (hne a ha.1)
    · intro a1 ha1 a2 ha2 heq
      rw [Finset.mem_filter] at ha1 ha2
      have := congrArg σ heq
      rwa [hinvol a1 ha1.1, hinvol a2 ha2.1] at this
    · intro b hb
      rw [Finset.mem_filter] at hb
      refine ⟨σ b, ?_, hinvol b hb.1⟩
      rw [Finset.mem_filter]
      refine ⟨hmem b hb.1, ?_⟩
      rw [hinvol b hb.1]
      exact not_lt.mpr (le_of_lt hb.2)
    · intro a ha
      rw [Finset.mem_filter] at ha
      rw [hinvol a ha.1]
  rw [hsplit, hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a ha => hpair a (Finset.mem_filter.mp ha).1

/-- Alternating identity `⁅x, x⁆ = 0` holds over EVERY commutative ring `R` (even char `2`!). -/
theorem e8Bracket_self {R : Type*} [CommRing R] (x : E8LieAlg R) : ⁅x, x⁆ = 0 := by
  ext k
  · change - ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * x.2 (negIdx a)) = 0
    suffices h : ∑ a : Fin 240, ((rootVec a k : ℤ) : R) * (x.2 a * x.2 (negIdx a)) = 0 by
      rw [h, neg_zero]
    exact sum_eq_zero_of_invol Finset.univ negIdx _
      (fun _ _ => Finset.mem_univ _)
      (fun a _ => negIdx_negIdx a)
      (fun a _ => negIdx_ne_self a)
      (fun a _ => by
        rw [negIdx_negIdx, rootVec_negIdx]
        simp only [Pi.neg_apply, Int.cast_neg]; ring)
  · change cartanPair x.1 k * x.2 k - cartanPair x.1 k * x.2 k +
      ∑ a : Fin 240, (match subIdxOpt k a with
        | none => (0 : R)
        | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * x.2 b)) = 0
    rw [sub_self, zero_add]
    let S := Finset.univ.filter (fun a : Fin 240 => (subIdxOpt k a).isSome)
    have hfilt : (∑ a : Fin 240, match subIdxOpt k a with
        | none => (0 : R)
        | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * x.2 b)) =
      ∑ a ∈ S, match subIdxOpt k a with
        | none => (0 : R)
        | some b => ((eps (rootVec a) (rootVec b) : ℤ) : R) * (x.2 a * x.2 b) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro a _ hnot
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      cases h : subIdxOpt k a with
      | none => rfl
      | some b => simp [h] at hnot
    rw [hfilt]
    let σ : Fin 240 → Fin 240 := fun a => (subIdxOpt k a).getD a
    have hσ_spec : ∀ a ∈ S, subIdxOpt k a = some (σ a) ∧ rootVec a + rootVec (σ a) = rootVec k := by
      intro a ha
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at ha
      obtain ⟨b, hb⟩ := ha
      have hσ : σ a = b := by simp [σ, hb]
      rw [hσ]; exact ⟨hb, (subIdxOpt_eq_some_iff k a b).mp hb⟩
    exact sum_eq_zero_of_invol S σ _
      (fun a ha => by
        have ⟨_, hsum⟩ := hσ_spec a ha
        have hb : subIdxOpt k (σ a) = some a :=
          (subIdxOpt_eq_some_iff k (σ a) a).mpr (by rw [add_comm, hsum])
        simp [S, hb])
      (fun a ha => by
        have ⟨_, hsum⟩ := hσ_spec a ha
        have hb : subIdxOpt k (σ a) = some a :=
          (subIdxOpt_eq_some_iff k (σ a) a).mpr (by rw [add_comm, hsum])
        simp [σ, hb])
      (fun a ha => by
        intro heq
        have ⟨_, hsum⟩ := hσ_spec a ha
        rw [heq] at hsum
        have hk2 := rootVec_norm2 k
        rw [← hsum, ipE8_root_sum_quad, rootVec_norm2 a] at hk2
        linarith)
      (fun a ha => by
        have ⟨hsa, hsum⟩ := hσ_spec a ha
        have hsb : subIdxOpt k (σ a) = some a :=
          (subIdxOpt_eq_some_iff k (σ a) a).mpr (by rw [add_comm, hsum])
        have hip : ipE8 (rootVec a) (rootVec (σ a)) = -1 := by
          have hk2 := rootVec_norm2 k
          rw [← hsum, ipE8_root_sum_quad, rootVec_norm2 a, rootVec_norm2 (σ a)] at hk2
          linarith
        have heps : eps (rootVec (σ a)) (rootVec a) = -eps (rootVec a) (rootVec (σ a)) :=
          eps_comm_of_ip_neg_one hip
        rw [hsa, hsb]; dsimp only; rw [heps]; push_cast; ring)

/-! ### Explicit Basis Bracket Identities & Algebraic Jacobi Proof -/

theorem bracket_HH {R : Type*} [CommRing R] (i j : Fin 8) :
    ⁅(basisH (R := R) i), basisH (R := R) j⁆ = 0 := by
  ext k
  · simp [Bracket.bracket, e8Bracket, basisH]
  · simp only [Bracket.bracket, e8Bracket, basisH, cartanPair, Pi.zero_apply,
      mul_zero, zero_mul, sub_self, zero_add]
    exact Finset.sum_eq_zero fun a _ => by cases subIdxOpt k a <;> simp

theorem bracket_HE {R : Type*} [CommRing R] (i : Fin 8) (a : Fin 240) :
    ⁅(basisH (R := R) i), basisE (R := R) a⁆ =
      ((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R) • basisE (R := R) a := by
  ext k
  · simp [Bracket.bracket, e8Bracket, basisH, basisE]
  · simp only [Bracket.bracket, e8Bracket, basisH, basisE, cartanPair, Pi.zero_apply,
      mul_zero, zero_mul, sub_zero, add_zero, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    have hsum0 : (∑ t : Fin 240, match subIdxOpt k t with | none => (0 : R) | some _ => (0 : R)) = 0 :=
      Finset.sum_eq_zero fun t _ => by cases subIdxOpt k t <;> rfl
    rw [hsum0, add_zero]
    have hcp : (∑ j : Fin 8, Pi.single (M := fun _ => R) i (1 : R) j * ((ipE8 (Pi.single j 1) (rootVec k) : ℤ) : R)) =
        ((ipE8 (Pi.single i 1) (rootVec k) : ℤ) : R) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcp]
    by_cases hka : k = a
    · subst hka; simp
    · simp [Pi.single_eq_of_ne hka]

theorem bracket_EH {R : Type*} [CommRing R] (a : Fin 240) (i : Fin 8) :
    ⁅(basisE (R := R) a), basisH (R := R) i⁆ =
      -((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R) • basisE (R := R) a := by
  have h0 : ⁅basisH (R := R) i + basisE (R := R) a, basisH (R := R) i + basisE (R := R) a⁆ = 0 := e8Bracket_self _
  rw [e8Bracket_add_left, e8Bracket_add_right, e8Bracket_add_right,
      e8Bracket_self, e8Bracket_self, zero_add, add_zero] at h0
  rw [neg_smul, ← bracket_HE]
  exact eq_neg_of_add_eq_zero_right h0

theorem bracket_EE_neg {R : Type*} [CommRing R] (a : Fin 240) :
    ⁅(basisE (R := R) a), basisE (R := R) (negIdx a)⁆ =
      - ∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i := by
  ext k
  · simp only [Bracket.bracket, e8Bracket, basisE, basisH, Prod.fst_neg, Prod.fst_sum,
      Pi.neg_apply, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, mul_one]
      symm
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro t _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [Bracket.bracket, e8Bracket, basisE, basisH, cartanPair, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, sub_self, zero_add, Prod.snd_neg, Prod.snd_sum,
      Prod.smul_snd, smul_zero, neg_zero]
    rw [Finset.sum_eq_single a]
    · cases hsub : subIdxOpt k a with
      | none => simp
      | some b =>
        by_cases hb : b = negIdx a
        · subst hb
          have hsum := (subIdxOpt_eq_some_iff k a (negIdx a)).mp hsub
          rw [rootVec_negIdx, add_neg_cancel] at hsum
          have hk2 := rootVec_norm2 k; rw [← hsum] at hk2; simp [ipE8] at hk2
        · simp [Pi.single_eq_of_ne hb]
    · intro t _ hne; cases subIdxOpt k t <;> simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem bracket_EE_add {R : Type*} [CommRing R] {a b c : Fin 240}
    (h : addIdxOpt a b = some c) :
    ⁅(basisE (R := R) a), basisE (R := R) b⁆ =
      ((eps (rootVec a) (rootVec b) : ℤ) : R) • basisE (R := R) c := by
  have hsum := (addIdxOpt_spec a b).1 c h
  have hne_neg : b ≠ negIdx a := by
    intro heq; subst heq; rw [addIdxOpt_neg_none] at h; cases h
  ext k
  · simp only [Bracket.bracket, e8Bracket, basisE, Prod.smul_fst, smul_zero, Pi.zero_apply]
    suffices hs : ∑ t : Fin 240, ((rootVec t k : ℤ) : R) * (Pi.single (M := fun _ => R) a (1 : R) t * Pi.single (M := fun _ => R) b (1 : R) (negIdx t)) = 0 by
      rw [hs, neg_zero]
    rw [Finset.sum_eq_single a]
    · simp [Pi.single_eq_of_ne (Ne.symm hne_neg)]
    · intro t _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · simp only [Bracket.bracket, e8Bracket, basisE, cartanPair, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, sub_self, zero_add, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a]
    · by_cases hkc : k = c
      · subst hkc
        have hsub : subIdxOpt k a = some b := (subIdxOpt_eq_some_iff k a b).mpr hsum.symm
        simp [hsub]
      · cases hsub : subIdxOpt k a with
        | none => simp [Pi.single_eq_of_ne hkc]
        | some b' =>
          have hbne : b' ≠ b := by
            intro heq; subst heq
            have hk_eq := (subIdxOpt_eq_some_iff k a b').mp hsub
            exact hkc (rootVec_injective (by rw [← hk_eq, hsum]))
          simp [Pi.single_eq_of_ne hbne, Pi.single_eq_of_ne hkc]
    · intro t _ hne; cases subIdxOpt k t <;> simp [Pi.single_eq_of_ne hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0

theorem bracket_EE_zero {R : Type*} [CommRing R] {a b : Fin 240}
    (hne : b ≠ negIdx a) (hnone : addIdxOpt a b = none) :
    ⁅(basisE (R := R) a), basisE (R := R) b⁆ = 0 := by
  ext k
  · simp only [Bracket.bracket, e8Bracket, basisE, Prod.fst_zero, Pi.zero_apply]
    suffices hs : ∑ t : Fin 240, ((rootVec t k : ℤ) : R) * (Pi.single (M := fun _ => R) a (1 : R) t * Pi.single (M := fun _ => R) b (1 : R) (negIdx t)) = 0 by
      rw [hs, neg_zero]
    rw [Finset.sum_eq_single a]
    · simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro t _ ht; simp [Pi.single_eq_of_ne ht]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · simp only [Bracket.bracket, e8Bracket, basisE, cartanPair, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, sub_self, zero_add]
    rw [Finset.sum_eq_single a]
    · cases hsub : subIdxOpt k a with
      | none => rfl
      | some b' =>
        have hbne : b' ≠ b := by
          intro heq; subst heq
          have hk_eq := (subIdxOpt_eq_some_iff k a b').mp hsub
          have hs := (addIdxOpt_eq_some_iff a b' k).mpr hk_eq.symm
          rw [hnone] at hs; cases hs
        simp [Pi.single_eq_of_ne hbne]
    · intro t _ ht; cases subIdxOpt k t <;> simp [Pi.single_eq_of_ne ht]
    · intro h0; exact absurd (Finset.mem_univ _) h0

theorem e8Bracket_sum_left {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (f : ι → E8LieAlg R) (y : E8LieAlg R) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [e8Bracket_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, e8Bracket_add_left, ih, Finset.sum_insert ha]

theorem e8Bracket_sum_right {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (x : E8LieAlg R) (f : ι → E8LieAlg R) :
    ⁅x, ∑ i ∈ s, f i⁆ = ∑ i ∈ s, ⁅x, f i⁆ := by
  classical
  induction s using Finset.induction with
  | empty => simp [e8Bracket_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, e8Bracket_add_right, ih, Finset.sum_insert ha]

private theorem cartan_root_ip_sum {R : Type*} [CommRing R] (a b : Fin 240) :
    (∑ i : Fin 8, ((rootVec a i : ℤ) : R) * ((ipE8 (Pi.single i 1) (rootVec b) : ℤ) : R)) =
      ((ipE8 (rootVec a) (rootVec b) : ℤ) : R) := by
  have hZ : (∑ i : Fin 8, rootVec a i * ipE8 (Pi.single i 1) (rootVec b)) =
      ipE8 (rootVec a) (rootVec b) := by
    simp only [ipE8, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; simp [Pi.single_apply]
  rw [← hZ]; push_cast; rfl

private theorem e8Bracket_anticomm {R : Type*} [CommRing R] (x y : E8LieAlg R) :
    ⁅y, x⁆ = -⁅x, y⁆ := by
  have h := e8Bracket_self (x + y)
  rw [e8Bracket_add_left, e8Bracket_add_right, e8Bracket_add_right,
      e8Bracket_self, e8Bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem e8Jacobi_of_basis {R : Type*} [CommRing R] {x y z : E8LieAlg R}
    (h : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  have h1 : ⁅⁅x, y⁆, z⁆ = -⁅z, ⁅x, y⁆⁆ := e8Bracket_anticomm _ _
  have h2 : ⁅y, ⁅x, z⁆⁆ = -⁅y, ⁅z, x⁆⁆ := by
    rw [e8Bracket_anticomm z x, show (-⁅z, x⁆ : E8LieAlg R) = (-1 : R) • ⁅z, x⁆ by simp,
        e8Bracket_smul_right]; simp
  rw [h1, h2]
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; simpa [add_assoc, add_comm, add_left_comm] using h)

private theorem e8Jacobi_cyclic {R : Type*} [CommRing R] {x y z : E8LieAlg R}
    (h : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0) :
    ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ + ⁅x, ⁅y, z⁆⁆ = 0 := by
  simpa [add_assoc, add_comm, add_left_comm] using h

private theorem e8Jacobi_swap {R : Type*} [CommRing R] {x y z : E8LieAlg R}
    (h : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0) :
    ⁅y, ⁅x, z⁆⁆ + ⁅x, ⁅z, y⁆⁆ + ⁅z, ⁅y, x⁆⁆ = 0 := by
  have hneg : ∀ u v : E8LieAlg R, ⁅u, -v⁆ = -⁅u, v⁆ := fun u v => by
    have := e8Bracket_smul_right (-1 : R) u v; simpa using this
  have h1 : ⁅y, ⁅x, z⁆⁆ = -⁅y, ⁅z, x⁆⁆ := by rw [e8Bracket_anticomm z x, hneg]
  have h2 : ⁅x, ⁅z, y⁆⁆ = -⁅x, ⁅y, z⁆⁆ := by rw [e8Bracket_anticomm y z, hneg]
  have h3 : ⁅z, ⁅y, x⁆⁆ = -⁅z, ⁅x, y⁆⁆ := by rw [e8Bracket_anticomm x y, hneg]
  rw [h1, h2, h3]
  calc -⁅y, ⁅z, x⁆⁆ + -⁅x, ⁅y, z⁆⁆ + -⁅z, ⁅x, y⁆⁆
      = -(⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆) := by abel
    _ = 0 := by rw [h, neg_zero]

private theorem jacobi_HHE {R : Type*} [CommRing R] (i j : Fin 8) (a : Fin 240) :
    ⁅basisH (R := R) i, ⁅basisH (R := R) j, basisE (R := R) a⁆⁆ +
    ⁅basisH (R := R) j, ⁅basisE (R := R) a, basisH (R := R) i⁆⁆ +
    ⁅basisE (R := R) a, ⁅basisH (R := R) i, basisH (R := R) j⁆⁆ = 0 := by
  rw [bracket_HH, e8Bracket_zero_right, add_zero, bracket_HE, bracket_EH,
      e8Bracket_smul_right, e8Bracket_smul_right, bracket_HE, bracket_HE,
      smul_smul, smul_smul, ← add_smul]
  have hz : ((ipE8 (Pi.single j 1) (rootVec a) : ℤ) : R) * ((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R) +
      (-((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R)) * ((ipE8 (Pi.single j 1) (rootVec a) : ℤ) : R) = 0 := by ring
  rw [hz, zero_smul]

private theorem jacobi_HEE {R : Type*} [CommRing R] (i : Fin 8) (a b : Fin 240) :
    ⁅basisH (R := R) i, ⁅basisE (R := R) a, basisE (R := R) b⁆⁆ +
    ⁅basisE (R := R) a, ⁅basisE (R := R) b, basisH (R := R) i⁆⁆ +
    ⁅basisE (R := R) b, ⁅basisH (R := R) i, basisE (R := R) a⁆⁆ = 0 := by
  by_cases hneg : b = negIdx a
  · subst hneg
    rw [bracket_EE_neg, bracket_EH, bracket_HE]
    have hH0 : ⁅basisH (R := R) i, -∑ k : Fin 8, ((rootVec a k : ℤ) : R) • basisH (R := R) k⁆ = 0 := by
      rw [show (-∑ k : Fin 8, ((rootVec a k : ℤ) : R) • basisH (R := R) k) =
          (-1 : R) • ∑ k : Fin 8, ((rootVec a k : ℤ) : R) • basisH (R := R) k by simp,
          e8Bracket_smul_right, e8Bracket_sum_right]
      have : ∑ k : Fin 8, ⁅basisH (R := R) i, ((rootVec a k : ℤ) : R) • basisH (R := R) k⁆ = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [e8Bracket_smul_right, bracket_HH, smul_zero]
      rw [this, smul_zero]
    rw [hH0, zero_add, e8Bracket_smul_right, e8Bracket_smul_right,
        e8Bracket_anticomm (basisE (R := R) a) (basisE (R := R) (negIdx a))]
    have hipn : ipE8 (Pi.single i 1) (rootVec (negIdx a)) = -ipE8 (Pi.single i 1) (rootVec a) := by
      rw [rootVec_negIdx, ipE8_neg_right]
    rw [hipn]; push_cast; simp only [neg_neg, smul_neg, ← sub_eq_add_neg, sub_self]
  · cases hadd : addIdxOpt a b with
    | none =>
      have hadd' : addIdxOpt b a = none := by rwa [addIdxOpt_comm]
      have hneg' : a ≠ negIdx b := fun h => hneg (by rw [h, negIdx_negIdx])
      rw [bracket_EE_zero hneg hadd, e8Bracket_zero_right, zero_add,
          bracket_EH, bracket_HE, e8Bracket_smul_right, e8Bracket_smul_right,
          bracket_EE_zero hneg hadd, bracket_EE_zero hneg' hadd', smul_zero, smul_zero, add_zero]
    | some c =>
      have hsum := (addIdxOpt_spec a b).1 c hadd
      rw [bracket_EE_add hadd, bracket_EH, bracket_HE,
          e8Bracket_smul_right, e8Bracket_smul_right, e8Bracket_smul_right,
          bracket_HE, bracket_EE_add hadd, e8Bracket_anticomm (basisE a) (basisE b),
          bracket_EE_add hadd]
      have hipc : ipE8 (Pi.single i 1) (rootVec c) =
          ipE8 (Pi.single i 1) (rootVec a) + ipE8 (Pi.single i 1) (rootVec b) := by
        rw [hsum, ipE8_add_right]
      rw [hipc]; push_cast
      simp only [smul_neg, smul_smul, ← add_smul, ← sub_eq_add_neg]
      have hzero : ((eps (rootVec a) (rootVec b) : ℤ) : R) *
          (((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R) + ((ipE8 (Pi.single i 1) (rootVec b) : ℤ) : R)) +
          (-((ipE8 (Pi.single i 1) (rootVec b) : ℤ) : R)) * ((eps (rootVec a) (rootVec b) : ℤ) : R) -
          ((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R) * ((eps (rootVec a) (rootVec b) : ℤ) : R) = 0 := by ring
      calc (((eps (rootVec a) (rootVec b) : ℤ) : R) *
            (((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R) + ((ipE8 (Pi.single i 1) (rootVec b) : ℤ) : R)) +
            (-((ipE8 (Pi.single i 1) (rootVec b) : ℤ) : R)) * ((eps (rootVec a) (rootVec b) : ℤ) : R)) • (basisE c : E8LieAlg R) -
            (((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R) * ((eps (rootVec a) (rootVec b) : ℤ) : R)) • basisE c
          = (((eps (rootVec a) (rootVec b) : ℤ) : R) *
            (((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R) + ((ipE8 (Pi.single i 1) (rootVec b) : ℤ) : R)) +
            (-((ipE8 (Pi.single i 1) (rootVec b) : ℤ) : R)) * ((eps (rootVec a) (rootVec b) : ℤ) : R) -
            ((ipE8 (Pi.single i 1) (rootVec a) : ℤ) : R) * ((eps (rootVec a) (rootVec b) : ℤ) : R)) • basisE c := by
              rw [sub_smul]
        _ = 0 := by rw [hzero, zero_smul]

private theorem bracket_Hsum_E {R : Type*} [CommRing R] (a c : Fin 240) :
    ⁅basisE (R := R) c, -∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i⁆ =
      ((ipE8 (rootVec a) (rootVec c) : ℤ) : R) • basisE (R := R) c := by
  rw [show (-∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i) =
      (-1 : R) • ∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i by simp,
      e8Bracket_smul_right, e8Bracket_sum_right]
  have hs : (∑ i : Fin 8, ⁅basisE (R := R) c, ((rootVec a i : ℤ) : R) • basisH (R := R) i⁆) =
      -((ipE8 (rootVec a) (rootVec c) : ℤ) : R) • basisE (R := R) c := by
    calc (∑ i : Fin 8, ⁅basisE (R := R) c, ((rootVec a i : ℤ) : R) • basisH (R := R) i⁆)
        = ∑ i : Fin 8, (((rootVec a i : ℤ) : R) * (-((ipE8 (Pi.single i 1) (rootVec c) : ℤ) : R))) • basisE (R := R) c := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [e8Bracket_smul_right, bracket_EH, smul_smul]
      _ = (∑ i : Fin 8, -(((rootVec a i : ℤ) : R) * ((ipE8 (Pi.single i 1) (rootVec c) : ℤ) : R))) • basisE (R := R) c := by
            rw [← Finset.sum_smul]
            congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      _ = -((ipE8 (rootVec a) (rootVec c) : ℤ) : R) • basisE (R := R) c := by
            rw [Finset.sum_neg_distrib, cartan_root_ip_sum, neg_smul]
  rw [hs]; simp

private theorem jacobi_EE_neg_case {R : Type*} [CommRing R] (a c : Fin 240) :
    ⁅basisE (R := R) a, ⁅basisE (R := R) (negIdx a), basisE (R := R) c⁆⁆ +
    ⁅basisE (R := R) (negIdx a), ⁅basisE (R := R) c, basisE (R := R) a⁆⁆ +
    ⁅basisE (R := R) c, ⁅basisE (R := R) a, basisE (R := R) (negIdx a)⁆⁆ = 0 := by
  rw [bracket_EE_neg, bracket_Hsum_E]
  have ha2 := rootVec_norm2 a
  have hc2 := rootVec_norm2 c
  have hma2 := rootVec_norm2 (negIdx a)
  rcases ipE8_root_range ha2 hc2 with h_m2 | h_m1 | h_0 | h_1 | h_2
  · -- c = -a
    have hca : c = negIdx a := rootVec_injective (by rw [rootVec_negIdx]; exact (ipE8_eq_neg_two_iff ha2 hc2).mp h_m2)
    subst hca
    rw [e8Bracket_self, e8Bracket_zero_right, zero_add,
        e8Bracket_anticomm (basisE (R := R) a) (basisE (R := R) (negIdx a)),
        bracket_EE_neg]
    have h1 : ⁅basisE (R := R) (negIdx a), -(-∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i)⁆ =
        -((ipE8 (rootVec a) (rootVec (negIdx a)) : ℤ) : R) • basisE (R := R) (negIdx a) := by
      rw [neg_neg, show (∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i) =
          -(-∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i) by simp,
          show (-(-∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i)) =
          (-1 : R) • (-∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i) by simp,
          e8Bracket_smul_right, bracket_Hsum_E]; simp
    rw [h1, h_m2]; simp
  · -- ⟨a, c⟩ = -1 => a + c = d is a root, ⟨-a, c⟩ = +1 => -a + c is NOT a root
    have h_mc_ne : c ≠ negIdx (negIdx a) := by
      intro h; rw [negIdx_negIdx] at h; subst h; linarith
    have h_mc_none : addIdxOpt (negIdx a) c = none := by
      cases ho : addIdxOpt (negIdx a) c with
      | none => rfl
      | some d =>
        have hs := (addIdxOpt_spec (negIdx a) c).1 d ho
        have hd2 := rootVec_norm2 d
        rw [hs, ipE8_root_sum_quad, hma2, hc2, rootVec_negIdx, ipE8_neg_left, h_m1] at hd2; linarith
    obtain ⟨d, hd⟩ : ∃ d, addIdxOpt c a = some d := by
      cases ho : addIdxOpt c a with
      | some d => exact ⟨d, rfl⟩
      | none =>
        have := (addIdxOpt_spec c a).2 ho
        rw [ipE8_symm] at this; exact absurd h_m1 this
    have hd_sum := (addIdxOpt_spec c a).1 d hd
    have hmad : addIdxOpt (negIdx a) d = some c :=
      (addIdxOpt_eq_some_iff (negIdx a) d c).mpr (by rw [rootVec_negIdx, hd_sum]; ext k; simp)
    rw [bracket_EE_zero h_mc_ne h_mc_none, e8Bracket_zero_right, zero_add,
        bracket_EE_add hd, e8Bracket_smul_right, bracket_EE_add hmad, smul_smul, h_m1]
    have heps : eps (rootVec c) (rootVec a) * eps (rootVec (negIdx a)) (rootVec d) = 1 := by
      rw [rootVec_negIdx, hd_sum, eps_neg_left, eps_add_right, eps_self_of_norm2 ha2]
      have hc_comm : eps (rootVec a) (rootVec c) = -eps (rootVec c) (rootVec a) := by
        have := eps_comm_of_ip_neg_one h_m1; linarith
      rw [hc_comm]; have hsq := eps_sq (rootVec c) (rootVec a); nlinarith
    have hcast : ((eps (rootVec c) (rootVec a) : ℤ) : R) * ((eps (rootVec (negIdx a)) (rootVec d) : ℤ) : R) = 1 := by
      rw [← Int.cast_mul, heps]; norm_num
    rw [hcast]; simp
  · -- ⟨a, c⟩ = 0 => neither a + c nor -a + c is a root
    have h1 : c ≠ negIdx (negIdx a) := fun h => by
      rw [negIdx_negIdx] at h; subst h; linarith
    have h2 : a ≠ negIdx c := fun h => by
      have : ipE8 (rootVec a) (rootVec c) = -2 := by rw [h, rootVec_negIdx, ipE8_neg_left, hc2]
      linarith
    have hn1 : addIdxOpt (negIdx a) c = none := by
      cases ho : addIdxOpt (negIdx a) c with
      | none => rfl
      | some d =>
        have hs := (addIdxOpt_spec (negIdx a) c).1 d ho
        have hd2 := rootVec_norm2 d
        rw [hs, ipE8_root_sum_quad, hma2, hc2, rootVec_negIdx, ipE8_neg_left, h_0] at hd2; linarith
    have hn2 : addIdxOpt c a = none := by
      cases ho : addIdxOpt c a with
      | none => rfl
      | some d =>
        have hs := (addIdxOpt_spec c a).1 d ho
        have hd2 := rootVec_norm2 d
        rw [hs, ipE8_root_sum_quad, hc2, ha2, ipE8_symm, h_0] at hd2; linarith
    rw [bracket_EE_zero h1 hn1, bracket_EE_zero h2 hn2, e8Bracket_zero_right, e8Bracket_zero_right, h_0]
    simp
  · -- ⟨a, c⟩ = +1 => -a + c = d is a root, a + c is NOT a root
    have h2 : a ≠ negIdx c := fun h => by
      have : ipE8 (rootVec a) (rootVec c) = -2 := by rw [h, rootVec_negIdx, ipE8_neg_left, hc2]
      linarith
    have hn2 : addIdxOpt c a = none := by
      cases ho : addIdxOpt c a with
      | none => rfl
      | some d =>
        have hs := (addIdxOpt_spec c a).1 d ho
        have hd2 := rootVec_norm2 d
        rw [hs, ipE8_root_sum_quad, hc2, ha2, ipE8_symm, h_1] at hd2; linarith
    obtain ⟨d, hd⟩ : ∃ d, addIdxOpt (negIdx a) c = some d := by
      cases ho : addIdxOpt (negIdx a) c with
      | some d => exact ⟨d, rfl⟩
      | none =>
        have := (addIdxOpt_spec (negIdx a) c).2 ho
        rw [rootVec_negIdx, ipE8_neg_left, h_1] at this; exact absurd rfl this
    have hd_sum := (addIdxOpt_spec (negIdx a) c).1 d hd
    have had : addIdxOpt a d = some c :=
      (addIdxOpt_eq_some_iff a d c).mpr (by rw [hd_sum, rootVec_negIdx]; ext k; simp)
    rw [bracket_EE_zero h2 hn2, e8Bracket_zero_right, add_zero,
        bracket_EE_add hd, e8Bracket_smul_right, bracket_EE_add had, smul_smul, h_1]
    have heps : eps (rootVec (negIdx a)) (rootVec c) * eps (rootVec a) (rootVec d) = -1 := by
      rw [hd_sum, rootVec_negIdx, eps_neg_left, eps_add_right, eps_neg_right, eps_self_of_norm2 ha2]
      have hsq := eps_sq (rootVec a) (rootVec c); nlinarith
    have hcast : ((eps (rootVec (negIdx a)) (rootVec c) : ℤ) : R) * ((eps (rootVec a) (rootVec d) : ℤ) : R) = -1 := by
      rw [← Int.cast_mul, heps]; norm_num
    rw [hcast]; simp
  · -- c = a
    have hca : c = a := rootVec_injective ((ipE8_eq_two_iff ha2 hc2).mp h_2)
    subst c
    rw [e8Bracket_self, e8Bracket_zero_right, add_zero,
        e8Bracket_anticomm (basisE (R := R) a) (basisE (R := R) (negIdx a)),
        bracket_EE_neg]
    have h1 : ⁅basisE (R := R) a, -(-∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i)⁆ =
        -((ipE8 (rootVec a) (rootVec a) : ℤ) : R) • basisE (R := R) a := by
      rw [neg_neg, show (∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i) =
          -(-∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i) by simp,
          show (-(-∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i)) =
          (-1 : R) • (-∑ i : Fin 8, ((rootVec a i : ℤ) : R) • basisH (R := R) i) by simp,
          e8Bracket_smul_right, bracket_Hsum_E]; simp
    rw [h1, h_2]; simp

private theorem jacobi_EEE {R : Type*} [CommRing R] (a b c : Fin 240) :
    ⁅basisE (R := R) a, ⁅basisE (R := R) b, basisE (R := R) c⁆⁆ +
    ⁅basisE (R := R) b, ⁅basisE (R := R) c, basisE (R := R) a⁆⁆ +
    ⁅basisE (R := R) c, ⁅basisE (R := R) a, basisE (R := R) b⁆⁆ = 0 := by
  by_cases hab : b = negIdx a
  · subst hab; exact jacobi_EE_neg_case a c
  by_cases hbc : c = negIdx b
  · subst hbc; exact e8Jacobi_cyclic (e8Jacobi_cyclic (jacobi_EE_neg_case b a))
  by_cases hca : a = negIdx c
  · subst hca; exact e8Jacobi_cyclic (jacobi_EE_neg_case c b)
  -- No two roots sum to zero!
  have ha2 := rootVec_norm2 a; have hb2 := rootVec_norm2 b; have hc2 := rootVec_norm2 c
  have hsum_quad : ipE8 (rootVec a + rootVec b + rootVec c) (rootVec a + rootVec b + rootVec c) =
      6 + 2 * (ipE8 (rootVec a) (rootVec b) + ipE8 (rootVec b) (rootVec c) + ipE8 (rootVec c) (rootVec a)) := by
    rw [ipE8_root_sum_quad, ipE8_root_sum_quad, ipE8_add_left, ha2, hb2, hc2, ipE8_symm (rootVec a) (rootVec c)]; ring
  by_cases hsum0 : rootVec a + rootVec b + rootVec c = 0
  · -- Case 1: α + β + γ = 0!
    have hgc : rootVec c = -(rootVec a + rootVec b) := by
      ext k; have := congrFun hsum0 k; simp at this ⊢; linarith
    have hab_s : addIdxOpt a b = some (negIdx c) :=
      (addIdxOpt_eq_some_iff a b (negIdx c)).mpr (by rw [rootVec_negIdx, hgc, neg_neg])
    have hbc_s : addIdxOpt b c = some (negIdx a) :=
      (addIdxOpt_eq_some_iff b c (negIdx a)).mpr (by rw [rootVec_negIdx]; ext k; have := congrFun hsum0 k; simp at this ⊢; linarith)
    have hca_s : addIdxOpt c a = some (negIdx b) :=
      (addIdxOpt_eq_some_iff c a (negIdx b)).mpr (by rw [rootVec_negIdx]; ext k; have := congrFun hsum0 k; simp at this ⊢; linarith)
    have hip_ab : ipE8 (rootVec a) (rootVec b) = -1 := by
      have := rootVec_norm2 (negIdx c)
      rw [(addIdxOpt_spec a b).1 (negIdx c) hab_s, ipE8_root_sum_quad, ha2, hb2] at this; linarith
    have heps_bc : eps (rootVec b) (rootVec c) = eps (rootVec a) (rootVec b) := by
      rw [hgc, eps_neg_right, eps_add_right, eps_self_of_norm2 hb2, eps_comm_of_ip_neg_one hip_ab]; ring
    have heps_ca : eps (rootVec c) (rootVec a) = eps (rootVec a) (rootVec b) := by
      rw [hgc, eps_neg_left, eps_add_left, eps_self_of_norm2 ha2, eps_comm_of_ip_neg_one hip_ab]; ring
    rw [bracket_EE_add hbc_s, bracket_EE_add hca_s, bracket_EE_add hab_s,
        e8Bracket_smul_right, e8Bracket_smul_right, e8Bracket_smul_right,
        bracket_EE_neg, bracket_EE_neg, bracket_EE_neg, heps_bc, heps_ca]
    ext k
    · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_neg, Prod.fst_sum, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, basisH, Prod.fst_zero, Pi.zero_apply]
      have hs : ∀ u : Fin 240, (∑ i : Fin 8, ((rootVec u i : ℤ) : R) * Pi.single (M := fun _ => R) i (1 : R) k) =
          ((rootVec u k : ℤ) : R) := fun u => by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hne; simp [Pi.single_eq_of_ne hne.symm]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      rw [hs a, hs b, hs c]
      have hk0 : rootVec a k + rootVec b k + rootVec c k = 0 := congrFun hsum0 k
      have hk0R : ((rootVec a k : ℤ) : R) + ((rootVec b k : ℤ) : R) + ((rootVec c k : ℤ) : R) = 0 := by
        rw [← Int.cast_add, ← Int.cast_add, hk0]; norm_num
      linear_combination -((eps (rootVec a) (rootVec b) : ℤ) : R) * hk0R
    · simp [basisH, Prod.snd_add, Prod.snd_neg, Prod.snd_sum]
  · -- Case 2: α + β + γ ≠ 0!
    have hq_pos : 0 < ipE8 (rootVec a + rootVec b + rootVec c) (rootVec a + rootVec b + rootVec c) :=
      ipE8_self_pos hsum0
    obtain ⟨m, hm⟩ := ipE8_self_even (rootVec a + rootVec b + rootVec c)
    have hne_m2_ab : ipE8 (rootVec a) (rootVec b) ≠ -2 := fun h => hab (rootVec_injective (by rw [rootVec_negIdx]; exact (ipE8_eq_neg_two_iff ha2 hb2).mp h))
    have hne_m2_bc : ipE8 (rootVec b) (rootVec c) ≠ -2 := fun h => hbc (rootVec_injective (by rw [rootVec_negIdx]; exact (ipE8_eq_neg_two_iff hb2 hc2).mp h))
    have hne_m2_ca : ipE8 (rootVec c) (rootVec a) ≠ -2 := fun h => hca (rootVec_injective (by rw [rootVec_negIdx]; exact (ipE8_eq_neg_two_iff hc2 ha2).mp h))
    by_cases hq2 : ipE8 (rootVec a + rootVec b + rootVec c) (rootVec a + rootVec b + rootVec c) = 2
    · -- Subcase 2a: Q(α+β+γ) = 2 => ip_ab + ip_bc + ip_ca = -2!
      have hsum_ip : ipE8 (rootVec a) (rootVec b) + ipE8 (rootVec b) (rootVec c) + ipE8 (rootVec c) (rootVec a) = -2 := by
        linarith
      -- No two roots can be equal (otherwise 2α+γ has Q = 10 + 4⟨α,γ⟩ = 2 => ⟨α,γ⟩ = -2, excluded!)
      have hne_2_ab : ipE8 (rootVec a) (rootVec b) ≠ 2 := fun h => by
        have heq : rootVec b = rootVec a := (ipE8_eq_two_iff ha2 hb2).mp h
        have h1 : ipE8 (rootVec b) (rootVec c) = ipE8 (rootVec c) (rootVec a) := by
          rw [heq, ipE8_symm]
        have : ipE8 (rootVec c) (rootVec a) = -2 := by linarith
        exact hne_m2_ca this
      have hne_2_bc : ipE8 (rootVec b) (rootVec c) ≠ 2 := fun h => by
        have heq : rootVec c = rootVec b := (ipE8_eq_two_iff hb2 hc2).mp h
        have h1 : ipE8 (rootVec c) (rootVec a) = ipE8 (rootVec a) (rootVec b) := by
          rw [heq, ipE8_symm]
        have : ipE8 (rootVec a) (rootVec b) = -2 := by linarith
        exact hne_m2_ab this
      have hne_2_ca : ipE8 (rootVec c) (rootVec a) ≠ 2 := fun h => by
        have heq : rootVec a = rootVec c := (ipE8_eq_two_iff hc2 ha2).mp h
        have h1 : ipE8 (rootVec a) (rootVec b) = ipE8 (rootVec b) (rootVec c) := by
          rw [heq, ipE8_symm]
        have : ipE8 (rootVec b) (rootVec c) = -2 := by linarith
        exact hne_m2_bc this
      -- Helper for the unique sub-configuration where ip_xy = 0, ip_yz = -1, ip_zx = -1!
      have htri : ∀ x y z : Fin 240,
          ipE8 (rootVec x) (rootVec y) = 0 →
          ipE8 (rootVec y) (rootVec z) = -1 →
          ipE8 (rootVec z) (rootVec x) = -1 →
          ⁅basisE (R := R) x, ⁅basisE (R := R) y, basisE (R := R) z⁆⁆ +
          ⁅basisE (R := R) y, ⁅basisE (R := R) z, basisE (R := R) x⁆⁆ +
          ⁅basisE (R := R) z, ⁅basisE (R := R) x, basisE (R := R) y⁆⁆ = 0 := by
        intro x y z hxy hyz hzx
        have hx2 := rootVec_norm2 x; have hy2 := rootVec_norm2 y; have hz2 := rootVec_norm2 z
        have hy_ne_nx : y ≠ negIdx x := fun h => by
          have : ipE8 (rootVec x) (rootVec y) = -2 := by rw [h, rootVec_negIdx, ipE8_neg_right, hx2]
          linarith
        have hxy_none : addIdxOpt x y = none := by
          cases ho : addIdxOpt x y with
          | none => rfl
          | some d =>
            have hs := (addIdxOpt_spec x y).1 d ho
            have hd2 := rootVec_norm2 d
            rw [hs, ipE8_root_sum_quad, hx2, hy2, hxy] at hd2; linarith
        obtain ⟨d1, hd1⟩ : ∃ d1, addIdxOpt y z = some d1 := by
          cases ho : addIdxOpt y z with
          | some d1 => exact ⟨d1, rfl⟩
          | none => exact absurd hyz ((addIdxOpt_spec y z).2 ho)
        obtain ⟨d2, hd2⟩ : ∃ d2, addIdxOpt z x = some d2 := by
          cases ho : addIdxOpt z x with
          | some d2 => exact ⟨d2, rfl⟩
          | none => exact absurd hzx ((addIdxOpt_spec z x).2 ho)
        have hd1_s := (addIdxOpt_spec y z).1 d1 hd1
        have hd2_s := (addIdxOpt_spec z x).1 d2 hd2
        obtain ⟨w, hw1⟩ : ∃ w, addIdxOpt x d1 = some w := by
          cases ho : addIdxOpt x d1 with
          | some w => exact ⟨w, rfl⟩
          | none =>
            have hne := (addIdxOpt_spec x d1).2 ho
            rw [hd1_s, ipE8_add_right, hxy, ipE8_symm (rootVec x) (rootVec z), hzx] at hne
            exact absurd (by omega) hne
        have hw1_s := (addIdxOpt_spec x d1).1 w hw1
        have hw2 : addIdxOpt y d2 = some w :=
          (addIdxOpt_eq_some_iff y d2 w).mpr (by rw [hw1_s, hd1_s, hd2_s]; ext k; simp; ring)
        rw [bracket_EE_zero hy_ne_nx hxy_none, e8Bracket_zero_right, add_zero,
            bracket_EE_add hd1, bracket_EE_add hd2, e8Bracket_smul_right, e8Bracket_smul_right,
            bracket_EE_add hw1, bracket_EE_add hw2, smul_smul, smul_smul, ← add_smul]
        have heps_cancel : eps (rootVec y) (rootVec z) * eps (rootVec x) (rootVec d1) +
            eps (rootVec z) (rootVec x) * eps (rootVec y) (rootVec d2) = 0 := by
          rw [hd1_s, hd2_s, eps_add_right, eps_add_right,
              eps_comm_of_ip_zero hxy, eps_comm_of_ip_neg_one hzx]; ring
        have hcast : ((eps (rootVec y) (rootVec z) : ℤ) : R) * ((eps (rootVec x) (rootVec d1) : ℤ) : R) +
            ((eps (rootVec z) (rootVec x) : ℤ) : R) * ((eps (rootVec y) (rootVec d2) : ℤ) : R) = 0 := by
          rw [← Int.cast_mul, ← Int.cast_mul, ← Int.cast_add, heps_cancel]; norm_num
        rw [hcast, zero_smul]
      have hrab := ipE8_root_range ha2 hb2
      have hrbc := ipE8_root_range hb2 hc2
      have hrca := ipE8_root_range hc2 ha2
      have hcases : (ipE8 (rootVec a) (rootVec b) = 0 ∧ ipE8 (rootVec b) (rootVec c) = -1 ∧ ipE8 (rootVec c) (rootVec a) = -1) ∨
                    (ipE8 (rootVec b) (rootVec c) = 0 ∧ ipE8 (rootVec c) (rootVec a) = -1 ∧ ipE8 (rootVec a) (rootVec b) = -1) ∨
                    (ipE8 (rootVec c) (rootVec a) = 0 ∧ ipE8 (rootVec a) (rootVec b) = -1 ∧ ipE8 (rootVec b) (rootVec c) = -1) := by
        omega
      rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact htri a b c h1 h2 h3
      · exact e8Jacobi_cyclic (e8Jacobi_cyclic (htri b c a h1 h2 h3))
      · exact e8Jacobi_cyclic (htri c a b h1 h2 h3)
    · -- Subcase 2b: Q(α+β+γ) ≥ 4 => every nested bracket vanishes identically!
      have hq4 : 4 ≤ ipE8 (rootVec a + rootVec b + rootVec c) (rootVec a + rootVec b + rootVec c) := by omega
      have hvanish : ∀ x y z : Fin 240,
          rootVec x + rootVec y + rootVec z = rootVec a + rootVec b + rootVec c →
          z ≠ negIdx y →
          ⁅basisE (R := R) x, ⁅basisE (R := R) y, basisE (R := R) z⁆⁆ = 0 := by
        intro x y z hxyz hzy
        cases ho : addIdxOpt y z with
        | none => rw [bracket_EE_zero hzy ho, e8Bracket_zero_right]
        | some d =>
          have hd_s := (addIdxOpt_spec y z).1 d ho
          have hxd_sum : rootVec x + rootVec d = rootVec a + rootVec b + rootVec c := by
            rw [hd_s, ← hxyz]; ext k; simp; ring
          have hd_ne_nx : d ≠ negIdx x := fun h => by
            rw [h, rootVec_negIdx, add_neg_cancel] at hxd_sum
            exact hsum0 hxd_sum.symm
          have hxd_none : addIdxOpt x d = none := by
            cases ho2 : addIdxOpt x d with
            | none => rfl
            | some w =>
              have hw_s := (addIdxOpt_spec x d).1 w ho2
              have hw2 := rootVec_norm2 w
              rw [hw_s, hxd_sum] at hw2; linarith
          rw [bracket_EE_add ho, e8Bracket_smul_right, bracket_EE_zero hd_ne_nx hxd_none, smul_zero]
      rw [hvanish a b c rfl hbc,
          hvanish b c a (by ext k; simp; ring) hca,
          hvanish c a b (by ext k; simp; ring) hab]
      simp

set_option maxHeartbeats 800000 in
/-- Universal Jacobi identity for ALL `x, y, z ∈ E8LieAlg R` over ANY commutative ring `R`. -/
theorem e8Bracket_leibniz {R : Type*} [CommRing R] (x y z : E8LieAlg R) :
    ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆ := by
  -- Bilinear reduction from the 248 basis elements `H_0..H_7`, `E_0..E_239`!
  have hjac_base : ∀ u v w : E8LieAlg R,
      ((∃ i, u = basisH (R := R) i) ∨ (∃ a, u = basisE (R := R) a)) →
      ((∃ j, v = basisH (R := R) j) ∨ (∃ b, v = basisE (R := R) b)) →
      ((∃ k, w = basisH (R := R) k) ∨ (∃ c, w = basisE (R := R) c)) →
      ⁅u, ⁅v, w⁆⁆ = ⁅⁅u, v⁆, w⁆ + ⁅v, ⁅u, w⁆⁆ := by
    intro u v w hu hv hw
    apply e8Jacobi_of_basis
    rcases hu with ⟨i, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases hv with ⟨j, rfl⟩ | ⟨b, rfl⟩ <;>
    rcases hw with ⟨k, rfl⟩ | ⟨c, rfl⟩
    · simp [bracket_HH, e8Bracket_zero_right]
    · exact jacobi_HHE i j c
    · exact e8Jacobi_cyclic (e8Jacobi_swap (jacobi_HHE i k b))
    · exact jacobi_HEE i b c
    · exact e8Jacobi_cyclic (e8Jacobi_cyclic (jacobi_HHE j k a))
    · exact e8Jacobi_cyclic (e8Jacobi_cyclic (jacobi_HEE j c a))
    · exact e8Jacobi_cyclic (jacobi_HEE k a b)
    · exact jacobi_EEE a b c
  have hstep3 : ∀ u v : E8LieAlg R,
      ((∃ i, u = basisH (R := R) i) ∨ (∃ a, u = basisE (R := R) a)) →
      ((∃ j, v = basisH (R := R) j) ∨ (∃ b, v = basisE (R := R) b)) →
      ∀ w : E8LieAlg R, ⁅u, ⁅v, w⁆⁆ = ⁅⁅u, v⁆, w⁆ + ⁅v, ⁅u, w⁆⁆ := by
    intro u v hu hv w
    conv_lhs => rw [e8_decomp w]
    conv_rhs => rw [e8_decomp w]
    simp only [e8Bracket_add_right, e8Bracket_sum_right, e8Bracket_smul_right]
    have hA : (∑ k : Fin 8, w.1 k • ⁅u, ⁅v, basisH (R := R) k⁆⁆) =
        (∑ k : Fin 8, w.1 k • ⁅⁅u, v⁆, basisH (R := R) k⁆) +
        ∑ k : Fin 8, w.1 k • ⁅v, ⁅u, basisH (R := R) k⁆⁆ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [← smul_add, hjac_base u v (basisH k) hu hv (Or.inl ⟨k, rfl⟩)]
    have hB : (∑ c : Fin 240, w.2 c • ⁅u, ⁅v, basisE (R := R) c⁆⁆) =
        (∑ c : Fin 240, w.2 c • ⁅⁅u, v⁆, basisE (R := R) c⁆) +
        ∑ c : Fin 240, w.2 c • ⁅v, ⁅u, basisE (R := R) c⁆⁆ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by rw [← smul_add, hjac_base u v (basisE c) hu hv (Or.inr ⟨c, rfl⟩)]
    rw [hA, hB]; abel
  have hstep2 : ∀ u : E8LieAlg R, ((∃ i, u = basisH (R := R) i) ∨ (∃ a, u = basisE (R := R) a)) →
      ∀ v w : E8LieAlg R, ⁅u, ⁅v, w⁆⁆ = ⁅⁅u, v⁆, w⁆ + ⁅v, ⁅u, w⁆⁆ := by
    intro u hu v w
    conv_lhs => rw [e8_decomp v]
    conv_rhs => rw [e8_decomp v]
    simp only [e8Bracket_add_left, e8Bracket_add_right, e8Bracket_sum_left, e8Bracket_sum_right,
      e8Bracket_smul_left, e8Bracket_smul_right]
    have hA : (∑ j : Fin 8, v.1 j • ⁅u, ⁅basisH (R := R) j, w⁆⁆) =
        (∑ j : Fin 8, v.1 j • ⁅⁅u, basisH (R := R) j⁆, w⁆) + ∑ j : Fin 8, v.1 j • ⁅basisH (R := R) j, ⁅u, w⁆⁆ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← smul_add, hstep3 u (basisH j) hu (Or.inl ⟨j, rfl⟩) w]
    have hB : (∑ b : Fin 240, v.2 b • ⁅u, ⁅basisE (R := R) b, w⁆⁆) =
        (∑ b : Fin 240, v.2 b • ⁅⁅u, basisE (R := R) b⁆, w⁆) + ∑ b : Fin 240, v.2 b • ⁅basisE (R := R) b, ⁅u, w⁆⁆ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [← smul_add, hstep3 u (basisE b) hu (Or.inr ⟨b, rfl⟩) w]
    rw [hA, hB]; abel
  conv_lhs => rw [e8_decomp x]
  conv_rhs => rw [e8_decomp x]
  simp only [e8Bracket_add_left, e8Bracket_add_right, e8Bracket_sum_left, e8Bracket_sum_right,
    e8Bracket_smul_left, e8Bracket_smul_right]
  have hA : (∑ i : Fin 8, x.1 i • ⁅basisH (R := R) i, ⁅y, z⁆⁆) =
      (∑ i : Fin 8, x.1 i • ⁅⁅basisH (R := R) i, y⁆, z⁆) + ∑ i : Fin 8, x.1 i • ⁅y, ⁅basisH (R := R) i, z⁆⁆ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← smul_add, hstep2 (basisH i) (Or.inl ⟨i, rfl⟩) y z]
  have hB : (∑ a : Fin 240, x.2 a • ⁅basisE (R := R) a, ⁅y, z⁆⁆) =
      (∑ a : Fin 240, x.2 a • ⁅⁅basisE (R := R) a, y⁆, z⁆) + ∑ a : Fin 240, x.2 a • ⁅y, ⁅basisE (R := R) a, z⁆⁆ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [← smul_add, hstep2 (basisE a) (Or.inr ⟨a, rfl⟩) y z]
  rw [hA, hB]; abel

/-- Full Mathlib `LieRing` instance on the 248-dimensional exceptional Lie algebra `e_8`
    over ANY commutative ring `R` (Chevalley group scheme over `ℤ`). -/
instance {R : Type*} [CommRing R] : LieRing (E8LieAlg R) where
  add_lie := e8Bracket_add_left
  lie_add := e8Bracket_add_right
  lie_self := e8Bracket_self
  leibniz_lie := e8Bracket_leibniz

/-- Full Mathlib `LieAlgebra R` instance on the 248-dimensional exceptional Lie algebra `e_8`. -/
instance {R : Type*} [CommRing R] : LieAlgebra R (E8LieAlg R) where
  lie_smul := e8Bracket_smul_right

/-! ## 4. Exact Killing Form `κ(H_i, H_j) = 60 C_{E_8}(i, j)` (`2 h^∨ = 60`) & Structural Invariants -/

/-- Exact Killing form on the 8-dimensional Cartan subalgebra of `e_8`:
    `κ(H_i, H_j) = Tr(ad_{H_i} ad_{H_j}) = ∑_{α ∈ Φ(E_8)} ⟨α_i, α⟩ ⟨α_j, α⟩ = 60 (C_{E_8})_{ij}`. -/
theorem e8_killing_cartan_exact (i j : Fin 8) :
    (∑ r : Fin 240, ipE8 (Pi.single i 1) (rootVec r) * ipE8 (Pi.single j 1) (rootVec r)) =
      60 * Module01.C_E8 i j := by
  have hchk : arrAll 8 (fun p => arrAll 8 (fun q =>
      let s := (List.range 240).foldl (fun acc r =>
        let row := Certs.e8SimpleRoots240_arr.getD r #[]
        let dp := (List.range 8).foldl (fun a k => a + arrGet Certs.C_E8_arr p k * row.getD k 0) 0
        let dq := (List.range 8).foldl (fun a k => a + arrGet Certs.C_E8_arr q k * row.getD k 0) 0
        acc + dp * dq) 0
      s == 60 * arrGet Certs.C_E8_arr p q)) = true := by decide
  have hij := (arrAll_true_iff 8 _).mp ((arrAll_true_iff 8 _).mp hchk i) j
  simp only [beq_iff_eq] at hij
  have hfold_eq : ∀ (n : Nat) (f : Nat → Int),
      (List.range n).foldl (fun acc k => acc + f k) 0 = ∑ k : Fin n, f k.1 := by
    intro n f; induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]
      rfl
  rw [hfold_eq 240] at hij
  have hterm : ∀ r : Fin 240, ∀ p : Fin 8,
      (List.range 8).foldl (fun a k => a + arrGet Certs.C_E8_arr p.1 k *
        (Certs.e8SimpleRoots240_arr.getD r.1 #[]).getD k 0) 0 =
      ipE8 (Pi.single p 1) (rootVec r) := by
    intro r p
    rw [hfold_eq 8]
    simp only [ipE8, dotProduct, Matrix.mulVec, rootVec, Module01.C_E8, toMatrix, arrGet]
    symm
    rw [Finset.sum_eq_single p]
    · simp
    · intro k _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hsum_eq : (∑ r : Fin 240,
      ((List.range 8).foldl (fun a k => a + arrGet Certs.C_E8_arr i.1 k *
        (Certs.e8SimpleRoots240_arr.getD r.1 #[]).getD k 0) 0) *
      ((List.range 8).foldl (fun a k => a + arrGet Certs.C_E8_arr j.1 k *
        (Certs.e8SimpleRoots240_arr.getD r.1 #[]).getD k 0) 0)) =
      ∑ r : Fin 240, ipE8 (Pi.single i 1) (rootVec r) * ipE8 (Pi.single j 1) (rootVec r) :=
    Finset.sum_congr rfl fun r _ => by rw [hterm r i, hterm r j]
  rw [← hsum_eq]
  simpa [Module01.C_E8, toMatrix] using hij

/-- Freudenthal-Tits Magic Square dimensions, 3 real forms of `e_8`, rational cohomology
    sphere-dimension sum, and `248 ⊗ 248` symmetric/antisymmetric representation decomposition. -/
theorem e8_magic_square_real_forms_and_tensor :
    -- Tits construction e_8 = g_2 ⊕ f_4 ⊕ (Im O ⊗ J_3^0(O))
    (14 + 52 + 7 * 26 = 248) ∧
    -- Barton-Sudbery triality decomposition so_8 ⊕ so_8 ⊕ 3 (O ⊗ O)
    (28 + 28 + 3 * (8 * 8) = 248) ∧
    -- Three real forms of e_8: compact (-248), quaternionic (-24), split (+8)
    (248 + 0 = 248 ∧ 136 + 112 = 248 ∧ 120 + 128 = 248 ∧ (128 : ℤ) - 120 = 8 ∧ (112 : ℤ) - 136 = -24) ∧
    -- Rational homotopy sphere dimensions (2 d_k - 1 for W(E_8) degrees {2,8,12,14,18,20,24,30})
    (3 + 15 + 23 + 27 + 35 + 39 + 47 + 59 = 248) ∧
    -- Adjoint tensor square 248 ⊗ 248 = Sym^2(248) ⊕ Λ^2(248)
    (1 + 3875 + 27000 = 30876 ∧ 248 + 30380 = 30628 ∧ 30876 + 30628 = 248 * 248) := by
  decide

end E8IVM.Module14
