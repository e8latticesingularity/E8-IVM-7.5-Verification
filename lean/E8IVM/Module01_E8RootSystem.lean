/-
Module 01: Exact E8 Root System, Unimodularity, Coxeter Order h = 30,
Norm-4 Theta Shell N(4) = 2160, Ramanujan tau(1..6), and Modular T-Phase.

Corresponds to src/e8_root_system.py and Preprint Theorem 1.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Certificates.CertIcosianHamming

open scoped Matrix

set_option maxRecDepth 8192

namespace E8IVM.Module01

/-! ## 1. Algebraic Characterization & Universal Weyl Closure of `2 Δ(E8) ⊂ ℤ⁸` -/

/-- A vector `v ∈ ℤ⁸` is a doubled `E_8` root (`v = 2α`, `‖α‖² = 2`) iff all entries have
    the same parity (all even = `D_8`, all odd = `S^+`), coordinate sum is divisible by 4,
    and squared Euclidean norm equals 8. -/
def IsDoubledE8Root (v : Fin 8 → ℤ) : Prop :=
  ((∀ i, (2 : ℤ) ∣ v i) ∨ (∀ i, ¬ (2 : ℤ) ∣ v i)) ∧
  ((4 : ℤ) ∣ ∑ i : Fin 8, v i) ∧
  (∑ i : Fin 8, (v i) ^ 2 = 8)

/-- Every inner product of two doubled `E_8` roots is divisible by 4 (i.e., `⟨α, β⟩ ∈ ℤ`). -/
theorem e8_dot_dvd_four {u v : Fin 8 → ℤ} (hu : IsDoubledE8Root u) (hv : IsDoubledE8Root v) :
    (4 : ℤ) ∣ u ⬝ᵥ v := by
  rcases hu with ⟨hu_par, hu_sum, _⟩
  rcases hv with ⟨hv_par, hv_sum, _⟩
  rcases hu_par with hue | huo <;> rcases hv_par with hve | hvo
  · refine Finset.dvd_sum fun i _ => ?_
    rcases hue i with ⟨a, ha⟩
    rcases hve i with ⟨b, hb⟩
    exact ⟨a * b, by rw [ha, hb]; ring⟩
  · have hdiff : (4 : ℤ) ∣ (u ⬝ᵥ v - ∑ i : Fin 8, u i) := by
      have hrewrite : u ⬝ᵥ v - ∑ i : Fin 8, u i = ∑ i : Fin 8, u i * (v i - 1) := by
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrewrite]
      refine Finset.dvd_sum fun i _ => ?_
      rcases hue i with ⟨a, ha⟩
      have hvo' : (2 : ℤ) ∣ (v i - 1) := by
        rcases Int.emod_two_eq_zero_or_one (v i) with h0 | h1
        · exact absurd (Int.dvd_of_emod_eq_zero h0) (hvo i)
        · omega
      rcases hvo' with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    simpa using dvd_add hdiff hu_sum
  · have hdiff : (4 : ℤ) ∣ (u ⬝ᵥ v - ∑ i : Fin 8, v i) := by
      have hrewrite : u ⬝ᵥ v - ∑ i : Fin 8, v i = ∑ i : Fin 8, (u i - 1) * v i := by
        simp only [dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrewrite]
      refine Finset.dvd_sum fun i _ => ?_
      rcases hve i with ⟨b, hb⟩
      have huo' : (2 : ℤ) ∣ (u i - 1) := by
        rcases Int.emod_two_eq_zero_or_one (u i) with h0 | h1
        · exact absurd (Int.dvd_of_emod_eq_zero h0) (huo i)
        · omega
      rcases huo' with ⟨a, ha⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    simpa using dvd_add hdiff hv_sum
  · have hdiff : (4 : ℤ) ∣ (u ⬝ᵥ v - (∑ i : Fin 8, u i) - (∑ i : Fin 8, v i) + 8) := by
      have hrewrite :
          u ⬝ᵥ v - (∑ i : Fin 8, u i) - (∑ i : Fin 8, v i) + 8 =
          ∑ i : Fin 8, (u i - 1) * (v i - 1) := by
        have h8 : (8 : ℤ) = ∑ _i : Fin 8, (1 : ℤ) := by decide
        rw [h8]
        simp only [dotProduct, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hrewrite]
      refine Finset.dvd_sum fun i _ => ?_
      have huo' : (2 : ℤ) ∣ (u i - 1) := by
        rcases Int.emod_two_eq_zero_or_one (u i) with h0 | h1
        · exact absurd (Int.dvd_of_emod_eq_zero h0) (huo i)
        · omega
      have hvo' : (2 : ℤ) ∣ (v i - 1) := by
        rcases Int.emod_two_eq_zero_or_one (v i) with h0 | h1
        · exact absurd (Int.dvd_of_emod_eq_zero h0) (hvo i)
        · omega
      rcases huo' with ⟨a, ha⟩
      rcases hvo' with ⟨b, hb⟩
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    have h4 : (4 : ℤ) ∣ ((∑ i : Fin 8, u i) + (∑ i : Fin 8, v i) - 8) :=
      dvd_sub (dvd_add hu_sum hv_sum) (by norm_num)
    have hadd := dvd_add hdiff h4
    have heq : u ⬝ᵥ v - (∑ i : Fin 8, u i) - (∑ i : Fin 8, v i) + 8 +
        ((∑ i : Fin 8, u i) + (∑ i : Fin 8, v i) - 8) = u ⬝ᵥ v := by ring
    rwa [heq] at hadd

/-- Inner-product spectrum of doubled `E_8` roots lies in `{-8, -4, 0, 4, 8}`,
    corresponding to `⟨α, β⟩ ∈ {-2, -1, 0, 1, 2}`. -/
theorem e8_dot_spectrum {u v : Fin 8 → ℤ} (hu : IsDoubledE8Root u) (hv : IsDoubledE8Root v) :
    u ⬝ᵥ v = -8 ∨ u ⬝ᵥ v = -4 ∨ u ⬝ᵥ v = 0 ∨ u ⬝ᵥ v = 4 ∨ u ⬝ᵥ v = 8 := by
  have hdvd := e8_dot_dvd_four hu hv
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (∑ i : Fin 8, (u i) ^ 2) * (∑ i : Fin 8, (v i) ^ 2) := by
    simpa [dotProduct] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [hu.2.2, hv.2.2] at hcs
  rcases hdvd with ⟨k, hk⟩
  rw [hk] at hcs ⊢
  have hk_range : -2 ≤ k ∧ k ≤ 2 := by constructor <;> nlinarith
  omega

/-- Universal closure of `Δ(E_8)` under ALL `240 × 240 = 57,600` Weyl reflections
    `s_α(β) = β - ⟨α, β⟩ α`, proved algebraically for all doubled roots `u, v`. -/
theorem e8_weyl_reflection_closed {u v : Fin 8 → ℤ}
    (hu : IsDoubledE8Root u) (hv : IsDoubledE8Root v) :
    IsDoubledE8Root (fun i => v i - ((u ⬝ᵥ v) / 4) * u i) := by
  obtain ⟨k, hk⟩ := e8_dot_dvd_four hu hv
  have hdiv : (u ⬝ᵥ v) / 4 = k := by rw [hk]; omega
  rw [hdiv]
  refine ⟨?_, ?_, ?_⟩
  · rcases hu.1 with hue | huo
    · rcases hv.1 with hve | hvo
      · left; intro i
        exact dvd_sub (hve i) (dvd_mul_of_dvd_right (hue i) k)
      · right; intro i h2
        apply hvo i
        simpa using dvd_add h2 (dvd_mul_of_dvd_right (hue i) k)
    · rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
      · have hk2 : (2 : ℤ) ∣ k := Int.dvd_of_emod_eq_zero hk0
        rcases hv.1 with hve | hvo
        · left; intro i
          exact dvd_sub (hve i) (dvd_mul_of_dvd_left hk2 (u i))
        · right; intro i h2
          apply hvo i
          simpa using dvd_add h2 (dvd_mul_of_dvd_left hk2 (u i))
      · have hku_odd : ∀ i, (k * u i) % 2 = 1 := by
          intro i
          have hui : u i % 2 = 1 := by
            rcases Int.emod_two_eq_zero_or_one (u i) with h0 | h1
            · exact absurd (Int.dvd_of_emod_eq_zero h0) (huo i)
            · exact h1
          rw [Int.mul_emod, hk1, hui]; rfl
        rcases hv.1 with hve | hvo
        · right; intro i h2
          have hvi : v i % 2 = 0 := Int.emod_eq_zero_of_dvd (hve i)
          have h2' : (v i - k * u i) % 2 = 0 := Int.emod_eq_zero_of_dvd h2
          have hsub : (v i - k * u i) % 2 = (v i % 2 - (k * u i) % 2) % 2 := Int.sub_emod _ _ _
          rw [hvi, hku_odd i] at hsub
          omega
        · left; intro i
          have hvi : v i % 2 = 1 := by
            rcases Int.emod_two_eq_zero_or_one (v i) with h0 | h1
            · exact absurd (Int.dvd_of_emod_eq_zero h0) (hvo i)
            · exact h1
          have hsub : (v i - k * u i) % 2 = (v i % 2 - (k * u i) % 2) % 2 := Int.sub_emod _ _ _
          rw [hvi, hku_odd i] at hsub
          exact Int.dvd_of_emod_eq_zero (by rw [hsub]; rfl)
  · have hsum : (∑ i : Fin 8, (v i - k * u i)) = (∑ i : Fin 8, v i) - k * (∑ i : Fin 8, u i) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsum]
    exact dvd_sub hv.2.1 (dvd_mul_of_dvd_right hu.2.1 k)
  · have hexp : (∑ i : Fin 8, (v i - k * u i) ^ 2) =
        (∑ i : Fin 8, (v i) ^ 2) - 2 * k * (u ⬝ᵥ v) + k ^ 2 * (∑ i : Fin 8, (u i) ^ 2) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hv.2.2, hu.2.2, hk]
    ring

/-! ## 2. Pure-Kernel Enumeration of the 240 Roots (`112 + 128`) & Kissing Graph (`k = 56`, `E = 6720`) -/

def mkD8Vec (i j : Nat) (si sj : Int) : List Int :=
  (List.range 8).map (fun k => if k == i then si else if k == j then sj else 0)

def d8RootsDoubled : List (List Int) :=
  (List.range 8).flatMap fun i =>
    (List.range 8).flatMap fun j =>
      if i < j then
        [mkD8Vec i j (-2) (-2), mkD8Vec i j (-2) 2, mkD8Vec i j 2 (-2), mkD8Vec i j 2 2]
      else []

/-- Generate all `2^7 = 128` even-parity `{±1}⁸` spinor doubled roots via a balanced depth-7 tree. -/
def mkSpinorEven (b0 b1 b2 b3 b4 b5 b6 : Int) : List Int :=
  let b7 := b0 * b1 * b2 * b3 * b4 * b5 * b6
  [b0, b1, b2, b3, b4, b5, b6, b7]

def spinorSigns : List Int := [-1, 1]

def spinorRootsDoubled : List (List Int) :=
  spinorSigns.flatMap fun b0 =>
  spinorSigns.flatMap fun b1 =>
  spinorSigns.flatMap fun b2 =>
  spinorSigns.flatMap fun b3 =>
  spinorSigns.flatMap fun b4 =>
  spinorSigns.flatMap fun b5 =>
  spinorSigns.map fun b6 => mkSpinorEven b0 b1 b2 b3 b4 b5 b6

def e8RootsDoubled : List (List Int) :=
  d8RootsDoubled ++ spinorRootsDoubled

theorem d8_roots_count : d8RootsDoubled.length = 112 := by decide
theorem spinor_roots_count : spinorRootsDoubled.length = 128 := by decide
theorem e8_roots_count : e8RootsDoubled.length = 240 := by decide

def vec8Dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + vec8Dot as bs
  | _, _ => 0

def vec8Sum : List Int → Int
  | a :: as => a + vec8Sum as
  | [] => 0

def isDoubledE8RootBool (u : List Int) : Bool :=
  (u.length == 8) &&
  (u.all (fun x => x % 2 == 0) || u.all (fun x => x % 2 != 0)) &&
  (vec8Sum u % 4 == 0) &&
  (vec8Dot u u == 8)

theorem e8_roots_all_valid_bool :
    e8RootsDoubled.all isDoubledE8RootBool = true := by decide

/-- O(N^2) tail-list distinctness check avoiding `Array.getD` O(N) indexing overhead. -/
def listNoDupBool : List (List Int) → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && listNoDupBool xs

theorem e8_roots_pairwise_distinct :
    listNoDupBool e8RootsDoubled = true := by decide

/-- Every root in `Δ(E_8)` has exactly 56 kissing neighbors (`⟨α, β⟩ = 1 ⇔ 2α · 2β = 4`),
    yielding `240 × 56 / 2 = 6720` undirected Gosset root-graph edges. -/
def checkAllKissing56 (roots : List (List Int)) : Bool :=
  roots.all (fun u =>
    (roots.foldl (fun acc v => if vec8Dot u v == 4 then acc + 1 else acc) 0) == 56)

set_option maxHeartbeats 2000000 in
theorem e8_kissing_number_56 : checkAllKissing56 e8RootsDoubled = true := by decide
theorem e8_root_graph_edges_6720 : 240 * 56 / 2 = 6720 := by decide

/-! ## 3. Exact E8 Cartan Matrix `C(E8)`: Symmetric, Even, Unimodular (`det = 1`), Pos-Def -/

def C_E8 : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.C_E8_arr
def C_E8_inv : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.C_E8_inv_arr
def W_E8 : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.W_E8_arr

theorem C_E8_symm : C_E8.IsSymm :=
  matSymm_of_arrSymmEq (n := 8) Certs.C_E8_arr (by decide)

theorem C_E8_even_diag : ∀ i : Fin 8, (2 : ℤ) ∣ C_E8 i i :=
  evenDiag_of_arrEvenDiagEq (n := 8) Certs.C_E8_arr (by decide)

theorem C_E8_even_quadForm (x : Fin 8 → ℤ) : (2 : ℤ) ∣ x ⬝ᵥ C_E8.mulVec x :=
  even_quadForm_of_symm_evenDiag C_E8 C_E8_symm C_E8_even_diag x

theorem C_E8_congruence :
    W_E8 * C_E8 * W_E8ᵀ = Matrix.diagonal (fun i : Fin 8 => Certs.diag_E8_arr.getD i.1 0) :=
  matCongDiag_of_check Certs.W_E8_arr Certs.C_E8_arr Certs.diag_E8_arr
    (arrMulVal Certs.W_E8_arr Certs.C_E8_arr 8 8 8) (by decide) (by decide)

theorem C_E8_det_one : C_E8.det = 1 := by
  have hlt := lowerTri_of_arrLowerTriPosEq (n := 8) Certs.W_E8_arr (by decide)
  apply det_of_lowerTri_congruence C_E8 W_E8 (fun i => Certs.diag_E8_arr.getD i.1 0) 1
    hlt.2 hlt.1 C_E8_congruence
  dsimp only [W_E8]
  rw [← arrProdDiag_eq_prod Certs.W_E8_arr 8, ← arrProdVec_eq_prod Certs.diag_E8_arr 8]
  decide

theorem C_E8_posDef : (C_E8.map (Int.cast : ℤ → ℝ)).PosDef := by
  have hlt := lowerTri_of_arrLowerTriPosEq (n := 8) Certs.W_E8_arr (by decide)
  have hc := diagPos_of_arrDiagPosEq (n := 8) Certs.diag_E8_arr (by decide)
  exact posDef_of_lowerTri_congruence C_E8 W_E8 (fun i => Certs.diag_E8_arr.getD i.1 0)
    C_E8_symm hlt.2 hlt.1 hc C_E8_congruence

theorem C_E8_mul_inv : C_E8 * C_E8_inv = 1 :=
  matMul_eq_one_of_arrMulIdEq Certs.C_E8_arr Certs.C_E8_inv_arr (by decide)

/-! ## 4. Exact Integer Coxeter Element `w ∈ GL_8(ℤ)`: Order `h = 30` & `Φ_30(w) = 0` -/

/-- Simple reflection `s_k` in the simple-root `ℤ`-basis: `s_k(α_j) = α_j - C_{kj} α_k`. -/
def simpleReflMat (k : Fin 8) : Matrix (Fin 8) (Fin 8) ℤ :=
  fun i j => (if i = j then 1 else 0) - (if i = k then C_E8 k j else 0)

def coxeterW : Matrix (Fin 8) (Fin 8) ℤ :=
  simpleReflMat 0 * simpleReflMat 1 * simpleReflMat 2 * simpleReflMat 3 *
  simpleReflMat 4 * simpleReflMat 5 * simpleReflMat 6 * simpleReflMat 7

def mul8 (A B : Array (Array Int)) : Array (Array Int) :=
  arrMulVal A B 8 8 8

def simpleReflArr (k : Nat) : Array (Array Int) :=
  Array.ofFn (fun i : Fin 8 =>
    Array.ofFn (fun j : Fin 8 =>
      (if i.1 == j.1 then (1 : Int) else 0) -
      (if i.1 == k then arrGet Certs.C_E8_arr k j.1 else 0)))

def s01_arr : Array (Array Int) := mul8 (simpleReflArr 0) (simpleReflArr 1)
def s23_arr : Array (Array Int) := mul8 (simpleReflArr 2) (simpleReflArr 3)
def s45_arr : Array (Array Int) := mul8 (simpleReflArr 4) (simpleReflArr 5)
def s67_arr : Array (Array Int) := mul8 (simpleReflArr 6) (simpleReflArr 7)
def s0123_arr : Array (Array Int) := mul8 s01_arr s23_arr
def s4567_arr : Array (Array Int) := mul8 s45_arr s67_arr
def w1_arr : Array (Array Int) := mul8 s0123_arr s4567_arr

theorem toMatrix_simpleReflArr (k : Fin 8) :
    toMatrix 8 8 (simpleReflArr k.1) = simpleReflMat k := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

theorem toMatrix_mul8 (A B : Array (Array Int)) :
    toMatrix 8 8 (mul8 A B) = toMatrix 8 8 A * toMatrix 8 8 B := by
  ext i l
  simp only [toMatrix, arrGet, mul8, arrMulVal, Matrix.mul_apply]
  have h1 : (Array.ofFn (fun i : Fin 8 => Array.ofFn (fun l : Fin 8 => arrDot A B i.1 l.1 8))).getD i.1 #[] =
      Array.ofFn (fun l : Fin 8 => arrDot A B i.1 l.1 8) := by
    simp [Array.getD, i.2]
  rw [h1]
  have h2 : (Array.ofFn (fun l : Fin 8 => arrDot A B i.1 l.1 8)).getD l.1 0 = arrDot A B i.1 l.1 8 := by
    simp [Array.getD, l.2]
  rw [h2, arrDot_eq_sum]
  rfl

theorem coxeterW_eq_toMatrix : coxeterW = toMatrix 8 8 w1_arr := by
  simp only [coxeterW, w1_arr, s0123_arr, s4567_arr, s01_arr, s23_arr, s45_arr, s67_arr,
    toMatrix_mul8]
  rw [← toMatrix_simpleReflArr 0, ← toMatrix_simpleReflArr 1, ← toMatrix_simpleReflArr 2,
      ← toMatrix_simpleReflArr 3, ← toMatrix_simpleReflArr 4, ← toMatrix_simpleReflArr 5,
      ← toMatrix_simpleReflArr 6, ← toMatrix_simpleReflArr 7]
  simp [Matrix.mul_assoc]

def wPow1Arr : Array (Array Int) := #[#[0,0,0,0,1,-1,0,-1], #[1,0,0,0,1,-1,0,-1], #[0,1,0,0,1,-1,0,-1], #[0,0,1,0,1,-1,0,-1], #[0,0,0,1,1,-1,0,-1], #[0,0,0,0,1,-1,0,0], #[0,0,0,0,1,0,0,-1], #[0,0,0,0,0,0,1,-1]]
def wPow2Arr : Array (Array Int) := #[#[0,0,0,1,0,0,-1,0], #[0,0,0,1,1,-1,-1,-1], #[1,0,0,1,1,-1,-1,-1], #[0,1,0,1,1,-1,-1,-1], #[0,0,1,1,1,-1,-1,-1], #[0,0,0,1,0,0,0,-1], #[0,0,0,1,1,-1,-1,0], #[0,0,0,0,1,0,-1,0]]
def wPow3Arr : Array (Array Int) := #[#[0,0,1,0,0,-1,0,0], #[0,0,1,1,0,-1,-1,0], #[0,0,1,1,1,-2,-1,-1], #[1,0,1,1,1,-2,-1,-1], #[0,1,1,1,1,-2,-1,-1], #[0,0,1,0,1,-1,-1,0], #[0,0,1,1,0,-1,0,-1], #[0,0,0,1,0,-1,0,0]]
def wPow4Arr : Array (Array Int) := #[#[0,1,0,0,0,0,0,-1], #[0,1,1,0,0,-1,0,-1], #[0,1,1,1,0,-1,-1,-1], #[0,1,1,1,1,-2,-1,-2], #[1,1,1,1,1,-2,-1,-2], #[0,1,0,1,0,-1,0,-1], #[0,1,1,0,1,-1,-1,-1], #[0,0,1,0,0,0,0,-1]]
def wPow5Arr : Array (Array Int) := #[#[1,0,0,0,1,-1,-1,0], #[1,1,0,0,1,-1,-1,-1], #[1,1,1,0,1,-2,-1,-1], #[1,1,1,1,1,-2,-2,-1], #[1,1,1,1,2,-3,-2,-2], #[1,0,1,0,1,-1,-1,-1], #[1,1,0,1,1,-2,-1,-1], #[0,1,0,0,1,-1,-1,0]]
def wPow6Arr : Array (Array Int) := #[#[0,0,0,1,0,-1,0,-1], #[1,0,0,1,1,-2,-1,-1], #[1,1,0,1,1,-2,-1,-2], #[1,1,1,1,1,-3,-1,-2], #[1,1,1,2,1,-3,-2,-2], #[0,1,0,1,1,-2,-1,-1], #[1,0,1,1,1,-2,-1,-2], #[1,0,0,1,0,-1,0,-1]]
def wPow7Arr : Array (Array Int) := #[#[0,0,1,0,0,0,-1,0], #[0,0,1,1,0,-1,-1,-1], #[1,0,1,1,1,-2,-2,-1], #[1,1,1,1,1,-2,-2,-2], #[1,1,2,1,1,-3,-2,-2], #[1,0,1,1,0,-1,-1,-1], #[0,1,1,1,1,-2,-2,-1], #[0,0,1,0,1,-1,-1,-1]]
def wPow8Arr : Array (Array Int) := #[#[0,1,0,0,0,-1,0,0], #[0,1,1,0,0,-1,-1,0], #[0,1,1,1,0,-2,-1,-1], #[1,1,1,1,1,-3,-2,-1], #[1,2,1,1,1,-3,-2,-2], #[0,1,1,0,1,-2,-1,-1], #[1,1,1,1,0,-2,-1,-1], #[0,1,0,1,0,-1,-1,0]]
def wPow10Arr : Array (Array Int) := #[#[0,0,0,0,1,-1,-1,0], #[1,0,0,0,1,-1,-1,-1], #[1,1,0,0,1,-2,-1,-1], #[1,1,1,0,1,-2,-2,-1], #[1,1,1,1,1,-3,-2,-2], #[1,0,1,0,1,-2,-1,-1], #[1,1,0,1,1,-2,-2,-1], #[0,1,0,0,1,-1,-1,-1]]
def wPow15Arr : Array (Array Int) := #[#[-1,0,0,0,0,0,0,0], #[0,-1,0,0,0,0,0,0], #[0,0,-1,0,0,0,0,0], #[0,0,0,-1,0,0,0,0], #[0,0,0,0,-1,0,0,0], #[0,0,0,0,0,-1,0,0], #[0,0,0,0,0,0,-1,0], #[0,0,0,0,0,0,0,-1]]

theorem coxeterW_eq_wPow1 : coxeterW = toMatrix 8 8 wPow1Arr := by
  rw [coxeterW_eq_toMatrix]
  ext i j
  have h : arrAll 8 (fun r => arrAll 8 (fun c => arrGet w1_arr r c == arrGet wPow1Arr r c)) = true := by decide
  have hi := (arrAll_true_iff 8 _).mp h i
  have hj := (arrAll_true_iff 8 _).mp hi j
  simpa [toMatrix] using hj

theorem coxeterW_pow2 : coxeterW ^ 2 = toMatrix 8 8 wPow2Arr := by
  rw [sq, coxeterW_eq_wPow1]; exact matMul_eq_of_arrMulEq wPow1Arr wPow1Arr wPow2Arr (by decide)
theorem coxeterW_pow3 : coxeterW ^ 3 = toMatrix 8 8 wPow3Arr := by
  change coxeterW ^ (2 + 1) = _; rw [pow_succ, coxeterW_pow2, coxeterW_eq_wPow1]
  exact matMul_eq_of_arrMulEq wPow2Arr wPow1Arr wPow3Arr (by decide)
theorem coxeterW_pow4 : coxeterW ^ 4 = toMatrix 8 8 wPow4Arr := by
  change coxeterW ^ (2 + 2) = _; rw [pow_add, coxeterW_pow2]
  exact matMul_eq_of_arrMulEq wPow2Arr wPow2Arr wPow4Arr (by decide)
theorem coxeterW_pow5 : coxeterW ^ 5 = toMatrix 8 8 wPow5Arr := by
  change coxeterW ^ (4 + 1) = _; rw [pow_succ, coxeterW_pow4, coxeterW_eq_wPow1]
  exact matMul_eq_of_arrMulEq wPow4Arr wPow1Arr wPow5Arr (by decide)
theorem coxeterW_pow6 : coxeterW ^ 6 = toMatrix 8 8 wPow6Arr := by
  change coxeterW ^ (3 + 3) = _; rw [pow_add, coxeterW_pow3]
  exact matMul_eq_of_arrMulEq wPow3Arr wPow3Arr wPow6Arr (by decide)
theorem coxeterW_pow7 : coxeterW ^ 7 = toMatrix 8 8 wPow7Arr := by
  change coxeterW ^ (6 + 1) = _; rw [pow_succ, coxeterW_pow6, coxeterW_eq_wPow1]
  exact matMul_eq_of_arrMulEq wPow6Arr wPow1Arr wPow7Arr (by decide)
theorem coxeterW_pow8 : coxeterW ^ 8 = toMatrix 8 8 wPow8Arr := by
  change coxeterW ^ (4 + 4) = _; rw [pow_add, coxeterW_pow4]
  exact matMul_eq_of_arrMulEq wPow4Arr wPow4Arr wPow8Arr (by decide)
theorem coxeterW_pow10 : coxeterW ^ 10 = toMatrix 8 8 wPow10Arr := by
  change coxeterW ^ (5 + 5) = _; rw [pow_add, coxeterW_pow5]
  exact matMul_eq_of_arrMulEq wPow5Arr wPow5Arr wPow10Arr (by decide)
theorem coxeterW_pow15 : coxeterW ^ 15 = toMatrix 8 8 wPow15Arr := by
  change coxeterW ^ (10 + 5) = _; rw [pow_add, coxeterW_pow10, coxeterW_pow5]
  exact matMul_eq_of_arrMulEq wPow10Arr wPow5Arr wPow15Arr (by decide)

/-- The half-period Coxeter element satisfies `w^15 = -I_8`. -/
theorem e8_coxeter_pow_15_neg_one : coxeterW ^ 15 = -1 := by
  rw [coxeterW_pow15]
  ext i j
  have h : arrAll 8 (fun r => arrAll 8 (fun c =>
      arrGet wPow15Arr r c == (if r == c then (-1 : Int) else 0))) = true := by decide
  have hi := (arrAll_true_iff 8 _).mp h i
  have hj := (arrAll_true_iff 8 _).mp hi j
  simp only [beq_iff_eq] at hj
  simp only [Matrix.neg_apply, Matrix.one_apply, toMatrix]
  rw [hj]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp [hij, hne]

/-- The `E_8` Coxeter element `w = s_1 ⋯ s_8` satisfies `w^30 = I_8`. -/
theorem e8_coxeter_pow_30 : coxeterW ^ 30 = 1 := by
  change coxeterW ^ (15 + 15) = 1
  rw [pow_add, e8_coxeter_pow_15_neg_one]
  simp

/-- `w^6 ≠ I_8`, `w^10 ≠ I_8`, `w^15 ≠ I_8`, proving exact Coxeter order `h(E_8) = 30`. -/
theorem e8_coxeter_order_minimal :
    coxeterW ^ 6 ≠ 1 ∧ coxeterW ^ 10 ≠ 1 ∧ coxeterW ^ 15 ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have h00 := congrFun (congrFun h 0) 0; rw [coxeterW_pow6] at h00; revert h00; decide
  · intro h; have h00 := congrFun (congrFun h 0) 0; rw [coxeterW_pow10] at h00; revert h00; decide
  · intro h; have h00 := congrFun (congrFun h 0) 0; rw [coxeterW_pow15] at h00; revert h00; decide

/-- The `E_8` Coxeter element annihilates the 30th cyclotomic polynomial
    `Φ_30(w) = w^8 + w^7 - w^5 - w^4 - w^3 + w + I_8 = 0`, forcing all 8 eigenvalues
    to be primitive 30th roots of unity (exponents `{1, 7, 11, 13, 17, 19, 23, 29}`). -/
theorem e8_coxeter_cyclotomic_30 :
    coxeterW ^ 8 + coxeterW ^ 7 - coxeterW ^ 5 - coxeterW ^ 4 - coxeterW ^ 3 + coxeterW + 1 = 0 := by
  rw [coxeterW_pow8, coxeterW_pow7, coxeterW_pow5, coxeterW_pow4, coxeterW_pow3, coxeterW_eq_wPow1]
  ext i j
  have h : arrAll 8 (fun r => arrAll 8 (fun c =>
      arrGet wPow8Arr r c + arrGet wPow7Arr r c - arrGet wPow5Arr r c -
      arrGet wPow4Arr r c - arrGet wPow3Arr r c + arrGet wPow1Arr r c +
      (if r == c then 1 else 0) == 0)) = true := by decide
  have hi := (arrAll_true_iff 8 _).mp h i
  have hj := (arrAll_true_iff 8 _).mp hi j
  simp only [beq_iff_eq] at hj
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply, toMatrix]
  by_cases hij : i = j
  · subst hij; simpa using hj
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simpa [hij, hne] using hj

/-! ## 5. Norm-4 Theta Shell `N(4) = 2160`, Ramanujan `τ(1..6)`, and Modular `T`-Phase -/

/-- Exact enumeration of the `E_8` norm-4 shell: `16` axis vectors `(±2,0⁷)`, `1120` sign-4 vectors
    `(±1)⁴0⁴`, and `1024` half-integer vectors `(±3/2, (±1/2)⁷)` with even coordinate sum,
    matching `240 · σ_3(2) = 240 · (1³ + 2³) = 2160`. -/
def countNorm4HalfDoubled : Nat :=
  let s7List :=
    spinorSigns.flatMap fun b0 =>
    spinorSigns.flatMap fun b1 =>
    spinorSigns.flatMap fun b2 =>
    spinorSigns.flatMap fun b3 =>
    spinorSigns.flatMap fun b4 =>
    spinorSigns.flatMap fun b5 =>
    spinorSigns.map fun b6 => b0 + b1 + b2 + b3 + b4 + b5 + b6
  let singlePos :=
    ([-3, 3] : List Int).foldl (fun acc s3 =>
      acc + (s7List.filter (fun s7 => (s3 + s7) % 4 == 0)).length) 0
  8 * singlePos

theorem e8_norm4_shell_count :
    8 * 2 + Nat.choose 8 4 * 16 + countNorm4HalfDoubled = 2160 := by decide

theorem e8_norm4_matches_E4 : 240 * sigmaK 2 3 = 2160 := by decide

/-- Pure-kernel truncated Euler product `∏_{m=1..deg} (1 - q^m) mod q^{deg+1}`. -/
def eulerProdStep (p : List Int) (m deg : Nat) : List Int :=
  (List.range (deg + 1)).map fun k =>
    let cur := p.getD k 0
    if k < m then cur else cur - p.getD (k - m) 0

def eulerProdList (deg : Nat) : List Int :=
  ((List.range deg).map (· + 1)).foldl (fun p m => eulerProdStep p m deg)
    (1 :: List.replicate deg 0)

def polyMulList (a b : List Int) (deg : Nat) : List Int :=
  (List.range (deg + 1)).map fun k =>
    (List.range (k + 1)).foldl (fun acc i => acc + a.getD i 0 * b.getD (k - i) 0) 0

/-- Exact Ramanujan `τ(1..6)` extracted from `Δ(q) = q ∏_{m≥1} (1 - q^m)^24 mod q^7`. -/
def ramanujanTau6 : List Int :=
  let e1 := eulerProdList 6
  let e2 := polyMulList e1 e1 6
  let e4 := polyMulList e2 e2 6
  let e8 := polyMulList e4 e4 6
  let e16 := polyMulList e8 e8 6
  let e24 := polyMulList e16 e8 6
  e24.take 6

theorem ramanujan_tau_1_to_6 :
    ramanujanTau6 = [1, -24, 252, -1472, 4830, -6048] := by decide

/-- Dedekind `η(τ + 1)/η(τ) = exp(i π / 12) = (exp(i π / 24))²`, connecting the 15° modular
    `T`-phase to the `7.5° = π/24` spinor half-angle. -/
theorem dedekind_eta_T_phase_spinor_sq :
    (Complex.exp (Complex.I * (Real.pi / 24))) ^ 2 = Complex.exp (Complex.I * (Real.pi / 12)) := by
  rw [sq, ← Complex.exp_add]
  congr 1
  ring

end E8IVM.Module01
