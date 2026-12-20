/-
Module 10: Exceptional Sublattice Hierarchy (E_7, E_6, D_5, A_4, D_4⊕D_4) & Milnor 16D
Isospectral Non-Isometric Tori, Universal 8-Variable Green-Schwarz Quartic Casimir
Factorization & Zamolodchikov E_8 Ratio, E_8/2E_8 Cosets (1+120+135=256), Explicit 24D
Turyn Leech Lattice Lambda_24 (Symmetric, Even, Unimodular, Positive-Definite, AND Pure
Algebraic Rootlessness `∀ x ≠ 0, xᵀ G x ≥ 4`), Taxicab 1729 Minimality, Ramanujan Nested
Radical, and Universal Mock Theta Upper Bound `f_N(q) < 4/3`.

Corresponds to src/e8_sublattices_zamolodchikov_and_moonshine.py and Preprint Theorems 18, 19, 20, 21.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Module01_E8RootSystem
import E8IVM.Module02_H4CutAndProject
import E8IVM.Module09_GoldenInflationHammingEpstein
import E8IVM.Certificates.CertIcosianHamming
import E8IVM.Certificates.CertLeech24
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed

open scoped Matrix

set_option maxRecDepth 16384

namespace E8IVM.Module10

/-! ## 1. Theorem 18: Exceptional Sublattice Hierarchy & Milnor 16D Isospectral Tori -/

def e7Roots : List (List Int) :=
  Module01.e8RootsDoubled.filter fun v =>
    v.getD 0 0 + v.getD 1 0 + v.getD 2 0 + v.getD 3 0 +
    v.getD 4 0 + v.getD 5 0 + v.getD 6 0 + v.getD 7 0 == 0

def e6Roots : List (List Int) :=
  Module01.e8RootsDoubled.filter fun v =>
    v.getD 5 0 == v.getD 6 0 && v.getD 6 0 == v.getD 7 0

def d5Roots : List (List Int) :=
  Module01.e8RootsDoubled.filter fun v =>
    v.getD 4 0 == v.getD 5 0 && v.getD 5 0 == v.getD 6 0 && v.getD 6 0 == v.getD 7 0

def a4Roots : List (List Int) :=
  Module01.e8RootsDoubled.filter fun v =>
    v.getD 3 0 == v.getD 4 0 && v.getD 4 0 == v.getD 5 0 &&
    v.getD 5 0 == v.getD 6 0 && v.getD 6 0 == v.getD 7 0

def d4d4Roots : List (List Int) :=
  Module01.e8RootsDoubled.filter fun v =>
    (v.getD 0 0 == 0 && v.getD 1 0 == 0 && v.getD 2 0 == 0 && v.getD 3 0 == 0) ||
    (v.getD 4 0 == 0 && v.getD 5 0 == 0 && v.getD 6 0 == 0 && v.getD 7 0 == 0)

theorem sublattice_root_counts :
    e7Roots.length = 126 ∧ e6Roots.length = 72 ∧ d5Roots.length = 40 ∧
    a4Roots.length = 20 ∧ d4d4Roots.length = 48 := by
  decide

def C_E7_arr : Array (Array Int) :=
  #[#[ 2, -1,  0,  0,  0,  0,  0], #[-1,  2, -1,  0,  0,  0,  0],
    #[ 0, -1,  2, -1,  0,  0,  0], #[ 0,  0, -1,  2, -1, -1,  0],
    #[ 0,  0,  0, -1,  2,  0,  0], #[ 0,  0,  0, -1,  0,  2, -1],
    #[ 0,  0,  0,  0,  0, -1,  2]]
def W_E7_arr : Array (Array Int) :=
  #[#[1, 0, 0, 0, 0, 0, 0], #[1, 2, 0, 0, 0, 0, 0], #[1, 2, 3, 0, 0, 0, 0],
    #[1, 2, 3, 4, 0, 0, 0], #[1, 2, 3, 4, 5, 0, 0], #[1, 2, 3, 4, 2, 3, 0],
    #[1, 2, 3, 4, 2, 3, 2]]
def diag_E7_arr : Array Int := #[2, 6, 12, 20, 30, 6, 2]

def C_E6_arr : Array (Array Int) :=
  #[#[ 2, -1,  0,  0,  0,  0], #[-1,  2, -1,  0,  0,  0],
    #[ 0, -1,  2, -1, -1,  0], #[ 0,  0, -1,  2,  0,  0],
    #[ 0,  0, -1,  0,  2, -1], #[ 0,  0,  0,  0, -1,  2]]
def W_E6_arr : Array (Array Int) :=
  #[#[1, 0, 0, 0, 0, 0], #[1, 2, 0, 0, 0, 0], #[1, 2, 3, 0, 0, 0],
    #[1, 2, 3, 4, 0, 0], #[2, 4, 6, 3, 5, 0], #[2, 4, 6, 3, 5, 4]]
def diag_E6_arr : Array Int := #[2, 6, 12, 20, 20, 12]

def C_D5_arr : Array (Array Int) :=
  #[#[ 2, -1,  0,  0,  0], #[-1,  2, -1, -1,  0], #[ 0, -1,  2,  0,  0],
    #[ 0, -1,  0,  2, -1], #[ 0,  0,  0, -1,  2]]
def W_D5_arr : Array (Array Int) :=
  #[#[1, 0, 0, 0, 0], #[1, 2, 0, 0, 0], #[1, 2, 3, 0, 0],
    #[1, 2, 1, 2, 0], #[1, 2, 1, 2, 2]]
def diag_D5_arr : Array Int := #[2, 6, 12, 4, 4]

def C_A4_arr : Array (Array Int) :=
  #[#[ 2, -1,  0,  0], #[-1,  2, -1,  0], #[ 0, -1,  2, -1], #[ 0,  0, -1,  2]]
def W_A4_arr : Array (Array Int) :=
  #[#[1, 0, 0, 0], #[1, 2, 0, 0], #[1, 2, 3, 0], #[1, 2, 3, 4]]
def diag_A4_arr : Array Int := #[2, 6, 12, 20]

theorem sublattice_cartan_dets :
    (toMatrix 7 7 C_E7_arr).det = 2 ∧
    (toMatrix 6 6 C_E6_arr).det = 3 ∧
    (toMatrix 5 5 C_D5_arr).det = 4 ∧
    (toMatrix 4 4 C_A4_arr).det = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hc := Module09.matCongDiag_of_list (n := 7) W_E7_arr C_E7_arr diag_E7_arr (by decide)
    have hlt := lowerTri_of_arrLowerTriPosEq (n := 7) W_E7_arr (by decide)
    apply det_of_lowerTri_congruence _ _ _ 2 hlt.2 hlt.1 hc
    rw [← arrProdDiag_eq_prod W_E7_arr 7, ← arrProdVec_eq_prod diag_E7_arr 7]; decide
  · have hc := Module09.matCongDiag_of_list (n := 6) W_E6_arr C_E6_arr diag_E6_arr (by decide)
    have hlt := lowerTri_of_arrLowerTriPosEq (n := 6) W_E6_arr (by decide)
    apply det_of_lowerTri_congruence _ _ _ 3 hlt.2 hlt.1 hc
    rw [← arrProdDiag_eq_prod W_E6_arr 6, ← arrProdVec_eq_prod diag_E6_arr 6]; decide
  · have hc := Module09.matCongDiag_of_list (n := 5) W_D5_arr C_D5_arr diag_D5_arr (by decide)
    have hlt := lowerTri_of_arrLowerTriPosEq (n := 5) W_D5_arr (by decide)
    apply det_of_lowerTri_congruence _ _ _ 4 hlt.2 hlt.1 hc
    rw [← arrProdDiag_eq_prod W_D5_arr 5, ← arrProdVec_eq_prod diag_D5_arr 5]; decide
  · have hc := Module09.matCongDiag_of_list (n := 4) W_A4_arr C_A4_arr diag_A4_arr (by decide)
    have hlt := lowerTri_of_arrLowerTriPosEq (n := 4) W_A4_arr (by decide)
    apply det_of_lowerTri_congruence _ _ _ 5 hlt.2 hlt.1 hc
    rw [← arrProdDiag_eq_prod W_A4_arr 4, ← arrProdVec_eq_prod diag_A4_arr 4]; decide

/-- Milnor 16D isospectral non-isometric tori: `E_4² ≡ E_8 (mod q^{21})` and equal root counts
    `|Φ(E_8 ⊕ E_8)| = 240 + 240 = 480 = 4 · C(16, 2) = |Φ(D_{16}^+)|`. -/
theorem milnor_16d_theta_and_roots :
    let e4 : Array Int := Array.ofFn (fun n : Fin 21 => if n.1 == 0 then (1 : Int) else 240 * sigmaK n.1 3)
    let e8 : Array Int := Array.ofFn (fun n : Fin 21 => if n.1 == 0 then (1 : Int) else 480 * sigmaK n.1 7)
    polyMulZ e4 e4 20 = e8 ∧ 240 + 240 = 4 * Nat.choose 16 2 := by
  decide

/-! ## 2. Theorem 19: Universal 8-Variable Green–Schwarz Identity & Zamolodchikov `E_8` Ratio -/

section UniversalGreenSchwarz
variable {R : Type*} [CommRing R]

def rootLinForm (r : List Int) (h : Fin 8 → R) : R :=
  (r.getD 0 0 : R) * h 0 + (r.getD 1 0 : R) * h 1 + (r.getD 2 0 : R) * h 2 + (r.getD 3 0 : R) * h 3 +
  (r.getD 4 0 : R) * h 4 + (r.getD 5 0 : R) * h 5 + (r.getD 6 0 : R) * h 6 + (r.getD 7 0 : R) * h 7

def even4Sums (x0 x1 x2 x3 : R) : List R :=
  [ x0 + x1 + x2 + x3,  x0 + x1 - x2 - x3,  x0 - x1 + x2 - x3,  x0 - x1 - x2 + x3,
   -x0 + x1 + x2 - x3, -x0 + x1 - x2 + x3, -x0 - x1 + x2 + x3, -x0 - x1 - x2 - x3]

def odd4Sums (x0 x1 x2 x3 : R) : List R :=
  [ x0 + x1 + x2 - x3,  x0 + x1 - x2 + x3,  x0 - x1 + x2 + x3,  x0 - x1 - x2 - x3,
   -x0 + x1 + x2 + x3, -x0 + x1 - x2 - x3, -x0 - x1 + x2 - x3, -x0 - x1 - x2 + x3]

/-- Universal 8-variable Green–Schwarz quartic trace factorization over ANY commutative ring `R`:
    using doubled `E_8` roots (`2α`), `∑ ⟨2α, h⟩² = 240 ‖h‖²` (`∑ ⟨α, h⟩² = 60 ‖h‖²`),
    `∑ ⟨2α, h⟩⁴ = 576 ‖h‖⁴` (`∑ ⟨α, h⟩⁴ = 36 ‖h‖⁴`), hence **`100 ∑ ⟨2α, h⟩⁴ = (∑ ⟨2α, h⟩²)²`**. -/
theorem green_schwarz_8var_universal (h : Fin 8 → R) :
    let hNorm2 := h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2 + h 4 ^ 2 + h 5 ^ 2 + h 6 ^ 2 + h 7 ^ 2
    let d8Sq := ((List.finRange 8).flatMap fun i =>
      ((List.finRange 8).filter (fun j => i.1 < j.1)).map fun j =>
        (2 * h i + 2 * h j) ^ 2 + (2 * h i - 2 * h j) ^ 2 +
        (-2 * h i + 2 * h j) ^ 2 + (-2 * h i - 2 * h j) ^ 2).sum
    let d8Qu := ((List.finRange 8).flatMap fun i =>
      ((List.finRange 8).filter (fun j => i.1 < j.1)).map fun j =>
        (2 * h i + 2 * h j) ^ 4 + (2 * h i - 2 * h j) ^ 4 +
        (-2 * h i + 2 * h j) ^ 4 + (-2 * h i - 2 * h j) ^ 4).sum
    let E1 := even4Sums (h 0) (h 1) (h 2) (h 3)
    let O1 := odd4Sums  (h 0) (h 1) (h 2) (h 3)
    let E2 := even4Sums (h 4) (h 5) (h 6) (h 7)
    let O2 := odd4Sums  (h 4) (h 5) (h 6) (h 7)
    let spSq := (E1.flatMap fun a => E2.map fun b => (a + b) ^ 2).sum +
                (O1.flatMap fun a => O2.map fun b => (a + b) ^ 2).sum
    let spQu := (E1.flatMap fun a => E2.map fun b => (a + b) ^ 4).sum +
                (O1.flatMap fun a => O2.map fun b => (a + b) ^ 4).sum
    let S2 := d8Sq + spSq
    let S4 := d8Qu + spQu
    S2 = 240 * hNorm2 ∧ S4 = 576 * hNorm2 ^ 2 ∧ 100 * S4 = S2 ^ 2 := by
  intro hNorm2 d8Sq d8Qu E1 O1 E2 O2 spSq spQu S2 S4
  -- Factor 64-term double sums into products of 8-term sums via exact binomial lemmas!
  have hSum2 : ∀ (A B : List R),
      (A.flatMap fun a => B.map fun b => (a + b) ^ 2).sum =
      (B.length : R) * (A.map (· ^ 2)).sum + 2 * A.sum * B.sum + (A.length : R) * (B.map (· ^ 2)).sum := by
    intro A B
    induction A with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, ih]
      have hB : (B.map fun b => (a + b) ^ 2).sum =
          (B.length : R) * a ^ 2 + 2 * a * B.sum + (B.map (· ^ 2)).sum := by
        clear ih
        induction B with
        | nil => simp
        | cons b bs ihB => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ihB]; ring
      rw [hB]; ring
  have hSum4 : ∀ (A B : List R),
      (A.flatMap fun a => B.map fun b => (a + b) ^ 4).sum =
      (B.length : R) * (A.map (· ^ 4)).sum + 4 * (A.map (· ^ 3)).sum * B.sum +
      6 * (A.map (· ^ 2)).sum * (B.map (· ^ 2)).sum + 4 * A.sum * (B.map (· ^ 3)).sum +
      (A.length : R) * (B.map (· ^ 4)).sum := by
    intro A B
    induction A with
    | nil => simp
    | cons a as ih =>
      simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one, ih]
      have hB : (B.map fun b => (a + b) ^ 4).sum =
          (B.length : R) * a ^ 4 + 4 * a ^ 3 * B.sum + 6 * a ^ 2 * (B.map (· ^ 2)).sum +
          4 * a * (B.map (· ^ 3)).sum + (B.map (· ^ 4)).sum := by
        clear ih
        induction B with
        | nil => simp
        | cons b bs ihB => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ihB]; ring
      rw [hB]; ring
  have hE_p1 : ∀ x0 x1 x2 x3 : R, (even4Sums x0 x1 x2 x3).sum = 0 := fun _ _ _ _ => by simp [even4Sums]; ring
  have hO_p1 : ∀ x0 x1 x2 x3 : R, (odd4Sums  x0 x1 x2 x3).sum = 0 := fun _ _ _ _ => by simp [odd4Sums]; ring
  have hE_p2 : ∀ x0 x1 x2 x3 : R, ((even4Sums x0 x1 x2 x3).map (· ^ 2)).sum = 8 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) :=
    fun _ _ _ _ => by simp [even4Sums]; ring
  have hO_p2 : ∀ x0 x1 x2 x3 : R, ((odd4Sums  x0 x1 x2 x3).map (· ^ 2)).sum = 8 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) :=
    fun _ _ _ _ => by simp [odd4Sums]; ring
  have hEO_p4 : ∀ x0 x1 x2 x3 : R,
      ((even4Sums x0 x1 x2 x3).map (· ^ 4)).sum + ((odd4Sums x0 x1 x2 x3).map (· ^ 4)).sum =
      16 * (x0 ^ 4 + x1 ^ 4 + x2 ^ 4 + x3 ^ 4) +
      96 * (x0 ^ 2 * x1 ^ 2 + x0 ^ 2 * x2 ^ 2 + x0 ^ 2 * x3 ^ 2 +
            x1 ^ 2 * x2 ^ 2 + x1 ^ 2 * x3 ^ 2 + x2 ^ 2 * x3 ^ 2) :=
    fun _ _ _ _ => by simp [even4Sums, odd4Sums]; ring
  have hspSq : spSq = 128 * hNorm2 := by
    simp only [spSq, hSum2, E1, O1, E2, O2, hE_p1, hO_p1, hE_p2, hO_p2]
    have hlE : (even4Sums (h 0) (h 1) (h 2) (h 3)).length = 8 := rfl
    have hlO : (odd4Sums (h 0) (h 1) (h 2) (h 3)).length = 8 := rfl
    have hlE2 : (even4Sums (h 4) (h 5) (h 6) (h 7)).length = 8 := rfl
    have hlO2 : (odd4Sums (h 4) (h 5) (h 6) (h 7)).length = 8 := rfl
    rw [hlE, hlO, hlE2, hlO2]
    simp only [hNorm2]; ring
  have hspQu : spQu = 128 * (h 0 ^ 4 + h 1 ^ 4 + h 2 ^ 4 + h 3 ^ 4 + h 4 ^ 4 + h 5 ^ 4 + h 6 ^ 4 + h 7 ^ 4) +
      768 * ((h 0 ^ 2 * h 1 ^ 2 + h 0 ^ 2 * h 2 ^ 2 + h 0 ^ 2 * h 3 ^ 2 + h 1 ^ 2 * h 2 ^ 2 + h 1 ^ 2 * h 3 ^ 2 + h 2 ^ 2 * h 3 ^ 2) +
             (h 4 ^ 2 * h 5 ^ 2 + h 4 ^ 2 * h 6 ^ 2 + h 4 ^ 2 * h 7 ^ 2 + h 5 ^ 2 * h 6 ^ 2 + h 5 ^ 2 * h 7 ^ 2 + h 6 ^ 2 * h 7 ^ 2) +
             (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2) * (h 4 ^ 2 + h 5 ^ 2 + h 6 ^ 2 + h 7 ^ 2)) := by
    simp only [spQu, hSum4, E1, O1, E2, O2, hE_p1, hO_p1, hE_p2, hO_p2]
    have hlE : (even4Sums (h 0) (h 1) (h 2) (h 3)).length = 8 := rfl
    have hlO : (odd4Sums (h 0) (h 1) (h 2) (h 3)).length = 8 := rfl
    have hlE2 : (even4Sums (h 4) (h 5) (h 6) (h 7)).length = 8 := rfl
    have hlO2 : (odd4Sums (h 4) (h 5) (h 6) (h 7)).length = 8 := rfl
    rw [hlE, hlO, hlE2, hlO2]
    have h1 := hEO_p4 (h 0) (h 1) (h 2) (h 3)
    have h2 := hEO_p4 (h 4) (h 5) (h 6) (h 7)
    have hcomb :
        (8 : R) * ((even4Sums (h 0) (h 1) (h 2) (h 3)).map (· ^ 4)).sum +
        (8 : R) * ((odd4Sums (h 0) (h 1) (h 2) (h 3)).map (· ^ 4)).sum =
        8 * (((even4Sums (h 0) (h 1) (h 2) (h 3)).map (· ^ 4)).sum +
             ((odd4Sums (h 0) (h 1) (h 2) (h 3)).map (· ^ 4)).sum) := by ring
    have hcomb2 :
        (8 : R) * ((even4Sums (h 4) (h 5) (h 6) (h 7)).map (· ^ 4)).sum +
        (8 : R) * ((odd4Sums (h 4) (h 5) (h 6) (h 7)).map (· ^ 4)).sum =
        8 * (((even4Sums (h 4) (h 5) (h 6) (h 7)).map (· ^ 4)).sum +
             ((odd4Sums (h 4) (h 5) (h 6) (h 7)).map (· ^ 4)).sum) := by ring
    calc _ = 8 * (((even4Sums (h 0) (h 1) (h 2) (h 3)).map (· ^ 4)).sum +
                  ((odd4Sums (h 0) (h 1) (h 2) (h 3)).map (· ^ 4)).sum) +
             8 * (((even4Sums (h 4) (h 5) (h 6) (h 7)).map (· ^ 4)).sum +
                  ((odd4Sums (h 4) (h 5) (h 6) (h 7)).map (· ^ 4)).sum) +
             768 * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2) * (h 4 ^ 2 + h 5 ^ 2 + h 6 ^ 2 + h 7 ^ 2) := by ring
      _ = _ := by rw [h1, h2]; ring
  have hd8Sq : d8Sq = 112 * hNorm2 := by
    simp only [d8Sq, hNorm2, List.finRange, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
      List.flatMap_nil, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil]
    norm_num; ring
  have hd8Qu : d8Qu = 448 * (h 0 ^ 4 + h 1 ^ 4 + h 2 ^ 4 + h 3 ^ 4 + h 4 ^ 4 + h 5 ^ 4 + h 6 ^ 4 + h 7 ^ 4) +
      384 * ((h 0 ^ 2 * h 1 ^ 2 + h 0 ^ 2 * h 2 ^ 2 + h 0 ^ 2 * h 3 ^ 2 + h 1 ^ 2 * h 2 ^ 2 + h 1 ^ 2 * h 3 ^ 2 + h 2 ^ 2 * h 3 ^ 2) +
             (h 4 ^ 2 * h 5 ^ 2 + h 4 ^ 2 * h 6 ^ 2 + h 4 ^ 2 * h 7 ^ 2 + h 5 ^ 2 * h 6 ^ 2 + h 5 ^ 2 * h 7 ^ 2 + h 6 ^ 2 * h 7 ^ 2) +
             (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2 + h 3 ^ 2) * (h 4 ^ 2 + h 5 ^ 2 + h 6 ^ 2 + h 7 ^ 2)) := by
    simp only [d8Qu, List.finRange, List.ofFn_succ, List.ofFn_zero, List.flatMap_cons,
      List.flatMap_nil, List.filter_cons, List.filter_nil, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil]
    norm_num; ring
  have hS2 : S2 = 240 * hNorm2 := by simp only [S2, hd8Sq, hspSq]; ring
  have hS4 : S4 = 576 * hNorm2 ^ 2 := by simp only [S4, hd8Qu, hspQu, hNorm2]; ring
  refine ⟨hS2, hS4, ?_⟩
  rw [hS2, hS4]; ring

end UniversalGreenSchwarz

/-- Exact Zamolodchikov `E_8` fundamental mass ratio `m_2 / m_1 = 2 cos(π/5) = φ`. -/
theorem zamolodchikov_mass_ratio_phi : 2 * Real.cos (Real.pi / 5) = Module02.phi := by
  rw [Real.cos_pi_div_five]; unfold Module02.phi; ring

/-! ## 3. Theorem 20: `E_8 / 2 E_8` Cosets (`1 + 120 + 135 = 256`), Turyn Operator `T`,
    24D Leech Lattice `Λ_24` (Even, Unimodular, Pos-Def, AND Pure Algebraic Rootlessness!),
    and `Θ_{Λ_24} = E_4³ - 720 Δ = 1 + 0q + 196560 q² + 16773120 q³ + ...` -/

def cosetMaskDoubled (v : List Int) : Nat :=
  let s : List Int := (List.range 8).map fun i =>
    let r := Module09.simpleRootsDoubled.getD i #[]
    (v.getD 0 0 * r.getD 0 0 + v.getD 1 0 * r.getD 1 0 + v.getD 2 0 * r.getD 2 0 +
     v.getD 3 0 * r.getD 3 0 + v.getD 4 0 * r.getD 4 0 + v.getD 5 0 * r.getD 5 0 +
     v.getD 6 0 * r.getD 6 0 + v.getD 7 0 * r.getD 7 0) / 4
  (List.range 8).foldl (fun mask k =>
    let row := Certs.C_E8_inv_arr.getD k #[]
    let ck := s.getD 0 0 * row.getD 0 0 + s.getD 1 0 * row.getD 1 0 + s.getD 2 0 * row.getD 2 0 +
              s.getD 3 0 * row.getD 3 0 + s.getD 4 0 * row.getD 4 0 + s.getD 5 0 * row.getD 5 0 +
              s.getD 6 0 * row.getD 6 0 + s.getD 7 0 * row.getD 7 0
    if ck % 2 != 0 then mask + (1 <<< k) else mask) 0

def dedupNat (l : List Nat) : List Nat :=
  l.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

def e8Norm4CosetReps135 : List (List Int) := [
  [-2,-2,-2,-2,0,0,0,0], [-2,-2,0,-2,-2,0,0,0], [-2,0,0,0,0,-2,-2,-2], [-2,0,-2,-2,-2,0,0,0], [-2,-2,-2,0,-2,0,0,0],
  [-2,-2,0,0,-2,-2,0,0], [-2,0,0,-2,0,0,-2,-2], [-2,0,-2,0,-2,-2,0,0], [-2,-2,0,0,0,0,-2,-2], [-2,0,-2,0,0,0,-2,-2],
  [-2,0,0,-2,-2,-2,0,0], [-2,-2,0,-2,0,-2,0,0], [-2,0,0,0,-2,0,-2,-2], [-2,0,-2,-2,0,-2,0,0], [-2,-2,-2,0,0,-2,0,0],
  [-2,-2,0,0,0,-2,-2,0], [-2,0,0,-2,-2,0,0,-2], [-2,0,-2,0,0,-2,-2,0], [-2,-2,0,0,-2,0,0,-2], [-2,0,-2,0,-2,0,0,-2],
  [-2,0,0,-2,0,-2,-2,0], [-2,-2,-2,0,0,0,0,-2], [-2,-2,0,-2,0,0,0,-2], [-2,0,-2,-2,0,0,0,-2], [-2,0,0,0,-2,-2,-2,0],
  [-2,-2,0,0,-2,0,-2,0], [-2,0,0,-2,0,-2,0,-2], [-2,0,-2,0,-2,0,-2,0], [-2,-2,0,0,0,-2,0,-2], [-2,0,-2,0,0,-2,0,-2],
  [-2,0,0,-2,-2,0,-2,0], [-2,-2,0,-2,0,0,-2,0], [-2,0,0,0,-2,-2,0,-2], [-2,0,-2,-2,0,0,-2,0], [-2,-2,-2,0,0,0,-2,0],
  [-2,-2,0,0,0,-2,2,0], [-2,0,0,-2,-2,0,0,2], [-2,0,-2,0,0,-2,2,0], [-2,-2,0,0,-2,0,0,2], [-2,0,-2,0,-2,0,0,2],
  [-2,0,0,-2,0,-2,2,0], [-2,-2,-2,0,0,0,0,2], [-2,-2,0,-2,0,0,0,2], [-2,0,-2,-2,0,0,0,2], [-2,0,0,0,-2,-2,2,0],
  [-2,-2,0,0,-2,0,2,0], [-2,0,0,-2,0,-2,0,2], [-2,0,-2,0,-2,0,2,0], [-2,-2,0,0,0,-2,0,2], [-2,0,-2,0,0,-2,0,2],
  [-2,0,0,-2,-2,0,2,0], [-2,-2,0,-2,0,0,2,0], [-2,0,0,0,-2,-2,0,2], [-2,0,-2,-2,0,0,2,0], [-2,-2,-2,0,0,0,2,0],
  [-4,0,0,0,0,0,0,0], [-2,-2,-2,2,0,0,0,0], [-2,-2,0,-2,2,0,0,0], [-2,0,0,0,0,-2,-2,2], [-2,0,-2,-2,2,0,0,0],
  [-2,-2,-2,0,2,0,0,0], [-2,-2,0,0,-2,2,0,0], [-2,0,0,-2,0,0,-2,2], [-2,0,-2,0,-2,2,0,0], [-2,-2,0,0,0,0,-2,2],
  [-2,0,-2,0,0,0,-2,2], [-2,0,0,-2,-2,2,0,0], [-2,-2,0,-2,0,2,0,0], [-2,0,0,0,-2,0,-2,2], [-2,0,-2,-2,0,2,0,0],
  [-2,-2,-2,0,0,2,0,0], [-3,1,-1,-1,-1,-1,-1,-1], [-3,-1,-1,1,1,1,1,1], [-3,-1,1,-1,-1,-1,-1,-1], [-3,1,-1,-1,1,1,1,1],
  [-3,-1,1,-1,1,1,1,1], [-3,-1,-1,1,-1,-1,-1,-1], [-3,1,1,-1,-1,1,1,1], [-3,1,-1,1,-1,1,1,1], [-3,-1,1,1,-1,1,1,1],
  [-3,-1,-1,-1,1,-1,-1,-1], [-3,1,1,1,-1,-1,1,1], [-3,1,1,1,1,1,-1,-1], [-3,1,1,-1,1,-1,1,1], [-3,1,-1,1,1,-1,1,1],
  [-3,-1,1,1,1,-1,1,1], [-3,-1,-1,-1,-1,1,-1,-1], [-3,1,1,1,1,-1,-1,1], [-3,1,1,1,-1,1,1,-1], [-3,1,-1,1,1,1,1,-1],
  [-3,-1,-1,-1,-1,-1,-1,1], [-3,-1,1,1,1,1,1,-1], [-3,1,1,-1,1,1,1,-1], [-3,1,1,1,-1,1,-1,1], [-3,1,1,1,1,-1,1,-1],
  [-3,1,1,-1,1,1,-1,1], [-3,1,-1,1,1,1,-1,1], [-3,-1,1,1,1,1,-1,1], [-3,-1,-1,-1,-1,-1,1,-1], [-3,1,-1,-1,-1,1,1,-1],
  [-3,-1,-1,1,1,-1,-1,1], [-3,-1,1,-1,-1,1,1,-1], [-3,1,-1,-1,1,-1,-1,1], [-3,-1,1,-1,1,-1,-1,1], [-3,-1,-1,1,-1,1,1,-1],
  [-3,1,1,-1,-1,-1,-1,1], [-3,1,-1,1,-1,-1,-1,1], [-3,-1,1,1,-1,-1,-1,1], [-3,-1,-1,-1,1,1,1,-1], [-3,1,-1,-1,1,-1,1,-1],
  [-3,-1,-1,1,-1,1,-1,1], [-3,-1,1,-1,1,-1,1,-1], [-3,1,-1,-1,-1,1,-1,1], [-3,-1,1,-1,-1,1,-1,1], [-3,-1,-1,1,1,-1,1,-1],
  [-3,1,-1,1,-1,-1,1,-1], [-3,-1,-1,-1,1,1,-1,1], [-3,-1,1,1,-1,-1,1,-1], [-3,1,1,-1,-1,-1,1,-1], [-3,1,1,1,1,1,1,1],
  [-3,1,1,1,-1,-1,-1,-1], [-3,1,-1,1,1,-1,-1,-1], [-3,-1,-1,-1,-1,1,1,1], [-3,-1,1,1,1,-1,-1,-1], [-3,1,1,-1,1,-1,-1,-1],
  [-3,1,-1,-1,1,1,-1,-1], [-3,-1,-1,1,-1,-1,1,1], [-3,-1,1,-1,1,1,-1,-1], [-3,1,-1,-1,-1,-1,1,1], [-3,-1,1,-1,-1,-1,1,1],
  [-3,-1,-1,1,1,1,-1,-1], [-3,1,-1,1,-1,1,-1,-1], [-3,-1,-1,-1,1,-1,1,1], [-3,-1,1,1,-1,1,-1,-1], [-3,1,1,-1,-1,1,-1,-1]
]

set_option maxHeartbeats 1500000 in
/-- Exact `E_8 / 2 E_8` coset orbit decomposition: `1` zero + `120` norm-2 + `135` norm-4 = `256` cosets. -/
theorem e8_mod_2e8_coset_partition :
    let m2 := dedupNat (Module01.e8RootsDoubled.map cosetMaskDoubled)
    let m4 := dedupNat (e8Norm4CosetReps135.map cosetMaskDoubled)
    e8Norm4CosetReps135.all (fun w =>
      (w.length == 8) && (Module01.vec8Dot w w == 16) &&
      (w.all (fun x => x % 2 == 0) || w.all (fun x => x % 2 != 0)) &&
      (Module01.vec8Sum w % 4 == 0)) = true ∧
    m2.length = 120 ∧ m4.length = 135 ∧
    !(m2.contains 0) ∧ !(m4.contains 0) ∧
    m2.all (fun x => !(m4.contains x)) = true ∧
    1 + m2.length + m4.length = 256 := by
  decide

def T_turyn    : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.T_turyn_arr
def Tbar_turyn : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.Tbar_turyn_arr
def G_L24      : Matrix (Fin 24) (Fin 24) ℤ := toMatrix 24 24 Certs.G_L24_arr
def G_L24_inv  : Matrix (Fin 24) (Fin 24) ℤ := toMatrix 24 24 Certs.G_L24_inv_arr
def W_L24      : Matrix (Fin 24) (Fin 24) ℤ := toMatrix 24 24 Certs.W_L24_arr
def H_L24      : Matrix (Fin 24) (Fin 24) ℤ := toMatrix 24 24 Certs.H_L24_arr
def cols32     : Matrix (Fin 24) (Fin 32) ℤ := toMatrix 24 32 Certs.cols32_turyn_arr
def M_span     : Matrix (Fin 32) (Fin 24) ℤ := toMatrix 32 24 Certs.M_span_L24_arr

/-- Exact octonionic Turyn operator identities on `E_8`:
    `T + Tbar = -I_8`, `T · Tbar = Tbar · T = 2 I_8`, `T² + T + 2 I_8 = 0`,
    and norm-doubling `Tᵀ C_{E_8} T = 2 C_{E_8}`, `Tbarᵀ C_{E_8} Tbar = 2 C_{E_8}`. -/
theorem turyn_operator_exact_identities :
    T_turyn + Tbar_turyn = -1 ∧
    T_turyn * Tbar_turyn = (2 : ℤ) • 1 ∧
    Tbar_turyn * T_turyn = (2 : ℤ) • 1 ∧
    T_turyn * T_turyn + T_turyn + (2 : ℤ) • 1 = 0 ∧
    T_turynᵀ * Module01.C_E8 * T_turyn = (2 : ℤ) • Module01.C_E8 ∧
    Tbar_turynᵀ * Module01.C_E8 * Tbar_turyn = (2 : ℤ) • Module01.C_E8 := by
  have hsum : T_turyn + Tbar_turyn = -1 := by
    have hchk : arrAll 8 (fun i => arrAll 8 (fun j =>
        arrGet Certs.T_turyn_arr i j + arrGet Certs.Tbar_turyn_arr i j ==
          if i == j then (-1 : Int) else 0)) = true := by decide
    ext i j
    have hi := (arrAll_true_iff 8 _).mp hchk i
    have hj := (arrAll_true_iff 8 _).mp hi j
    simp only [beq_iff_eq] at hj
    simp only [T_turyn, Tbar_turyn, toMatrix, Matrix.add_apply, Matrix.neg_apply, Matrix.one_apply]
    rw [hj]; by_cases h : i = j
    · subst h; simp
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h; simp [h, hne]
  have hTTb : T_turyn * Tbar_turyn = (2 : ℤ) • 1 := by
    have h := Module09.matMul_diag_eq_of_list (m := 8) (k := 8)
      Certs.T_turyn_arr Certs.Tbar_turyn_arr #[2, 2, 2, 2, 2, 2, 2, 2] (by decide)
    rw [T_turyn, Tbar_turyn, h]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hTbT : Tbar_turyn * T_turyn = (2 : ℤ) • 1 := by
    have h := Module09.matMul_diag_eq_of_list (m := 8) (k := 8)
      Certs.Tbar_turyn_arr Certs.T_turyn_arr #[2, 2, 2, 2, 2, 2, 2, 2] (by decide)
    rw [T_turyn, Tbar_turyn, h]; ext i j; fin_cases i <;> fin_cases j <;> decide
  have hquad : T_turyn * T_turyn + T_turyn + (2 : ℤ) • 1 = 0 := by
    have hTb : Tbar_turyn = -1 - T_turyn := eq_sub_of_add_eq' hsum
    rw [hTb, Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one] at hTTb
    ext i j
    have hij := congrFun (congrFun hTTb i) j
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.zero_apply, smul_eq_mul] at hij ⊢
    linarith
  have hnormT : T_turynᵀ * Module01.C_E8 * T_turyn = (2 : ℤ) • Module01.C_E8 := by
    let Tt_arr : Array (Array Int) :=
      Array.ofFn fun i : Fin 8 => Array.ofFn fun j : Fin 8 => arrGet Certs.T_turyn_arr j.1 i.1
    let CT_arr : Array (Array Int) := arrMulVal Certs.C_E8_arr Certs.T_turyn_arr 8 8 8
    have h1 : Module01.C_E8 * T_turyn = toMatrix 8 8 CT_arr :=
      matMul_eq_of_arrMulEq (m := 8) (k := 8) (n := 8) Certs.C_E8_arr Certs.T_turyn_arr CT_arr (by decide)
    have hTt : T_turynᵀ = toMatrix 8 8 Tt_arr := by
      ext i j; simp [T_turyn, Tt_arr, toMatrix, arrGet, Matrix.transpose_apply]
    let twoC_arr : Array (Array Int) :=
      Array.ofFn fun i : Fin 8 => Array.ofFn fun j : Fin 8 => 2 * arrGet Certs.C_E8_arr i.1 j.1
    have h2 : toMatrix 8 8 Tt_arr * toMatrix 8 8 CT_arr = toMatrix 8 8 twoC_arr :=
      matMul_eq_of_arrMulEq (m := 8) (k := 8) (n := 8) Tt_arr CT_arr twoC_arr (by decide)
    rw [Matrix.mul_assoc, h1, hTt, h2]
    ext i j; simp [Module01.C_E8, twoC_arr, toMatrix, arrGet, Matrix.smul_apply, smul_eq_mul]
  have hnormTb : Tbar_turynᵀ * Module01.C_E8 * Tbar_turyn = (2 : ℤ) • Module01.C_E8 := by
    let Tbt_arr : Array (Array Int) :=
      Array.ofFn fun i : Fin 8 => Array.ofFn fun j : Fin 8 => arrGet Certs.Tbar_turyn_arr j.1 i.1
    let CTb_arr : Array (Array Int) := arrMulVal Certs.C_E8_arr Certs.Tbar_turyn_arr 8 8 8
    have h1 : Module01.C_E8 * Tbar_turyn = toMatrix 8 8 CTb_arr :=
      matMul_eq_of_arrMulEq (m := 8) (k := 8) (n := 8) Certs.C_E8_arr Certs.Tbar_turyn_arr CTb_arr (by decide)
    have hTbt : Tbar_turynᵀ = toMatrix 8 8 Tbt_arr := by
      ext i j; simp [Tbar_turyn, Tbt_arr, toMatrix, arrGet, Matrix.transpose_apply]
    let twoC_arr : Array (Array Int) :=
      Array.ofFn fun i : Fin 8 => Array.ofFn fun j : Fin 8 => 2 * arrGet Certs.C_E8_arr i.1 j.1
    have h2 : toMatrix 8 8 Tbt_arr * toMatrix 8 8 CTb_arr = toMatrix 8 8 twoC_arr :=
      matMul_eq_of_arrMulEq (m := 8) (k := 8) (n := 8) Tbt_arr CTb_arr twoC_arr (by decide)
    rw [Matrix.mul_assoc, h1, hTbt, h2]
    ext i j; simp [Module01.C_E8, twoC_arr, toMatrix, arrGet, Matrix.smul_apply, smul_eq_mul]
  exact ⟨hsum, hTTb, hTbT, hquad, hnormT, hnormTb⟩

private def G3_arr_leech : Array (Array Int) :=
  Array.ofFn fun i : Fin 24 => Array.ofFn fun j : Fin 24 =>
    if i.1 / 8 == j.1 / 8 then arrGet Certs.C_E8_arr (i.1 % 8) (j.1 % 8) else 0

private lemma leech_g3_quad_split (v : Fin 24 → ℤ) :
    v ⬝ᵥ (toMatrix 24 24 G3_arr_leech).mulVec v =
      (fun k : Fin 8 => v ⟨k.1, by omega⟩) ⬝ᵥ Module01.C_E8.mulVec (fun k : Fin 8 => v ⟨k.1, by omega⟩) +
      (fun k : Fin 8 => v ⟨8 + k.1, by omega⟩) ⬝ᵥ Module01.C_E8.mulVec (fun k : Fin 8 => v ⟨8 + k.1, by omega⟩) +
      (fun k : Fin 8 => v ⟨16 + k.1, by omega⟩) ⬝ᵥ Module01.C_E8.mulVec (fun k : Fin 8 => v ⟨16 + k.1, by omega⟩) := by
  let Q (z : Fin 8 → ℤ) : ℤ := z ⬝ᵥ Module01.C_E8.mulVec z
  let a : Fin 8 → ℤ := fun k => v ⟨k.1, by omega⟩
  let b : Fin 8 → ℤ := fun k => v ⟨8 + k.1, by omega⟩
  let c : Fin 8 → ℤ := fun k => v ⟨16 + k.1, by omega⟩
  change v ⬝ᵥ (toMatrix 24 24 G3_arr_leech).mulVec v = Q a + Q b + Q c
  have hsum24 : ∀ (f : Fin 24 → ℤ),
      ∑ i : Fin 24, f i =
      (∑ i : Fin 8, f ⟨i.1, by omega⟩) + (∑ i : Fin 8, f ⟨8 + i.1, by omega⟩) +
      (∑ i : Fin 8, f ⟨16 + i.1, by omega⟩) := by
    intro f
    have h1 : ∑ i : Fin 24, f i =
        (∑ i : Fin 16, f ⟨i.1, by omega⟩) + (∑ i : Fin 8, f ⟨16 + i.1, by omega⟩) := by
      simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.sum_univ_add (a := 16) (b := 8) f
    have h2 : ∑ i : Fin 16, f ⟨i.1, by omega⟩ =
        (∑ i : Fin 8, f ⟨i.1, by omega⟩) + (∑ i : Fin 8, f ⟨8 + i.1, by omega⟩) := by
      simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.sum_univ_add (a := 8) (b := 8) (fun i : Fin 16 => f ⟨i.1, by omega⟩)
    rw [h1, h2]
  have hG3_entry : ∀ (i j : Fin 24),
      toMatrix 24 24 G3_arr_leech i j =
        if i.1 / 8 = j.1 / 8 then
          Module01.C_E8 ⟨i.1 % 8, Nat.mod_lt _ (by omega)⟩ ⟨j.1 % 8, Nat.mod_lt _ (by omega)⟩
        else 0 := by
    have hchkG : arrAll 24 (fun p => arrAll 24 (fun q =>
      arrGet G3_arr_leech p q ==
        if p / 8 == q / 8 then arrGet Certs.C_E8_arr (p % 8) (q % 8) else 0)) = true := by
      decide
    intro i j
    have hi := (arrAll_true_iff 24 _).mp hchkG i
    have hj := (arrAll_true_iff 24 _).mp hi j
    simp only [beq_iff_eq] at hj
    by_cases hdiv : i.1 / 8 = j.1 / 8
    · simp only [hdiv, ↓reduceIte] at hj ⊢
      simpa [toMatrix, Module01.C_E8] using hj
    · simp only [hdiv, ↓reduceIte] at hj ⊢
      simpa [toMatrix] using hj
  generalize hGM : toMatrix 24 24 G3_arr_leech = GM
  have hEntry : ∀ (p q : Fin 24),
      GM p q =
        if p.1 / 8 = q.1 / 8 then
          Module01.C_E8 ⟨p.1 % 8, Nat.mod_lt _ (by omega)⟩ ⟨q.1 % 8, Nat.mod_lt _ (by omega)⟩
        else 0 := by
    intro p q; rw [← hGM]; exact hG3_entry p q
  clear hGM hG3_entry
  simp only [dotProduct, Matrix.mulVec]
  rw [hsum24]
  have hb0 : (∑ i : Fin 8, v ⟨i.1, by omega⟩ * ∑ j : Fin 24, GM ⟨i.1, by omega⟩ j * v j) = Q a := by
    simp only [Q, dotProduct, Matrix.mulVec, a]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; rw [hsum24]
    have hs0 : ∑ j : Fin 8, GM ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ * v ⟨j.1, by omega⟩ =
        ∑ j : Fin 8, Module01.C_E8 i j * v ⟨j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ => by
        rw [hEntry]; dsimp only
        have hdiv : i.1 / 8 = j.1 / 8 := by omega
        have hmi : (⟨i.1 % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
        have hmj : (⟨j.1 % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
        simp only [hdiv, ↓reduceIte, hmi, hmj]
    have hs1 : ∑ j : Fin 8, GM ⟨i.1, by omega⟩ ⟨8 + j.1, by omega⟩ * v ⟨8 + j.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hEntry]; dsimp only
        have hne : i.1 / 8 ≠ (8 + j.1) / 8 := by omega
        simp only [hne, ↓reduceIte, zero_mul]
    have hs2 : ∑ j : Fin 8, GM ⟨i.1, by omega⟩ ⟨16 + j.1, by omega⟩ * v ⟨16 + j.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hEntry]; dsimp only
        have hne : i.1 / 8 ≠ (16 + j.1) / 8 := by omega
        simp only [hne, ↓reduceIte, zero_mul]
    rw [hs0, hs1, hs2, add_zero, add_zero]
  have hb1 : (∑ i : Fin 8, v ⟨8 + i.1, by omega⟩ * ∑ j : Fin 24, GM ⟨8 + i.1, by omega⟩ j * v j) = Q b := by
    simp only [Q, dotProduct, Matrix.mulVec, b]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; rw [hsum24]
    have hs0 : ∑ j : Fin 8, GM ⟨8 + i.1, by omega⟩ ⟨j.1, by omega⟩ * v ⟨j.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hEntry]; dsimp only
        have hne : (8 + i.1) / 8 ≠ j.1 / 8 := by omega
        simp only [hne, ↓reduceIte, zero_mul]
    have hs1 : ∑ j : Fin 8, GM ⟨8 + i.1, by omega⟩ ⟨8 + j.1, by omega⟩ * v ⟨8 + j.1, by omega⟩ =
        ∑ j : Fin 8, Module01.C_E8 i j * v ⟨8 + j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ => by
        rw [hEntry]; dsimp only
        have hdiv : (8 + i.1) / 8 = (8 + j.1) / 8 := by omega
        have hmi : (⟨(8 + i.1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
        have hmj : (⟨(8 + j.1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
        simp only [hdiv, ↓reduceIte, hmi, hmj]
    have hs2 : ∑ j : Fin 8, GM ⟨8 + i.1, by omega⟩ ⟨16 + j.1, by omega⟩ * v ⟨16 + j.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hEntry]; dsimp only
        have hne : (8 + i.1) / 8 ≠ (16 + j.1) / 8 := by omega
        simp only [hne, ↓reduceIte, zero_mul]
    rw [hs0, hs1, hs2, zero_add, add_zero]
  have hb2 : (∑ i : Fin 8, v ⟨16 + i.1, by omega⟩ * ∑ j : Fin 24, GM ⟨16 + i.1, by omega⟩ j * v j) = Q c := by
    simp only [Q, dotProduct, Matrix.mulVec, c]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; rw [hsum24]
    have hs0 : ∑ j : Fin 8, GM ⟨16 + i.1, by omega⟩ ⟨j.1, by omega⟩ * v ⟨j.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hEntry]; dsimp only
        have hne : (16 + i.1) / 8 ≠ j.1 / 8 := by omega
        simp only [hne, ↓reduceIte, zero_mul]
    have hs1 : ∑ j : Fin 8, GM ⟨16 + i.1, by omega⟩ ⟨8 + j.1, by omega⟩ * v ⟨8 + j.1, by omega⟩ = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [hEntry]; dsimp only
        have hne : (16 + i.1) / 8 ≠ (8 + j.1) / 8 := by omega
        simp only [hne, ↓reduceIte, zero_mul]
    have hs2 : ∑ j : Fin 8, GM ⟨16 + i.1, by omega⟩ ⟨16 + j.1, by omega⟩ * v ⟨16 + j.1, by omega⟩ =
        ∑ j : Fin 8, Module01.C_E8 i j * v ⟨16 + j.1, by omega⟩ :=
      Finset.sum_congr rfl fun j _ => by
        rw [hEntry]; dsimp only
        have hdiv : (16 + i.1) / 8 = (16 + j.1) / 8 := by omega
        have hmi : (⟨(16 + i.1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = i := Fin.ext (by dsimp only; omega)
        have hmj : (⟨(16 + j.1) % 8, Nat.mod_lt _ (by omega)⟩ : Fin 8) = j := Fin.ext (by dsimp only; omega)
        simp only [hdiv, ↓reduceIte, hmi, hmj]
    rw [hs0, hs1, hs2, zero_add, zero_add]
  rw [hb0, hb1, hb2]

set_option maxHeartbeats 2500000 in
/-- Exact 24D Turyn Leech lattice `Λ_24` Gram matrix properties: symmetric, even, unimodular (`det = 1`),
    explicit integer inverse `G_L24 * G_L24_inv = 1`, positive-definite, AND **pure algebraic rootlessness**:
    `∀ x : Fin 24 → ℤ, x ≠ 0 → 4 ≤ x ⬝ᵥ G_L24.mulVec x` (ZERO vectors of squared norm 2 in all of `Λ_24`!). -/
theorem leech_24d_unimodular_posdef_and_rootless :
    G_L24.IsSymm ∧
    (∀ x : Fin 24 → ℤ, (2 : ℤ) ∣ (x ⬝ᵥ G_L24.mulVec x)) ∧
    G_L24.det = 1 ∧
    G_L24 * G_L24_inv = 1 ∧
    (∀ x : Fin 24 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ G_L24.mulVec x) ∧
    (∀ x : Fin 24 → ℤ, x ≠ 0 → 4 ≤ x ⬝ᵥ G_L24.mulVec x) := by
  have hsym : G_L24.IsSymm := matSymm_of_arrSymmEq (n := 24) Certs.G_L24_arr (by decide)
  have hev : ∀ i : Fin 24, (2 : ℤ) ∣ G_L24 i i := evenDiag_of_arrEvenDiagEq (n := 24) Certs.G_L24_arr (by decide)
  have hquadEven : ∀ x : Fin 24 → ℤ, (2 : ℤ) ∣ (x ⬝ᵥ G_L24.mulVec x) :=
    even_quadForm_of_symm_evenDiag G_L24 hsym hev
  have hcong := Module09.matCongDiag_of_list (n := 24) Certs.W_L24_arr Certs.G_L24_arr Certs.diag_L24_arr (by decide)
  have hlt := lowerTri_of_arrLowerTriPosEq (n := 24) Certs.W_L24_arr (by decide)
  have hcpos := diagPos_of_arrDiagPosEq (n := 24) Certs.diag_L24_arr (by decide)
  have hdet : G_L24.det = 1 := by
    apply det_of_lowerTri_congruence G_L24 W_L24 (fun i => Certs.diag_L24_arr.getD i.1 0) 1 hlt.2 hlt.1 hcong
    dsimp only [W_L24]
    rw [← arrProdDiag_eq_prod Certs.W_L24_arr 24, ← arrProdVec_eq_prod Certs.diag_L24_arr 24]
    decide
  have hinv : G_L24 * G_L24_inv = 1 := by
    have h := Module09.matMul_diag_eq_of_list (m := 24) (k := 24)
      Certs.G_L24_arr Certs.G_L24_inv_arr (Array.replicate 24 1) (by decide)
    rw [G_L24, G_L24_inv, h]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, Array.getD, hij, i.2]
  have hpos : ∀ x : Fin 24 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ G_L24.mulVec x := fun x hx =>
    quadForm_pos_of_posDef G_L24
      (posDef_of_lowerTri_congruence G_L24 W_L24
        (fun i => Certs.diag_L24_arr.getD i.1 0) hsym hlt.2 hlt.1 hcpos hcong) x hx
  -- Pure algebraic rootlessness proof via `cols32 * M_span = H_L24` and `2 G_L24 = H_L24ᵀ (C_E8 ⊕ C_E8 ⊕ C_E8) H_L24`!
  have hrootless : ∀ x : Fin 24 → ℤ, x ≠ 0 → 4 ≤ x ⬝ᵥ G_L24.mulVec x := by
    let G3_arr := G3_arr_leech
    let Ht_arr : Array (Array Int) :=
      Array.ofFn fun i : Fin 24 => Array.ofFn fun j : Fin 24 => arrGet Certs.H_L24_arr j.1 i.1
    let twoG24_arr : Array (Array Int) :=
      Array.ofFn fun i : Fin 24 => Array.ofFn fun j : Fin 24 => 2 * arrGet Certs.G_L24_arr i.1 j.1
    -- Verify `cols32 * M_span = H_L24`
    have hspan : cols32 * M_span = H_L24 := by
      have hI : toMatrix 24 24 (Array.ofFn fun i : Fin 24 => Array.ofFn fun j : Fin 24 => if i.1 == j.1 then (1 : Int) else 0) = 1 := by
        ext i j; simp [toMatrix, arrGet, Matrix.one_apply, Fin.ext_iff]
      let I24_arr : Array (Array Int) :=
        Array.ofFn fun i : Fin 24 => Array.ofFn fun j : Fin 24 => if i.1 == j.1 then (1 : Int) else 0
      -- Use `matMul_pair_eq_of_list` with padded identity or direct `listMatMulEq`
      have hchk : Module09.listMatMulPairEq Certs.cols32_turyn_arr Certs.M_span_L24_arr
          (Array.ofFn fun i : Fin 24 => Array.ofFn fun j : Fin 32 => if j.1 < 24 then arrGet Certs.H_L24_arr i.1 j.1 else 0)
          (Array.ofFn fun i : Fin 32 => Array.ofFn fun j : Fin 24 => if i.1 == j.1 then (1 : Int) else 0) 24 32 24 = true := by decide
      have heq := Module09.matMul_pair_eq_of_list (m := 24) (k := 32) (n := 24) _ _ _ _ hchk
      rw [cols32, M_span, heq]
      ext i j
      simp only [H_L24, toMatrix, Matrix.mul_apply, arrGet, Array.getD, Array.size_ofFn,
        i.2, j.2, dite_true, Array.getElem_ofFn]
      rw [Finset.sum_eq_single (Fin.castLE (by decide : 24 ≤ 32) j)]
      · have hj32 : j.1 < 32 := by omega
        simp [j.2, hj32]
      · intro t _ ht
        have hne : t.1 ≠ j.1 := fun h => ht (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Verify `H_L24ᵀ * G3 * H_L24 = 2 G_L24`
    have hgram : H_L24ᵀ * toMatrix 24 24 G3_arr * H_L24 = (2 : ℤ) • G_L24 := by
      let G3H_arr : Array (Array Int) :=
        let g3l := Module09.toListMat G3_arr
        let ht := Module09.listTransposeAux 24 (Module09.toListMat Certs.H_L24_arr)
        (g3l.map fun r => (ht.map fun c => Module09.listDot r c).toArray).toArray
      have h1 : toMatrix 24 24 G3_arr * H_L24 = toMatrix 24 24 G3H_arr := by
        let I24 : Array (Array Int) := Array.ofFn fun i : Fin 24 => Array.ofFn fun j : Fin 24 => if i.1 == j.1 then (1 : Int) else 0
        have hchk : Module09.listMatMulPairEq G3_arr Certs.H_L24_arr G3H_arr I24 24 24 24 = true := by decide
        have heq := Module09.matMul_pair_eq_of_list (m := 24) (k := 24) (n := 24) _ _ _ _ hchk
        have hI : toMatrix 24 24 I24 = 1 := by
          ext i j; simp [I24, toMatrix, arrGet, Matrix.one_apply, Fin.ext_iff]
        rw [H_L24, heq, hI, Matrix.mul_one]
      have h2 : H_L24ᵀ * toMatrix 24 24 G3H_arr = (2 : ℤ) • G_L24 := by
        let I24 : Array (Array Int) := Array.ofFn fun i : Fin 24 => Array.ofFn fun j : Fin 24 => if i.1 == j.1 then (1 : Int) else 0
        have hchk : Module09.listMatMulPairEq Ht_arr G3H_arr twoG24_arr I24 24 24 24 = true := by decide
        have heq := Module09.matMul_pair_eq_of_list (m := 24) (k := 24) (n := 24) _ _ _ _ hchk
        have hI : toMatrix 24 24 I24 = 1 := by
          ext i j; simp [I24, toMatrix, arrGet, Matrix.one_apply, Fin.ext_iff]
        have hHt : H_L24ᵀ = toMatrix 24 24 Ht_arr := by
          ext i j; simp [H_L24, Ht_arr, toMatrix, arrGet, Matrix.transpose_apply]
        rw [hHt, heq, hI, Matrix.mul_one]
        ext i j; simp [G_L24, twoG24_arr, toMatrix, arrGet, Matrix.smul_apply, smul_eq_mul]
      rw [Matrix.mul_assoc, h1, h2]
    -- Helper lemmas on `Q(u) = u ⬝ᵥ C_E8.mulVec u`
    let Q (u : Fin 8 → ℤ) : ℤ := u ⬝ᵥ Module01.C_E8.mulVec u
    have hQ_even : ∀ u, (2 : ℤ) ∣ Q u := Module01.C_E8_even_quadForm
    have hQ_pos : ∀ u, u ≠ 0 → 2 ≤ Q u := by
      intro u hu
      have hp := quadForm_pos_of_posDef Module01.C_E8 Module01.C_E8_posDef u hu
      obtain ⟨k, hk⟩ := hQ_even u
      simp only [Q] at hk ⊢
      omega
    have hQ_nonneg : ∀ u, 0 ≤ Q u := by
      intro u; by_cases hu : u = 0
      · subst hu; simp [Q]
      · linarith [hQ_pos u hu]
    have hQ_zero_iff : ∀ u, Q u = 0 ↔ u = 0 := by
      intro u; constructor
      · intro h0; by_contra hne; linarith [hQ_pos u hne]
      · intro h0; subst h0; simp [Q]
    have hQT : ∀ u, Q (T_turyn.mulVec u) = 2 * Q u := by
      intro u
      simp only [Q]
      calc (T_turyn.mulVec u) ⬝ᵥ Module01.C_E8.mulVec (T_turyn.mulVec u)
          = (u ᵥ* T_turynᵀ) ⬝ᵥ Module01.C_E8.mulVec (T_turyn.mulVec u) := by
            rw [Matrix.vecMul_transpose]
        _ = u ⬝ᵥ T_turynᵀ.mulVec (Module01.C_E8.mulVec (T_turyn.mulVec u)) := by
            rw [← Matrix.dotProduct_mulVec]
        _ = u ⬝ᵥ (T_turynᵀ * Module01.C_E8 * T_turyn).mulVec u := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = u ⬝ᵥ ((2 : ℤ) • Module01.C_E8).mulVec u := by
            rw [turyn_operator_exact_identities.2.2.2.2.1]
        _ = 2 * (u ⬝ᵥ Module01.C_E8.mulVec u) := by
            rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hQ_imT : ∀ y u, y = T_turyn.mulVec u → y ≠ 0 → 4 ≤ Q y := by
      intro y u hy hyne
      have hune : u ≠ 0 := by intro h0; subst h0; simp at hy; exact hyne hy
      rw [hy, hQT u]; linarith [hQ_pos u hune]
    have hQ_imT_inter_Tbar : ∀ y u v, y = T_turyn.mulVec u → y = Tbar_turyn.mulVec v → y ≠ 0 → 8 ≤ Q y := by
      intro y u v hu hv hyne
      have h1 : Tbar_turyn.mulVec y = (2 : ℤ) • u := by
        rw [hu, Matrix.mulVec_mulVec, turyn_operator_exact_identities.2.2.1, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h2 : T_turyn.mulVec y = (2 : ℤ) • v := by
        rw [hv, Matrix.mulVec_mulVec, turyn_operator_exact_identities.2.1, Matrix.smul_mulVec, Matrix.one_mulVec]
      have hy2 : y = (-2 : ℤ) • (u + v) := by
        have hsum := congrArg (fun M => M.mulVec y) turyn_operator_exact_identities.1
        rw [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, h1, h2] at hsum
        ext k; have hk := congrFun hsum k
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hk ⊢; linarith
      have huvne : u + v ≠ 0 := by intro h0; rw [h0, smul_zero] at hy2; exact hyne hy2
      have hQ4 : Q y = 4 * Q (u + v) := by
        rw [hy2]; simp only [Q, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hQ4]; linarith [hQ_pos (u + v) huvne]
    -- Block structure of `cols32`
    have hcols_blocks : ∀ (w : Fin 32 → ℤ),
        let u0 : Fin 8 → ℤ := fun k => w ⟨k.1, by omega⟩
        let u1 : Fin 8 → ℤ := fun k => w ⟨8 + k.1, by omega⟩
        let u2 : Fin 8 → ℤ := fun k => w ⟨16 + k.1, by omega⟩
        let u3 : Fin 8 → ℤ := fun k => w ⟨24 + k.1, by omega⟩
        let v := cols32.mulVec w
        let a : Fin 8 → ℤ := fun k => v ⟨k.1, by omega⟩
        let b : Fin 8 → ℤ := fun k => v ⟨8 + k.1, by omega⟩
        let c : Fin 8 → ℤ := fun k => v ⟨16 + k.1, by omega⟩
        a = Tbar_turyn.mulVec u0 + T_turyn.mulVec u1 ∧
        b = Tbar_turyn.mulVec u0 + T_turyn.mulVec u2 ∧
        c = Tbar_turyn.mulVec u0 - T_turyn.mulVec u1 - T_turyn.mulVec u2 + (2 : ℤ) • u3 := by
      have hchk0 : arrAll 8 (fun i => arrAll 8 (fun j =>
          (arrGet Certs.cols32_turyn_arr i j == arrGet Certs.Tbar_turyn_arr i j) &&
          (arrGet Certs.cols32_turyn_arr i (8 + j) == arrGet Certs.T_turyn_arr i j) &&
          (arrGet Certs.cols32_turyn_arr i (16 + j) == 0) &&
          (arrGet Certs.cols32_turyn_arr i (24 + j) == 0) &&
          (arrGet Certs.cols32_turyn_arr (8 + i) j == arrGet Certs.Tbar_turyn_arr i j) &&
          (arrGet Certs.cols32_turyn_arr (8 + i) (8 + j) == 0) &&
          (arrGet Certs.cols32_turyn_arr (8 + i) (16 + j) == arrGet Certs.T_turyn_arr i j) &&
          (arrGet Certs.cols32_turyn_arr (8 + i) (24 + j) == 0) &&
          (arrGet Certs.cols32_turyn_arr (16 + i) j == arrGet Certs.Tbar_turyn_arr i j) &&
          (arrGet Certs.cols32_turyn_arr (16 + i) (8 + j) == -(arrGet Certs.T_turyn_arr i j)) &&
          (arrGet Certs.cols32_turyn_arr (16 + i) (16 + j) == -(arrGet Certs.T_turyn_arr i j)) &&
          (arrGet Certs.cols32_turyn_arr (16 + i) (24 + j) == if i == j then (2 : Int) else 0))) = true := by decide
      intro w u0 u1 u2 u3 v a b c
      have hsum32 : ∀ (f : Fin 32 → ℤ),
          ∑ j : Fin 32, f j =
          (∑ j : Fin 8, f ⟨j.1, by omega⟩) + (∑ j : Fin 8, f ⟨8 + j.1, by omega⟩) +
          (∑ j : Fin 8, f ⟨16 + j.1, by omega⟩) + (∑ j : Fin 8, f ⟨24 + j.1, by omega⟩) := by
        intro f
        have h1 : ∑ j : Fin 32, f j =
            (∑ j : Fin 24, f ⟨j.1, by omega⟩) + (∑ j : Fin 8, f ⟨24 + j.1, by omega⟩) := by
          simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.sum_univ_add (a := 24) (b := 8) f
        have h2 : ∑ j : Fin 24, f ⟨j.1, by omega⟩ =
            (∑ j : Fin 16, f ⟨j.1, by omega⟩) + (∑ j : Fin 8, f ⟨16 + j.1, by omega⟩) := by
          simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.sum_univ_add (a := 16) (b := 8) (fun j : Fin 24 => f ⟨j.1, by omega⟩)
        have h3 : ∑ j : Fin 16, f ⟨j.1, by omega⟩ =
            (∑ j : Fin 8, f ⟨j.1, by omega⟩) + (∑ j : Fin 8, f ⟨8 + j.1, by omega⟩) := by
          simpa [Fin.castAdd, Fin.castLE, Fin.natAdd] using Fin.sum_univ_add (a := 8) (b := 8) (fun j : Fin 16 => f ⟨j.1, by omega⟩)
        rw [h1, h2, h3]
      have hget := fun (i j : Fin 8) => (arrAll_true_iff 8 _).mp ((arrAll_true_iff 8 _).mp hchk0 i) j
      refine ⟨?_, ?_, ?_⟩
      · ext i
        simp only [a, v, cols32, Tbar_turyn, T_turyn, toMatrix, Matrix.mulVec, dotProduct,
          Pi.add_apply, u0, u1]
        rw [hsum32]
        have hterm : ∀ j : Fin 8,
            arrGet Certs.cols32_turyn_arr i.1 j.1 = arrGet Certs.Tbar_turyn_arr i.1 j.1 ∧
            arrGet Certs.cols32_turyn_arr i.1 (8 + j.1) = arrGet Certs.T_turyn_arr i.1 j.1 ∧
            arrGet Certs.cols32_turyn_arr i.1 (16 + j.1) = 0 ∧
            arrGet Certs.cols32_turyn_arr i.1 (24 + j.1) = 0 := fun j => by
          have hj := hget i j; simp only [Bool.and_eq_true, beq_iff_eq] at hj
          exact ⟨hj.1.1.1.1.1.1.1.1.1.1.1, hj.1.1.1.1.1.1.1.1.1.1.2, hj.1.1.1.1.1.1.1.1.1.2, hj.1.1.1.1.1.1.1.1.2⟩
        have hs0 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr i.1 j.1 * w ⟨j.1, by omega⟩ =
            ∑ j : Fin 8, arrGet Certs.Tbar_turyn_arr i.1 j.1 * w ⟨j.1, by omega⟩ :=
          Finset.sum_congr rfl fun j _ => by rw [(hterm j).1]
        have hs1 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr i.1 (8 + j.1) * w ⟨8 + j.1, by omega⟩ =
            ∑ j : Fin 8, arrGet Certs.T_turyn_arr i.1 j.1 * w ⟨8 + j.1, by omega⟩ :=
          Finset.sum_congr rfl fun j _ => by rw [(hterm j).2.1]
        have hs2 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr i.1 (16 + j.1) * w ⟨16 + j.1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [(hterm j).2.2.1, zero_mul]
        have hs3 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr i.1 (24 + j.1) * w ⟨24 + j.1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [(hterm j).2.2.2, zero_mul]
        rw [hs0, hs1, hs2, hs3, add_zero, add_zero]
      · ext i
        simp only [b, v, cols32, Tbar_turyn, T_turyn, toMatrix, Matrix.mulVec, dotProduct,
          Pi.add_apply, u0, u2]
        rw [hsum32]
        have hterm : ∀ j : Fin 8,
            arrGet Certs.cols32_turyn_arr (8 + i.1) j.1 = arrGet Certs.Tbar_turyn_arr i.1 j.1 ∧
            arrGet Certs.cols32_turyn_arr (8 + i.1) (8 + j.1) = 0 ∧
            arrGet Certs.cols32_turyn_arr (8 + i.1) (16 + j.1) = arrGet Certs.T_turyn_arr i.1 j.1 ∧
            arrGet Certs.cols32_turyn_arr (8 + i.1) (24 + j.1) = 0 := fun j => by
          have hj := hget i j; simp only [Bool.and_eq_true, beq_iff_eq] at hj
          exact ⟨hj.1.1.1.1.1.1.1.2, hj.1.1.1.1.1.1.2, hj.1.1.1.1.1.2, hj.1.1.1.1.2⟩
        have hs0 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr (8 + i.1) j.1 * w ⟨j.1, by omega⟩ =
            ∑ j : Fin 8, arrGet Certs.Tbar_turyn_arr i.1 j.1 * w ⟨j.1, by omega⟩ :=
          Finset.sum_congr rfl fun j _ => by rw [(hterm j).1]
        have hs1 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr (8 + i.1) (8 + j.1) * w ⟨8 + j.1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [(hterm j).2.1, zero_mul]
        have hs2 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr (8 + i.1) (16 + j.1) * w ⟨16 + j.1, by omega⟩ =
            ∑ j : Fin 8, arrGet Certs.T_turyn_arr i.1 j.1 * w ⟨16 + j.1, by omega⟩ :=
          Finset.sum_congr rfl fun j _ => by rw [(hterm j).2.2.1]
        have hs3 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr (8 + i.1) (24 + j.1) * w ⟨24 + j.1, by omega⟩ = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [(hterm j).2.2.2, zero_mul]
        rw [hs0, hs1, hs2, hs3, add_zero, add_zero]
      · ext i
        simp only [c, v, cols32, Tbar_turyn, T_turyn, toMatrix, Matrix.mulVec, dotProduct,
          Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, u0, u1, u2, u3]
        rw [hsum32]
        have hterm : ∀ j : Fin 8,
            arrGet Certs.cols32_turyn_arr (16 + i.1) j.1 = arrGet Certs.Tbar_turyn_arr i.1 j.1 ∧
            arrGet Certs.cols32_turyn_arr (16 + i.1) (8 + j.1) = -(arrGet Certs.T_turyn_arr i.1 j.1) ∧
            arrGet Certs.cols32_turyn_arr (16 + i.1) (16 + j.1) = -(arrGet Certs.T_turyn_arr i.1 j.1) ∧
            arrGet Certs.cols32_turyn_arr (16 + i.1) (24 + j.1) = if i.1 = j.1 then 2 else 0 := fun j => by
          have hj := hget i j; simp only [Bool.and_eq_true, beq_iff_eq] at hj
          exact ⟨hj.1.1.1.2, hj.1.1.2, hj.1.2, hj.2⟩
        have h4 : ∑ j : Fin 8, (if i.1 = j.1 then (2 : ℤ) else 0) * w ⟨24 + j.1, by omega⟩ =
            2 * w ⟨24 + i.1, by omega⟩ := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; have : i.1 ≠ j.1 := fun h => hne (Fin.ext h).symm; simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs0 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr (16 + i.1) j.1 * w ⟨j.1, by omega⟩ =
            ∑ j : Fin 8, arrGet Certs.Tbar_turyn_arr i.1 j.1 * w ⟨j.1, by omega⟩ :=
          Finset.sum_congr rfl fun j _ => by rw [(hterm j).1]
        have hs1 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr (16 + i.1) (8 + j.1) * w ⟨8 + j.1, by omega⟩ =
            -(∑ j : Fin 8, arrGet Certs.T_turyn_arr i.1 j.1 * w ⟨8 + j.1, by omega⟩) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [(hterm j).2.1, neg_mul]
        have hs2 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr (16 + i.1) (16 + j.1) * w ⟨16 + j.1, by omega⟩ =
            -(∑ j : Fin 8, arrGet Certs.T_turyn_arr i.1 j.1 * w ⟨16 + j.1, by omega⟩) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [(hterm j).2.2.1, neg_mul]
        have hs3 : ∑ j : Fin 8, arrGet Certs.cols32_turyn_arr (16 + i.1) (24 + j.1) * w ⟨24 + j.1, by omega⟩ =
            2 * w ⟨24 + i.1, by omega⟩ := by
          calc _ = ∑ j : Fin 8, (if i.1 = j.1 then (2 : ℤ) else 0) * w ⟨24 + j.1, by omega⟩ :=
                Finset.sum_congr rfl fun j _ => by rw [(hterm j).2.2.2]
            _ = 2 * w ⟨24 + i.1, by omega⟩ := h4
        rw [hs0, hs1, hs2, hs3]
        ring
    -- Now prove `4 ≤ x ⬝ᵥ G_L24.mulVec x` for ANY nonzero `x : Fin 24 → ℤ`!
    intro x hx
    by_contra hlt4
    have hq2 : x ⬝ᵥ G_L24.mulVec x = 2 := by
      have hp := hpos x hx
      obtain ⟨k, hk⟩ := hquadEven x
      omega
    let w := M_span.mulVec x
    let v := H_L24.mulVec x
    have hv_eq : v = cols32.mulVec w := by
      simp only [v, w, Matrix.mulVec_mulVec, hspan]
    let a : Fin 8 → ℤ := fun k => v ⟨k.1, by omega⟩
    let b : Fin 8 → ℤ := fun k => v ⟨8 + k.1, by omega⟩
    let c : Fin 8 → ℤ := fun k => v ⟨16 + k.1, by omega⟩
    -- Exact block norm sum `Q a + Q b + Q c = 2 (x ⬝ᵥ G_L24.mulVec x) = 4`
    have hQabc : Q a + Q b + Q c = 4 := by
      have hG3 : v ⬝ᵥ (toMatrix 24 24 G3_arr).mulVec v = 2 * (x ⬝ᵥ G_L24.mulVec x) := by
        calc v ⬝ᵥ (toMatrix 24 24 G3_arr).mulVec v
            = (x ᵥ* H_L24ᵀ) ⬝ᵥ (toMatrix 24 24 G3_arr).mulVec (H_L24.mulVec x) := by
              simp only [v]; rw [Matrix.vecMul_transpose]
          _ = x ⬝ᵥ H_L24ᵀ.mulVec ((toMatrix 24 24 G3_arr).mulVec (H_L24.mulVec x)) := by
              rw [← Matrix.dotProduct_mulVec]
          _ = x ⬝ᵥ (H_L24ᵀ * toMatrix 24 24 G3_arr * H_L24).mulVec x := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = x ⬝ᵥ ((2 : ℤ) • G_L24).mulVec x := by rw [hgram]
          _ = 2 * (x ⬝ᵥ G_L24.mulVec x) := by
              rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hsplit : v ⬝ᵥ (toMatrix 24 24 G3_arr).mulVec v = Q a + Q b + Q c :=
        leech_g3_quad_split v
      linarith [hG3, hsplit, hq2]
    -- Extract Turyn image witnesses: `a - b, a - c, b - c ∈ im(T)` and `a + b + c ∈ im(Tbar)`!
    let u0 : Fin 8 → ℤ := fun k => w ⟨k.1, by omega⟩
    let u1 : Fin 8 → ℤ := fun k => w ⟨8 + k.1, by omega⟩
    let u2 : Fin 8 → ℤ := fun k => w ⟨16 + k.1, by omega⟩
    let u3 : Fin 8 → ℤ := fun k => w ⟨24 + k.1, by omega⟩
    have ⟨ha_eq, hb_eq, hc_eq⟩ := hcols_blocks w
    have ha_eq' : a = Tbar_turyn.mulVec u0 + T_turyn.mulVec u1 := by simpa [a, hv_eq] using ha_eq
    have hb_eq' : b = Tbar_turyn.mulVec u0 + T_turyn.mulVec u2 := by simpa [b, hv_eq] using hb_eq
    have hc_eq' : c = Tbar_turyn.mulVec u0 - T_turyn.mulVec u1 - T_turyn.mulVec u2 + (2 : ℤ) • u3 := by
      simpa [c, hv_eq] using hc_eq
    have h2u3_T : (2 : ℤ) • u3 = T_turyn.mulVec (Tbar_turyn.mulVec u3) := by
      rw [Matrix.mulVec_mulVec, turyn_operator_exact_identities.2.1, Matrix.smul_mulVec, Matrix.one_mulVec]
    have h2u3_Tb : (2 : ℤ) • u3 = Tbar_turyn.mulVec (T_turyn.mulVec u3) := by
      rw [Matrix.mulVec_mulVec, turyn_operator_exact_identities.2.2.1, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hab_T : a - b = T_turyn.mulVec (u1 - u2) := by
      rw [ha_eq', hb_eq', Matrix.mulVec_sub]; ext k; simp
    have hac_T : a - c = T_turyn.mulVec ((2 : ℤ) • u1 + u2 - Tbar_turyn.mulVec u3) := by
      rw [ha_eq', hc_eq', h2u3_T, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
      ext k; simp; ring
    have hbc_T : b - c = T_turyn.mulVec (u1 + (2 : ℤ) • u2 - Tbar_turyn.mulVec u3) := by
      rw [hb_eq', hc_eq', h2u3_T, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
      ext k; simp; ring
    have habc_Tb : a + b + c = Tbar_turyn.mulVec ((3 : ℤ) • u0 + T_turyn.mulVec u3) := by
      rw [ha_eq', hb_eq', hc_eq', h2u3_Tb, Matrix.mulVec_add, Matrix.mulVec_smul]
      ext k; simp; ring
    -- Case analysis on even nonnegative integers `Q a + Q b + Q c = 4`!
    obtain ⟨ka, hka⟩ := hQ_even a
    obtain ⟨kb, hkb⟩ := hQ_even b
    obtain ⟨kc, hkc⟩ := hQ_even c
    have hna := hQ_nonneg a; have hnb := hQ_nonneg b; have hnc := hQ_nonneg c
    have hcases : (Q a = 4 ∧ Q b = 0 ∧ Q c = 0) ∨ (Q a = 0 ∧ Q b = 4 ∧ Q c = 0) ∨
                  (Q a = 0 ∧ Q b = 0 ∧ Q c = 4) ∨ (Q a = 2 ∧ Q b = 2 ∧ Q c = 0) ∨
                  (Q a = 2 ∧ Q b = 0 ∧ Q c = 2) ∨ (Q a = 0 ∧ Q b = 2 ∧ Q c = 2) := by omega
    rcases hcases with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hb0 := (hQ_zero_iff b).mp h2; have hc0 := (hQ_zero_iff c).mp h3
      have haT : a = T_turyn.mulVec (u1 - u2) := by simpa [hb0] using hab_T
      have haTb : a = Tbar_turyn.mulVec ((3 : ℤ) • u0 + T_turyn.mulVec u3) := by simpa [hb0, hc0] using habc_Tb
      have hane : a ≠ 0 := fun h => by rw [h, (hQ_zero_iff 0).mpr rfl] at h1; omega
      linarith [hQ_imT_inter_Tbar a _ _ haT haTb hane]
    · have ha0 := (hQ_zero_iff a).mp h1; have hc0 := (hQ_zero_iff c).mp h3
      have hbT : b = T_turyn.mulVec (-(u1 - u2)) := by
        rw [Matrix.mulVec_neg, ← hab_T, ha0]; simp
      have hbTb : b = Tbar_turyn.mulVec ((3 : ℤ) • u0 + T_turyn.mulVec u3) := by simpa [ha0, hc0] using habc_Tb
      have hbne : b ≠ 0 := fun h => by rw [h, (hQ_zero_iff 0).mpr rfl] at h2; omega
      linarith [hQ_imT_inter_Tbar b _ _ hbT hbTb hbne]
    · have ha0 := (hQ_zero_iff a).mp h1; have hb0 := (hQ_zero_iff b).mp h2
      have hcT : c = T_turyn.mulVec (-((2 : ℤ) • u1 + u2 - Tbar_turyn.mulVec u3)) := by
        rw [Matrix.mulVec_neg, ← hac_T, ha0]; simp
      have hcTb : c = Tbar_turyn.mulVec ((3 : ℤ) • u0 + T_turyn.mulVec u3) := by simpa [ha0, hb0] using habc_Tb
      have hcne : c ≠ 0 := fun h => by rw [h, (hQ_zero_iff 0).mpr rfl] at h3; omega
      linarith [hQ_imT_inter_Tbar c _ _ hcT hcTb hcne]
    · have hc0 := (hQ_zero_iff c).mp h3
      have haT : a = T_turyn.mulVec ((2 : ℤ) • u1 + u2 - Tbar_turyn.mulVec u3) := by simpa [hc0] using hac_T
      have hane : a ≠ 0 := fun h => by rw [h, (hQ_zero_iff 0).mpr rfl] at h1; omega
      linarith [hQ_imT a _ haT hane]
    · have hb0 := (hQ_zero_iff b).mp h2
      have haT : a = T_turyn.mulVec (u1 - u2) := by simpa [hb0] using hab_T
      have hane : a ≠ 0 := fun h => by rw [h, (hQ_zero_iff 0).mpr rfl] at h1; omega
      linarith [hQ_imT a _ haT hane]
    · have ha0 := (hQ_zero_iff a).mp h1
      have hbT : b = T_turyn.mulVec (-(u1 - u2)) := by
        rw [Matrix.mulVec_neg, ← hab_T, ha0]; simp
      have hbne : b ≠ 0 := fun h => by rw [h, (hQ_zero_iff 0).mpr rfl] at h2; omega
      linarith [hQ_imT b _ hbT hbne]
  exact ⟨hsym, hquadEven, hdet, hinv, hpos, hrootless⟩

/-- Exact Leech theta series `Θ_{Λ_24}(τ) = E_4(τ)³ - 720 Δ(τ) = 1 + 0q + 196560 q² + 16773120 q³ + ...`
    and Turyn kissing-number decomposition `720 + 11520 + 184320 = 196560`. -/
def eulerProdZ (N : Nat) : Array Int :=
  (List.range N).foldl (fun acc m0 =>
    let m := m0 + 1
    let factor : Array Int := Array.ofFn fun k : Fin (N + 1) =>
      if k.1 == 0 then (1 : Int) else if k.1 == m then -1 else 0
    polyMulZ acc factor N) (Array.ofFn fun k : Fin (N + 1) => if k.1 == 0 then (1 : Int) else 0)

theorem leech_theta_series_and_kissing_196560 :
    let e4 : Array Int := Array.ofFn (fun n : Fin 7 => if n.1 == 0 then (1 : Int) else 240 * sigmaK n.1 3)
    let e4_2 := polyMulZ e4 e4 6
    let e4_3 := polyMulZ e4_2 e4 6
    let eu := eulerProdZ 5
    let p2 := polyMulZ eu eu 5
    let p4 := polyMulZ p2 p2 5
    let p8 := polyMulZ p4 p4 5
    let p16 := polyMulZ p8 p8 5
    let p24 := polyMulZ p16 p8 5
    let delAt (n : Nat) : Int := if n == 0 then 0 else p24.getD (n - 1) 0
    let th (n : Nat) : Int := e4_3.getD n 0 - 720 * delAt n
    th 0 = 1 ∧ th 1 = 0 ∧ th 2 = 196560 ∧ th 3 = 16773120 ∧
    720 + 11520 + 184320 = 196560 := by
  decide

/-! ## 4. Theorem 21: Taxicab 1729 Minimality, Ramanujan Nested Radical & Mock Theta `f(q) < 4/3` -/

def cubeSumsLt1729 : List Nat :=
  (((List.range 12).flatMap fun a0 =>
    let a := a0 + 1
    ((List.range 12).filter (fun b0 => a ≤ b0 + 1)).map fun b0 =>
      a ^ 3 + (b0 + 1) ^ 3)).filter (· < 1729)

def listNoDupNat : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && listNoDupNat xs

/-- Exact Hardy–Ramanujan Taxicab `Ta(2) = 1729 = 1³ + 12³ = 9³ + 10³ = 7 · 13 · 19`
    and exhaustive minimality across all positive-cube sums `< 1729` (every `1 ≤ a ≤ b` with
    `a³ + b³ < 1729` has `b ≤ 12`, and all such sums are pairwise distinct!). -/
theorem taxicab_1729_exact_minimality :
    1 ^ 3 + 12 ^ 3 = 1729 ∧ 9 ^ 3 + 10 ^ 3 = 1729 ∧ 7 * 13 * 19 = 1729 ∧
    13 ^ 3 > 1729 ∧
    listNoDupNat cubeSumsLt1729 = true := by
  decide

/-- Ramanujan nested-radical telescopic identity: `n + 2 = √(1 + (n + 1)(n + 3))` for ALL `n : ℕ`
    (yielding `3 = √(1 + 2 √(1 + 3 √(1 + ...)))` at `n = 1`). -/
theorem ramanujan_nested_radical_identity (n : ℕ) :
    ((n : ℝ) + 2) = Real.sqrt (1 + ((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
  have hsq : 1 + ((n : ℝ) + 1) * ((n : ℝ) + 3) = ((n : ℝ) + 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- Ramanujan 3rd-order mock theta partial sum `f_N(q) = ∑_{n=0}^N q^{n²} / (-q; q)_n²`. -/
noncomputable def mockThetaPartial (q : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), q ^ (n ^ 2) / (∏ k ∈ Finset.range n, (1 + q ^ (k + 1)) ^ 2)

/-- Universal analytic upper bound for ALL `q ∈ (0, 1)` and ALL `N : ℕ`:
    `1 ≤ f_N(q) < 4/3`, with exact geometric limit `∑' n, (1/4)^n = 4/3`. -/
theorem mock_theta_universal_bound_four_thirds :
    (∀ q : ℝ, 0 < q → q < 1 → ∀ N : ℕ, 1 ≤ mockThetaPartial q N ∧ mockThetaPartial q N < 4 / 3) ∧
    (∑' n : ℕ, ((1 / 4 : ℝ) ^ n)) = 4 / 3 := by
  constructor
  · intro q hq0 hq1 N
    have hterm_nonneg : ∀ n : ℕ, 0 ≤ q ^ (n ^ 2) / (∏ k ∈ Finset.range n, (1 + q ^ (k + 1)) ^ 2) := by
      intro n; positivity
    have hge1 : 1 ≤ mockThetaPartial q N := by
      have h0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.succ_pos N)
      have hle := Finset.single_le_sum (fun n _ => hterm_nonneg n) h0
      unfold mockThetaPartial
      simpa using hle
    have hterm_le : ∀ n : ℕ,
        q ^ (n ^ 2) / (∏ k ∈ Finset.range n, (1 + q ^ (k + 1)) ^ 2) ≤ (1 / 4 : ℝ) ^ n := by
      intro n
      have hden_pos : 0 < ∏ k ∈ Finset.range n, (1 + q ^ (k + 1)) ^ 2 := by positivity
      have hden_ge_all : ∀ m : ℕ, 4 ^ m * (∏ k ∈ Finset.range m, q ^ (k + 1)) ≤
          ∏ k ∈ Finset.range m, (1 + q ^ (k + 1)) ^ 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, Finset.prod_range_succ, Finset.prod_range_succ]
          have h1 : 4 * q ^ (m + 1) ≤ (1 + q ^ (m + 1)) ^ 2 := by
            have : (1 - q ^ (m + 1)) ^ 2 ≥ 0 := sq_nonneg _
            nlinarith
          calc 4 ^ m * 4 * ((∏ k ∈ Finset.range m, q ^ (k + 1)) * q ^ (m + 1))
              = (4 ^ m * ∏ k ∈ Finset.range m, q ^ (k + 1)) * (4 * q ^ (m + 1)) := by ring
            _ ≤ (∏ k ∈ Finset.range m, (1 + q ^ (k + 1)) ^ 2) * (1 + q ^ (m + 1)) ^ 2 :=
              mul_le_mul ih h1 (by positivity) (by positivity)
      have hden_ge := hden_ge_all n
      have hprod_q : ∏ k ∈ Finset.range n, q ^ (k + 1) = q ^ (∑ k ∈ Finset.range n, (k + 1)) := by
        rw [Finset.prod_pow_eq_pow_sum]
      have hsum_le_all : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k + 1) ≤ m ^ 2 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          nlinarith
      have hsum_le := hsum_le_all n
      have hqpow_le : q ^ (n ^ 2) ≤ ∏ k ∈ Finset.range n, q ^ (k + 1) := by
        rw [hprod_q]
        exact pow_le_pow_of_le_one (le_of_lt hq0) (le_of_lt hq1) hsum_le
      have h4pos : (0 : ℝ) < 4 ^ n := by positivity
      rw [div_le_iff₀ hden_pos, one_div, inv_pow, mul_comm, ← div_eq_mul_inv, le_div_iff₀ h4pos]
      nlinarith [hqpow_le, hden_ge]
    have hsum_le : mockThetaPartial q N ≤ ∑ n ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ n :=
      Finset.sum_le_sum fun n _ => hterm_le n
    have hgeom : ∑ n ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ n = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ (N + 1)) := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      ring
    have hlt43 : ∑ n ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ n < 4 / 3 := by
      rw [hgeom]
      have hp : (0 : ℝ) < (1 / 4 : ℝ) ^ (N + 1) := by positivity
      linarith
    exact ⟨hge1, lt_of_le_of_lt hsum_le hlt43⟩
  · rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num

end E8IVM.Module10
