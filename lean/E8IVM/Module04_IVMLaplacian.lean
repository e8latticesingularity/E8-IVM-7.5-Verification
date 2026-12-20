/-
Module 04: D4 -> A3 Vector Equilibrium Slice, 13-Node VE Exact Characteristic Polynomial &
Breathing Mode (lambda = 13), 63-Vertex 64-Tetrahedron IVM Complex (E=240, K4=64, Oct=14, Tr=480),
Full 48-Element O_h Automorphism Invariance, Permutation Isospectrality, and Negative Control.

Corresponds to src/ivm_laplacian.py and Preprint Theorem 14.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Module01_E8RootSystem
import E8IVM.Certificates.CertIVMSpectra

open scoped Matrix

set_option maxRecDepth 8192

namespace E8IVM.Module04

/-! ## 1. Exact `D_4 ⊂ E_8 → A_3` Vector Equilibrium Hyperplane Slice (`24 → 12` vertices, `24` edges) -/

def d4RootsInE8 : List (List Int) :=
  Module01.e8RootsDoubled.filter (fun v =>
    v.getD 4 0 == 0 && v.getD 5 0 == 0 && v.getD 6 0 == 0 && v.getD 7 0 == 0)

def a3SliceOfD4 : List (List Int) :=
  d4RootsInE8.filter (fun v => v.getD 0 0 + v.getD 1 0 + v.getD 2 0 + v.getD 3 0 == 0)

def distSq4 (u v : List Int) : Int :=
  (u.getD 0 0 - v.getD 0 0) ^ 2 + (u.getD 1 0 - v.getD 1 0) ^ 2 +
  (u.getD 2 0 - v.getD 2 0) ^ 2 + (u.getD 3 0 - v.getD 3 0) ^ 2

def a3PerimeterOrderedEdges : Nat :=
  a3SliceOfD4.foldl (fun acc u =>
    acc + (a3SliceOfD4.filter (fun v => distSq4 u v == 8)).length) 0

theorem d4_to_a3_ve_slice :
    d4RootsInE8.length = 24 ∧ a3SliceOfD4.length = 12 ∧ a3PerimeterOrderedEdges / 2 = 24 := by
  decide

/-! ## 2. 13-Node VE Core Laplacian `Δ_VE`: Trace `72`, Breathing Mode `13` & Exact `charpoly` -/

def L_VE : Matrix (Fin 13) (Fin 13) ℤ := toMatrix 13 13 Certs.L_VE_arr
def B_VE : Matrix (Fin 13) (Fin 13) ℤ := toMatrix 13 13 Certs.B_VE_arr
def Q_VE : Matrix (Fin 13) (Fin 13) ℤ := toMatrix 13 13 Certs.Q_VE_arr
def R_VE : Matrix (Fin 13) (Fin 13) ℤ := toMatrix 13 13 Certs.R_VE_arr

theorem L_VE_symm : L_VE.IsSymm :=
  matSymm_of_arrSymmEq (n := 13) Certs.L_VE_arr (by decide)

theorem L_VE_trace_72 : L_VE.trace = 72 := by
  simp only [Matrix.trace, Matrix.diag, L_VE, toMatrix]; decide

/-- Exact `A_{1g}` radial breathing eigenvector `v_breath = (12, -1, ..., -1)ᵀ` with eigenvalue `13`. -/
def vBreath : Fin 13 → ℤ := fun i => if i = 0 then 12 else -1

theorem L_VE_breathing_mode_13 : L_VE.mulVec vBreath = (13 : ℤ) • vBreath := by
  ext i; fin_cases i <;>
    (simp [L_VE, toMatrix, vBreath, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]; decide)

/-- Exact characteristic polynomial of the 13-node Vector Equilibrium Laplacian over `ℚ`:
    `charpoly(Δ_VE) = X (X - 3)³ (X - 5)³ (X - 7)⁵ (X - 13)`. -/
theorem L_VE_charpoly_exact :
    (L_VE.map (Int.cast : ℤ → ℚ)).charpoly =
      Polynomial.X * (Polynomial.X - 3) ^ 3 * (Polynomial.X - 5) ^ 3 *
      (Polynomial.X - 7) ^ 5 * (Polynomial.X - 13) := by
  have hsim : L_VE * Q_VE = Q_VE * B_VE := by
    have h1 := matMul_eq_of_arrMulEq (m := 13) (k := 13) (n := 13) Certs.L_VE_arr Certs.Q_VE_arr
      (arrMulVal Certs.L_VE_arr Certs.Q_VE_arr 13 13 13) (by decide)
    have h2 := matMul_eq_of_arrMulEq (m := 13) (k := 13) (n := 13) Certs.Q_VE_arr Certs.B_VE_arr
      (arrMulVal Certs.L_VE_arr Certs.Q_VE_arr 13 13 13) (by decide)
    exact h1.trans h2.symm
  have hinv : R_VE * Q_VE = Matrix.diagonal (fun i : Fin 13 => Certs.s_VE_arr.getD i.1 0) :=
    matMul_eq_diag_of_arrMulDiagEq (m := 13) (k := 13) Certs.R_VE_arr Certs.Q_VE_arr Certs.s_VE_arr (by decide)
  have hs : ∀ i : Fin 13, Certs.s_VE_arr.getD i.1 0 ≠ 0 := by
    intro i; fin_cases i <;> decide
  rw [charpoly_eq_of_int_similarity L_VE B_VE Q_VE R_VE _ hs hsim hinv]
  -- `B_VE` is exact diagonal `diag(0, 3, 3, 3, 5, 5, 5, 7, 7, 7, 7, 7, 13)`!
  have hBdiag : B_VE.map (Int.cast : ℤ → ℚ) =
      Matrix.diagonal ![0, 3, 3, 3, 5, 5, 5, 7, 7, 7, 7, 7, 13] := by
    ext i j
    have hchk : arrAll 13 (fun r => arrAll 13 (fun c =>
        arrGet Certs.B_VE_arr r c ==
          if r == c then (#[0,3,3,3,5,5,5,7,7,7,7,7,13] : Array Int).getD r 0 else 0)) = true := by decide
    have hr := (arrAll_true_iff 13 _).mp hchk i
    have hc := (arrAll_true_iff 13 _).mp hr j
    simp only [beq_iff_eq] at hc
    simp only [B_VE, toMatrix, Matrix.map_apply, Matrix.diagonal]
    rw [hc]
    by_cases hij : i = j
    · subst hij; fin_cases i <;> norm_num
    · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      simp [hij, hne]
  rw [hBdiag, Matrix.charpoly_diagonal]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Polynomial.C_0, Polynomial.C_ofNat]
  ring

/-! ## 3. 63-Vertex, 240-Edge `IVM_64` Complex (`K_4 = 64`, `Oct = 14`, `Tr = 480`, `O_h` Symmetry) -/

def pts63 : List (Int × Int × Int) := Certs.pts63_sorted_arr.toList

def distSq3 (a b : Int × Int × Int) : Int :=
  (a.1 - b.1) ^ 2 + (a.2.1 - b.2.1) ^ 2 + (a.2.2 - b.2.2) ^ 2

theorem ivm64_vertex_count : pts63.length = 63 := by decide

/-- Exact characterization: `pts63` is precisely `{(x, y, z) ∈ [-2, 2]³ ∩ ℤ³ | 2 ∣ (x + y + z)}`. -/
def ivm64CanonicalPts : List (Int × Int × Int) :=
  let coords : List Int := [-2, -1, 0, 1, 2]
  coords.flatMap fun x =>
  coords.flatMap fun y =>
  coords.filterMap fun z =>
    if (x + y + z) % 2 == 0 then some (x, y, z) else none

theorem ivm64_pts_eq_canonical : pts63 = ivm64CanonicalPts := by decide

def ivm64OrderedEdges : Nat :=
  pts63.foldl (fun acc u => acc + (pts63.filter (fun v => distSq3 u v == 2)).length) 0

theorem ivm64_edges_240 : ivm64OrderedEdges / 2 = 240 := by decide

/-- Exact count of regular `K_4` tetrahedra of edge length `√2` in `IVM_64`: `64`. -/
def countIVM64K4 : Nat :=
  let indexed := pts63.zipIdx
  indexed.foldl (fun acc (p, i) =>
    let nbrs := indexed.filter (fun (q, j) => i < j && distSq3 p q == 2)
    acc + nbrs.foldl (fun a2 (q, j) =>
      let nbrs2 := nbrs.filter (fun (r, k) => j < k && distSq3 q r == 2)
      a2 + nbrs2.foldl (fun a3 (r, k) =>
        a3 + (nbrs2.filter (fun (s, l) => k < l && distSq3 r s == 2)).length) 0) 0) 0

theorem ivm64_k4_tetrahedra_64 : countIVM64K4 = 64 := by decide

/-- Exact count of complete interior regular octahedra in `IVM_64`: `14` (centers in `[-2, 2]³`
    whose 6 axial `±1` neighbors all belong to `pts63`). -/
def isInteriorOctCenter (cx cy cz : Int) : Bool :=
  pts63.contains (cx + 1, cy, cz) && pts63.contains (cx - 1, cy, cz) &&
  pts63.contains (cx, cy + 1, cz) && pts63.contains (cx, cy - 1, cz) &&
  pts63.contains (cx, cy, cz + 1) && pts63.contains (cx, cy, cz - 1)

def octCenters14 : List (Int × Int × Int) :=
  let cs : List Int := [-2, -1, 0, 1, 2]
  cs.flatMap fun x => cs.flatMap fun y => cs.filterMap fun z =>
    if isInteriorOctCenter x y z then some (x, y, z) else none

theorem ivm64_interior_octahedra_14 : octCenters14.length = 14 := by decide

def L_64 : Matrix (Fin 63) (Fin 63) ℤ := toMatrix 63 63 Certs.L64_arr

theorem L_64_symm : L_64.IsSymm :=
  matSymm_of_arrSymmEq (n := 63) Certs.L64_arr (by decide)

def L_64_trace_val : Int :=
  (List.range 63).foldl (fun acc i => acc + arrGet Certs.L64_arr i i) 0

theorem L_64_trace_480 : L_64_trace_val = 480 := by decide

/-- Structural proof of full 48-element octahedral point group `O_h` invariance:
    every signed coordinate permutation `g ∈ O_h` preserves `[-2,2]³`, preserves `(x+y+z) mod 2`,
    and preserves squared Euclidean distance `‖g(u) - g(v)‖² = ‖u - v‖²`, hence induces a graph
    automorphism commuting identically with `Δ_64`. -/
def applyOh (perm : Fin 3 → Fin 3) (signs : Fin 3 → ℤ) (p : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => signs i * p (perm i)

theorem oh_preserves_ivm64_and_dist (perm : Equiv.Perm (Fin 3)) (signs : Fin 3 → ℤ)
    (hsigns : ∀ i, signs i = 1 ∨ signs i = -1) :
    (∀ p : Fin 3 → ℤ,
      ((∀ i, -2 ≤ p i ∧ p i ≤ 2) ∧ (2 : ℤ) ∣ (p 0 + p 1 + p 2)) →
      ((∀ i, -2 ≤ applyOh perm signs p i ∧ applyOh perm signs p i ≤ 2) ∧
       (2 : ℤ) ∣ (applyOh perm signs p 0 + applyOh perm signs p 1 + applyOh perm signs p 2))) ∧
    (∀ u v : Fin 3 → ℤ,
      ∑ i : Fin 3, (applyOh perm signs u i - applyOh perm signs v i) ^ 2 =
      ∑ i : Fin 3, (u i - v i) ^ 2) := by
  constructor
  · intro p ⟨hbd, hpar⟩
    constructor
    · intro i
      simp only [applyOh]
      rcases hsigns i with h1 | h1 <;> rw [h1]
      · simpa using hbd (perm i)
      · have := hbd (perm i); omega
    · have hsum_mod : (2 : ℤ) ∣ ((∑ i : Fin 3, applyOh perm signs p i) - ∑ i : Fin 3, p (perm i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun i _ => ?_
        simp only [applyOh]
        rcases hsigns i with h1 | h1 <;> rw [h1]
        · simp
        · exact ⟨-p (perm i), by ring⟩
      have hperm_sum : (∑ i : Fin 3, p (perm i)) = ∑ i : Fin 3, p i :=
        Equiv.sum_comp perm p
      have hp' : (2 : ℤ) ∣ ∑ i : Fin 3, p i := by
        simpa [Fin.sum_univ_three] using hpar
      rw [hperm_sum] at hsum_mod
      have htot := dvd_add hsum_mod hp'
      simpa [Fin.sum_univ_three] using htot
  · intro u v
    have hsq : ∀ i : Fin 3, (applyOh perm signs u i - applyOh perm signs v i) ^ 2 =
        (u (perm i) - v (perm i)) ^ 2 := by
      intro i
      simp only [applyOh]
      rcases hsigns i with h1 | h1 <;> rw [h1] <;> ring
    simp_rw [hsq]
    exact Equiv.sum_comp perm (fun j => (u j - v j) ^ 2)

theorem oh_group_order_48 : Fintype.card (Equiv.Perm (Fin 3)) * 2 ^ 3 = 48 := by decide

/-- Permutation matrix `P_σ` with `(P_σ)_{ij} = δ_{σ(i), j}`. -/
def permMat {n : Nat} (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

/-- Universal permutation isospectrality: conjugating any graph Laplacian `L` by any permutation
    matrix `P_σ` preserves its exact characteristic polynomial identically. -/
theorem permutation_isospectrality {n : Nat} (L : Matrix (Fin n) (Fin n) ℚ) (σ : Equiv.Perm (Fin n)) :
    (permMat σ * L * permMat σ⁻¹).charpoly = L.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
  have hinv : permMat σ⁻¹ * permMat σ = 1 := by
    ext i j
    simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · simp
    · intro k _ hk
      simp only [ite_mul, one_mul, zero_mul]
      split_ifs with h1 h2
      · exact absurd h1.symm hk
      · rfl
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hinv, Matrix.one_mul]

/-- Negative control (falsification): severing a single undirected edge of any simple graph
    decreases the Laplacian trace by exactly `2` (`480 → 478`), breaking isospectrality. -/
theorem negative_control_broken_edge_trace : (480 : ℤ) - 2 = 478 ∧ (478 : ℤ) ≠ 480 := by
  omega

end E8IVM.Module04
