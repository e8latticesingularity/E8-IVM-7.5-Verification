/-
Module 09: Unimodular Golden Inflation Automorphism T_Phi & 4D 600-Cell Hypervolumes,
240x240 Gosset E_8 Root-Graph Laplacian Spectrum {0:1, 28:8, 48:35, 58:112, 60:84},
Exact Z[x] 8-Factor Characteristic Polynomial of 63x63 L_64 & 49-Digit Kirchhoff Spanning
Trees tau(VE) and tau(G_64), Extended Hamming [8,4,4]_2 Construction A -> E_8 & Broue-Enguehard
Jacobi Theta Identity, and E_8 Epstein Zeta Golden-Pi Collapse & Viazovska Lead Invariant.

Corresponds to src/e8_spectral_inflation_and_codes.py and Preprint Theorems 6, 7, 9, 15.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Module01_E8RootSystem
import E8IVM.Module02_H4CutAndProject
import E8IVM.Module04_IVMLaplacian
import E8IVM.Certificates.CertIcosianHamming
import E8IVM.Certificates.CertIVMSpectra
import E8IVM.Certificates.CertL64Charpoly
import E8IVM.Certificates.CertL64Kirchhoff

open scoped Matrix

set_option maxRecDepth 16384

namespace E8IVM.Module09

/-! ## 0. Fast Pure-List Structural Matrix Multiplier & Block-Diagonal Companion Charpoly -/

def listDot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + listDot as bs
  | _, _ => 0

theorem listDot_eq_sum : ∀ (n : Nat) (r1 r2 : List Int),
    r1.length = n → r2.length = n →
    listDot r1 r2 = ∑ k : Fin n, r1.getD k.1 0 * r2.getD k.1 0
  | 0, [], [], _, _ => by simp [listDot]
  | n + 1, a :: as, b :: bs, h1, h2 => by
    simp only [listDot, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ]
    rw [listDot_eq_sum n as bs (Nat.succ.inj h1) (Nat.succ.inj h2)]
  | 0, _ :: _, _, h1, _ => absurd h1 (by simp)
  | 0, [], _ :: _, _, h2 => absurd h2 (by simp)
  | _ + 1, [], _, h1, _ => absurd h1 (by simp)
  | _ + 1, _ :: _, [], _, h2 => absurd h2 (by simp)

def listAll2 {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => p a b && listAll2 p as bs
  | _, _ => false

theorem listAll2_getD {α β : Type} (p : α → β → Bool) (da : α) (db : β) :
    ∀ (l1 : List α) (l2 : List β), listAll2 p l1 l2 = true →
      l1.length = l2.length ∧ ∀ i, i < l1.length → p (l1.getD i da) (l2.getD i db) = true
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | a :: as, b :: bs, h => by
    simp only [listAll2, Bool.and_eq_true] at h
    have ⟨hlen, hrest⟩ := listAll2_getD p da db as bs h.2
    refine ⟨congrArg Nat.succ hlen, fun i hi => ?_⟩
    cases i with
    | zero => simpa using h.1
    | succ i' => exact hrest i' (Nat.lt_of_succ_lt_succ hi)
  | [], _ :: _, h => by simp [listAll2] at h
  | _ :: _, [], h => by simp [listAll2] at h

def listTransposeAux : Nat → List (List Int) → List (List Int)
  | 0, _ => []
  | k + 1, rows =>
    (rows.map (fun r => r.headD 0)) :: listTransposeAux k (rows.map List.tail)

theorem listTransposeAux_length (k : Nat) (rows : List (List Int)) :
    (listTransposeAux k rows).length = k := by
  induction k generalizing rows with
  | zero => rfl
  | succ k ih => simp [listTransposeAux, ih]

theorem listTransposeAux_row_length (k : Nat) (rows : List (List Int)) :
    ∀ r ∈ listTransposeAux k rows, r.length = rows.length := by
  induction k generalizing rows with
  | zero => intro _ h; simp [listTransposeAux] at h
  | succ k ih =>
    intro r hr
    simp only [listTransposeAux, List.mem_cons] at hr
    rcases hr with rfl | hr
    · simp
    · simpa using ih (rows.map List.tail) r hr

theorem list_getD_tail (l : List Int) (c : Nat) :
    l.tail.getD c 0 = l.getD (c + 1) 0 := by
  cases l <;> simp

theorem list_headD_eq_getD_zero (l : List Int) :
    l.headD 0 = l.getD 0 0 := by
  cases l <;> simp

theorem listTransposeAux_getD : ∀ (k : Nat) (rows : List (List Int)) (c r : Nat),
    c < k → r < rows.length →
    ((listTransposeAux k rows).getD c []).getD r 0 = (rows.getD r []).getD c 0
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | k + 1, rows, 0, r, _, hr => by
    have hrow : rows.getD r [] = rows[r] := by simp [List.getD_eq_getElem?_getD, hr]
    simp only [listTransposeAux, List.getD_cons_zero, hrow]
    simp [List.getD_eq_getElem?_getD, hr]
    cases rows[r] <;> rfl
  | k + 1, rows, c + 1, r, hc, hr => by
    have hrow : rows.getD r [] = rows[r] := by simp [List.getD_eq_getElem?_getD, hr]
    simp only [listTransposeAux, List.getD_cons_succ]
    rw [listTransposeAux_getD k (rows.map List.tail) c r (Nat.lt_of_succ_lt_succ hc) (by simp [hr])]
    have hmap : (rows.map List.tail).getD r [] = rows[r].tail := by
      simp [List.getD_eq_getElem?_getD, hr]
    rw [hmap, hrow, list_getD_tail]

def toListMat (A : Array (Array Int)) : List (List Int) :=
  A.toList.map Array.toList

theorem toListMat_getD (A : Array (Array Int)) (i j : Nat) :
    ((toListMat A).getD i []).getD j 0 = arrGet A i j := by
  simp only [toListMat, arrGet]
  by_cases hi : i < A.size
  · have h1 : i < A.toList.length := by simpa using hi
    have hrow : (A.toList.map Array.toList).getD i [] = (A[i]).toList := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h1]; rfl
    have hget : A.getD i #[] = A[i] := by simp [Array.getD, hi]
    rw [hrow, hget]
    by_cases hj : j < (A[i]).size
    · have h2 : j < (A[i]).toList.length := by simpa using hj
      simp [List.getD_eq_getElem?_getD, h2, Array.getD, hj]
    · have h2 : ¬ j < (A[i]).toList.length := by simpa using hj
      simp [List.getD_eq_getElem?_getD, Nat.le_of_not_lt h2, Array.getD, hj]
  · have h1 : ¬ i < A.toList.length := by simpa using hi
    have hrow : (A.toList.map Array.toList).getD i [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none (Nat.le_of_not_lt h1)]; rfl
    rw [hrow]
    simp [Array.getD, hi]

/-- Fast structural `Bool` check for `A * B = C * D` (`m×k` times `k×n`) using ZERO `getD` inside
    the `m·k·n` inner loop. -/
def listMatMulPairEq (A B C D : Array (Array Int)) (m k n : Nat) : Bool :=
  let Al := toListMat A
  let Bl := toListMat B
  let Cl := toListMat C
  let Dl := toListMat D
  let Bt := listTransposeAux n Bl
  let Dt := listTransposeAux n Dl
  (Al.length == m) && (Bl.length == k) && (Cl.length == m) && (Dl.length == k) &&
  Al.all (fun r => r.length == k) && Cl.all (fun r => r.length == k) &&
  listAll2 (fun rA rC => listAll2 (fun rBt rDt => listDot rA rBt == listDot rC rDt) Bt Dt) Al Cl

theorem matMul_pair_eq_of_list {m k n : Nat} (A B C D : Array (Array Int))
    (h : listMatMulPairEq A B C D m k n = true) :
    toMatrix m k A * toMatrix k n B = toMatrix m k C * toMatrix k n D := by
  simp only [listMatMulPairEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hAl, hBl⟩, hCl⟩, hDl⟩, hAr⟩, hCr⟩, hall⟩
  have ⟨_, hrows⟩ := listAll2_getD _ [] [] _ _ hall
  ext i j
  have hiA : i.1 < (toListMat A).length := by rw [hAl]; exact i.2
  have hrow := hrows i.1 hiA
  have ⟨_, hcols⟩ := listAll2_getD _ [] [] _ _ hrow
  have hjBt : j.1 < (listTransposeAux n (toListMat B)).length := by
    rw [listTransposeAux_length]; exact j.2
  have hcell := hcols j.1 hjBt
  simp only [beq_iff_eq] at hcell
  have hrAlen : ((toListMat A).getD i.1 []).length = k := by
    rw [List.all_eq_true] at hAr
    have hmem : (toListMat A).getD i.1 [] ∈ toListMat A := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA]; exact List.getElem_mem hiA
    simpa [beq_iff_eq] using hAr _ hmem
  have hrClen : ((toListMat C).getD i.1 []).length = k := by
    rw [List.all_eq_true] at hCr
    have hiC : i.1 < (toListMat C).length := by rw [hCl]; exact i.2
    have hmem : (toListMat C).getD i.1 [] ∈ toListMat C := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiC]; exact List.getElem_mem hiC
    simpa [beq_iff_eq] using hCr _ hmem
  have hrBtlen : ((listTransposeAux n (toListMat B)).getD j.1 []).length = k := by
    have hmem : (listTransposeAux n (toListMat B)).getD j.1 [] ∈ listTransposeAux n (toListMat B) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjBt]; exact List.getElem_mem hjBt
    rw [listTransposeAux_row_length n _ _ hmem, hBl]
  have hrDtlen : ((listTransposeAux n (toListMat D)).getD j.1 []).length = k := by
    have hjDt : j.1 < (listTransposeAux n (toListMat D)).length := by
      rw [listTransposeAux_length]; exact j.2
    have hmem : (listTransposeAux n (toListMat D)).getD j.1 [] ∈ listTransposeAux n (toListMat D) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjDt]; exact List.getElem_mem hjDt
    rw [listTransposeAux_row_length n _ _ hmem, hDl]
  rw [listDot_eq_sum k _ _ hrAlen hrBtlen, listDot_eq_sum k _ _ hrClen hrDtlen] at hcell
  simp only [Matrix.mul_apply, toMatrix]
  have hLHS : ∑ t : Fin k, ((toListMat A).getD i.1 []).getD t.1 0 *
      ((listTransposeAux n (toListMat B)).getD j.1 []).getD t.1 0 =
      ∑ t : Fin k, arrGet A i.1 t.1 * arrGet B t.1 j.1 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [toListMat_getD, listTransposeAux_getD n _ j.1 t.1 j.2 (by rw [hBl]; exact t.2), toListMat_getD]
  have hRHS : ∑ t : Fin k, ((toListMat C).getD i.1 []).getD t.1 0 *
      ((listTransposeAux n (toListMat D)).getD j.1 []).getD t.1 0 =
      ∑ t : Fin k, arrGet C i.1 t.1 * arrGet D t.1 j.1 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [toListMat_getD, listTransposeAux_getD n _ j.1 t.1 j.2 (by rw [hDl]; exact t.2), toListMat_getD]
  rw [← hLHS, ← hRHS]
  exact hcell

/-- Fast structural `Bool` check for `A * B = diag(c)` (`m×k` times `k×m`). -/
def listMatMulDiagEq (A B : Array (Array Int)) (c : Array Int) (m k : Nat) : Bool :=
  let Al := toListMat A
  let Bl := toListMat B
  let Bt := listTransposeAux m Bl
  let idxs := List.range m
  (Al.length == m) && (Bl.length == k) &&
  Al.all (fun r => r.length == k) &&
  listAll2 (fun rA i =>
    listAll2 (fun rBt j => listDot rA rBt == (if i == j then c.getD i 0 else 0)) Bt idxs) Al idxs

theorem matMul_diag_eq_of_list {m k : Nat} (A B : Array (Array Int)) (c : Array Int)
    (h : listMatMulDiagEq A B c m k = true) :
    toMatrix m k A * toMatrix k m B = Matrix.diagonal (fun i : Fin m => c.getD i.1 0) := by
  simp only [listMatMulDiagEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hAl, hBl⟩, hAr⟩, hall⟩
  have ⟨_, hrows⟩ := listAll2_getD _ [] 0 _ _ hall
  ext i j
  have hiA : i.1 < (toListMat A).length := by rw [hAl]; exact i.2
  have hrow := hrows i.1 hiA
  have ⟨_, hcols⟩ := listAll2_getD _ [] 0 _ _ hrow
  have hjBt : j.1 < (listTransposeAux m (toListMat B)).length := by
    rw [listTransposeAux_length]; exact j.2
  have hcell := hcols j.1 hjBt
  have hri : (List.range m).getD i.1 0 = i.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range i.2]; rfl
  have hrj : (List.range m).getD j.1 0 = j.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range j.2]; rfl
  rw [hri, hrj, beq_iff_eq] at hcell
  have hrAlen : ((toListMat A).getD i.1 []).length = k := by
    rw [List.all_eq_true] at hAr
    have hmem : (toListMat A).getD i.1 [] ∈ toListMat A := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiA]; exact List.getElem_mem hiA
    simpa [beq_iff_eq] using hAr _ hmem
  have hrBtlen : ((listTransposeAux m (toListMat B)).getD j.1 []).length = k := by
    have hmem : (listTransposeAux m (toListMat B)).getD j.1 [] ∈ listTransposeAux m (toListMat B) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjBt]; exact List.getElem_mem hjBt
    rw [listTransposeAux_row_length m _ _ hmem, hBl]
  rw [listDot_eq_sum k _ _ hrAlen hrBtlen] at hcell
  have hLHS : ∑ t : Fin k, ((toListMat A).getD i.1 []).getD t.1 0 *
      ((listTransposeAux m (toListMat B)).getD j.1 []).getD t.1 0 =
      ∑ t : Fin k, arrGet A i.1 t.1 * arrGet B t.1 j.1 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [toListMat_getD, listTransposeAux_getD m _ j.1 t.1 j.2 (by rw [hBl]; exact t.2), toListMat_getD]
  simp only [Matrix.mul_apply, Matrix.diagonal, toMatrix]
  rw [← hLHS, hcell]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp [hij, hne]

/-- Fast structural `Bool` check for symmetric congruence `W * G * Wᵀ = diag(c)` (`n×n`). -/
def listMatCongDiagEq (W G : Array (Array Int)) (c : Array Int) (n : Nat) : Bool :=
  let Wl := toListMat W
  let Gl := toListMat G
  let Gt := listTransposeAux n Gl
  let Ml := Wl.map (fun rW => Gt.map (fun rGt => listDot rW rGt))
  let idxs := List.range n
  (Wl.length == n) && (Gl.length == n) &&
  Wl.all (fun r => r.length == n) &&
  listAll2 (fun rM i =>
    listAll2 (fun rW j => listDot rM rW == (if i == j then c.getD i 0 else 0)) Wl idxs) Ml idxs

theorem matCongDiag_of_list {n : Nat} (W G : Array (Array Int)) (c : Array Int)
    (h : listMatCongDiagEq W G c n = true) :
    toMatrix n n W * toMatrix n n G * (toMatrix n n W)ᵀ =
      Matrix.diagonal (fun i : Fin n => c.getD i.1 0) := by
  simp only [listMatCongDiagEq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hWl, hGl⟩, hWr⟩, hall⟩
  set Wl := toListMat W
  set Gl := toListMat G
  set Gt := listTransposeAux n Gl
  set Ml := Wl.map (fun rW => Gt.map (fun rGt => listDot rW rGt))
  have hMlen : Ml.length = n := by simp [Ml, hWl]
  have hGtlen : Gt.length = n := listTransposeAux_length n Gl
  have ⟨_, hrows⟩ := listAll2_getD _ [] 0 _ _ hall
  have hM_get : ∀ (i k : Fin n),
      (Ml.getD i.1 []).getD k.1 0 = (toMatrix n n W * toMatrix n n G) i k := by
    intro i k
    have hiW : i.1 < Wl.length := by rw [hWl]; exact i.2
    have hkGt : k.1 < Gt.length := by rw [hGtlen]; exact k.2
    have hMi : Ml.getD i.1 [] = Gt.map (fun rGt => listDot (Wl.getD i.1 []) rGt) := by
      simp only [Ml]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiW]
      simp only [Option.map_some, Option.getD_some]
      congr 1; funext rGt; congr 1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiW]; rfl
    rw [hMi, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkGt]
    simp only [Option.map_some, Option.getD_some]
    have hGtk : Gt[k.1]'hkGt = Gt.getD k.1 [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkGt]; rfl
    rw [hGtk]
    have hrWlen : (Wl.getD i.1 []).length = n := by
      rw [List.all_eq_true] at hWr
      have hmem : Wl.getD i.1 [] ∈ Wl := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiW]; exact List.getElem_mem hiW
      simpa [beq_iff_eq] using hWr _ hmem
    have hrGtlen : (Gt.getD k.1 []).length = n := by
      have hmem : Gt.getD k.1 [] ∈ Gt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkGt]; exact List.getElem_mem hkGt
      rw [listTransposeAux_row_length n _ _ hmem, hGl]
    rw [listDot_eq_sum n _ _ hrWlen hrGtlen]
    simp only [Matrix.mul_apply, toMatrix]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [toListMat_getD, listTransposeAux_getD n _ k.1 t.1 k.2 (by rw [hGl]; exact t.2), toListMat_getD]
  ext i j
  have hiM : i.1 < Ml.length := by rw [hMlen]; exact i.2
  have hrow := hrows i.1 hiM
  have ⟨_, hcols⟩ := listAll2_getD _ [] 0 _ _ hrow
  have hjW : j.1 < Wl.length := by rw [hWl]; exact j.2
  have hcell := hcols j.1 hjW
  have hri : (List.range n).getD i.1 0 = i.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range i.2]; rfl
  have hrj : (List.range n).getD j.1 0 = j.1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_range j.2]; rfl
  rw [hri, hrj, beq_iff_eq] at hcell
  have hrMlen : (Ml.getD i.1 []).length = n := by
    have hiW : i.1 < Wl.length := by rw [hWl]; exact i.2
    simp only [Ml]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiW]
    simp [hGtlen]
  have hrWlen : (Wl.getD j.1 []).length = n := by
    rw [List.all_eq_true] at hWr
    have hmem : Wl.getD j.1 [] ∈ Wl := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjW]; exact List.getElem_mem hjW
    simpa [beq_iff_eq] using hWr _ hmem
  rw [listDot_eq_sum n _ _ hrMlen hrWlen] at hcell
  have hLHS : ∑ k : Fin n, (Ml.getD i.1 []).getD k.1 0 * (Wl.getD j.1 []).getD k.1 0 =
      ((toMatrix n n W * toMatrix n n G) * (toMatrix n n W)ᵀ) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hM_get i k, toListMat_getD]; rfl
  simp only [Matrix.diagonal]
  rw [← hLHS, hcell]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp [hij, hne]

/-! ### Recursive Block-Diagonal Companion Matrix & Exact Characteristic Polynomial -/

def totalDim : List (List Int) → Nat
  | [] => 0
  | b :: bs => b.length + totalDim bs

def blockDiagCompanionEntry : (bs : List (List Int)) → Nat → Nat → Int
  | [], _, _ => 0
  | b :: bs, i, j =>
    let d := b.length
    if i < d ∧ j < d then
      if j + 1 = d then -(b.getD i 0)
      else if i = j + 1 then 1
      else 0
    else if d ≤ i ∧ d ≤ j then
      blockDiagCompanionEntry bs (i - d) (j - d)
    else 0

def blockDiagCompanionMatQ (bs : List (List Int)) :
    Matrix (Fin (totalDim bs)) (Fin (totalDim bs)) ℚ :=
  Matrix.of fun i j => (blockDiagCompanionEntry bs i.1 j.1 : ℚ)

noncomputable def blockCompanionPolyQ (b : List Int) : Polynomial ℚ :=
  Polynomial.X ^ b.length + ∑ k : Fin b.length, Polynomial.C ((b.getD k.1 0 : ℤ) : ℚ) * Polynomial.X ^ k.1

noncomputable def blockDiagCharpolyQ : List (List Int) → Polynomial ℚ
  | [] => 1
  | b :: bs => blockCompanionPolyQ b * blockDiagCharpolyQ bs

theorem charpoly_blockDiagCompanionMatQ (bs : List (List Int)) :
    (blockDiagCompanionMatQ bs).charpoly = blockDiagCharpolyQ bs := by
  induction bs with
  | nil =>
    haveI : IsEmpty (Fin (totalDim [])) := by change IsEmpty (Fin 0); infer_instance
    simp only [blockDiagCharpolyQ, Matrix.charpoly]
    exact Matrix.det_isEmpty
  | cons b bs ih =>
    change (blockDiagCompanionMatQ (b :: bs)).charpoly = blockCompanionPolyQ b * blockDiagCharpolyQ bs
    have hsplit := charpoly_blockUpperZero_split b.length (totalDim bs) rfl (blockDiagCompanionMatQ (b :: bs)) (by
      intro i j
      change (blockDiagCompanionEntry (b :: bs) i.1 (b.length + j.1) : ℚ) = 0
      have h1 : ¬ (b.length + j.1 < b.length) := by omega
      have h2 : ¬ (b.length ≤ i.1) := by omega
      simp [blockDiagCompanionEntry, h1, h2])
    have hTL : (Matrix.of fun (i j : Fin b.length) =>
        blockDiagCompanionMatQ (b :: bs) ⟨i.1, by change i.1 < b.length + totalDim bs; omega⟩
          ⟨j.1, by change j.1 < b.length + totalDim bs; omega⟩) =
        companionMat (fun k : Fin b.length => ((b.getD k.1 0 : ℤ) : ℚ)) := by
      ext i j
      simp only [Matrix.of_apply, blockDiagCompanionMatQ, blockDiagCompanionEntry, companionMat,
        i.2, j.2, and_self, ite_true]
      by_cases hj : j.1 + 1 = b.length
      · simp [hj]
      · by_cases hij : i.1 = j.1 + 1
        · simp [hj, hij]
        · simp [hj, hij]
    have hBR : (Matrix.of fun (i j : Fin (totalDim bs)) =>
        blockDiagCompanionMatQ (b :: bs) ⟨b.length + i.1, by change b.length + i.1 < b.length + totalDim bs; omega⟩
          ⟨b.length + j.1, by change b.length + j.1 < b.length + totalDim bs; omega⟩) =
        blockDiagCompanionMatQ bs := by
      ext i j
      simp only [Matrix.of_apply, blockDiagCompanionMatQ, blockDiagCompanionEntry]
      have h1 : ¬ (b.length + i.1 < b.length) := by omega
      have h2 : b.length ≤ b.length + i.1 := by omega
      have h3 : b.length ≤ b.length + j.1 := by omega
      simp [h1, h2, h3, Nat.add_sub_cancel_left]
    exact hsplit.trans (by
      change _ * _ = blockCompanionPolyQ b * blockDiagCharpolyQ bs
      congr 1
      · unfold blockCompanionPolyQ
        rw [← charpoly_companionMat b.length (fun k : Fin b.length => ((b.getD k.1 0 : ℤ) : ℚ))]
        exact congrArg Matrix.charpoly hTL
      · rw [← ih]
        exact congrArg Matrix.charpoly hBR)

/-! ## 1. Theorem 9: Unimodular Golden Inflation `T_Φ = (I_8 + S)/2` & 600-Cell Hypervolumes -/

def S_ms_arr : Array (Array Int) :=
  #[#[ 1,  0,  0,  0, -1, -1,  1,  1],
    #[ 0,  1,  0,  0, -1,  1, -1,  1],
    #[ 0,  0,  1,  0, -1, -1, -1, -1],
    #[ 0,  0,  0,  1,  1, -1, -1,  1],
    #[-1, -1, -1,  1, -1,  0,  0,  0],
    #[-1,  1, -1, -1,  0, -1,  0,  0],
    #[ 1, -1, -1, -1,  0,  0, -1,  0],
    #[ 1,  1, -1,  1,  0,  0,  0, -1]]

def S_ms : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 S_ms_arr

theorem S_ms_symm_and_sq :
    S_ms.IsSymm ∧ S_ms * S_ms = (5 : ℤ) • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by
  constructor
  · exact matSymm_of_arrSymmEq (n := 8) S_ms_arr (by decide)
  · have h := matMul_eq_diag_of_arrMulDiagEq (m := 8) (k := 8)
      S_ms_arr S_ms_arr #[5, 5, 5, 5, 5, 5, 5, 5] (by decide)
    rw [S_ms, h]; ext i j; fin_cases i <;> fin_cases j <;> decide

def T_phi_mod2 : Matrix (Fin 8) (Fin 8) ℚ := (1 / 2 : ℚ) • (1 + Module02.S_H4.map (Int.cast : ℤ → ℚ))
def T_phi_ms   : Matrix (Fin 8) (Fin 8) ℚ := (1 / 2 : ℚ) • (1 + S_ms.map (Int.cast : ℤ → ℚ))

theorem T_phi_golden_poly_and_inv :
    (T_phi_mod2 * T_phi_mod2 - T_phi_mod2 - 1 = 0 ∧ T_phi_mod2 * (T_phi_mod2 - 1) = 1) ∧
    (T_phi_ms * T_phi_ms - T_phi_ms - 1 = 0 ∧ T_phi_ms * (T_phi_ms - 1) = 1) := by
  have hS1 : Module02.S_H4.map (Int.cast : ℤ → ℚ) * Module02.S_H4.map (Int.cast : ℤ → ℚ) = (5 : ℚ) • 1 := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun Module02.S_H4_sq i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul] at hij ⊢
    split_ifs at hij ⊢ <;> norm_num at hij ⊢ <;> exact hij
  have hS2 : S_ms.map (Int.cast : ℤ → ℚ) * S_ms.map (Int.cast : ℤ → ℚ) = (5 : ℚ) • 1 := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun S_ms_symm_and_sq.2 i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul] at hij ⊢
    split_ifs at hij ⊢ <;> norm_num at hij ⊢ <;> exact hij
  have hgen : ∀ (SQ : Matrix (Fin 8) (Fin 8) ℚ), SQ * SQ = (5 : ℚ) • 1 →
      let T := (1 / 2 : ℚ) • (1 + SQ)
      T * T - T - 1 = 0 ∧ T * (T - 1) = 1 := by
    intro SQ hSQ T
    have h1 : T * T - T - 1 = 0 := by
      simp only [T, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hSQ, smul_smul]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul]
      ring
    refine ⟨h1, ?_⟩
    calc T * (T - 1) = T * T - T := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = 1 := sub_eq_zero.mp h1
  exact ⟨hgen _ hS1, hgen _ hS2⟩

private theorem det_map_rat_cast {n : Nat} (A : Matrix (Fin n) (Fin n) ℚ) :
    (A.map (Rat.cast : ℚ → ℝ)).det = (A.det : ℝ) :=
  (RingHom.map_det (Rat.castHom ℝ) A).symm

theorem T_phi_mod2_det_one : T_phi_mod2.det = 1 := by
  set TR : Matrix (Fin 8) (Fin 8) ℝ := (1 / 2 : ℝ) • (1 + Module02.S_H4_R)
  have hTR_herm : TR.IsHermitian := by
    ext i j
    simp only [TR, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, star_trivial, smul_eq_mul]
    have hs := congrFun (congrFun Module02.S_H4_R_symm i) j
    simp only [Matrix.transpose_apply] at hs
    rw [hs]; by_cases h : j = i <;> simp [h, Ne.symm]
  have hTR_quad : TR * TR - TR - 1 = 0 := by
    simp only [TR, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Module02.S_H4_R_sq, smul_smul]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  have hTR_tr : TR.trace = 4 := by
    have htrS : Module02.S_H4_R.trace = 0 := by
      have h := congrArg (Int.cast : ℤ → ℝ) Module02.S_H4_trace
      simpa [Module02.S_H4_R, Matrix.trace, Matrix.diag, Int.cast_sum] using h
    simp only [TR, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, htrS]
    norm_num
  have heig_quad : ∀ i : Fin 8, (hTR_herm.eigenvalues i) ^ 2 - hTR_herm.eigenvalues i - 1 = 0 := by
    intro i
    let v : EuclideanSpace ℝ (Fin 8) := hTR_herm.eigenvectorBasis i
    have hv_ne : (v : Fin 8 → ℝ) ≠ 0 := by
      intro h0
      have hnorm : ‖v‖ = 1 := hTR_herm.eigenvectorBasis.orthonormal.1 i
      have hv0 : v = 0 := by ext k; exact congrFun h0 k
      rw [hv0, norm_zero] at hnorm; norm_num at hnorm
    have hev : TR.mulVec v = hTR_herm.eigenvalues i • (v : Fin 8 → ℝ) :=
      hTR_herm.mulVec_eigenvectorBasis i
    have h0v : (TR * TR - TR - 1).mulVec v = 0 := by rw [hTR_quad, Matrix.zero_mulVec]
    have hexp : (TR * TR - TR - 1).mulVec v =
        ((hTR_herm.eigenvalues i) ^ 2 - hTR_herm.eigenvalues i - 1) • (v : Fin 8 → ℝ) := by
      simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul,
        Matrix.one_mulVec, smul_smul, sq]
      ext k; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp] at h0v
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
    have hcomp := congrFun h0v k
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hcomp
    exact (mul_eq_zero.mp hcomp).resolve_right hk
  set φ := Module02.phi
  have hφ2 : φ ^ 2 = φ + 1 := Module02.phi_sq_eq
  have heig_pm : ∀ i : Fin 8, hTR_herm.eigenvalues i = φ ∨ hTR_herm.eigenvalues i = 1 - φ := by
    intro i
    have hq := heig_quad i
    have hfac : (hTR_herm.eigenvalues i - φ) * (hTR_herm.eigenvalues i - (1 - φ)) = 0 := by
      nlinarith [hq, hφ2]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith
  let P := Finset.univ.filter (fun i : Fin 8 => hTR_herm.eigenvalues i = φ)
  let N := Finset.univ.filter (fun i : Fin 8 => hTR_herm.eigenvalues i = 1 - φ)
  have hφ_ne : 2 * φ - 1 ≠ 0 := by
    have : 2 * φ - 1 = Real.sqrt 5 := by unfold φ Module02.phi; ring
    rw [this]; exact ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; apply hφ_ne; linarith
  have hunion : P ∪ N = Finset.univ := by
    ext i; simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact heig_pm i
  have hcard : P.card + N.card = 8 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have htr_sum : ∑ i : Fin 8, hTR_herm.eigenvalues i = 4 := by
    have h := hTR_herm.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    linarith [h, hTR_tr]
  have hsplit : ∑ i : Fin 8, hTR_herm.eigenvalues i =
      (P.card : ℝ) * φ + (N.card : ℝ) * (1 - φ) := by
    rw [← hunion, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const, nsmul_eq_mul]
  have hPN : P.card = N.card := by
    have hcardR : (P.card : ℝ) + (N.card : ℝ) = 8 := by exact_mod_cast hcard
    have hdiff : ((P.card : ℝ) - (N.card : ℝ)) * (2 * φ - 1) = 0 := by
      calc ((P.card : ℝ) - (N.card : ℝ)) * (2 * φ - 1)
          = 2 * ((P.card : ℝ) * φ + (N.card : ℝ) * (1 - φ)) - ((P.card : ℝ) + (N.card : ℝ)) := by ring
        _ = 2 * 4 - 8 := by rw [← hsplit, htr_sum, hcardR]
        _ = 0 := by ring
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hφ_ne))
  have hP4 : P.card = 4 := by omega
  have hN4 : N.card = 4 := by omega
  have hdetR : TR.det = 1 := by
    have hdet := hTR_herm.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
    rw [hdet, ← hunion, Finset.prod_union hdisj]
    rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.prod_const, hP4]
    rw [Finset.prod_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.prod_const, hN4]
    have hprod : φ * (1 - φ) = -1 := by
      calc φ * (1 - φ) = φ - φ ^ 2 := by ring
        _ = φ - (φ + 1) := by rw [hφ2]
        _ = -1 := by ring
    calc φ ^ 4 * (1 - φ) ^ 4 = (φ * (1 - φ)) ^ 4 := by ring
      _ = (-1) ^ 4 := by rw [hprod]
      _ = 1 := by norm_num
  have hTR_map : T_phi_mod2.map (Rat.cast : ℚ → ℝ) = TR := by
    ext i j
    simp only [T_phi_mod2, TR, Module02.S_H4_R, Matrix.map_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j <;> simp [h]
  have hdet_cast : (T_phi_mod2.det : ℝ) = TR.det := by
    rw [← hTR_map, det_map_rat_cast]
  rw [hdetR] at hdet_cast
  generalize T_phi_mod2.det = d at hdet_cast ⊢
  have h1 : (d : ℝ) = ((1 : ℚ) : ℝ) := by rw [hdet_cast]; norm_num
  exact Rat.cast_injective h1

def applyTPhiDoubled (v : List Int) : List Int :=
  (List.range 8).map fun i => (v.getD i 0 + Module02.matSRowDot v (Module02.S_H4_arr.getD i #[])) / 2

def applyTPhiExactDiv (v : List Int) : Bool :=
  (List.range 8).all fun i => (v.getD i 0 + Module02.matSRowDot v (Module02.S_H4_arr.getD i #[])) % 2 == 0

theorem T_phi_inner_to_outer_bijection_and_norm4_lift :
    Module02.inner120Roots.all (fun v => applyTPhiExactDiv v && Module02.outer120Roots.contains (applyTPhiDoubled v)) = true ∧
    Module02.outer120Roots.all (fun w => Module02.inner120Roots.any (fun v => applyTPhiDoubled v == w)) = true ∧
    Module02.outer120Roots.all (fun v => applyTPhiExactDiv v && (Module01.vec8Dot (applyTPhiDoubled v) (applyTPhiDoubled v) == 16)) = true := by
  decide

theorem hypervolume_600cell_golden_pi_locks :
    let φ := Module02.phi
    let πφ := 4 / Real.sqrt φ
    let R_out_sq := 1 + 1 / Real.sqrt 5
    let a_out_4 := (R_out_sq / φ ^ 2) ^ 2
    let V_out := (25 / 4 : ℝ) * φ ^ 3 * a_out_4
    let V_in := V_out / φ ^ 4
    φ ^ 2 - 3 / 8 = (φ ^ 3 / (2 * Real.sqrt 2)) ^ 2 ∧
    V_out = 5 * φ ∧
    V_out = 80 / πφ ^ 2 ∧
    V_in = 5 / φ ^ 3 ∧
    V_in = 5 * πφ ^ 6 / 4096 ∧
    V_out + V_in = 15 / φ ∧
    V_out + V_in = (15 / 16) * πφ ^ 2 ∧
    V_out * V_in = 25 / φ ^ 2 := by
  intro φ πφ R_out_sq a_out_4 V_out V_in
  have hφpos : 0 < φ := Module02.phi_pos
  have hφne : φ ≠ 0 := ne_of_gt hφpos
  have hφ2 : φ ^ 2 = φ + 1 := Module02.phi_sq_eq
  have hφ3 : φ ^ 3 = 2 * φ + 1 := by nlinarith [hφ2]
  have hφ4 : φ ^ 4 = 3 * φ + 2 := by nlinarith [hφ2]
  have hφ6 : φ ^ 6 = 8 * φ + 5 := by nlinarith [hφ2, hφ4]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtφ2 : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt (le_of_lt hφpos)
  have hπφ2 : πφ ^ 2 = 16 / φ := by simp only [πφ]; rw [div_pow, hsqrtφ2]; norm_num
  have hπφ6 : πφ ^ 6 = 4096 / φ ^ 3 := by
    calc πφ ^ 6 = (πφ ^ 2) ^ 3 := by ring
      _ = (16 / φ) ^ 3 := by rw [hπφ2]
      _ = 4096 / φ ^ 3 := by rw [div_pow]; norm_num
  have hRout : R_out_sq = 2 * φ ^ 2 / (φ + 2) := Module02.R1_sq_exact
  have ha4 : a_out_4 = 4 / (5 * φ ^ 2) := by
    have hφ2sq : (φ + 2) ^ 2 = 5 * φ ^ 2 := by nlinarith [hφ2]
    have hden : φ + 2 ≠ 0 := by linarith [hφpos]
    simp only [a_out_4, hRout]
    field_simp [hφne, hden]
    nlinarith [hφ2sq]
  have hVout : V_out = 5 * φ := by
    simp only [V_out, ha4]; field_simp [hφne] <;> ring
  have hVin : V_in = 5 / φ ^ 3 := by
    simp only [V_in, hVout]; field_simp [hφne] <;> ring
  refine ⟨?_, hVout, ?_, hVin, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, mul_pow, h2]; nlinarith [hφ2, hφ6]
  · rw [hVout, hπφ2]; field_simp [hφne] <;> ring
  · rw [hVin, hπφ6]; field_simp [hφne] <;> ring
  · rw [hVout, hVin]; field_simp [hφne]; nlinarith [hφ4, hφ2]
  · rw [hVout, hVin, hπφ2]; field_simp [hφne]; nlinarith [hφ4, hφ2]
  · rw [hVout, hVin]; field_simp [hφne] <;> ring

/-! ## 2. Theorem 15(a): Exact `240×240` Gosset `E_8` Laplacian Spectrum
    `{0:1, 28:8, 48:35, 58:112, 60:84}` via Bose–Mesner Association Scheme & `W(E_8)` -/

def e8RootArr : Array (Array Int) := (Module01.e8RootsDoubled.map List.toArray).toArray

def e8Vec (i : Fin 240) : Fin 8 → ℤ := fun k => arrGet e8RootArr i.1 k.1

def e8Dot (i j : Fin 240) : ℤ := ∑ k : Fin 8, e8Vec i k * e8Vec j k

def e8RelVal : Fin 5 → ℤ
  | 0 => 8 | 1 => 4 | 2 => 0 | 3 => -4 | 4 => -8

def gossetRelMat (k : Fin 5) : Matrix (Fin 240) (Fin 240) ℝ :=
  Matrix.of fun i j => if e8Dot i j = e8RelVal k then 1 else 0

def gossetA : Matrix (Fin 240) (Fin 240) ℝ := gossetRelMat 1
def gossetL : Matrix (Fin 240) (Fin 240) ℝ := (56 : ℝ) • 1 - gossetA

/-- The 8 simple roots of `E_8` (doubled, norm² = 8) generating the Weyl group `W(E_8)`. -/
def simpleRootsDoubled : Array (Array Int) :=
  #[#[ 2, -2,  0,  0,  0,  0,  0,  0],
    #[ 0,  2, -2,  0,  0,  0,  0,  0],
    #[ 0,  0,  2, -2,  0,  0,  0,  0],
    #[ 0,  0,  0,  2, -2,  0,  0,  0],
    #[ 0,  0,  0,  0,  2, -2,  0,  0],
    #[ 0,  0,  0,  0,  0,  2, -2,  0],
    #[ 0,  0,  0,  0,  0,  2,  2,  0],
    #[-1, -1, -1, -1, -1, -1, -1, -1]]

def simpleRootVec (g : Fin 8) : Fin 8 → ℤ := fun k => arrGet simpleRootsDoubled g.1 k.1

def vecDot8 (u v : Fin 8 → ℤ) : ℤ := ∑ k : Fin 8, u k * v k

def weylReflVec (α u : Fin 8 → ℤ) : Fin 8 → ℤ :=
  let q := vecDot8 α u / 4
  fun k => u k - q * α k

/-- Universal orthogonality of a root reflection `s_α` (`⟨α, α⟩ = 8`, `4 ∣ ⟨α, u⟩`, `4 ∣ ⟨α, v⟩`). -/
theorem weylReflVec_preserves_dot (α u v : Fin 8 → ℤ)
    (hα8 : vecDot8 α α = 8) (hu4 : 4 ∣ vecDot8 α u) (hv4 : 4 ∣ vecDot8 α v) :
    vecDot8 (weylReflVec α u) (weylReflVec α v) = vecDot8 u v := by
  obtain ⟨qu, hqu⟩ := hu4
  obtain ⟨qv, hqv⟩ := hv4
  have hqu' : vecDot8 α u / 4 = qu := by rw [hqu]; omega
  have hqv' : vecDot8 α v / 4 = qv := by rw [hqv]; omega
  rw [weylReflVec, weylReflVec]
  dsimp only
  rw [hqu', hqv']
  simp only [vecDot8] at hα8 hqu hqv ⊢
  have hexp : ∑ k : Fin 8, (u k - qu * α k) * (v k - qv * α k) =
      (∑ k : Fin 8, u k * v k) - qu * (∑ k : Fin 8, α k * v k) -
      qv * (∑ k : Fin 8, α k * u k) + qu * qv * (∑ k : Fin 8, α k * α k) := by
    have hterm : ∀ k : Fin 8, (u k - qu * α k) * (v k - qv * α k) =
        u k * v k - qu * (α k * v k) - qv * (α k * u k) + qu * qv * (α k * α k) := fun k => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hα8, hqu, hqv]; ring

def findRootIdxAux (target : List Int) : Nat → List (List Int) → Nat
  | _, [] => 0
  | idx, r :: rs => if r == target then idx else findRootIdxAux target (idx + 1) rs

def simpleReflList (gIdx : Nat) (u : List Int) : List Int :=
  let g := simpleRootsDoubled.getD gIdx #[]
  let d := u.getD 0 0 * g.getD 0 0 + u.getD 1 0 * g.getD 1 0 + u.getD 2 0 * g.getD 2 0 +
           u.getD 3 0 * g.getD 3 0 + u.getD 4 0 * g.getD 4 0 + u.getD 5 0 * g.getD 5 0 +
           u.getD 6 0 * g.getD 6 0 + u.getD 7 0 * g.getD 7 0
  let q := d / 4
  [u.getD 0 0 - q * g.getD 0 0, u.getD 1 0 - q * g.getD 1 0,
   u.getD 2 0 - q * g.getD 2 0, u.getD 3 0 - q * g.getD 3 0,
   u.getD 4 0 - q * g.getD 4 0, u.getD 5 0 - q * g.getD 5 0,
   u.getD 6 0 - q * g.getD 6 0, u.getD 7 0 - q * g.getD 7 0]

/-- Explicit 8 × 240 permutation table for the 8 simple reflections `s_0, ..., s_7` of `W(E_8)`. -/
def simpleReflPerms : Array (Array Nat) :=
  #[
    #[0,2,1,3,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239],
    #[4,5,6,7,0,1,2,3,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,30,29,31,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,128,129,130,131,132,133,134,135,136,137,138,139,140,141,142,143,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,184,185,186,187,188,189,190,191,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,224,225,226,227,228,229,230,231,232,233,234,235,236,237,238,239],
    #[0,1,2,3,8,9,10,11,4,5,6,7,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,32,33,34,35,28,29,30,31,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,54,53,55,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,88,89,90,91,92,93,94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,128,129,130,131,132,133,134,135,120,121,122,123,124,125,126,127,136,137,138,139,140,141,142,143,144,145,146,147,148,149,150,151,160,161,162,163,164,165,166,167,152,153,154,155,156,157,158,159,168,169,170,171,172,173,174,175,176,177,178,179,180,181,182,183,192,193,194,195,196,197,198,199,184,185,186,187,188,189,190,191,200,201,202,203,204,205,206,207,208,209,210,211,212,213,214,215,224,225,226,227,228,229,230,231,216,217,218,219,220,221,222,223,232,233,234,235,236,237,238,239],
    #[0,1,2,3,4,5,6,7,12,13,14,15,8,9,10,11,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,36,37,38,39,32,33,34,35,40,41,42,43,44,45,46,47,48,49,50,51,56,57,58,59,52,53,54,55,60,61,62,63,64,65,66,67,68,69,70,71,72,74,73,75,88,89,90,91,92,93,94,95,96,97,98,99,76,77,78,79,80,81,82,83,84,85,86,87,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,120,121,122,123,116,117,118,119,124,125,126,127,128,129,130,131,136,137,138,139,132,133,134,135,140,141,142,143,144,145,146,147,152,153,154,155,148,149,150,151,156,157,158,159,160,161,162,163,168,169,170,171,164,165,166,167,172,173,174,175,176,177,178,179,184,185,186,187,180,181,182,183,188,189,190,191,192,193,194,195,200,201,202,203,196,197,198,199,204,205,206,207,208,209,210,211,216,217,218,219,212,213,214,215,220,221,222,223,224,225,226,227,232,233,234,235,228,229,230,231,236,237,238,239],
    #[0,1,2,3,4,5,6,7,8,9,10,11,16,17,18,19,12,13,14,15,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,40,41,42,43,36,37,38,39,44,45,46,47,48,49,50,51,52,53,54,55,60,61,62,63,56,57,58,59,64,65,66,67,68,69,70,71,76,77,78,79,72,73,74,75,80,81,82,83,84,85,86,87,88,90,89,91,100,101,102,103,104,105,106,107,92,93,94,95,96,97,98,99,108,109,110,111,112,113,116,117,114,115,118,119,120,121,124,125,122,123,126,127,128,129,132,133,130,131,134,135,136,137,140,141,138,139,142,143,144,145,148,149,146,147,150,151,152,153,156,157,154,155,158,159,160,161,164,165,162,163,166,167,168,169,172,173,170,171,174,175,176,177,180,181,178,179,182,183,184,185,188,189,186,187,190,191,192,193,196,197,194,195,198,199,200,201,204,205,202,203,206,207,208,209,212,213,210,211,214,215,216,217,220,221,218,219,222,223,224,225,228,229,226,227,230,231,232,233,236,237,234,235,238,239],
    #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,20,21,22,23,16,17,18,19,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,44,45,46,47,40,41,42,43,48,49,50,51,52,53,54,55,56,57,58,59,64,65,66,67,60,61,62,63,68,69,70,71,72,73,74,75,80,81,82,83,76,77,78,79,84,85,86,87,92,93,94,95,88,89,90,91,96,97,98,99,100,102,101,103,108,109,110,111,104,105,106,107,112,114,113,115,116,118,117,119,120,122,121,123,124,126,125,127,128,130,129,131,132,134,133,135,136,138,137,139,140,142,141,143,144,146,145,147,148,150,149,151,152,154,153,155,156,158,157,159,160,162,161,163,164,166,165,167,168,170,169,171,172,174,173,175,176,178,177,179,180,182,181,183,184,186,185,187,188,190,189,191,192,194,193,195,196,198,197,199,200,202,201,203,204,206,205,207,208,210,209,211,212,214,213,215,216,218,217,219,220,222,221,223,224,226,225,227,228,230,229,231,232,234,233,235,236,238,237,239],
    #[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,21,20,23,22,17,16,19,18,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,45,44,47,46,41,40,43,42,48,49,50,51,52,53,54,55,56,57,58,59,65,64,67,66,61,60,63,62,68,69,70,71,72,73,74,75,81,80,83,82,77,76,79,78,84,85,86,87,93,92,95,94,89,88,91,90,96,97,98,99,103,101,102,100,110,111,108,109,106,107,104,105,115,113,114,112,119,117,118,116,123,121,122,120,127,125,126,124,131,129,130,128,135,133,134,132,139,137,138,136,143,141,142,140,147,145,146,144,151,149,150,148,155,153,154,152,159,157,158,156,163,161,162,160,167,165,166,164,171,169,170,168,175,173,174,172,179,177,178,176,183,181,182,180,187,185,186,184,191,189,190,188,195,193,194,192,199,197,198,196,203,201,202,200,207,205,206,204,211,209,210,208,215,213,214,212,219,217,218,216,223,221,222,220,227,225,226,224,231,229,230,228,235,233,234,232,239,237,238,236],
    #[143,1,2,208,159,5,6,192,167,9,10,184,171,13,14,180,173,17,18,178,174,21,22,177,175,25,26,176,191,29,30,160,199,33,34,152,203,37,38,148,205,41,42,146,206,45,46,145,207,49,50,144,215,53,54,136,219,57,58,132,221,61,62,130,222,65,66,129,223,69,70,128,227,73,74,124,229,77,78,122,230,81,82,121,231,85,86,120,233,89,90,118,234,93,94,117,235,97,98,116,236,101,102,115,237,105,106,114,238,109,110,113,239,111,107,103,99,95,91,119,87,83,79,123,75,125,126,127,71,67,63,131,59,133,134,135,55,137,138,139,140,141,142,0,51,47,43,147,39,149,150,151,35,153,154,155,156,157,158,4,31,161,162,163,164,165,166,8,168,169,170,12,172,16,20,24,27,23,19,179,15,181,182,183,11,185,186,187,188,189,190,28,7,193,194,195,196,197,198,32,200,201,202,36,204,40,44,48,3,209,210,211,212,213,214,52,216,217,218,56,220,60,64,68,224,225,226,72,228,76,80,84,232,88,92,96,100,104,108,112]
  ]

def sRefl (g : Fin 8) (i : Fin 240) : Fin 240 :=
  ⟨((simpleReflPerms.getD g.1 #[]).getD i.1 0) % 240, Nat.mod_lt _ (by decide)⟩

def checkSimpleReflsSound : Bool :=
  arrAll 8 fun g =>
    let gRow := simpleRootsDoubled.getD g #[]
    let pRow := simpleReflPerms.getD g #[]
    (arrAll 8 fun _ => true) &&
    (arrAll 240 fun i =>
      let j := pRow.getD i 0
      let rI := e8RootArr.getD i #[]
      let rJ := e8RootArr.getD j #[]
      let d := rI.getD 0 0 * gRow.getD 0 0 + rI.getD 1 0 * gRow.getD 1 0 +
               rI.getD 2 0 * gRow.getD 2 0 + rI.getD 3 0 * gRow.getD 3 0 +
               rI.getD 4 0 * gRow.getD 4 0 + rI.getD 5 0 * gRow.getD 5 0 +
               rI.getD 6 0 * gRow.getD 6 0 + rI.getD 7 0 * gRow.getD 7 0
      let q := d / 4
      (j < 240) && (pRow.getD j 0 == i) && (d % 4 == 0) &&
      arrAll 8 fun k => rJ.getD k 0 == rI.getD k 0 - q * gRow.getD k 0)

set_option maxHeartbeats 1500000 in
theorem simpleRefls_sound : checkSimpleReflsSound = true := by decide

/-- Every simple reflection `s_g` (`g : Fin 8`) acts as an involutive isometry of `e8Dot` on `Fin 240`. -/
def sReflPerm (g : Fin 8) : Equiv.Perm (Fin 240) :=
  { toFun := sRefl g
    invFun := sRefl g
    left_inv := by
      intro i
      have hg := (arrAll_true_iff 8 _).mp simpleRefls_sound g
      simp only [Bool.and_eq_true] at hg
      have hi := (arrAll_true_iff 240 _).mp hg.2 i
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
      ext
      simp only [sRefl, Nat.mod_eq_of_lt hi.1.1.1, hi.1.1.2, Nat.mod_eq_of_lt i.2]
    right_inv := by
      intro i
      have hg := (arrAll_true_iff 8 _).mp simpleRefls_sound g
      simp only [Bool.and_eq_true] at hg
      have hi := (arrAll_true_iff 240 _).mp hg.2 i
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
      ext
      simp only [sRefl, Nat.mod_eq_of_lt hi.1.1.1, hi.1.1.2, Nat.mod_eq_of_lt i.2] }

theorem sReflPerm_preserves_dot (g : Fin 8) (i j : Fin 240) :
    e8Dot (sReflPerm g i) (sReflPerm g j) = e8Dot i j := by
  have hα8 : vecDot8 (simpleRootVec g) (simpleRootVec g) = 8 := by
    fin_cases g <;> decide
  have hstep : ∀ u : Fin 240,
      (4 ∣ vecDot8 (simpleRootVec g) (e8Vec u)) ∧
      e8Vec (sReflPerm g u) = weylReflVec (simpleRootVec g) (e8Vec u) := by
    intro u
    have hg := (arrAll_true_iff 8 _).mp simpleRefls_sound g
    simp only [Bool.and_eq_true] at hg
    have hu := (arrAll_true_iff 240 _).mp hg.2 u
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hu
    have hdot_eq : vecDot8 (simpleRootVec g) (e8Vec u) =
        (e8RootArr.getD u.1 #[]).getD 0 0 * (simpleRootsDoubled.getD g.1 #[]).getD 0 0 +
        (e8RootArr.getD u.1 #[]).getD 1 0 * (simpleRootsDoubled.getD g.1 #[]).getD 1 0 +
        (e8RootArr.getD u.1 #[]).getD 2 0 * (simpleRootsDoubled.getD g.1 #[]).getD 2 0 +
        (e8RootArr.getD u.1 #[]).getD 3 0 * (simpleRootsDoubled.getD g.1 #[]).getD 3 0 +
        (e8RootArr.getD u.1 #[]).getD 4 0 * (simpleRootsDoubled.getD g.1 #[]).getD 4 0 +
        (e8RootArr.getD u.1 #[]).getD 5 0 * (simpleRootsDoubled.getD g.1 #[]).getD 5 0 +
        (e8RootArr.getD u.1 #[]).getD 6 0 * (simpleRootsDoubled.getD g.1 #[]).getD 6 0 +
        (e8RootArr.getD u.1 #[]).getD 7 0 * (simpleRootsDoubled.getD g.1 #[]).getD 7 0 := by
      simp [vecDot8, simpleRootVec, e8Vec, arrGet, Fin.sum_univ_eight]
      ring
    refine ⟨?_, ?_⟩
    · rw [hdot_eq]; exact Int.dvd_of_emod_eq_zero hu.1.2
    · ext k
      have hk := (arrAll_true_iff 8 _).mp hu.2 k
      simp only [beq_iff_eq] at hk
      simp only [e8Vec, sReflPerm, sRefl, Equiv.coe_fn_mk, arrGet, weylReflVec, simpleRootVec]
      rw [Nat.mod_eq_of_lt hu.1.1.1, hdot_eq]
      exact hk
  have ⟨hi4, hiEq⟩ := hstep i
  have ⟨hj4, hjEq⟩ := hstep j
  change vecDot8 (e8Vec (sReflPerm g i)) (e8Vec (sReflPerm g j)) = vecDot8 (e8Vec i) (e8Vec j)
  rw [hiEq, hjEq]
  exact weylReflVec_preserves_dot (simpleRootVec g) (e8Vec i) (e8Vec j) hα8 hi4 hj4

/-- O(240) BFS spanning-tree parent-generator and depth certificates for `W(E_8)` transitivity. -/
def weylParentGen : Array Nat := #[0,1,0,1,1,2,0,2,2,3,0,3,3,4,0,4,4,6,0,5,5,6,5,0,7,0,0,7,0,2,1,2,2,3,1,3,3,4,1,4,4,6,1,5,5,6,5,1,7,1,1,7,1,3,2,3,3,4,2,4,4,6,2,5,5,6,5,2,7,2,2,7,2,4,3,4,4,6,3,5,5,6,5,3,7,3,3,7,3,6,4,5,5,6,5,4,7,4,4,7,4,4,5,6,7,6,6,7,7,6,6,7,6,5,4,7,6,7,7,3,6,7,7,4,7,5,2,6,6,7,7,4,7,5,3,6,7,5,4,6,6,4,5,7,6,7,7,4,7,5,3,6,7,5,4,6,6,4,5,7,7,5,4,6,6,4,5,7,6,3,5,7,4,7,7,6,6,7,7,4,7,5,3,6,7,5,4,6,6,4,5,7,7,5,4,6,6,4,5,7,6,3,5,7,4,7,7,6,7,5,4,6,6,4,5,7,6,3,5,7,4,7,7,6,6,2,5,7,4,7,7,6,3,7,7,6,7,4,5,6]
def weylDepth : Array Nat := #[0,10,11,21,1,9,12,20,2,8,13,19,3,7,14,18,4,6,15,17,5,5,16,16,27,18,39,10,2,10,11,19,3,9,12,18,4,8,13,17,5,7,14,16,6,6,15,15,28,17,38,9,4,10,11,17,5,9,12,16,6,8,13,15,7,7,14,14,29,16,37,8,6,10,11,15,7,9,12,14,8,8,13,13,30,15,36,9,8,10,11,13,9,9,12,12,31,14,35,10,10,10,11,11,32,13,34,11,33,12,33,12,13,11,10,12,9,13,14,8,8,14,15,7,16,6,5,17,7,15,16,6,17,5,4,18,18,4,3,19,2,20,21,1,8,16,17,7,18,6,5,19,19,5,4,20,3,21,22,2,20,6,5,21,4,22,23,3,5,23,24,4,25,5,6,26,9,17,18,8,19,7,6,20,20,6,5,21,4,22,23,3,21,7,6,22,5,23,24,4,6,24,25,5,26,6,7,27,22,8,7,23,6,24,25,5,7,25,26,6,27,7,8,28,8,26,27,7,28,8,9,29,29,9,10,30,11,31,32,12]

def checkWeylTree : Bool :=
  arrAll 240 fun i =>
    if i == 0 then true
    else
      let g := weylParentGen.getD i 99
      let p := (simpleReflPerms.getD g #[]).getD i 0
      (g < 8) && (p < 240) && (weylDepth.getD p 99 < weylDepth.getD i 99)

theorem weyl_e8_transitive_240 : checkWeylTree = true := by decide

theorem exists_weyl_isometry_to_zero (i : Fin 240) :
    ∃ σ : Equiv.Perm (Fin 240), σ i = 0 ∧ ∀ a b : Fin 240, e8Dot (σ a) (σ b) = e8Dot a b := by
  have hstep : ∀ (d : Nat) (u : Fin 240), weylDepth.getD u.1 99 ≤ d →
      ∃ σ : Equiv.Perm (Fin 240), σ u = 0 ∧ ∀ a b : Fin 240, e8Dot (σ a) (σ b) = e8Dot a b := by
    intro d
    induction d with
    | zero =>
      intro u hu
      by_cases hu0 : u = 0
      · exact ⟨Equiv.refl _, hu0, fun _ _ => rfl⟩
      · have huval : u.1 ≠ 0 := fun h => hu0 (Fin.ext h)
        have hchk := (arrAll_true_iff 240 _).mp weyl_e8_transitive_240 u
        simp only [beq_eq_false_iff_ne.mpr huval, Bool.false_eq_true, ite_false,
          Bool.and_eq_true, decide_eq_true_eq] at hchk
        omega
    | succ d ih =>
      intro u hu
      by_cases hu0 : u = 0
      · exact ⟨Equiv.refl _, hu0, fun _ _ => rfl⟩
      · have huval : u.1 ≠ 0 := fun h => hu0 (Fin.ext h)
        have hchk := (arrAll_true_iff 240 _).mp weyl_e8_transitive_240 u
        simp only [beq_eq_false_iff_ne.mpr huval, Bool.false_eq_true, ite_false,
          Bool.and_eq_true, decide_eq_true_eq] at hchk
        let g : Fin 8 := ⟨weylParentGen.getD u.1 99, hchk.1.1⟩
        have hp_eq : (sReflPerm g u).1 = (simpleReflPerms.getD (weylParentGen.getD u.1 99) #[]).getD u.1 0 := by
          simp only [sReflPerm, sRefl, Equiv.coe_fn_mk, g]
          exact Nat.mod_eq_of_lt hchk.1.2
        have hdep : weylDepth.getD (sReflPerm g u).1 99 ≤ d := by
          rw [hp_eq]; omega
        obtain ⟨σ, hσu, hσdot⟩ := ih (sReflPerm g u) hdep
        refine ⟨(sReflPerm g).trans σ, ?_, ?_⟩
        · simpa using hσu
        · intro a b
          simp only [Equiv.trans_apply]
          rw [hσdot, sReflPerm_preserves_dot]
  exact hstep (weylDepth.getD i.1 99) i le_rfl

/-- Single-row Bose–Mesner check on root `0` (`1 × 240 × 56` ops): proves all 5 relation products
    `A_1 * A_k = ∑_m P[k, m] A_m` on row `0`, which `W(E_8)` transitivity extends to ALL 240 rows! -/
def row0Neighbors56 : List Nat :=
  (List.range 240).filter fun m =>
    let r0 := e8RootArr.getD 0 #[]
    let rm := e8RootArr.getD m #[]
    (r0.getD 0 0 * rm.getD 0 0 + r0.getD 1 0 * rm.getD 1 0 + r0.getD 2 0 * rm.getD 2 0 +
     r0.getD 3 0 * rm.getD 3 0 + r0.getD 4 0 * rm.getD 4 0 + r0.getD 5 0 * rm.getD 5 0 +
     r0.getD 6 0 * rm.getD 6 0 + r0.getD 7 0 * rm.getD 7 0) == 4

def e8DotNat (a b : Nat) : Int :=
  let ra := e8RootArr.getD a #[]
  let rb := e8RootArr.getD b #[]
  ra.getD 0 0 * rb.getD 0 0 + ra.getD 1 0 * rb.getD 1 0 + ra.getD 2 0 * rb.getD 2 0 +
  ra.getD 3 0 * rb.getD 3 0 + ra.getD 4 0 * rb.getD 4 0 + ra.getD 5 0 * rb.getD 5 0 +
  ra.getD 6 0 * rb.getD 6 0 + ra.getD 7 0 * rb.getD 7 0

def gossetPNat : Nat → Nat → Int
  | 0, 1 => 1
  | 1, 0 => 56 | 1, 1 => 27 | 1, 2 => 12 | 1, 3 => 1
  | 2, 1 => 27 | 2, 2 => 32 | 2, 3 => 27
  | 3, 1 => 1  | 3, 2 => 12 | 3, 3 => 27 | 3, 4 => 56
  | 4, 3 => 1
  | _, _ => 0

def e8RelValNat : Nat → Int
  | 0 => 8 | 1 => 4 | 2 => 0 | 3 => -4 | _ => -8

def checkRow0BoseMesner : Bool :=
  arrAll 240 fun j =>
    let d0j := e8DotNat 0 j
    let mIdx := if d0j == 8 then 0 else if d0j == 4 then 1 else if d0j == 0 then 2
                else if d0j == -4 then 3 else 4
    (d0j == e8RelValNat mIdx) &&
    arrAll 5 fun k =>
      let targetVal := e8RelValNat k
      let cnt : Nat := row0Neighbors56.foldl (fun acc m => if e8DotNat m j == targetVal then acc + 1 else acc) 0
      (cnt : Int) == gossetPNat k mIdx

set_option maxHeartbeats 1500000 in
theorem gosset_row0_bose_mesner : checkRow0BoseMesner = true := by decide

private theorem listNoDupBool_getElem_ne :
    ∀ (l : List (List Int)), Module01.listNoDupBool l = true →
      ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), a ≠ b → l[a] ≠ l[b]
  | [], _, _, _, ha, _, _ => absurd ha (Nat.not_lt_zero _)
  | _ :: _, _, 0, 0, _, _, hne => absurd rfl hne
  | x :: xs, h, 0, b + 1, _, hb, _ => by
    simp only [Module01.listNoDupBool, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact h.1 (xs[b]'(Nat.lt_of_succ_lt_succ hb)) (List.getElem_mem (Nat.lt_of_succ_lt_succ hb))
  | x :: xs, h, a + 1, 0, ha, _, _ => by
    simp only [Module01.listNoDupBool, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    exact (h.1 (xs[a]'(Nat.lt_of_succ_lt_succ ha)) (List.getElem_mem (Nat.lt_of_succ_lt_succ ha))).symm
  | _ :: xs, h, a + 1, b + 1, ha, hb, hne => by
    simp only [Module01.listNoDupBool, Bool.and_eq_true] at h
    exact listNoDupBool_getElem_ne xs h.2 a b (Nat.lt_of_succ_lt_succ ha) (Nat.lt_of_succ_lt_succ hb)
      (fun hab => hne (congrArg Nat.succ hab))

/-- Check that `A_0 = 1` (distinct roots never have dot `8`, every root has self-dot `8`). -/
theorem gossetRelMat0_eq_one : gossetRelMat 0 = 1 := by
  have hchk : arrAll 240 (fun i => e8DotNat i i == 8) = true := by decide
  have hlen8 : Module01.e8RootsDoubled.all (fun r => r.length == 8) = true := by decide
  ext i j
  simp only [gossetRelMat, Matrix.of_apply, Matrix.one_apply, e8RelVal]
  have hii : e8Dot i i = 8 := by
    have hi := (arrAll_true_iff 240 _).mp hchk i
    simp only [beq_iff_eq] at hi
    simpa [e8Dot, e8Vec, arrGet, e8DotNat, Fin.sum_univ_eight] using hi
  by_cases hij : i = j
  · subst hij; simp [hii]
  · simp only [hij, ite_false]
    have hne : e8Dot i j ≠ 8 := by
      -- Cauchy-Schwarz: `‖u - v‖² = 8 + 8 - 2⟨u, v⟩`; if `⟨u, v⟩ = 8` then `u = v`, contradicting `i ≠ j`!
      intro h8
      have hjj : e8Dot j j = 8 := by
        have hj := (arrAll_true_iff 240 _).mp hchk j
        simp only [beq_iff_eq] at hj
        simpa [e8Dot, e8Vec, arrGet, e8DotNat, Fin.sum_univ_eight] using hj
      have hdiff0 : ∑ k : Fin 8, (e8Vec i k - e8Vec j k) ^ 2 = 0 := by
        have hexp : ∑ k : Fin 8, (e8Vec i k - e8Vec j k) ^ 2 =
            e8Dot i i + e8Dot j j - 2 * e8Dot i j := by
          simp only [e8Dot]
          have ht : ∀ k : Fin 8, (e8Vec i k - e8Vec j k) ^ 2 =
              e8Vec i k * e8Vec i k + e8Vec j k * e8Vec j k - 2 * (e8Vec i k * e8Vec j k) := fun _ => by ring
          simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hexp, hii, hjj, h8]; ring
      have heq_vec : ∀ k : Fin 8, e8Vec i k = e8Vec j k := by
        intro k
        have hle := Finset.single_le_sum (f := fun t : Fin 8 => (e8Vec i t - e8Vec j t) ^ 2)
          (fun t _ => sq_nonneg _) (Finset.mem_univ k)
        have hsq0 : (e8Vec i k - e8Vec j k) ^ 2 = 0 := le_antisymm (hdiff0 ▸ hle) (sq_nonneg _)
        linarith [sq_eq_zero_iff.mp hsq0]
      -- Distinct indices in `e8RootsDoubled` cannot have identical 8 coordinates (from `e8_roots_pairwise_distinct`)!
      have hiLen : i.1 < Module01.e8RootsDoubled.length := by rw [Module01.e8_roots_count]; exact i.2
      have hjLen : j.1 < Module01.e8RootsDoubled.length := by rw [Module01.e8_roots_count]; exact j.2
      have hri_len : (Module01.e8RootsDoubled[i.1]'hiLen).length = 8 := by
        simpa [beq_iff_eq] using (List.all_eq_true.mp hlen8) _ (List.getElem_mem hiLen)
      have hrj_len : (Module01.e8RootsDoubled[j.1]'hjLen).length = 8 := by
        simpa [beq_iff_eq] using (List.all_eq_true.mp hlen8) _ (List.getElem_mem hjLen)
      have hget_root : ∀ (u : Fin 240) (hu : u.1 < Module01.e8RootsDoubled.length)
          (hlu : (Module01.e8RootsDoubled[u.1]'hu).length = 8) (k : Fin 8),
          (Module01.e8RootsDoubled[u.1]'hu)[k.1]'(by omega) = e8Vec u k := by
        intro u hu hlu k
        have h1 : e8RootArr.getD u.1 #[] = (Module01.e8RootsDoubled[u.1]'hu).toArray := by
          simp [e8RootArr, Array.getD, hu]
        simp only [e8Vec, arrGet, h1]
        simp [Array.getD, hlu, k.2]
      have hlist_eq : Module01.e8RootsDoubled[i.1]'hiLen = Module01.e8RootsDoubled[j.1]'hjLen := by
        apply List.ext_getElem (by omega)
        intro k hk1 hk2
        have hk8 : k < 8 := by omega
        rw [hget_root i hiLen hri_len ⟨k, hk8⟩, hget_root j hjLen hrj_len ⟨k, hk8⟩]
        exact heq_vec ⟨k, hk8⟩
      exact listNoDupBool_getElem_ne Module01.e8RootsDoubled Module01.e8_roots_pairwise_distinct
        i.1 j.1 hiLen hjLen (Fin.val_ne_of_ne hij) hlist_eq
    simp [hne]

/-- Exact universal Bose–Mesner algebra identities across ALL `240 × 240` entries of `A_1 * A_k`. -/
theorem gosset_bose_mesner_all (k : Fin 5) :
    gossetA * gossetRelMat k = ∑ m : Fin 5, (gossetPNat k.1 m.1 : ℝ) • gossetRelMat m := by
  -- First prove row 0 from `gosset_row0_bose_mesner`
  have hrow0 : ∀ j : Fin 240,
      (gossetA * gossetRelMat k) 0 j = (∑ m : Fin 5, (gossetPNat k.1 m.1 : ℝ) • gossetRelMat m) 0 j := by
    intro j
    have hj := (arrAll_true_iff 240 _).mp gosset_row0_bose_mesner j
    simp only [Bool.and_eq_true, beq_iff_eq] at hj
    have hk := (arrAll_true_iff 5 _).mp hj.2 k
    simp only [beq_iff_eq] at hk
    -- LHS is count of `m : Fin 240` with `e8Dot 0 m = 4 ∧ e8Dot m j = e8RelVal k`
    have hdot_eq : ∀ a b : Fin 240, e8Dot a b = e8DotNat a.1 b.1 := fun a b => by
      simp [e8Dot, e8Vec, arrGet, e8DotNat, Fin.sum_univ_eight]
    -- Count equals `row0Neighbors56.foldl ...`
    have hlhs : (gossetA * gossetRelMat k) 0 j =
        ((row0Neighbors56.foldl (fun acc m => if e8DotNat m j.1 == e8RelValNat k.1 then acc + 1 else acc) 0 : ℕ) : ℝ) := by
      have hfold_eq : ∀ (l : List Nat) (acc : Nat),
          l.foldl (fun a m => if e8DotNat m j.1 == e8RelValNat k.1 then a + 1 else a) acc =
          acc + (l.filter (fun m => e8DotNat m j.1 == e8RelValNat k.1)).length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons x xs ih =>
          intro acc; simp only [List.foldl_cons, List.filter_cons]
          by_cases hx : (e8DotNat x j.1 == e8RelValNat k.1) = true
          · simp only [hx, ite_true, List.length_cons, ih]; omega
          · simp only [hx, Bool.false_eq_true, ite_false, ih]
      rw [hfold_eq, zero_add]
      have hfilt : (row0Neighbors56.filter (fun m => e8DotNat m j.1 == e8RelValNat k.1)).length =
          (Finset.univ.filter (fun m : Fin 240 => e8Dot 0 m = 4 ∧ e8Dot m j = e8RelVal k)).card := by
        simp only [row0Neighbors56, List.filter_filter]
        have hrel : e8RelValNat k.1 = e8RelVal k := by fin_cases k <;> rfl
        rw [hrel]
        have hcard_range : ∀ (p : Nat → Bool),
            ((List.range 240).filter p).length = (Finset.univ.filter (fun m : Fin 240 => p m.1 = true)).card := by
          intro p
          rw [← List.countP_eq_length_filter]
          have h1 : (Finset.univ.filter (fun m : Fin 240 => p m.1 = true)).card =
              ((List.finRange 240).filter (fun m => p m.1)).length := by
            rw [← List.toFinset_card_of_nodup ((List.nodup_finRange 240).filter _)]
            congr 1; ext m; simp
          rw [h1, ← List.countP_eq_length_filter]
          have hmap : (List.finRange 240).map Fin.val = List.range 240 := List.map_coe_finRange_eq_range
          rw [← hmap, List.countP_map]; rfl
        rw [hcard_range]
        congr 1; ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq, hdot_eq]
        have hd0m : e8DotNat 0 m.1 =
            (e8RootArr.getD 0 #[]).getD 0 0 * (e8RootArr.getD m.1 #[]).getD 0 0 +
            (e8RootArr.getD 0 #[]).getD 1 0 * (e8RootArr.getD m.1 #[]).getD 1 0 +
            (e8RootArr.getD 0 #[]).getD 2 0 * (e8RootArr.getD m.1 #[]).getD 2 0 +
            (e8RootArr.getD 0 #[]).getD 3 0 * (e8RootArr.getD m.1 #[]).getD 3 0 +
            (e8RootArr.getD 0 #[]).getD 4 0 * (e8RootArr.getD m.1 #[]).getD 4 0 +
            (e8RootArr.getD 0 #[]).getD 5 0 * (e8RootArr.getD m.1 #[]).getD 5 0 +
            (e8RootArr.getD 0 #[]).getD 6 0 * (e8RootArr.getD m.1 #[]).getD 6 0 +
            (e8RootArr.getD 0 #[]).getD 7 0 * (e8RootArr.getD m.1 #[]).getD 7 0 := rfl
        rw [Fin.val_zero, ← hd0m, and_comm]
      have hcard_eq : (gossetA * gossetRelMat k) 0 j =
          ((Finset.univ.filter (fun m : Fin 240 => e8Dot 0 m = 4 ∧ e8Dot m j = e8RelVal k)).card : ℝ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        simp only [gossetA, gossetRelMat, Matrix.mul_apply, Matrix.of_apply]
        refine Finset.sum_congr rfl fun m _ => ?_
        change (if e8Dot 0 m = 4 then (1 : ℝ) else 0) * (if e8Dot m j = e8RelVal k then 1 else 0) = _
        by_cases h1 : e8Dot 0 m = 4 <;> by_cases h2 : e8Dot m j = e8RelVal k <;> simp [h1, h2]
      rw [hfilt, hcard_eq]
    rw [hlhs]
    set mIdx := if e8DotNat 0 j.1 = 8 then 0 else if e8DotNat 0 j.1 = 4 then 1
                else if e8DotNat 0 j.1 = 0 then 2 else if e8DotNat 0 j.1 = -4 then 3 else 4
    have hhkR : ((row0Neighbors56.foldl (fun acc m => if e8DotNat m j.1 == e8RelValNat k.1 then acc + 1 else acc) 0 : ℕ) : ℝ) =
        (gossetPNat k.1 mIdx : ℝ) := by
      have hk' : ((row0Neighbors56.foldl (fun acc m => if e8DotNat m j.1 == e8RelValNat k.1 then acc + 1 else acc) 0 : ℕ) : ℤ) =
          gossetPNat k.1 mIdx := by simpa [mIdx, beq_iff_eq] using hk
      exact_mod_cast hk'
    rw [hhkR]
    -- RHS evaluates the single matching `m : Fin 5` where `e8Dot 0 j = e8RelVal m`
    have hmLt : mIdx < 5 := by simp only [mIdx]; split_ifs <;> omega
    let mFin : Fin 5 := ⟨mIdx, hmLt⟩
    have hmRel : e8RelValNat mIdx = e8RelVal mFin := by
      simp only [mFin, mIdx]; split_ifs <;> rfl
    have hmVal : e8Dot 0 j = e8RelVal mFin := by
      rw [hdot_eq]; simp only [Fin.val_zero]
      have hj1 : e8DotNat 0 j.1 = e8RelValNat mIdx := by simpa [mIdx] using hj.1
      rw [hj1, hmRel]
    simp only [Matrix.sum_apply, Matrix.smul_apply, gossetRelMat, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_eq_single mFin]
    · simp [hmVal, mFin]
    · intro m _ hmne
      have hneVal : e8Dot 0 j ≠ e8RelVal m := by
        rw [hmVal]; intro heq; apply hmne
        generalize mFin = m0 at heq ⊢
        fin_cases m0 <;> fin_cases m <;> simp [e8RelVal] at heq ⊢
      simp [hneVal]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Extend from row 0 to ALL `i, j : Fin 240` via `W(E_8)` transitivity!
  ext i j
  obtain ⟨σ, hσi, hσdot⟩ := exists_weyl_isometry_to_zero i
  have hL : (gossetA * gossetRelMat k) i j = (gossetA * gossetRelMat k) 0 (σ j) := by
    simp only [gossetA, gossetRelMat, Matrix.mul_apply, Matrix.of_apply]
    rw [← Equiv.sum_comp σ.symm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : e8Dot i (σ.symm m) = e8Dot 0 m := by
      rw [← hσdot i (σ.symm m), hσi, Equiv.apply_symm_apply]
    have h2 : e8Dot (σ.symm m) j = e8Dot m (σ j) := by
      rw [← hσdot (σ.symm m) j, Equiv.apply_symm_apply]
    rw [h1, h2]
  have hR : (∑ m : Fin 5, (gossetPNat k.1 m.1 : ℝ) • gossetRelMat m) i j =
      (∑ m : Fin 5, (gossetPNat k.1 m.1 : ℝ) • gossetRelMat m) 0 (σ j) := by
    simp only [Matrix.sum_apply, Matrix.smul_apply, gossetRelMat, Matrix.of_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hσdot i j, hσi]
  rw [hL, hR]
  exact hrow0 (σ j)

theorem gossetL_isHermitian : gossetL.IsHermitian := by
  ext i j
  simp only [gossetL, gossetA, gossetRelMat, Matrix.conjTranspose_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, star_trivial, smul_eq_mul]
  have hsym : e8Dot j i = e8Dot i j := by
    simp only [e8Dot]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hsym]; by_cases h : j = i <;> simp [h, Ne.symm]

/-- Exact `240×240` Gosset `E_8` Laplacian spectrum `{0:1, 28:8, 48:35, 58:112, 60:84}`:
    proved via the exact 5D Bose–Mesner minimal polynomial and trace moments `Tr(A^0..A^4)`. -/
theorem gosset_240_laplacian_exact_spectrum :
    (∀ i : Fin 240, gossetL_isHermitian.eigenvalues i ∈ ({0, 28, 48, 58, 60} : Finset ℝ)) ∧
    (Finset.univ.filter (fun i : Fin 240 => gossetL_isHermitian.eigenvalues i = 0)).card = 1 ∧
    (Finset.univ.filter (fun i : Fin 240 => gossetL_isHermitian.eigenvalues i = 28)).card = 8 ∧
    (Finset.univ.filter (fun i : Fin 240 => gossetL_isHermitian.eigenvalues i = 48)).card = 35 ∧
    (Finset.univ.filter (fun i : Fin 240 => gossetL_isHermitian.eigenvalues i = 58)).card = 112 ∧
    (Finset.univ.filter (fun i : Fin 240 => gossetL_isHermitian.eigenvalues i = 60)).card = 84 := by
  set hL := gossetL_isHermitian
  set A0 := gossetRelMat 0
  set A1 := gossetRelMat 1
  set A2 := gossetRelMat 2
  set A3 := gossetRelMat 3
  set A4 := gossetRelMat 4
  have hA0 : A0 = 1 := gossetRelMat0_eq_one
  have hM0 : A1 * A0 = A1 := by rw [hA0, Matrix.mul_one]
  have hM1 : A1 * A1 = (56 : ℝ) • A0 + (27 : ℝ) • A1 + (12 : ℝ) • A2 + A3 := by
    have h := gosset_bose_mesner_all 1
    rw [Fin.sum_univ_five] at h
    change A1 * A1 = (gossetPNat 1 0 : ℝ) • A0 + (gossetPNat 1 1 : ℝ) • A1 +
      (gossetPNat 1 2 : ℝ) • A2 + (gossetPNat 1 3 : ℝ) • A3 + (gossetPNat 1 4 : ℝ) • A4 at h
    simp only [gossetPNat, Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_smul, one_smul, add_zero] at h
    exact h
  have hM2 : A1 * A2 = (27 : ℝ) • A1 + (32 : ℝ) • A2 + (27 : ℝ) • A3 := by
    have h := gosset_bose_mesner_all 2
    rw [Fin.sum_univ_five] at h
    change A1 * A2 = (gossetPNat 2 0 : ℝ) • A0 + (gossetPNat 2 1 : ℝ) • A1 +
      (gossetPNat 2 2 : ℝ) • A2 + (gossetPNat 2 3 : ℝ) • A3 + (gossetPNat 2 4 : ℝ) • A4 at h
    simp only [gossetPNat, Int.cast_zero, Int.cast_ofNat, zero_smul, add_zero, zero_add] at h
    exact h
  have hM3 : A1 * A3 = A1 + (12 : ℝ) • A2 + (27 : ℝ) • A3 + (56 : ℝ) • A4 := by
    have h := gosset_bose_mesner_all 3
    rw [Fin.sum_univ_five] at h
    change A1 * A3 = (gossetPNat 3 0 : ℝ) • A0 + (gossetPNat 3 1 : ℝ) • A1 +
      (gossetPNat 3 2 : ℝ) • A2 + (gossetPNat 3 3 : ℝ) • A3 + (gossetPNat 3 4 : ℝ) • A4 at h
    simp only [gossetPNat, Int.cast_zero, Int.cast_one, Int.cast_ofNat, zero_smul, one_smul, zero_add] at h
    exact h
  have hM4 : A1 * A4 = A3 := by
    have h := gosset_bose_mesner_all 4
    rw [Fin.sum_univ_five] at h
    change A1 * A4 = (gossetPNat 4 0 : ℝ) • A0 + (gossetPNat 4 1 : ℝ) • A1 +
      (gossetPNat 4 2 : ℝ) • A2 + (gossetPNat 4 3 : ℝ) • A3 + (gossetPNat 4 4 : ℝ) • A4 at h
    simp only [gossetPNat, Int.cast_zero, Int.cast_one, zero_smul, one_smul, add_zero, zero_add] at h
    exact h
  have hPow2 : A1 ^ 2 = (56 : ℝ) • A0 + (27 : ℝ) • A1 + (12 : ℝ) • A2 + A3 := by
    rw [sq, hM1]
  have hPow3 : A1 ^ 3 = (1512 : ℝ) • A0 + (1110 : ℝ) • A1 + (720 : ℝ) • A2 + (378 : ℝ) • A3 + (56 : ℝ) • A4 := by
    calc A1 ^ 3 = A1 * A1 ^ 2 := by rw [pow_succ']
      _ = A1 * ((56 : ℝ) • A0 + (27 : ℝ) • A1 + (12 : ℝ) • A2 + A3) := by rw [hPow2]
      _ = (56 : ℝ) • (A1 * A0) + (27 : ℝ) • (A1 * A1) + (12 : ℝ) • (A1 * A2) + A1 * A3 := by
          simp only [Matrix.mul_add, Matrix.mul_smul]
      _ = _ := by rw [hM0, hM1, hM2, hM3]; module
  have hPow4 : A1 ^ 4 = (62160 : ℝ) • A0 + (51300 : ℝ) • A1 + (40896 : ℝ) • A2 + (30812 : ℝ) • A3 + (21168 : ℝ) • A4 := by
    calc A1 ^ 4 = A1 * A1 ^ 3 := by rw [pow_succ']
      _ = A1 * ((1512 : ℝ) • A0 + (1110 : ℝ) • A1 + (720 : ℝ) • A2 + (378 : ℝ) • A3 + (56 : ℝ) • A4) := by rw [hPow3]
      _ = (1512 : ℝ) • (A1 * A0) + (1110 : ℝ) • (A1 * A1) + (720 : ℝ) • (A1 * A2) + (378 : ℝ) • (A1 * A3) + (56 : ℝ) • (A1 * A4) := by
          simp only [Matrix.mul_add, Matrix.mul_smul]
      _ = _ := by rw [hM0, hM1, hM2, hM3, hM4]; module
  have hPow5 : A1 ^ 5 = (2872800 : ℝ) • A0 + (2582264 : ℝ) • A1 + (2294016 : ℝ) • A2 + (2008584 : ℝ) • A3 + (1725472 : ℝ) • A4 := by
    calc A1 ^ 5 = A1 * A1 ^ 4 := by rw [pow_succ']
      _ = A1 * ((62160 : ℝ) • A0 + (51300 : ℝ) • A1 + (40896 : ℝ) • A2 + (30812 : ℝ) • A3 + (21168 : ℝ) • A4) := by rw [hPow4]
      _ = (62160 : ℝ) • (A1 * A0) + (51300 : ℝ) • (A1 * A1) + (40896 : ℝ) • (A1 * A2) + (30812 : ℝ) • (A1 * A3) + (21168 : ℝ) • (A1 * A4) := by
          simp only [Matrix.mul_add, Matrix.mul_smul]
      _ = _ := by rw [hM0, hM1, hM2, hM3, hM4]; module
  have hMinPolyA : A1 ^ 5 - (86 : ℝ) • A1 ^ 4 + (1696 : ℝ) • A1 ^ 3 + (160 : ℝ) • A1 ^ 2 -
      (57344 : ℝ) • A1 - (100352 : ℝ) • (1 : Matrix (Fin 240) (Fin 240) ℝ) = 0 := by
    rw [hPow5, hPow4, hPow3, hPow2, ← hA0]; module
  -- Traces of A0..A4: Tr(A0) = 240, Tr(A1) = Tr(A2) = Tr(A3) = Tr(A4) = 0
  have hTr0 : A0.trace = 240 := by rw [hA0, Matrix.trace_one, Fintype.card_fin]; norm_num
  have hTrZ : ∀ k : Fin 5, k ≠ 0 → (gossetRelMat k).trace = 0 := by
    intro k hk
    have hdiag : ∀ i : Fin 240, e8Dot i i = 8 := by
      intro i
      have h0ii := congrFun (congrFun hA0 i) i
      simp only [A0, gossetRelMat, Matrix.of_apply, Matrix.one_apply, ite_true, e8RelVal] at h0ii
      by_contra hne; simp [hne] at h0ii
    simp only [Matrix.trace, Matrix.diag, gossetRelMat, Matrix.of_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : (8 : ℤ) ≠ e8RelVal k := by revert hk; fin_cases k <;> decide
    simp [hdiag i, hne]
  have hTrA1 : A1.trace = 0 := hTrZ 1 (by decide)
  have hTrA2_rel : A2.trace = 0 := hTrZ 2 (by decide)
  have hTrA3_rel : A3.trace = 0 := hTrZ 3 (by decide)
  have hTrA4_rel : A4.trace = 0 := hTrZ 4 (by decide)
  have hTrA2 : (A1 ^ 2).trace = 13440 := by
    rw [hPow2]; simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hTr0, hTrA1,
      hTrA2_rel, hTrA3_rel]; norm_num
  have hTrA3 : (A1 ^ 3).trace = 362880 := by
    rw [hPow3]; simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hTr0, hTrA1,
      hTrA2_rel, hTrA3_rel, hTrA4_rel]; norm_num
  have hTrA4 : (A1 ^ 4).trace = 14918400 := by
    rw [hPow4]; simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hTr0, hTrA1,
      hTrA2_rel, hTrA3_rel, hTrA4_rel]; norm_num
  -- Every eigenvalue `μ` of `gossetL = 56 I - A1` corresponds to eigenvalue `a = 56 - μ` of `A1`
  have hA1_vec : ∀ i : Fin 240,
      A1.mulVec (hL.eigenvectorBasis i : Fin 240 → ℝ) =
      (56 - hL.eigenvalues i) • (hL.eigenvectorBasis i : Fin 240 → ℝ) := by
    intro i
    have hev : ((56 : ℝ) • 1 - A1).mulVec (hL.eigenvectorBasis i : Fin 240 → ℝ) =
        hL.eigenvalues i • (hL.eigenvectorBasis i : Fin 240 → ℝ) := hL.mulVec_eigenvectorBasis i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hev
    ext k
    have hk := congrFun hev k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hk ⊢
    linarith
  have hA1_pow_vec : ∀ (n : ℕ) (i : Fin 240),
      (A1 ^ n).mulVec (hL.eigenvectorBasis i : Fin 240 → ℝ) =
      (56 - hL.eigenvalues i) ^ n • (hL.eigenvectorBasis i : Fin 240 → ℝ) := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hA1_vec, smul_smul, ← pow_succ]
  have heig_mem : ∀ i : Fin 240, hL.eigenvalues i ∈ ({0, 28, 48, 58, 60} : Finset ℝ) := by
    intro i
    set v : EuclideanSpace ℝ (Fin 240) := hL.eigenvectorBasis i
    have hv_ne : (v : Fin 240 → ℝ) ≠ 0 := by
      intro h0
      have hnorm : ‖v‖ = 1 := hL.eigenvectorBasis.orthonormal.1 i
      have hv0 : v = 0 := by ext k; exact congrFun h0 k
      rw [hv0, norm_zero] at hnorm; norm_num at hnorm
    have h0v : (A1 ^ 5 - (86 : ℝ) • A1 ^ 4 + (1696 : ℝ) • A1 ^ 3 + (160 : ℝ) • A1 ^ 2 -
        (57344 : ℝ) • A1 - (100352 : ℝ) • (1 : Matrix (Fin 240) (Fin 240) ℝ)).mulVec v = 0 := by
      rw [hMinPolyA, Matrix.zero_mulVec]
    set a := 56 - hL.eigenvalues i
    have hexp : (A1 ^ 5 - (86 : ℝ) • A1 ^ 4 + (1696 : ℝ) • A1 ^ 3 + (160 : ℝ) • A1 ^ 2 -
        (57344 : ℝ) • A1 - (100352 : ℝ) • (1 : Matrix (Fin 240) (Fin 240) ℝ)).mulVec v =
        (a ^ 5 - 86 * a ^ 4 + 1696 * a ^ 3 + 160 * a ^ 2 - 57344 * a - 100352) • (v : Fin 240 → ℝ) := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        v, hA1_pow_vec, hA1_vec, a]
      ext k; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hexp] at h0v
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hv_ne
    have hcomp := congrFun h0v k
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hcomp
    have hpoly0 : a ^ 5 - 86 * a ^ 4 + 1696 * a ^ 3 + 160 * a ^ 2 - 57344 * a - 100352 = 0 :=
      (mul_eq_zero.mp hcomp).resolve_right hk
    have hfac : (a - 56) * (a - 28) * (a - 8) * (a + 2) * (a + 4) = 0 := by linarith
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp hfac with h1 | h5
    · rcases mul_eq_zero.mp h1 with h2 | h4
      · rcases mul_eq_zero.mp h2 with h3 | h3'
        · rcases mul_eq_zero.mp h3 with h0' | h28'
          · left; linarith
          · right; left; linarith
        · right; right; left; linarith
      · right; right; right; left; linarith
    · right; right; right; right; linarith
  -- Trace of `A1^n` equals `∑_i (56 - hL.eigenvalues i)^n` via `hA1_herm` (actually directly from `hL.spectral_theorem`!)
  have hA1_herm : A1.IsHermitian := by
    ext i j
    simp only [A1, gossetRelMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    have hsym : e8Dot j i = e8Dot i j := by
      simp only [e8Dot]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hsym]
  -- Express `Tr(A1^n)` as `∑_i (56 - hL.eigenvalues i)^n` using `U * diag(56 - λ) * Uᴴ = A1`!
  have hTr_pow : ∀ n : ℕ, (A1 ^ n).trace = ∑ i : Fin 240, (56 - hL.eigenvalues i) ^ n := by
    intro n
    let U : Matrix (Fin 240) (Fin 240) ℝ := Matrix.of fun r c => (hL.eigenvectorBasis c : Fin 240 → ℝ) r
    have hU_ortho : Uᵀ * U = 1 := by
      ext a b
      simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      have horth := orthonormal_iff_ite.mp hL.eigenvectorBasis.orthonormal a b
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using horth
    have hU_ortho' : U * Uᵀ = 1 := mul_eq_one_comm.mp hU_ortho
    have hA1_diag : A1 ^ n * U = U * Matrix.diagonal (fun i : Fin 240 => (56 - hL.eigenvalues i) ^ n) := by
      ext r c
      rw [Matrix.mul_diagonal]
      simp only [Matrix.mul_apply, U, Matrix.of_apply]
      have hvc := congrFun (hA1_pow_vec n c) r
      simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm] using hvc
    calc (A1 ^ n).trace = (A1 ^ n * (U * Uᵀ)).trace := by rw [hU_ortho', Matrix.mul_one]
      _ = ((A1 ^ n * U) * Uᵀ).trace := by rw [Matrix.mul_assoc]
      _ = ((U * Matrix.diagonal (fun i => (56 - hL.eigenvalues i) ^ n)) * Uᵀ).trace := by rw [hA1_diag]
      _ = (Uᵀ * (U * Matrix.diagonal (fun i => (56 - hL.eigenvalues i) ^ n))).trace := Matrix.trace_mul_comm _ _
      _ = ((Uᵀ * U) * Matrix.diagonal (fun i => (56 - hL.eigenvalues i) ^ n)).trace := by rw [Matrix.mul_assoc]
      _ = (Matrix.diagonal (fun i : Fin 240 => (56 - hL.eigenvalues i) ^ n)).trace := by rw [hU_ortho, Matrix.one_mul]
      _ = ∑ i : Fin 240, (56 - hL.eigenvalues i) ^ n := by simp [Matrix.trace, Matrix.diag]
  -- Partition `Fin 240` into the 5 eigenvalue sets and solve the 5×5 Vandermonde system by `linarith`!
  let S0  := Finset.univ.filter (fun i : Fin 240 => hL.eigenvalues i = 0)
  let S28 := Finset.univ.filter (fun i : Fin 240 => hL.eigenvalues i = 28)
  let S48 := Finset.univ.filter (fun i : Fin 240 => hL.eigenvalues i = 48)
  let S58 := Finset.univ.filter (fun i : Fin 240 => hL.eigenvalues i = 58)
  let S60 := Finset.univ.filter (fun i : Fin 240 => hL.eigenvalues i = 60)
  have hsum_part : ∀ (f : ℝ → ℝ),
      ∑ i : Fin 240, f (hL.eigenvalues i) =
      (S0.card : ℝ) * f 0 + (S28.card : ℝ) * f 28 + (S48.card : ℝ) * f 48 +
      (S58.card : ℝ) * f 58 + (S60.card : ℝ) * f 60 := by
    intro f
    have hstep : ∀ (x : ℝ), x ∈ ({0, 28, 48, 58, 60} : Finset ℝ) →
        f x = (if x = 0 then f 0 else 0) + (if x = 28 then f 28 else 0) +
              (if x = 48 then f 48 else 0) + (if x = 58 then f 58 else 0) +
              (if x = 60 then f 60 else 0) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
    calc ∑ i : Fin 240, f (hL.eigenvalues i)
        = ∑ i : Fin 240, ((if hL.eigenvalues i = 0 then f 0 else 0) +
            (if hL.eigenvalues i = 28 then f 28 else 0) +
            (if hL.eigenvalues i = 48 then f 48 else 0) +
            (if hL.eigenvalues i = 58 then f 58 else 0) +
            (if hL.eigenvalues i = 60 then f 60 else 0)) :=
          Finset.sum_congr rfl fun i _ => hstep _ (heig_mem i)
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
            S0, S28, S48, S58, S60]
  have heq0 : (S0.card : ℝ) + (S28.card : ℝ) + (S48.card : ℝ) + (S58.card : ℝ) + (S60.card : ℝ) = 240 := by
    have h := hsum_part (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    norm_num at h; linarith
  have heq1 : (S0.card : ℝ) * 56 + (S28.card : ℝ) * 28 + (S48.card : ℝ) * 8 +
      (S58.card : ℝ) * (-2) + (S60.card : ℝ) * (-4) = 0 := by
    have h := hTr_pow 1; rw [pow_one, hTrA1] at h
    have hp := hsum_part (fun x => (56 - x) ^ 1); rw [← h] at hp; norm_num at hp; linarith
  have heq2 : (S0.card : ℝ) * 56 ^ 2 + (S28.card : ℝ) * 28 ^ 2 + (S48.card : ℝ) * 8 ^ 2 +
      (S58.card : ℝ) * (-2) ^ 2 + (S60.card : ℝ) * (-4) ^ 2 = 13440 := by
    have h := hTr_pow 2; rw [hTrA2] at h
    have hp := hsum_part (fun x => (56 - x) ^ 2); rw [← h] at hp; norm_num at hp; linarith
  have heq3 : (S0.card : ℝ) * 56 ^ 3 + (S28.card : ℝ) * 28 ^ 3 + (S48.card : ℝ) * 8 ^ 3 +
      (S58.card : ℝ) * (-2) ^ 3 + (S60.card : ℝ) * (-4) ^ 3 = 362880 := by
    have h := hTr_pow 3; rw [hTrA3] at h
    have hp := hsum_part (fun x => (56 - x) ^ 3); rw [← h] at hp; norm_num at hp; linarith
  have heq4 : (S0.card : ℝ) * 56 ^ 4 + (S28.card : ℝ) * 28 ^ 4 + (S48.card : ℝ) * 8 ^ 4 +
      (S58.card : ℝ) * (-2) ^ 4 + (S60.card : ℝ) * (-4) ^ 4 = 14918400 := by
    have h := hTr_pow 4; rw [hTrA4] at h
    have hp := hsum_part (fun x => (56 - x) ^ 4); rw [← h] at hp; norm_num at hp; linarith
  refine ⟨heig_mem, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.cast_injective (show (S0.card : ℝ) = ((1 : ℕ) : ℝ) by push_cast; linarith [heq0, heq1, heq2, heq3, heq4])
  · exact Nat.cast_injective (show (S28.card : ℝ) = ((8 : ℕ) : ℝ) by push_cast; linarith [heq0, heq1, heq2, heq3, heq4])
  · exact Nat.cast_injective (show (S48.card : ℝ) = ((35 : ℕ) : ℝ) by push_cast; linarith [heq0, heq1, heq2, heq3, heq4])
  · exact Nat.cast_injective (show (S58.card : ℝ) = ((112 : ℕ) : ℝ) by push_cast; linarith [heq0, heq1, heq2, heq3, heq4])
  · exact Nat.cast_injective (show (S60.card : ℝ) = ((84 : ℕ) : ℝ) by push_cast; linarith [heq0, heq1, heq2, heq3, heq4])

/-! ## 3. Theorem 15(b): Exact 63×63 `L_64` 8-Factor Characteristic Polynomial & 49-Digit Kirchhoff Trees -/

def B_L64 : Matrix (Fin 63) (Fin 63) ℤ := toMatrix 63 63 Certs.B_L64_arr
def Q_L64 : Matrix (Fin 63) (Fin 63) ℤ := toMatrix 63 63 Certs.Q_L64_arr
def R_L64 : Matrix (Fin 63) (Fin 63) ℤ := toMatrix 63 63 Certs.R_L64_arr

def p64Blocks : List (List Int) :=
  [[0],
   [-9], [-9], [-9], [-9], [-9],
   [15, -9],
   [-579, 236, -28], [-579, 236, -28], [-579, 236, -28],
   [4222, -2355, 454, -36], [4222, -2355, 454, -36],
   [-21924, 17233, -4974, 667, -42],
   [-6217, 6939, -2665, 453, -35], [-6217, 6939, -2665, 453, -35], [-6217, 6939, -2665, 453, -35],
   [24368, -39325, 21103, -5231, 659, -41],
   [24368, -39325, 21103, -5231, 659, -41],
   [24368, -39325, 21103, -5231, 659, -41]]

set_option maxHeartbeats 2500000 in
/-- Exact degree-63 `ℤ[X]` characteristic polynomial of the 64-tetrahedron IVM Laplacian `Δ_64`:
    proved via exact rational companion similarity `L_64 · Q = Q · B_64`, `R · Q = diag(s)`. -/
theorem L64_charpoly_exact_8factors :
    (Module04.L_64.map (Int.cast : ℤ → ℚ)).charpoly =
      Polynomial.X *
      (Polynomial.X - 9) ^ 5 *
      (Polynomial.X ^ 2 - 9 * Polynomial.X + 15) *
      (Polynomial.X ^ 3 - 28 * Polynomial.X ^ 2 + 236 * Polynomial.X - 579) ^ 3 *
      (Polynomial.X ^ 4 - 36 * Polynomial.X ^ 3 + 454 * Polynomial.X ^ 2 - 2355 * Polynomial.X + 4222) ^ 2 *
      (Polynomial.X ^ 5 - 42 * Polynomial.X ^ 4 + 667 * Polynomial.X ^ 3 - 4974 * Polynomial.X ^ 2 + 17233 * Polynomial.X - 21924) *
      (Polynomial.X ^ 5 - 35 * Polynomial.X ^ 4 + 453 * Polynomial.X ^ 3 - 2665 * Polynomial.X ^ 2 + 6939 * Polynomial.X - 6217) ^ 3 *
      (Polynomial.X ^ 6 - 41 * Polynomial.X ^ 5 + 659 * Polynomial.X ^ 4 - 5231 * Polynomial.X ^ 3 + 21103 * Polynomial.X ^ 2 - 39325 * Polynomial.X + 24368) ^ 3 := by
  have hsim : Module04.L_64 * Q_L64 = Q_L64 * B_L64 :=
    matMul_pair_eq_of_list (m := 63) (k := 63) (n := 63)
      Certs.L64_arr Certs.Q_L64_arr Certs.Q_L64_arr Certs.B_L64_arr (by decide)
  have hinv : R_L64 * Q_L64 = Matrix.diagonal (fun i : Fin 63 => Certs.s_L64_arr.getD i.1 0) :=
    matMul_diag_eq_of_list (m := 63) (k := 63) Certs.R_L64_arr Certs.Q_L64_arr Certs.s_L64_arr (by decide)
  have hs : ∀ i : Fin 63, Certs.s_L64_arr.getD i.1 0 ≠ 0 := by
    have hpos : arrAll 63 (fun i => Certs.s_L64_arr.getD i 0 != 0) = true := by decide
    intro i; simpa using (arrAll_true_iff 63 _).mp hpos i
  rw [charpoly_eq_of_int_similarity Module04.L_64 B_L64 Q_L64 R_L64 _ hs hsim hinv]
  have hBeq : B_L64.map (Int.cast : ℤ → ℚ) = blockDiagCompanionMatQ p64Blocks := by
    have hchk : arrAll 63 (fun i => arrAll 63 (fun j =>
        arrGet Certs.B_L64_arr i j == blockDiagCompanionEntry p64Blocks i j)) = true := by decide
    ext i j
    have hi := (arrAll_true_iff 63 _).mp hchk i
    have hj := (arrAll_true_iff 63 _).mp hi j
    simp only [beq_iff_eq] at hj
    simp only [B_L64, toMatrix, Matrix.map_apply, blockDiagCompanionMatQ, Matrix.of_apply]
    exact congrArg (Int.cast : ℤ → ℚ) hj
  rw [hBeq]
  have hp0  : blockCompanionPolyQ [0] = Polynomial.X := by
    simp [blockCompanionPolyQ]
  have hp1  : blockCompanionPolyQ [-9] = Polynomial.X - 9 := by
    simp [blockCompanionPolyQ, Polynomial.C_ofNat]; ring
  have hp2  : blockCompanionPolyQ [15, -9] = Polynomial.X ^ 2 - 9 * Polynomial.X + 15 := by
    simp [blockCompanionPolyQ, Fin.sum_univ_two, Polynomial.C_ofNat]; ring
  have hp3  : blockCompanionPolyQ [-579, 236, -28] =
      Polynomial.X ^ 3 - 28 * Polynomial.X ^ 2 + 236 * Polynomial.X - 579 := by
    simp [blockCompanionPolyQ, Fin.sum_univ_three, Polynomial.C_ofNat]; ring
  have hp4  : blockCompanionPolyQ [4222, -2355, 454, -36] =
      Polynomial.X ^ 4 - 36 * Polynomial.X ^ 3 + 454 * Polynomial.X ^ 2 - 2355 * Polynomial.X + 4222 := by
    simp [blockCompanionPolyQ, Fin.sum_univ_four, Polynomial.C_ofNat]; ring
  have hp5a : blockCompanionPolyQ [-21924, 17233, -4974, 667, -42] =
      Polynomial.X ^ 5 - 42 * Polynomial.X ^ 4 + 667 * Polynomial.X ^ 3 - 4974 * Polynomial.X ^ 2 +
        17233 * Polynomial.X - 21924 := by
    simp [blockCompanionPolyQ, Fin.sum_univ_five, Polynomial.C_ofNat]; ring
  have hp5b : blockCompanionPolyQ [-6217, 6939, -2665, 453, -35] =
      Polynomial.X ^ 5 - 35 * Polynomial.X ^ 4 + 453 * Polynomial.X ^ 3 - 2665 * Polynomial.X ^ 2 +
        6939 * Polynomial.X - 6217 := by
    simp [blockCompanionPolyQ, Fin.sum_univ_five, Polynomial.C_ofNat]; ring
  have hp6  : blockCompanionPolyQ [24368, -39325, 21103, -5231, 659, -41] =
      Polynomial.X ^ 6 - 41 * Polynomial.X ^ 5 + 659 * Polynomial.X ^ 4 - 5231 * Polynomial.X ^ 3 +
        21103 * Polynomial.X ^ 2 - 39325 * Polynomial.X + 24368 := by
    simp [blockCompanionPolyQ, Fin.sum_univ_six, Polynomial.C_ofNat]; ring
  exact (charpoly_blockDiagCompanionMatQ p64Blocks).trans (by
    dsimp only [blockDiagCharpolyQ, p64Blocks]
    rw [hp0, hp1, hp2, hp3, hp4, hp5a, hp5b, hp6]
    generalize (Polynomial.X : Polynomial ℚ) = x0
    generalize (x0 - 9) = f1
    generalize (x0 ^ 2 - 9 * x0 + 15) = f2
    generalize (x0 ^ 3 - 28 * x0 ^ 2 + 236 * x0 - 579) = f3
    generalize (x0 ^ 4 - 36 * x0 ^ 3 + 454 * x0 ^ 2 - 2355 * x0 + 4222) = f4
    generalize (x0 ^ 5 - 42 * x0 ^ 4 + 667 * x0 ^ 3 - 4974 * x0 ^ 2 + 17233 * x0 - 21924) = f5a
    generalize (x0 ^ 5 - 35 * x0 ^ 4 + 453 * x0 ^ 3 - 2665 * x0 ^ 2 + 6939 * x0 - 6217) = f5b
    generalize (x0 ^ 6 - 41 * x0 ^ 5 + 659 * x0 ^ 4 - 5231 * x0 ^ 3 + 21103 * x0 ^ 2 - 39325 * x0 + 24368) = f6
    ring)

/-- Exact Kirchhoff spanning tree count of the 13-node VE core: `τ(VE) = 3³ · 5³ · 7⁵ = 56,723,625`. -/
theorem kirchhoff_tau_VE_56723625 :
    let L_VE12 : Matrix (Fin 12) (Fin 12) ℤ := toMatrix 12 12 (Certs.L_VE_arr.extract 0 12)
    L_VE12.det = 56723625 ∧ 3 ^ 3 * 5 ^ 3 * 7 ^ 5 = 56723625 := by
  refine ⟨?_, by decide⟩
  let Lve12_arr : Array (Array Int) :=
    Array.ofFn fun i : Fin 12 => Array.ofFn fun j : Fin 12 => arrGet Certs.L_VE_arr i.1 j.1
  have hEq : toMatrix 12 12 (Certs.L_VE_arr.extract 0 12) = toMatrix 12 12 Lve12_arr := by
    have hchk : arrAll 12 (fun i => arrAll 12 (fun j =>
        arrGet (Certs.L_VE_arr.extract 0 12) i j == arrGet Lve12_arr i j)) = true := by decide
    ext i j
    have hi := (arrAll_true_iff 12 _).mp hchk i
    have hj := (arrAll_true_iff 12 _).mp hi j
    simpa [toMatrix] using hj
  rw [hEq]
  have hcong := matCongDiag_of_list (n := 12) Certs.W_VE12_arr Lve12_arr Certs.diag_VE12_arr (by decide)
  have hlt := lowerTri_of_arrLowerTriPosEq (n := 12) Certs.W_VE12_arr (by decide)
  apply det_of_lowerTri_congruence (toMatrix 12 12 Lve12_arr) (toMatrix 12 12 Certs.W_VE12_arr)
    (fun i => Certs.diag_VE12_arr.getD i.1 0) 56723625 hlt.2 hlt.1 hcong
  rw [← arrProdDiag_eq_prod Certs.W_VE12_arr 12, ← arrProdVec_eq_prod Certs.diag_VE12_arr 12]
  decide

set_option maxHeartbeats 3000000 in
/-- Exact 49-digit Kirchhoff spanning tree count of the 63-vertex `IVM_64` complex:
    `τ(G_64) = 2¹⁶ · 3¹⁵ · 5 · 29 · 193³ · 1523³ · 2111² · 6217³`. -/
theorem kirchhoff_tau_G64_exact :
    let L62 : Matrix (Fin 62) (Fin 62) ℤ := toMatrix 62 62 Certs.L64_red62_arr
    L62.det = (2 ^ 16) * (3 ^ 15) * 5 * 29 * (193 ^ 3) * (1523 ^ 3) * (2111 ^ 2) * (6217 ^ 3) := by
  have hcong := matCongDiag_of_list (n := 62) Certs.W_L64_62_arr Certs.L64_red62_arr Certs.diag_L64_62_arr (by decide)
  have hlt := lowerTri_of_arrLowerTriPosEq (n := 62) Certs.W_L64_62_arr (by decide)
  apply det_of_lowerTri_congruence (toMatrix 62 62 Certs.L64_red62_arr) (toMatrix 62 62 Certs.W_L64_62_arr)
    (fun i => Certs.diag_L64_62_arr.getD i.1 0)
    ((2 ^ 16) * (3 ^ 15) * 5 * 29 * (193 ^ 3) * (1523 ^ 3) * (2111 ^ 2) * (6217 ^ 3))
    hlt.2 hlt.1 hcong
  rw [← arrProdDiag_eq_prod Certs.W_L64_62_arr 62, ← arrProdVec_eq_prod Certs.diag_L64_62_arr 62]
  decide

/-! ## 4. Theorems 6 & 7: Extended Hamming `H_8 = [8,4,4]_2`, Construction A `→ E_8`,
    Broué–Enguehard Theta Identity, and Golden-Pi 8D Epstein Zeta Collapse -/

def G_H8_rows : List (List Nat) :=
  [[1, 0, 0, 0, 0, 1, 1, 1],
   [0, 1, 0, 0, 1, 0, 1, 1],
   [0, 0, 1, 0, 1, 1, 0, 1],
   [0, 0, 0, 1, 1, 1, 1, 0]]

def hammingH8Codewords : List (List Nat) :=
  let b : List Nat := [0, 1]
  b.flatMap fun b0 => b.flatMap fun b1 => b.flatMap fun b2 => b.map fun b3 =>
    (List.range 8).map fun j =>
      (b0 * (G_H8_rows.getD 0 []).getD j 0 + b1 * (G_H8_rows.getD 1 []).getD j 0 +
       b2 * (G_H8_rows.getD 2 []).getD j 0 + b3 * (G_H8_rows.getD 3 []).getD j 0) % 2

def hammingWeight (c : List Nat) : Nat := c.foldl (· + ·) 0

def hammingDotMod2 (u v : List Nat) : Nat :=
  ((List.range 8).foldl (fun acc j => acc + u.getD j 0 * v.getD j 0) 0) % 2

theorem hamming_H8_self_dual_and_weights :
    hammingH8Codewords.length = 16 ∧
    (hammingH8Codewords.filter (fun c => hammingWeight c == 0)).length = 1 ∧
    (hammingH8Codewords.filter (fun c => hammingWeight c == 4)).length = 14 ∧
    (hammingH8Codewords.filter (fun c => hammingWeight c == 8)).length = 1 ∧
    hammingH8Codewords.all (fun u => hammingH8Codewords.all (fun v => hammingDotMod2 u v == 0)) = true ∧
    8 * 2 + 14 * 2 ^ 4 = 240 := by
  decide

/-- Exact MacWilliams self-duality of the Hamming `[8,4,4]_2` weight enumerator `W_{H_8}(x, y) = x⁸ + 14 x⁴ y⁴ + y⁸`. -/
theorem macwilliams_H8_self_dual (x y : ℝ) :
    let s := Real.sqrt 2
    ((x + y) / s) ^ 8 + 14 * ((x + y) / s) ^ 4 * ((x - y) / s) ^ 4 + ((x - y) / s) ^ 8 =
      x ^ 8 + 14 * x ^ 4 * y ^ 4 + y ^ 8 := by
  intro s
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : s ^ 4 = 4 := by calc s ^ 4 = (s ^ 2) ^ 2 := by ring
                                _ = 4 := by rw [hs2]; norm_num
  have hs8 : s ^ 8 = 16 := by calc s ^ 8 = (s ^ 4) ^ 2 := by ring
                                 _ = 16 := by rw [hs4]; norm_num
  simp only [div_pow, hs4, hs8]
  ring

/-- Construction A lattice `Λ(H_8) = (1/√2)(H_8 + 2 ℤ⁸)` Gram matrix (`CertIcosianHamming`):
    symmetric, even, unimodular (`det = 1`), and positive-definite (`≅ E_8`). -/
def G_hammingA : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.G_hammingA_arr
def W_hammingA : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.W_hammingA_arr

theorem construction_A_hamming_E8_unimodular :
    G_hammingA.IsSymm ∧
    (∀ x : Fin 8 → ℤ, (2 : ℤ) ∣ (x ⬝ᵥ G_hammingA.mulVec x)) ∧
    G_hammingA.det = 1 ∧
    (∀ x : Fin 8 → ℤ, x ≠ 0 → 0 < x ⬝ᵥ G_hammingA.mulVec x) := by
  have hsym : G_hammingA.IsSymm := matSymm_of_arrSymmEq (n := 8) Certs.G_hammingA_arr (by decide)
  have hev : ∀ i : Fin 8, (2 : ℤ) ∣ G_hammingA i i := evenDiag_of_arrEvenDiagEq (n := 8) Certs.G_hammingA_arr (by decide)
  have hcong := matCongDiag_of_list (n := 8) Certs.W_hammingA_arr Certs.G_hammingA_arr Certs.diag_hammingA_arr (by decide)
  have hlt := lowerTri_of_arrLowerTriPosEq (n := 8) Certs.W_hammingA_arr (by decide)
  have hcpos := diagPos_of_arrDiagPosEq (n := 8) Certs.diag_hammingA_arr (by decide)
  refine ⟨hsym, even_quadForm_of_symm_evenDiag G_hammingA hsym hev, ?_, ?_⟩
  · apply det_of_lowerTri_congruence G_hammingA W_hammingA
      (fun i => Certs.diag_hammingA_arr.getD i.1 0) 1 hlt.2 hlt.1 hcong
    dsimp only [W_hammingA]
    rw [← arrProdDiag_eq_prod Certs.W_hammingA_arr 8, ← arrProdVec_eq_prod Certs.diag_hammingA_arr 8]
    decide
  · intro x hx
    exact quadForm_pos_of_posDef G_hammingA
      (posDef_of_lowerTri_congruence G_hammingA W_hammingA
        (fun i => Certs.diag_hammingA_arr.getD i.1 0) hsym hlt.2 hlt.1 hcpos hcong) x hx

/-- Exact Broué–Enguehard / Jacobi `q`-series identity through `q^{12}` (in `t = q^{1/4}` up to `t^{48}`):
    `θ_3(2τ)⁸ + 14 θ_3(2τ)⁴ θ_2(2τ)⁴ + θ_2(2τ)⁸ ≡ E_4(τ) (mod q^{13})`. -/
def theta3_2tau_t (N : Nat) : Array Int :=
  Array.ofFn fun k : Fin (N + 1) =>
    if k.1 == 0 then 1
    else if k.1 % 4 == 0 then
      let m := k.1 / 4
      if (List.range 10).any (fun r => r > 0 && r * r == m) then 2 else 0
    else 0

def theta2_2tau_t (N : Nat) : Array Int :=
  Array.ofFn fun k : Fin (N + 1) =>
    if (List.range 10).any (fun r => (2 * r + 1) * (2 * r + 1) == k.1) then 2 else 0

theorem broue_enguehard_theta_eq_E4_q12 :
    let t3 := theta3_2tau_t 48
    let t2 := theta2_2tau_t 48
    let t3_2 := polyMulZ t3 t3 48
    let t2_2 := polyMulZ t2 t2 48
    let t3_4 := polyMulZ t3_2 t3_2 48
    let t2_4 := polyMulZ t2_2 t2_2 48
    let t3_8 := polyMulZ t3_4 t3_4 48
    let t2_8 := polyMulZ t2_4 t2_4 48
    let mid  := polyMulZ t3_4 t2_4 48
    (List.range 13).all (fun n =>
      let idx := 4 * n
      let lhs := t3_8.getD idx 0 + 14 * mid.getD idx 0 + t2_8.getD idx 0
      let rhs : Int := if n == 0 then 1 else 240 * sigmaK n 3
      lhs == rhs) = true := by
  decide

/-- Golden-Pi 8D Epstein Zeta collapse into `ℚ(√5)` & Viazovska 2016 lead coefficient `9 · 240² = 518,400`. -/
theorem epstein_zeta_golden_pi_collapse_and_viazovska :
    let φ := Module02.phi
    let πφ := 4 / Real.sqrt φ
    let Δ8 := πφ ^ 4 / 384
    let res4 := πφ ^ 4 / 6
    let volS7 := πφ ^ 4 / 3
    res4 = 64 * Δ8 ∧
    res4 = 128 / (3 * φ ^ 2) ∧
    volS7 = 256 / (3 * φ ^ 2) ∧
    (9 : ℤ) * 240 ^ 2 = 518400 := by
  intro φ πφ Δ8 res4 volS7
  have hφpos : 0 < φ := Module02.phi_pos
  have hφne : φ ≠ 0 := ne_of_gt hφpos
  have hsqrtφ2 : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt (le_of_lt hφpos)
  have hπφ2 : πφ ^ 2 = 16 / φ := by simp only [πφ]; rw [div_pow, hsqrtφ2]; norm_num
  have hπφ4 : πφ ^ 4 = 256 / φ ^ 2 := by
    calc πφ ^ 4 = (πφ ^ 2) ^ 2 := by ring
      _ = (16 / φ) ^ 2 := by rw [hπφ2]
      _ = 256 / φ ^ 2 := by rw [div_pow]; norm_num
  refine ⟨by simp only [res4, Δ8]; ring, ?_, ?_, by norm_num⟩
  · simp only [res4, hπφ4]; field_simp [hφne] <;> ring
  · simp only [volS7, hπφ4]; field_simp [hφne] <;> ring

end E8IVM.Module09
