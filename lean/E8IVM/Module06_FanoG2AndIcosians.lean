/-
Module 06: Octonionic G2 Calibration 3-Form (Universal 21-Variable Identity over Any CommRing),
Fano Plane PG(2,2) Spectral & 4+3 Selection Theorems (|Aut| = 168, |det M_F| = 24),
and Exact Binary Icosian Group I_120 subset H(Q(sqrt 5)) & Isometric Isomorphism I ~= E_8.

Corresponds to src/fano_g2_and_icosian.py and Preprint Theorems 10, 12.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Certificates.CertIcosianHamming

open scoped Matrix

set_option maxRecDepth 8192

namespace E8IVM.Module06

/-! ## 1. Preprint Theorem 10 — Universal 21-Variable `G_2` Octonion Calibration & Fano Split -/

section UniversalG2

variable {R : Type*} [CommRing R]

/-- `3 × 3` Gram determinant `‖x ∧ y ∧ z‖² = det(⟨v_i, v_j⟩)` of three octonions. -/
def wedge3NormSq (x y z : Octonion R) : R :=
  let xx := Octonion.inner x x
  let yy := Octonion.inner y y
  let zz := Octonion.inner z z
  let xy := Octonion.inner x y
  let xz := Octonion.inner x z
  let yz := Octonion.inner y z
  xx * (yy * zz - yz * yz) - xy * (xy * zz - yz * xz) + xz * (xy * yz - yy * xz)

/-- The `G_2`-invariant associative calibration 3-form `φ(x, y, z) = ⟨x, y · z⟩` on `Im(𝕆)`. -/
def g2Phi3 (x y z : Octonion R) : R :=
  Octonion.inner x (Octonion.mul y z)

/-- Total skew-symmetry and pure-imaginary image of the octonionic associator `[x, y, z]`
    on `Im(𝕆)³`, proved universally over ANY commutative ring `R`. -/
theorem octonion_associator_alternating (x1 x2 x3 x4 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 z1 z2 z3 z4 z5 z6 z7 : R) :
    let x := Octonion.imVec x1 x2 x3 x4 x5 x6 x7
    let y := Octonion.imVec y1 y2 y3 y4 y5 y6 y7
    let z := Octonion.imVec z1 z2 z3 z4 z5 z6 z7
    (Octonion.assoc x y z).c0 = 0 ∧
    Octonion.assoc y x z = Octonion.neg (Octonion.assoc x y z) ∧
    Octonion.assoc x z y = Octonion.neg (Octonion.assoc x y z) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Octonion.assoc, Octonion.sub, Octonion.mul, Octonion.imVec]; ring
  · ext <;> simp only [Octonion.assoc, Octonion.sub, Octonion.mul, Octonion.neg, Octonion.imVec] <;> ring
  · ext <;> simp only [Octonion.assoc, Octonion.sub, Octonion.mul, Octonion.neg, Octonion.imVec] <;> ring

set_option maxHeartbeats 1500000 in
/-- Exact universal 21-variable `G_2` calibration norm identity over ANY commutative ring `R`:
        `‖[x, y, z]‖² = 4 (‖x ∧ y ∧ z‖² - φ(x, y, z)²)`. -/
theorem g2_calibration_21var_identity (x1 x2 x3 x4 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 z1 z2 z3 z4 z5 z6 z7 : R) :
    let x := Octonion.imVec x1 x2 x3 x4 x5 x6 x7
    let y := Octonion.imVec y1 y2 y3 y4 y5 y6 y7
    let z := Octonion.imVec z1 z2 z3 z4 z5 z6 z7
    Octonion.normSq (Octonion.assoc x y z) =
      4 * (wedge3NormSq x y z - (g2Phi3 x y z) ^ 2) := by
  simp only [Octonion.normSq, Octonion.assoc, Octonion.sub, Octonion.mul, Octonion.inner,
    Octonion.imVec, wedge3NormSq, g2Phi3]
  ring

end UniversalG2

/-- Basis imaginary octonion `e_k` (`k ∈ {1..7}`) over `ℤ`. -/
def eBasis (k : Nat) : Octonion Int :=
  ⟨if k == 0 then 1 else 0, if k == 1 then 1 else 0, if k == 2 then 1 else 0,
   if k == 3 then 1 else 0, if k == 4 then 1 else 0, if k == 5 then 1 else 0,
   if k == 6 then 1 else 0, if k == 7 then 1 else 0⟩

/-- Exact `4+3` gravity-bridge products `e_1 e_4 = e_5`, `e_2 e_4 = e_6`, `e_3 e_4 = e_7`,
    and hidden-sector associator `[e_5, e_6, e_7] = +2 e_4`. -/
theorem fano_4plus3_gravity_bridge :
    Octonion.mul (eBasis 1) (eBasis 4) = eBasis 5 ∧
    Octonion.mul (eBasis 2) (eBasis 4) = eBasis 6 ∧
    Octonion.mul (eBasis 3) (eBasis 4) = eBasis 7 ∧
    Octonion.assoc (eBasis 5) (eBasis 6) (eBasis 7) = Octonion.add (eBasis 4) (eBasis 4) := by
  decide

/-- Enumeration of all `C(7,3) = 35` imaginary basis triads `(i < j < k)`:
    `7` associative Fano lines (`‖[e_i,e_j,e_k]‖² = 0`), `28` anti-lines (`= 4`), total sum `112`,
    and exact `4+3` sector counts `(3,0)→(1,3,12), (2,1)→(3,15,60), (1,2)→(3,9,36), (0,3)→(0,1,4)`. -/
def triads35 : List (Nat × Nat × Nat) :=
  [1,2,3,4,5,6,7].flatMap fun i =>
  [1,2,3,4,5,6,7].flatMap fun j =>
  [1,2,3,4,5,6,7].filterMap fun k =>
    if i < j && j < k then some (i, j, k) else none

def triadAssocNormSq (t : Nat × Nat × Nat) : Int :=
  Octonion.normSq (Octonion.assoc (eBasis t.1) (eBasis t.2.1) (eBasis t.2.2))

def countInM4 (t : Nat × Nat × Nat) : Nat :=
  (if t.1 ≤ 4 then 1 else 0) + (if t.2.1 ≤ 4 then 1 else 0) + (if t.2.2 ≤ 4 then 1 else 0)

theorem fano_35_triads_and_4plus3_sectors :
    triads35.length = 35 ∧
    (triads35.filter (fun t => triadAssocNormSq t == 0)).length = 7 ∧
    (triads35.filter (fun t => triadAssocNormSq t == 4)).length = 28 ∧
    triads35.foldl (fun acc t => acc + triadAssocNormSq t) 0 = 112 ∧
    (triads35.filter (fun t => countInM4 t == 3 && triadAssocNormSq t == 0)).length = 1 ∧
    (triads35.filter (fun t => countInM4 t == 3 && triadAssocNormSq t == 4)).length = 3 ∧
    (triads35.filter (fun t => countInM4 t == 2 && triadAssocNormSq t == 0)).length = 3 ∧
    (triads35.filter (fun t => countInM4 t == 2 && triadAssocNormSq t == 4)).length = 15 ∧
    (triads35.filter (fun t => countInM4 t == 1 && triadAssocNormSq t == 0)).length = 3 ∧
    (triads35.filter (fun t => countInM4 t == 1 && triadAssocNormSq t == 4)).length = 9 ∧
    (triads35.filter (fun t => countInM4 t == 0 && triadAssocNormSq t == 0)).length = 0 ∧
    (triads35.filter (fun t => countInM4 t == 0 && triadAssocNormSq t == 4)).length = 1 := by
  decide

/-! ### Fano Incidence Matrix `M_F` (`M_F M_Fᵀ = 2 I_7 + J_7`, `|det M_F| = 24`) & `|GL_3(𝔽_2)| = 168` -/

def M_Fano_arr : Array (Array Int) :=
  #[#[1, 1, 1, 0, 0, 0, 0],
    #[1, 0, 0, 1, 1, 0, 0],
    #[1, 0, 0, 0, 0, 1, 1],
    #[0, 1, 0, 1, 0, 1, 0],
    #[0, 1, 0, 0, 1, 0, 1],
    #[0, 0, 1, 1, 0, 0, 1],
    #[0, 0, 1, 0, 1, 1, 0]]

def M_Fano : Matrix (Fin 7) (Fin 7) ℤ := toMatrix 7 7 M_Fano_arr
def Gram_Fano : Matrix (Fin 7) (Fin 7) ℤ := fun i j => if i = j then 3 else 1

theorem fano_incidence_gram : M_Fano * M_Fanoᵀ = Gram_Fano := by
  have hchk : arrAll 7 (fun i => arrAll 7 (fun j =>
      arrDotTrans M_Fano_arr M_Fano_arr i j 7 == (if i == j then (3 : Int) else 1))) = true := by
    decide
  ext i j
  have hi := (arrAll_true_iff 7 _).mp hchk i
  have hj := (arrAll_true_iff 7 _).mp hi j
  simp only [beq_iff_eq] at hj
  simp only [Matrix.mul_apply, Matrix.transpose_apply, M_Fano, Gram_Fano, toMatrix]
  rw [← arrDotTrans_eq_sum M_Fano_arr M_Fano_arr i.1 j.1 7, hj]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp [hij, hne]

theorem fano_gram_trace_21 : Gram_Fano.trace = 21 := by
  simp only [Matrix.trace, Matrix.diag, Gram_Fano]; decide

/-- Exact determinant `|det(M_F)| = 24` via lower-triangular congruence on `M_F M_Fᵀ = 2 I_7 + J_7`
    proving `det(M_F)² = det(2 I_7 + J_7) = 9 · 2⁶ = 576 = 24²` (zero 7! expansion). -/
theorem fano_incidence_abs_det_24 : |M_Fano.det| = 24 := by
  -- Lower-triangular matrix W clearing 2 I_7 + J_7 to diagonal:
  -- Explicit exact integer congruence W * (2 I_7 + J_7) * Wᵀ = diag(c)
  let W_fano_arr : Array (Array Int) :=
    #[#[ 1,  0,  0,  0,  0,  0,  0],
      #[-1,  3,  0,  0,  0,  0,  0],
      #[-1, -1,  4,  0,  0,  0,  0],
      #[-1, -1, -1,  5,  0,  0,  0],
      #[-1, -1, -1, -1,  6,  0,  0],
      #[-1, -1, -1, -1, -1,  7,  0],
      #[-1, -1, -1, -1, -1, -1,  8]]
  let G_fano_arr : Array (Array Int) :=
    Array.ofFn (fun i : Fin 7 => Array.ofFn (fun j : Fin 7 => if i.1 == j.1 then (3 : Int) else 1))
  let c_fano_arr : Array Int := #[3, 24, 40, 60, 84, 112, 144]
  have hG_eq : toMatrix 7 7 G_fano_arr = Gram_Fano := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hcong : toMatrix 7 7 W_fano_arr * Gram_Fano * (toMatrix 7 7 W_fano_arr)ᵀ =
      Matrix.diagonal (fun i : Fin 7 => c_fano_arr.getD i.1 0) := by
    rw [← hG_eq]
    exact matCongDiag_of_check W_fano_arr G_fano_arr c_fano_arr
      (arrMulVal W_fano_arr G_fano_arr 7 7 7) (by decide) (by decide)
  have hlt := lowerTri_of_arrLowerTriPosEq (n := 7) W_fano_arr (by decide)
  have hdetG : Gram_Fano.det = 576 := by
    apply det_of_lowerTri_congruence Gram_Fano (toMatrix 7 7 W_fano_arr)
      (fun i => c_fano_arr.getD i.1 0) 576 hlt.2 hlt.1 hcong
    rw [← arrProdDiag_eq_prod W_fano_arr 7, ← arrProdVec_eq_prod c_fano_arr 7]
    decide
  have hsq : M_Fano.det ^ 2 = 24 ^ 2 := by
    calc M_Fano.det ^ 2 = M_Fano.det * M_Fanoᵀ.det := by rw [Matrix.det_transpose, sq]
      _ = (M_Fano * M_Fanoᵀ).det := (Matrix.det_mul M_Fano M_Fanoᵀ).symm
      _ = Gram_Fano.det := by rw [fano_incidence_gram]
      _ = 576 := hdetG
      _ = 24 ^ 2 := by norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h <;> rw [h] <;> norm_num

/-- Exact enumeration of `|GL_3(𝔽_2)| = |Aut(PG(2,2))| = 168` (`(8-1)(8-2)(8-4) = 7 × 6 × 4 = 168`). -/
def countGL3F2 : Nat :=
  let bits : List Nat := [0, 1]
  let rows : List (Nat × Nat × Nat) :=
    bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => (a, b, c)
  rows.foldl (fun acc r0 =>
    rows.foldl (fun a2 r1 =>
      rows.foldl (fun a3 r2 =>
        let det :=
          r0.1 * (r1.2.1 * r2.2.2 + r1.2.2 * r2.2.1) +
          r0.2.1 * (r1.1 * r2.2.2 + r1.2.2 * r2.1) +
          r0.2.2 * (r1.1 * r2.2.1 + r1.2.1 * r2.1)
        if det % 2 == 1 then a3 + 1 else a3) a2) acc) 0

theorem aut_pg22_order_168 : countGL3F2 = 168 := by decide

/-! ## 2. Preprint Theorem 12 — Exact Binary Icosian Group `I_120 ⊂ ℍ(ℚ(√5))` & `𝕀 ≅ E_8` -/

/-- Scaled exact element of `(1/4) ℤ[√5]` stored as `(a, b) : ℤ × ℤ` representing `(a + b√5)/4`.
    Every coordinate of all 120 binary icosians lies in `(1/4) ℤ[√5]`, enabling zero-GCD
    exact multiplication in Lean's kernel. -/
abbrev Z5Q4 := Int × Int

def z5Add (x y : Z5Q4) : Z5Q4 := (x.1 + y.1, x.2 + y.2)
def z5Sub (x y : Z5Q4) : Z5Q4 := (x.1 - y.1, x.2 - y.2)
def z5Neg (x : Z5Q4) : Z5Q4 := (-x.1, -x.2)
/-- Product of `(a1 + b1√5)/4` and `(a2 + b2√5)/4` scaled back by 4 (dividing exact numerator by 4). -/
def z5Mul4 (x y : Z5Q4) : Z5Q4 := ((x.1 * y.1 + 5 * x.2 * y.2) / 4, (x.1 * y.2 + x.2 * y.1) / 4)

def z5Mul4Exact (x y : Z5Q4) : Bool :=
  (x.1 * y.1 + 5 * x.2 * y.2) % 4 == 0 && (x.1 * y.2 + x.2 * y.1) % 4 == 0

/-- Scaled quaternion in `ℍ((1/4) ℤ[√5])`. -/
abbrev IcosQ := Z5Q4 × Z5Q4 × Z5Q4 × Z5Q4

def icosToQuat (q : IcosQ) : Quat QSqrt5 :=
  ⟨⟨q.1.1 / 4, q.1.2 / 4⟩, ⟨q.2.1.1 / 4, q.2.1.2 / 4⟩,
   ⟨q.2.2.1.1 / 4, q.2.2.1.2 / 4⟩, ⟨q.2.2.2.1 / 4, q.2.2.2.2 / 4⟩⟩

def icosMul (p q : IcosQ) : IcosQ :=
  let (a0, a1, a2, a3) := p
  let (b0, b1, b2, b3) := q
  let mulRaw (x y : Z5Q4) : Z5Q4 := (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  let c0 := z5Sub (z5Sub (z5Sub (mulRaw a0 b0) (mulRaw a1 b1)) (mulRaw a2 b2)) (mulRaw a3 b3)
  let c1 := z5Sub (z5Add (z5Add (mulRaw a0 b1) (mulRaw a1 b0)) (mulRaw a2 b3)) (mulRaw a3 b2)
  let c2 := z5Add (z5Add (z5Sub (mulRaw a0 b2) (mulRaw a1 b3)) (mulRaw a2 b0)) (mulRaw a3 b1)
  let c3 := z5Add (z5Sub (z5Add (mulRaw a0 b3) (mulRaw a1 b2)) (mulRaw a2 b1)) (mulRaw a3 b0)
  ((c0.1 / 4, c0.2 / 4), (c1.1 / 4, c1.2 / 4), (c2.1 / 4, c2.2 / 4), (c3.1 / 4, c3.2 / 4))

def icosMulNoRem (p q : IcosQ) : Bool :=
  let (a0, a1, a2, a3) := p
  let (b0, b1, b2, b3) := q
  let mulRaw (x y : Z5Q4) : Z5Q4 := (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
  let c0 := z5Sub (z5Sub (z5Sub (mulRaw a0 b0) (mulRaw a1 b1)) (mulRaw a2 b2)) (mulRaw a3 b3)
  let c1 := z5Sub (z5Add (z5Add (mulRaw a0 b1) (mulRaw a1 b0)) (mulRaw a2 b3)) (mulRaw a3 b2)
  let c2 := z5Add (z5Add (z5Sub (mulRaw a0 b2) (mulRaw a1 b3)) (mulRaw a2 b0)) (mulRaw a3 b1)
  let c3 := z5Add (z5Sub (z5Add (mulRaw a0 b3) (mulRaw a1 b2)) (mulRaw a2 b1)) (mulRaw a3 b0)
  c0.1 % 4 == 0 && c0.2 % 4 == 0 && c1.1 % 4 == 0 && c1.2 % 4 == 0 &&
  c2.1 % 4 == 0 && c2.2 % 4 == 0 && c3.1 % 4 == 0 && c3.2 % 4 == 0

def icosConj (q : IcosQ) : IcosQ := (q.1, z5Neg q.2.1, z5Neg q.2.2.1, z5Neg q.2.2.2)

def icosOne : IcosQ := ((4, 0), (0, 0), (0, 0), (0, 0))

/-- Soundness lemma: whenever `icosMulNoRem p q = true`, `icosMul p q` computes the EXACT
    quaternion product in `Quat QSqrt5` with zero remainder or approximation. -/
theorem icosToQuat_mul (p q : IcosQ) (h : icosMulNoRem p q = true) :
    icosToQuat (icosMul p q) = icosToQuat p * icosToQuat q := by
  rcases p with ⟨⟨a0r, a0i⟩, ⟨a1r, a1i⟩, ⟨a2r, a2i⟩, ⟨a3r, a3i⟩⟩
  rcases q with ⟨⟨b0r, b0i⟩, ⟨b1r, b1i⟩, ⟨b2r, b2i⟩, ⟨b3r, b3i⟩⟩
  simp only [icosMulNoRem, z5Add, z5Sub, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h0r, h0i⟩, h1r⟩, h1i⟩, h2r⟩, h2i⟩, h3r⟩, h3i⟩
  have hdiv : ∀ (n : ℤ), n % 4 = 0 → ((n / 4 : ℤ) : ℚ) / 4 = (n : ℚ) / 16 := by
    intro n hn
    have h4 : (4 : ℤ) * (n / 4) = n := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hn)
    have hq : (4 : ℚ) * ((n / 4 : ℤ) : ℚ) = (n : ℚ) := by exact_mod_cast h4
    linarith
  ext <;> simp only [icosToQuat, icosMul, z5Add, z5Sub, Quat.mul_w, Quat.mul_x, Quat.mul_y, Quat.mul_z,
    QSqrt5.add_re, QSqrt5.add_im, QSqrt5.sub_re, QSqrt5.sub_im, QSqrt5.mul_re, QSqrt5.mul_im]
  · rw [hdiv _ h0r]; push_cast; ring
  · rw [hdiv _ h0i]; push_cast; ring
  · rw [hdiv _ h1r]; push_cast; ring
  · rw [hdiv _ h1i]; push_cast; ring
  · rw [hdiv _ h2r]; push_cast; ring
  · rw [hdiv _ h2i]; push_cast; ring
  · rw [hdiv _ h3r]; push_cast; ring
  · rw [hdiv _ h3i]; push_cast; ring

/-- Complete enumeration of all 120 binary icosians `I_120 ≅ 2I ⊂ ℍ(ℚ(√5))`:
    `8` unit axes `(±1,0,0,0)` + `16` Hurwitz vertices `(±1/2)⁴` + `96` even permutations of
    `(0, ±1/2, ±φ⁻¹/2, ±φ/2)`. -/
def evenPerms4 : List (Nat × Nat × Nat × Nat) :=
  [(0,1,2,3), (0,2,3,1), (0,3,1,2),
   (1,0,3,2), (1,2,0,3), (1,3,2,0),
   (2,0,1,3), (2,1,3,0), (2,3,0,1),
   (3,0,2,1), (3,1,0,2), (3,2,1,0)]

def icosPermute (p : Nat × Nat × Nat × Nat) (v0 v1 v2 v3 : Z5Q4) : IcosQ :=
  let get (k : Nat) : Z5Q4 :=
    if k == 0 then v0 else if k == 1 then v1 else if k == 2 then v2 else v3
  (get p.1, get p.2.1, get p.2.2.1, get p.2.2.2)

def icosians120 : List IcosQ :=
  let axes : List IcosQ :=
    [((4,0),(0,0),(0,0),(0,0)), ((-4,0),(0,0),(0,0),(0,0)),
     ((0,0),(4,0),(0,0),(0,0)), ((0,0),(-4,0),(0,0),(0,0)),
     ((0,0),(0,0),(4,0),(0,0)), ((0,0),(0,0),(-4,0),(0,0)),
     ((0,0),(0,0),(0,0),(4,0)), ((0,0),(0,0),(0,0),(-4,0))]
  let sgn : List Int := [-1, 1]
  let halfs : List IcosQ :=
    sgn.flatMap fun s0 => sgn.flatMap fun s1 => sgn.flatMap fun s2 => sgn.map fun s3 =>
      ((2*s0, 0), (2*s1, 0), (2*s2, 0), (2*s3, 0))
  let golden96 : List IcosQ :=
    evenPerms4.flatMap fun perm =>
    sgn.flatMap fun s1 => sgn.flatMap fun s2 => sgn.map fun s3 =>
      icosPermute perm (0, 0) (2*s1, 0) (-s2, s2) (s3, s3)
  axes ++ halfs ++ golden96

def listNoDupIcos : List IcosQ → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && listNoDupIcos xs

theorem icosians120_card_and_distinct :
    icosians120.length = 120 ∧ listNoDupIcos icosians120 = true := by decide

/-- Exact unit quaternionic norm `N_ℍ(q) = q · q̄ = 1` for all 120 elements of `I_120`. -/
theorem icosians120_unit_norm :
    icosians120.all (fun q => icosMulNoRem q (icosConj q) && (icosMul q (icosConj q) == icosOne)) = true := by
  decide

/-- Bucketed `O(1)`-overhead membership check for `I_120` indexed by `q.1.1 ∈ {-4..4}`
    (9 buckets of ≤ 24 elements instead of a 120-element linear scan). -/
def icosBucket (k : Int) : List IcosQ :=
  icosians120.filter (fun q => q.1.1 == k)

def icosBucketM4 : List IcosQ := icosBucket (-4)
def icosBucketM2 : List IcosQ := icosBucket (-2)
def icosBucketM1 : List IcosQ := icosBucket (-1)
def icosBucket0  : List IcosQ := icosBucket 0
def icosBucketP1 : List IcosQ := icosBucket 1
def icosBucketP2 : List IcosQ := icosBucket 2
def icosBucketP4 : List IcosQ := icosBucket 4

def inIcosiansFast (q : IcosQ) : Bool :=
  match q.1.1 with
  | -4 => icosBucketM4.contains q
  | -2 => icosBucketM2.contains q
  | -1 => icosBucketM1.contains q
  |  0 => icosBucket0.contains q
  |  1 => icosBucketP1.contains q
  |  2 => icosBucketP2.contains q
  |  4 => icosBucketP4.contains q
  |  _ => false

theorem inIcosiansFast_imp_contains (q : IcosQ) (h : inIcosiansFast q = true) :
    icosians120.contains q = true := by
  have hsub : ∀ k : Int, (icosBucket k).contains q = true → icosians120.contains q = true := by
    intro k hk
    rw [List.contains_iff_exists_mem_beq] at hk ⊢
    obtain ⟨y, hy, hyeq⟩ := hk
    exact ⟨y, (List.mem_filter.mp hy).1, hyeq⟩
  unfold inIcosiansFast at h
  split at h
  · exact hsub (-4) h
  · exact hsub (-2) h
  · exact hsub (-1) h
  · exact hsub 0 h
  · exact hsub 1 h
  · exact hsub 2 h
  · exact hsub 4 h
  · simp at h

set_option maxHeartbeats 4000000 in
/-- Exact multiplicative closure of `I_120` across all `120 × 120 = 14,400` products in `ℍ(ℚ(√5))`. -/
theorem icosians120_group_closed :
    icosians120.all (fun a => icosians120.all (fun b =>
      icosMulNoRem a b && icosians120.contains (icosMul a b))) = true := by
  have hfast : icosians120.all (fun a => icosians120.all (fun b =>
      icosMulNoRem a b && inIcosiansFast (icosMul a b))) = true := by decide
  rw [List.all_eq_true] at hfast ⊢
  intro a ha
  have ha' := hfast a ha
  rw [List.all_eq_true] at ha' ⊢
  intro b hb
  have hb' := ha' b hb
  simp only [Bool.and_eq_true] at hb' ⊢
  exact ⟨hb'.1, inIcosiansFast_imp_contains _ hb'.2⟩

/-- Exact center `{±1}` (`|Z(I_120)| = 2`) and element-order histogram `{1:1, 2:1, 3:20, 4:30, 5:24, 6:20, 10:24}`. -/
def icosOrderAux (a cur : IcosQ) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if cur == icosOne then 11 - fuel
    else icosOrderAux a (icosMul cur a) fuel

def icosOrder (a : IcosQ) : Nat := icosOrderAux a a 11

set_option maxHeartbeats 2500000 in
theorem icosians120_center_and_orders :
    (icosians120.filter (fun a => icosians120.all (fun b => icosMul a b == icosMul b a))).length = 2 ∧
    (icosians120.filter (fun a => icosOrder a == 1)).length = 1 ∧
    (icosians120.filter (fun a => icosOrder a == 2)).length = 1 ∧
    (icosians120.filter (fun a => icosOrder a == 3)).length = 20 ∧
    (icosians120.filter (fun a => icosOrder a == 4)).length = 30 ∧
    (icosians120.filter (fun a => icosOrder a == 5)).length = 24 ∧
    (icosians120.filter (fun a => icosOrder a == 6)).length = 20 ∧
    (icosians120.filter (fun a => icosOrder a == 10)).length = 24 := by
  decide

/-! ### Exact Conway–Sloane / Moody–Patera Weighted-Trace Icosian Lattice `𝕀 ≅ E_8` (`det = 1`) -/

def G_icosian : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.G_icosian_arr
def W_icosian : Matrix (Fin 8) (Fin 8) ℤ := toMatrix 8 8 Certs.W_icosian_arr

/-- Verify that the HNF `ℤ`-basis Gram matrix `G_icosian` equals the exact weighted-trace inner
    product `tr_{ℚ(√5)/ℚ}((1 + 1/√5) Re(x ȳ))` of the 8 HNF basis quaternions in `CertIcosianHamming`. -/
def weightedTraceIP_2x (r1 r2 : Array Int) : Int :=
  -- Each coord k ∈ {0..3} is (u_k + v_k φ)/2 with u_k = r[2k], v_k = r[2k+1]
  -- Re(x ȳ) = (1/4) ∑_k (u1 u2 + v1 v2 + (u1 v2 + v1 u2 + v1 v2) φ)
  -- For A + B φ = (A + B/2) + (B/2)√5, tr((1 + 1/√5)(A + B φ)) = 2(A + B/2) + 2(B/2) = 2A + 2B?
  -- Check: (1 + 1/√5)( (A + B/2) + (B/2)√5 ) has rational part (A + B/2) + (B/2) = A + B!
  -- So tr = 2(A + B)! Dividing by 4 gives (A + B) / 2!
  let abSum := (List.range 4).foldl (fun acc k =>
    let u1 := r1.getD (2*k) 0; let v1 := r1.getD (2*k+1) 0
    let u2 := r2.getD (2*k) 0; let v2 := r2.getD (2*k+1) 0
    let A := u1 * u2 + v1 * v2
    let B := u1 * v2 + v1 * u2 + v1 * v2
    acc + A + B) 0
  abSum / 2

theorem G_icosian_matches_weighted_trace :
    arrAll 8 (fun i => arrAll 8 (fun j =>
      weightedTraceIP_2x (Certs.icosian_zbasis_2x_arr.getD i #[])
                         (Certs.icosian_zbasis_2x_arr.getD j #[]) ==
        arrGet Certs.G_icosian_arr i j)) = true := by decide

theorem G_icosian_symm : G_icosian.IsSymm :=
  matSymm_of_arrSymmEq (n := 8) Certs.G_icosian_arr (by decide)

theorem G_icosian_even_quadForm (x : Fin 8 → ℤ) : (2 : ℤ) ∣ x ⬝ᵥ G_icosian.mulVec x :=
  even_quadForm_of_symm_evenDiag G_icosian G_icosian_symm
    (evenDiag_of_arrEvenDiagEq (n := 8) Certs.G_icosian_arr (by decide)) x

theorem G_icosian_congruence :
    W_icosian * G_icosian * W_icosianᵀ =
      Matrix.diagonal (fun i : Fin 8 => Certs.diag_icosian_arr.getD i.1 0) :=
  matCongDiag_of_check Certs.W_icosian_arr Certs.G_icosian_arr Certs.diag_icosian_arr
    (arrMulVal Certs.W_icosian_arr Certs.G_icosian_arr 8 8 8) (by decide) (by decide)

theorem G_icosian_det_one : G_icosian.det = 1 := by
  have hlt := lowerTri_of_arrLowerTriPosEq (n := 8) Certs.W_icosian_arr (by decide)
  apply det_of_lowerTri_congruence G_icosian W_icosian (fun i => Certs.diag_icosian_arr.getD i.1 0) 1
    hlt.2 hlt.1 G_icosian_congruence
  dsimp only [W_icosian]
  rw [← arrProdDiag_eq_prod Certs.W_icosian_arr 8, ← arrProdVec_eq_prod Certs.diag_icosian_arr 8]
  decide

theorem G_icosian_posDef : (G_icosian.map (Int.cast : ℤ → ℝ)).PosDef := by
  have hlt := lowerTri_of_arrLowerTriPosEq (n := 8) Certs.W_icosian_arr (by decide)
  have hc := diagPos_of_arrDiagPosEq (n := 8) Certs.diag_icosian_arr (by decide)
  exact posDef_of_lowerTri_congruence G_icosian W_icosian (fun i => Certs.diag_icosian_arr.getD i.1 0)
    G_icosian_symm hlt.2 hlt.1 hc G_icosian_congruence

/-- Unweighted vs. weighted trace audit: on `φ⁻¹ · 1 ∈ φ⁻¹ I_120`, the unweighted trace gives odd
    squared norm `3` (failing to be an even lattice), while the Conway–Sloane weighted trace restores `2`. -/
theorem icosian_unweighted_vs_weighted_trace :
    let qSq : QSqrt5 := QSqrt5.phiInv * QSqrt5.phiInv
    let wFactor : QSqrt5 := ⟨1, 1/5⟩ -- 1 + 1/√5 = 1 + (1/5)√5
    QSqrt5.tr qSq = 3 ∧ QSqrt5.tr (wFactor * qSq) = 2 := by
  norm_num [QSqrt5.tr, QSqrt5.phiInv]

end E8IVM.Module06
