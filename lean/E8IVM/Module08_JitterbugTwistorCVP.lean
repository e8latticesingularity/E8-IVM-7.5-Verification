/-
Module 08: Exact 3D Jitterbug Kinematics & Golden-Pi Icosahedral Phase-Lock,
[1,1,1] Hexagonal A_2 Projection of IVM_64, Hexeract Q_6 Projection & Maxwell Rigidity,
4th-Order 48-Denominator IVM Dispersion & Brillouin Ceiling, Closed-Form so(3) Rodrigues
Inversion & Golden-Pi Closure Identities, Penrose Twistor Klein Quadric, and Universal
Conway-Sloane E_8 Covering Radius Proof (rho(E_8) = 1 over all R^8).

Corresponds to src/jitterbug_ivm_and_geometry.py and Preprint Theorems 16, 17, 22, 23.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Module02_H4CutAndProject
import E8IVM.Module04_IVMLaplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.IntermediateValue

open scoped Matrix

set_option maxRecDepth 8192

namespace E8IVM.Module08

/-! ## 1. Theorem 16: Exact 3D Rigid-Triangle Jitterbug Kinematics & Golden-Pi Icosahedral Lock -/

/-- Exact 3D moving vertices `A(θ), B(θ), C(θ)` of the `(+++)` Jitterbug triangle with unit
    FCC/IVM edge `s = √2` (`s² = 2`), rotating around `n = (1,1,1)/√3` while sliding radially
    with `h(θ) = (2/√3) cos θ`. -/
noncomputable def jbA (θ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ - Real.sin θ / Real.sqrt 3, Real.cos θ + Real.sin θ / Real.sqrt 3, 0]

noncomputable def jbB (θ : ℝ) : Fin 3 → ℝ :=
  ![0, Real.cos θ - Real.sin θ / Real.sqrt 3, Real.cos θ + Real.sin θ / Real.sqrt 3]

noncomputable def jbC (θ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ + Real.sin θ / Real.sqrt 3, 0, Real.cos θ - Real.sin θ / Real.sqrt 3]

noncomputable def distSqR3 (u v : Fin 3 → ℝ) : ℝ :=
  (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 + (u 2 - v 2) ^ 2

/-- Exact rigid-edge conservation: `‖A(θ)-B(θ)‖² = ‖B(θ)-C(θ)‖² = ‖C(θ)-A(θ)‖² = 2` for ALL `θ ∈ ℝ`. -/
theorem jitterbug_rigid_edges (θ : ℝ) :
    distSqR3 (jbA θ) (jbB θ) = 2 ∧
    distSqR3 (jbB θ) (jbC θ) = 2 ∧
    distSqR3 (jbC θ) (jbA θ) = 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [distSqR3, jbA, jbB, jbC, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hne]
    nlinarith [h3, hsc]

/-- Exact hinge continuity between the `(+++)` face rotated by `+θ` and the `(++-)` face rotated
    by `-θ` around `(1, 1, -1)/√3`: their shared vertex coincides identically for all `θ ∈ ℝ`. -/
theorem jitterbug_hinge_continuity (θ : ℝ) :
    let uA0_ppm : Fin 3 → ℝ := ![1/3, 1/3, 2/3]
    let cross_ppm : Fin 3 → ℝ := ![1 / Real.sqrt 3, -1 / Real.sqrt 3, 0]
    let h_ppm : Fin 3 → ℝ := ![(2/3) * Real.cos θ, (2/3) * Real.cos θ, -(2/3) * Real.cos θ]
    (fun i => h_ppm i + uA0_ppm i * Real.cos (-θ) + cross_ppm i * Real.sin (-θ)) = jbA θ := by
  intro uA0_ppm cross_ppm h_ppm
  ext i
  fin_cases i <;>
    simp [uA0_ppm, cross_ppm, h_ppm, jbA, Real.cos_neg, Real.sin_neg] <;> ring

/-- Exact circumradius law: `R(θ)² = ‖A(θ)‖² = (2/3)(1 + 2 cos² θ)` for all `θ ∈ ℝ`. -/
theorem jitterbug_circumradius_exact (θ : ℝ) :
    (jbA θ 0) ^ 2 + (jbA θ 1) ^ 2 + (jbA θ 2) ^ 2 = 2 * (1 + 2 * Real.cos θ ^ 2) / 3 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  simp only [jbA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hne]
  nlinarith [h3, hsc]

/-- Exact Synergetic volume `V_syn(θ) = 16 cos θ + 4 cos(3θ) + (4/√3) sin(3θ)`. -/
noncomputable def V_syn (θ : ℝ) : ℝ :=
  16 * Real.cos θ + 4 * Real.cos (3 * θ) + (4 / Real.sqrt 3) * Real.sin (3 * θ)

/-- Exact symbolic triangulation proof: `4 det(A, B, C) + 6 det(B, B_{--+}, C) = V_syn(θ)`
    identically for ALL `θ ∈ ℝ` (8 rigid triangles + 12 convex folding-square triangles). -/
theorem jitterbug_V_syn_triangulation (θ : ℝ) :
    let a := Real.cos θ - Real.sin θ / Real.sqrt 3
    let b := Real.cos θ + Real.sin θ / Real.sqrt 3
    let det_rigid := a ^ 3 + b ^ 3
    let det_fold := 2 * a * b ^ 2
    4 * det_rigid + 6 * det_fold = V_syn θ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hc3 : Real.cos (3 * θ) = 4 * Real.cos θ ^ 3 - 3 * Real.cos θ := Real.cos_three_mul θ
  have hs3 : Real.sin (3 * θ) = 3 * Real.sin θ - 4 * Real.sin θ ^ 3 := Real.sin_three_mul θ
  simp only [V_syn, hc3, hs3]
  field_simp [hne]
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
  have hs3' : Real.sin θ ^ 3 = Real.sin θ * (1 - Real.cos θ ^ 2) := by
    calc Real.sin θ ^ 3 = Real.sin θ * Real.sin θ ^ 2 := by ring
      _ = Real.sin θ * (1 - Real.cos θ ^ 2) := by rw [hs2]
  have h3cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [h3]
  ring_nf
  rw [h3cube, h3, hs3', hs2]
  ring

/-- Exact endpoint Synergetic volumes: VE `V_syn(0) = 20`, Octahedron `V_syn(π/3) = 4`. -/
theorem jitterbug_V_syn_endpoints :
    V_syn 0 = 20 ∧ V_syn (Real.pi / 3) = 4 := by
  constructor
  · simp [V_syn]; norm_num
  · simp only [V_syn]
    have h3 : 3 * (Real.pi / 3) = Real.pi := by ring
    rw [h3, Real.cos_pi_div_three, Real.cos_pi, Real.sin_pi]
    norm_num

/-- Exact derivative `V_syn'(θ) = -16 sin θ - 12 sin(3θ) + 4√3 cos(3θ)` and proof of a strict
    pre-contraction volumetric maximum `θ_peak ∈ (0, π/12)` (`0° < θ_peak < 15°`) via IVT. -/
noncomputable def dV_syn (θ : ℝ) : ℝ :=
  -16 * Real.sin θ - 12 * Real.sin (3 * θ) + 4 * Real.sqrt 3 * Real.cos (3 * θ)

theorem jitterbug_hasDerivAt_V_syn (θ : ℝ) : HasDerivAt V_syn (dV_syn θ) θ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h1 : HasDerivAt (fun x => 16 * Real.cos x) (16 * (-Real.sin θ)) θ :=
    (Real.hasDerivAt_cos θ).const_mul 16
  have h3x : HasDerivAt (fun x => 3 * x) 3 θ := by
    simpa using (hasDerivAt_id θ).const_mul (3 : ℝ)
  have h2 : HasDerivAt (fun x => 4 * Real.cos (3 * x)) (4 * (-Real.sin (3 * θ) * 3)) θ :=
    ((Real.hasDerivAt_cos (3 * θ)).comp θ h3x).const_mul 4
  have h3' : HasDerivAt (fun x => (4 / Real.sqrt 3) * Real.sin (3 * x))
      ((4 / Real.sqrt 3) * (Real.cos (3 * θ) * 3)) θ :=
    ((Real.hasDerivAt_sin (3 * θ)).comp θ h3x).const_mul (4 / Real.sqrt 3)
  have hsum := (h1.add h2).add h3'
  convert hsum using 1
  · ext x; simp [V_syn]
  · unfold dV_syn
    field_simp [hne]
    ring_nf; rw [h3]; ring

theorem jitterbug_pre_contraction_peak_exists :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 12), dV_syn θ = 0 := by
  have hcont : ContinuousOn dV_syn (Set.Icc 0 (Real.pi / 12)) := by
    unfold dV_syn; fun_prop
  have h0 : 0 < dV_syn 0 := by
    simp only [dV_syn, mul_zero, Real.sin_zero, Real.cos_zero]; positivity
  have h12 : dV_syn (Real.pi / 12) < 0 := by
    simp only [dV_syn]
    have hmul : 3 * (Real.pi / 12) = Real.pi / 4 := by ring
    rw [hmul, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsin_pos : 0 < Real.sin (Real.pi / 12) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt3_lt : Real.sqrt 3 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    nlinarith [hsin_pos, hsqrt2, hsqrt3_lt]
  have hle : (0 : ℝ) ≤ Real.pi / 12 := by positivity
  have hmem : (0 : ℝ) ∈ Set.Icc (dV_syn (Real.pi / 12)) (dV_syn 0) :=
    ⟨le_of_lt h12, le_of_lt h0⟩
  obtain ⟨θ, hθIcc, hθ0⟩ := intermediate_value_Icc' hle hcont hmem
  refine ⟨θ, ⟨?_, ?_⟩, hθ0⟩
  · rcases eq_or_lt_of_le hθIcc.1 with rfl | hlt
    · linarith
    · exact hlt
  · rcases eq_or_lt_of_le hθIcc.2 with rfl | hlt
    · linarith
    · exact hlt

/-- Exact Golden-Pi Icosahedral Phase-Lock identities (`φ = (1+√5)/2`, `π_φ = 4/√φ`):
    all 9 algebraic identities verified with zero approximation. -/
theorem jitterbug_golden_pi_icosahedral_lock :
    let φ := Module02.phi
    let πφ := 4 / Real.sqrt φ
    let c := φ ^ 2 / (2 * Real.sqrt 2)
    let s := Real.sqrt 6 / (4 * φ)
    let c3 := 4 * c ^ 3 - 3 * c
    let s3 := 3 * s - 4 * s ^ 3
    c ^ 2 + s ^ 2 = 1 ∧
    s / c = Real.sqrt 3 / φ ^ 3 ∧
    (16 / 3 : ℝ) * (Real.sqrt 3 / 2 * c - (1 / 2) * s) ^ 2 = 2 ∧
    c = 64 * Real.sqrt 2 / πφ ^ 4 ∧
    s = Real.sqrt 6 * πφ ^ 2 / 64 ∧
    2 * (1 + 2 * c ^ 2) / 3 = (φ + 2) / 2 ∧
    c3 + s3 / Real.sqrt 3 = c ∧
    16 * c + 4 * c3 + (4 / Real.sqrt 3) * s3 = 5 * Real.sqrt 2 * φ ^ 2 ∧
    5 * Real.sqrt 2 * φ ^ 2 = 1280 * Real.sqrt 2 / πφ ^ 4 := by
  intro φ πφ c s c3 s3
  have hφpos : 0 < φ := Module02.phi_pos
  have hφne : φ ≠ 0 := ne_of_gt hφpos
  have hφ2 : φ ^ 2 = φ + 1 := Module02.phi_sq_eq
  have hφ3 : φ ^ 3 = 2 * φ + 1 := by nlinarith [hφ2]
  have hφ4 : φ ^ 4 = 3 * φ + 2 := by nlinarith [hφ2]
  have hφ6 : φ ^ 6 = 8 * φ + 5 := by nlinarith [hφ2, hφ4]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hne3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h26 : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have : (2 * 6 : ℝ) = 2 ^ 2 * 3 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h36 : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have : (3 * 6 : ℝ) = 3 ^ 2 * 2 := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrtφ2 : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt (le_of_lt hφpos)
  have hπφ2 : πφ ^ 2 = 16 / φ := by
    simp only [πφ]; rw [div_pow, hsqrtφ2]; norm_num
  have hπφ4 : πφ ^ 4 = 256 / φ ^ 2 := by
    calc πφ ^ 4 = (πφ ^ 2) ^ 2 := by ring
      _ = (16 / φ) ^ 2 := by rw [hπφ2]
      _ = 256 / φ ^ 2 := by rw [div_pow]; norm_num
  have hc2 : c ^ 2 = φ ^ 4 / 8 := by
    simp only [c]; rw [div_pow, mul_pow, h2]; ring
  have hs2 : s ^ 2 = 3 / (8 * φ ^ 2) := by
    simp only [s]; rw [div_pow, mul_pow, h6]; ring
  have hpyth : c ^ 2 + s ^ 2 = 1 := by
    rw [hc2, hs2]
    field_simp [hφne]
    nlinarith [hφ6, hφ2]
  have hharm : c3 + s3 / Real.sqrt 3 = c := by
    have hc_diff : c3 - c = -4 * c * s ^ 2 := by
      simp only [c3]
      calc 4 * c ^ 3 - 3 * c - c = 4 * c * (c ^ 2 - 1) := by ring
        _ = 4 * c * (-s ^ 2) := by rw [show c ^ 2 - 1 = -s ^ 2 by linarith [hpyth]]
        _ = -4 * c * s ^ 2 := by ring
    have hcs2 : -4 * c * s ^ 2 = -3 / (4 * Real.sqrt 2) := by
      rw [hs2]; simp only [c]; field_simp [hφne, hne2]; ring
    have hs_div : s / Real.sqrt 3 = Real.sqrt 2 / (4 * φ) := by
      simp only [s]; field_simp [hφne, hne3]; rw [← h23]; ring
    have hs3_fac : s3 / Real.sqrt 3 = (s / Real.sqrt 3) * (3 - 4 * s ^ 2) := by
      simp only [s3]; ring
    have h34s : 3 - 4 * s ^ 2 = 3 * φ / 2 := by
      rw [hs2]; field_simp [hφne]; nlinarith [hφ2, hφ3]
    have hs3_val : s3 / Real.sqrt 3 = 3 / (4 * Real.sqrt 2) := by
      rw [hs3_fac, hs_div, h34s]
      field_simp [hφne, hne2]
      nlinarith [h2]
    have hneg : -3 / (4 * Real.sqrt 2) = -(3 / (4 * Real.sqrt 2)) := by ring
    linarith [hc_diff, hcs2, hs3_val, hneg]
  have hc_pi : c = 64 * Real.sqrt 2 / πφ ^ 4 := by
    rw [hπφ4]; simp only [c]; field_simp [hφne, hne2]; nlinarith [h2]
  refine ⟨hpyth, ?_, ?_, hc_pi, ?_, ?_, hharm, ?_, ?_⟩
  · simp only [c, s]
    rw [div_div_div_eq]
    have hnum : Real.sqrt 6 * (2 * Real.sqrt 2) = 4 * Real.sqrt 3 := by
      calc Real.sqrt 6 * (2 * Real.sqrt 2) = 2 * (Real.sqrt 2 * Real.sqrt 6) := by ring
        _ = 2 * (2 * Real.sqrt 3) := by rw [h26]
        _ = 4 * Real.sqrt 3 := by ring
    rw [hnum]; field_simp [hφne] <;> ring
  · have hlin : Real.sqrt 3 / 2 * c - (1 / 2) * s = Real.sqrt 6 / 4 := by
      have hc_term : Real.sqrt 3 / 2 * c = Real.sqrt 6 * φ ^ 2 / 8 := by
        simp only [c]
        calc Real.sqrt 3 / 2 * (φ ^ 2 / (2 * Real.sqrt 2))
            = (Real.sqrt 2 * Real.sqrt 3) * φ ^ 2 / (4 * Real.sqrt 2 ^ 2) := by
              field_simp [hne2] <;> ring
          _ = Real.sqrt 6 * φ ^ 2 / 8 := by rw [h23, h2]; ring
      have hs_term : (1 / 2 : ℝ) * s = Real.sqrt 6 / (8 * φ) := by
        simp only [s]; ring
      have hphi_inv : φ ^ 2 - 1 / φ = 2 := by
        field_simp [hφne]; linarith [hφ3, hφ2]
      calc Real.sqrt 3 / 2 * c - (1 / 2) * s
          = Real.sqrt 6 * φ ^ 2 / 8 - Real.sqrt 6 / (8 * φ) := by rw [hc_term, hs_term]
        _ = (Real.sqrt 6 / 8) * (φ ^ 2 - 1 / φ) := by ring
        _ = (Real.sqrt 6 / 8) * 2 := by rw [hphi_inv]
        _ = Real.sqrt 6 / 4 := by ring
    rw [hlin, div_pow, h6]; norm_num
  · rw [hπφ2]; simp only [s]; field_simp [hφne] <;> ring
  · rw [hc2, hφ4]; ring
  · have h4s : 4 / Real.sqrt 3 * s3 = 4 * (s3 / Real.sqrt 3) := by ring
    have h20 : 16 * c + 4 * c3 + 4 / Real.sqrt 3 * s3 = 20 * c := by linarith [hharm, h4s]
    rw [h20]; simp only [c]; field_simp [hne2]; nlinarith [h2]
  · rw [hπφ4]; field_simp [hφne]; ring

/-! ## 2. Theorem 17: `[1,1,1]` `A_2` Projection, `Q_6` Multiplicity, Maxwell Rigidity & IVM Dispersion -/

def ivmProj2D (p : Int × Int × Int) : Int × Int := (p.1 - p.2.1, p.1 + p.2.1 - 2 * p.2.2)

def dedupPair : List (Int × Int) → List (Int × Int)
  | [] => []
  | x :: xs => let r := dedupPair xs; if r.contains x then r else x :: r

def dedupInt : List Int → List Int
  | [] => []
  | x :: xs => let r := dedupInt xs; if r.contains x then r else x :: r

def ivm64Proj2D : List (Int × Int) := dedupPair (Module04.pts63.map ivmProj2D)

def ivm64Depths : List Int :=
  dedupInt (Module04.pts63.map (fun p => p.1 + p.2.1 + p.2.2))

theorem ivm64_111_hexagonal_projection :
    ivm64Proj2D.length = 49 ∧
    ivm64Depths.length = 7 ∧
    ([-6, -4, -2, 0, 2, 4, 6] : List Int).all (fun d => ivm64Depths.contains d) = true := by
  decide

/-- Exact 6-hypercube `Q_6 = {-1, +1}^6 → {-1, 0, +1}^3` projection multiplicity histogram
    `{1: 8, 2: 12, 4: 6, 8: 1}` summing to `64`. -/
def q6ProjectedPts : List (Int × Int × Int) :=
  let s : List Int := [-1, 1]
  s.flatMap fun a => s.flatMap fun b => s.flatMap fun c =>
  s.flatMap fun d => s.flatMap fun e => s.map fun f =>
    ((a + b) / 2, (c + d) / 2, (e + f) / 2)

def grid27 : List (Int × Int × Int) :=
  let g : List Int := [-1, 0, 1]
  g.flatMap fun x => g.flatMap fun y => g.map fun z => (x, y, z)

def countMult (m : Nat) : Nat :=
  (grid27.filter (fun p => (q6ProjectedPts.filter (fun q => q == p)).length == m)).length

theorem hexeract_Q6_multiplicity_histogram :
    q6ProjectedPts.length = 64 ∧
    countMult 1 = 8 ∧ countMult 2 = 12 ∧ countMult 4 = 6 ∧ countMult 8 = 1 ∧
    1 * 8 + 2 * 12 + 4 * 6 + 8 * 1 = 64 := by
  decide

/-- Maxwell rigidity excess on `IVM_64` (`V = 63, E = 240`): `240 - (3·63 - 6) = 57` states of self-stress. -/
theorem maxwell_rigidity_ivm64 : 240 - (3 * 63 - 6) = 57 := by decide

/-- Exact 4th-order 48-denominator isotropic-vs-cubic Taylor expansion of the 12-neighbor FCC/IVM
    stencil over ANY commutative ring (with `1/√2` scaled out by `2`), plus Brillouin-zone ceiling `8`. -/
theorem ivm_fourth_order_48_denominator {R : Type*} [CommRing R] (dx dy dz : R) :
    let sum12_4 :=
      2 * ((dx + dy) ^ 4 + (dx - dy) ^ 4 + (dy + dz) ^ 4 + (dy - dz) ^ 4 + (dz + dx) ^ 4 + (dz - dx) ^ 4)
    sum12_4 = 4 * (3 * (dx ^ 2 + dy ^ 2 + dz ^ 2) ^ 2 - (dx ^ 4 + dy ^ 4 + dz ^ 4)) := by
  ring

theorem ivm_brillouin_ceiling_8 (cx cy cz : ℝ)
    (hx : -1 ≤ cx ∧ cx ≤ 1) (hy : -1 ≤ cy ∧ cy ≤ 1) (hz : -1 ≤ cz ∧ cz ≤ 1) :
    0 ≤ 2 * (3 - (cx * cy + cy * cz + cz * cx)) ∧
    2 * (3 - (cx * cy + cy * cz + cz * cx)) ≤ 8 := by
  constructor
  · have h1 : cx * cy ≤ 1 := by nlinarith
    have h2 : cy * cz ≤ 1 := by nlinarith
    have h3 : cz * cx ≤ 1 := by nlinarith
    linarith
  · -- Since `(cx + cy + cz)^2 ≥ 0` and `cx^2, cy^2, cz^2 ≤ 1`,
    -- `2 (cx*cy + cy*cz + cz*cx) = (cx+cy+cz)^2 - (cx^2+cy^2+cz^2) ≥ -3` is only `-3/2`;
    -- sharper: `cx*cy + cy*cz + cz*cx ≥ -1` because it is multilinear on `[-1, 1]^3`!
    have hprod1 : 0 ≤ (1 + cx) * (1 + cy) * (1 + cz) := by
      have a : 0 ≤ 1 + cx := by linarith
      have b : 0 ≤ 1 + cy := by linarith
      have c : 0 ≤ 1 + cz := by linarith
      positivity
    have hprod2 : 0 ≤ (1 - cx) * (1 - cy) * (1 - cz) := by
      have a : 0 ≤ 1 - cx := by linarith
      have b : 0 ≤ 1 - cy := by linarith
      have c : 0 ≤ 1 - cz := by linarith
      positivity
    -- Sum of the two: `2 + 2(cx*cy + cy*cz + cz*cx) = (1+cx)(1+cy)(1+cz) + (1-cx)(1-cy)(1-cz) ≥ 0`!
    have hsum : 2 * (1 + cx * cy + cy * cz + cz * cx) =
        (1 + cx) * (1 + cy) * (1 + cz) + (1 - cx) * (1 - cy) * (1 - cz) := by ring
    linarith

/-! ## 3. Theorem 22: Closed-Form `so(3)` Rodrigues Inversion & Master Golden-Pi Closure Identities -/

def skew3 {R : Type*} [CommRing R] (b1 b2 b3 : R) : Matrix (Fin 3) (Fin 3) R :=
  !![  0, -b3,  b2;
      b3,   0, -b1;
     -b2,  b1,   0]

def rodriguesNum {R : Type*} [CommRing R] (b1 b2 b3 : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1 + b1 * b1, b1 * b2 - b3, b1 * b3 + b2;
     b2 * b1 + b3, 1 + b2 * b2, b2 * b3 - b1;
     b3 * b1 - b2, b3 * b2 + b1, 1 + b3 * b3]

/-- Exact symbolic Rodrigues inversion and Cayley `SO(3)` closure over ALL `(b1, b2, b3) ∈ ℝ³`. -/
theorem rodrigues_inversion_and_cayley_SO3 (b1 b2 b3 : ℝ) :
    let d := 1 + b1 ^ 2 + b2 ^ 2 + b3 ^ 2
    let S := skew3 b1 b2 b3
    let Xi := (1 / d) • rodriguesNum b1 b2 b3
    let R := (1 + S) * Xi
    (1 - S).det = d ∧
    (1 - S) * Xi = 1 ∧
    Rᵀ * R = 1 ∧
    R.det = 1 ∧
    Xi.trace = (3 + (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) / d ∧
    Xi.det = 1 / d ∧
    R.trace = (3 - (b1 ^ 2 + b2 ^ 2 + b3 ^ 2)) / d := by
  intro d S Xi R
  have hd_pos : 0 < d := by simp only [d]; positivity
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hdetIS : (1 - S).det = d := by
    simp only [Matrix.det_fin_three, S, skew3, d, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  have hinv : (1 - S) * Xi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Xi, S, skew3, rodriguesNum, d, Matrix.mul_apply, Fin.sum_univ_three]
      field_simp [hd_ne]; ring
  have hdetXi : Xi.det = 1 / d := by
    have hmul := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one, hdetIS] at hmul
    field_simp [hd_ne]; linarith
  have hdetPlus : (1 + S).det = d := by
    simp only [Matrix.det_fin_three, S, skew3, d, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num; ring
  refine ⟨hdetIS, hinv, ?_, ?_, ?_, hdetXi, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
    · simp [R, Xi, S, skew3, rodriguesNum, d, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]
      field_simp [hd_ne]; ring
  · simp only [R]; rw [Matrix.det_mul, hdetPlus, hdetXi]; field_simp [hd_ne]
  · simp only [Matrix.trace, Matrix.diag, Xi, rodriguesNum, d, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.sum_univ_three, smul_eq_mul]
    field_simp [hd_ne]; ring
  · simp [Matrix.trace, Matrix.diag, R, Xi, S, skew3, rodriguesNum, d, Matrix.mul_apply,
      Fin.sum_univ_three]
    field_simp [hd_ne] <;> ring

/-- Critical Golden-Pi shear `‖β‖² = (π_φ/4)² = φ⁻¹` locks `det Ξ = φ⁻¹` and `Tr Ξ = √5`, plus all
    5 Master Golden-Pi algebraic closure identities (`14400 = |W(H_4)|`, `864`, `75/2`, `150`, `2/φ²`). -/
theorem golden_pi_master_closure_identities :
    let φ := Module02.phi
    let πφ := 4 / Real.sqrt φ
    let b2 := (πφ / 4) ^ 2
    let Δ8 := πφ ^ 4 / 384
    let dθ := πφ / 24
    let κ : ℝ := 15 / 2
    b2 = 1 / φ ∧
    1 / (1 + b2) = 1 / φ ∧
    (3 + b2) / (1 + b2) = Real.sqrt 5 ∧
    4 - 2 * φ = 3 * Δ8 ∧
    4 - 2 * φ = 2 / φ ^ 2 ∧
    πφ ^ 4 * (κ * φ) ^ 2 = 14400 ∧
    Δ8 / dθ ^ 4 = 864 ∧
    (120 / πφ ^ 2) ^ 2 * Δ8 = 75 / 2 ∧
    (240 / πφ ^ 2) ^ 2 * Δ8 = 150 := by
  intro φ πφ b2 Δ8 dθ κ
  have hφpos : 0 < φ := Module02.phi_pos
  have hφne : φ ≠ 0 := ne_of_gt hφpos
  have hφ2 : φ ^ 2 = φ + 1 := Module02.phi_sq_eq
  have hsqrtφ2 : Real.sqrt φ ^ 2 = φ := Real.sq_sqrt (le_of_lt hφpos)
  have hπφ2 : πφ ^ 2 = 16 / φ := by simp only [πφ]; rw [div_pow, hsqrtφ2]; norm_num
  have hπφ4 : πφ ^ 4 = 256 / φ ^ 2 := by
    calc πφ ^ 4 = (πφ ^ 2) ^ 2 := by ring
      _ = (16 / φ) ^ 2 := by rw [hπφ2]
      _ = 256 / φ ^ 2 := by rw [div_pow]; norm_num
  have hb2 : b2 = 1 / φ := by simp only [b2, div_pow, hπφ2]; ring
  have h1b2 : 1 + b2 = φ := by rw [hb2]; field_simp [hφne]; linarith [hφ2]
  have hsqrt5 : 2 * φ - 1 = Real.sqrt 5 := by unfold φ Module02.phi; ring
  have hΔ8 : Δ8 = 2 / (3 * φ ^ 2) := by simp only [Δ8, hπφ4]; ring
  have h42 : 4 - 2 * φ = 2 / φ ^ 2 := by
    field_simp [hφne]
    calc φ ^ 2 * (4 - 2 * φ) = (φ + 1) * (4 - 2 * φ) := by rw [hφ2]
      _ = 4 + 2 * φ - 2 * φ ^ 2 := by ring
      _ = 4 + 2 * φ - 2 * (φ + 1) := by rw [hφ2]
      _ = 2 := by ring
  refine ⟨hb2, ?_, ?_, ?_, h42, ?_, ?_, ?_, ?_⟩
  · rw [h1b2]
  · rw [h1b2, hb2]; field_simp [hφne]; nlinarith [hφ2, hsqrt5]
  · rw [h42, hΔ8]; ring
  · rw [hπφ4]; simp only [κ]; field_simp [hφne]; ring
  · simp only [Δ8, dθ]
    have hneπ : πφ ≠ 0 := by simp only [πφ]; positivity
    field_simp [hneπ]; norm_num
  · rw [hπφ2, hΔ8]; field_simp [hφne]; ring
  · rw [hπφ2, hΔ8]; field_simp [hφne]; ring

/-! ## 4. Theorem 23: Penrose Twistor Klein Quadric & Universal `E_8` Covering Radius `ρ(E_8) = 1` -/

/-- Exact Penrose Twistor `2×2` Hermitian null-cone determinant `(t² - X² - Y² - Z²)/2`. -/
theorem penrose_twistor_minkowski_det (t X Y Z : ℝ) :
    let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      !![((t + Z : ℝ) : ℂ) / s, ((X : ℂ) - Complex.I * (Y : ℂ)) / s;
         ((X : ℂ) + Complex.I * (Y : ℂ)) / s, ((t - Z : ℝ) : ℂ) / s]
    M.det = (((t ^ 2 - X ^ 2 - Y ^ 2 - Z ^ 2) / 2 : ℝ) : ℂ) := by
  intro s M
  have hs2 : s ^ 2 = 2 := by
    simp only [s]; norm_cast; exact Real.sq_sqrt (by norm_num)
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs2; norm_num at hs2
  simp only [Matrix.det_fin_two, M, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  field_simp [hsne]
  rw [hs2]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf
  rw [hI2]
  ring

/-- Universal Plücker–Klein quadric identity `P_{01} P_{23} - P_{02} P_{13} + P_{03} P_{12} = 0`
    for any decomposable bivector `P_{ab} = u_a v_b - u_b v_a` over any `CommRing`. -/
theorem plucker_klein_quadric {R : Type*} [CommRing R] (u v : Fin 4 → R) :
    let P := fun a b => u a * v b - u b * v a
    P 0 1 * P 2 3 - P 0 2 * P 1 3 + P 0 3 * P 1 2 = 0 := by
  intro P; simp only [P]; ring

/-- Membership in the `E_8` lattice in `ℝ⁸`: either `x ∈ D_8` (integer coords with even sum)
    or `x ∈ D_8 + (1/2, ..., 1/2)` (half-integer coords with even integer-part sum). -/
def InE8Lattice (x : Fin 8 → ℝ) : Prop :=
  (∃ z : Fin 8 → ℤ, (2 : ℤ) ∣ (∑ i, z i) ∧ ∀ i, x i = (z i : ℝ)) ∨
  (∃ z : Fin 8 → ℤ, (2 : ℤ) ∣ (∑ i, z i) ∧ ∀ i, x i = (z i : ℝ) + 1 / 2)

/-- Universal Conway–Sloane `E_8` Covering Radius Theorem over ALL `y ∈ ℝ⁸`:
    for EVERY `y : Fin 8 → ℝ`, there exists `x ∈ E_8` with `‖y - x‖² ≤ 1` (`ρ(E_8) ≤ 1`). -/
theorem e8_covering_radius_le_one (y : Fin 8 → ℝ) :
    ∃ x : Fin 8 → ℝ, InE8Lattice x ∧ ∑ i : Fin 8, (y i - x i) ^ 2 ≤ 1 := by
  let n : Fin 8 → ℤ := fun i => Int.floor (y i)
  let t : Fin 8 → ℝ := fun i => y i - (n i : ℝ)
  have ht0 : ∀ i, 0 ≤ t i := fun i => sub_nonneg.mpr (Int.floor_le (y i))
  have ht1 : ∀ i, t i < 1 := fun i => sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (y i))
  let c : Fin 8 → ℝ := fun i => |t i - 1 / 2|
  have hc0 : ∀ i, 0 ≤ c i := fun i => abs_nonneg _
  have hc_le : ∀ i, c i ≤ 1 / 2 := fun i => by
    rw [abs_le]; constructor <;> linarith [ht0 i, ht1 i]
  let u : Fin 8 → ℝ := fun i => 2 * c i
  have hu0 : ∀ i, 0 ≤ u i := fun i => by simp only [u]; linarith [hc0 i]
  have hu1 : ∀ i, u i ≤ 1 := fun i => by simp only [u]; linarith [hc_le i]
  by_cases hsum : ∑ i : Fin 8, u i ≤ 4
  · -- Branch 1: Half-integer coset `D_8 + 1/2` achieves `∑ (y_i - x_i)^2 ≤ 1`.
    obtain ⟨kmax, _, hkmax⟩ := Finset.exists_max_image Finset.univ u ⟨0, Finset.mem_univ 0⟩
    have hbound : ∑ i : Fin 8, c i ^ 2 + (1 - 2 * c kmax) ≤ 1 := by
      have hu2_le : ∑ i : Fin 8, u i ^ 2 ≤ u kmax * ∑ i : Fin 8, u i := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hle := hkmax i (Finset.mem_univ i)
        have hi0 := hu0 i
        nlinarith
      have h4u : ∑ i : Fin 8, u i ^ 2 ≤ 4 * u kmax := by
        have hk0 := hu0 kmax
        nlinarith [hu2_le, hsum]
      have hcu : ∑ i : Fin 8, u i ^ 2 = 4 * ∑ i : Fin 8, c i ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [u]; ring
      simp only [u] at h4u
      linarith
    by_cases heven : (2 : ℤ) ∣ (∑ i : Fin 8, n i)
    · refine ⟨fun i => (n i : ℝ) + 1 / 2, Or.inr ⟨n, heven, fun _ => rfl⟩, ?_⟩
      have heq : ∑ i : Fin 8, (y i - ((n i : ℝ) + 1 / 2)) ^ 2 = ∑ i : Fin 8, c i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : y i - ((n i : ℝ) + 1 / 2) = t i - 1 / 2 := by simp only [t]; ring
        rw [this, show c i ^ 2 = (t i - 1 / 2) ^ 2 by simp only [c, sq_abs]]
      rw [heq]; linarith [hc_le kmax]
    · -- Flip coordinate `kmax` by `+1` if `t kmax ≥ 1/2` else `-1` to make integer sum even
      let δ : ℤ := if 1 / 2 ≤ t kmax then 1 else -1
      let z : Fin 8 → ℤ := fun i => if i = kmax then n i + δ else n i
      have hz_even : (2 : ℤ) ∣ (∑ i : Fin 8, z i) := by
        have hdiff : (∑ i : Fin 8, z i) = (∑ i : Fin 8, n i) + δ := by
          have h1 : ∀ i : Fin 8, z i = n i + if i = kmax then δ else 0 := by
            intro i; by_cases h : i = kmax <;> simp [z, h]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hdiff]
        have hδ : δ = 1 ∨ δ = -1 := by simp only [δ]; split_ifs <;> simp
        rcases hδ with h1 | h1 <;> rw [h1] <;> omega
      refine ⟨fun i => (z i : ℝ) + 1 / 2, Or.inr ⟨z, hz_even, fun _ => rfl⟩, ?_⟩
      have hterm_eq : ∀ i : Fin 8, (y i - ((z i : ℝ) + 1 / 2)) ^ 2 =
          c i ^ 2 + if i = kmax then 1 - 2 * c kmax else 0 := by
        intro i
        by_cases hi : i = kmax
        · subst hi
          simp only [z, ite_true, Int.cast_add]
          by_cases ht : 1 / 2 ≤ t i
          · have hδ1 : (δ : ℝ) = 1 := by simp only [δ, ht, ite_true, Int.cast_one]
            have hci : c i = t i - 1 / 2 := abs_of_nonneg (by linarith)
            rw [hδ1, hci]; simp only [t]; ring
          · have hδm : (δ : ℝ) = -1 := by simp only [δ, ht, ite_false, Int.cast_neg, Int.cast_one]
            have hci : c i = -(t i - 1 / 2) := abs_of_neg (by linarith)
            rw [hδm, hci]; simp only [t]; ring
        · simp only [z, hi, ite_false]
          have : y i - ((n i : ℝ) + 1 / 2) = t i - 1 / 2 := by simp only [t]; ring
          rw [this, show c i ^ 2 = (t i - 1 / 2) ^ 2 by simp only [c, sq_abs], add_zero]
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hbound
  · -- Branch 2: Integer coset `D_8` achieves `∑ (y_i - x_i)^2 ≤ 1`.
    push_neg at hsum
    obtain ⟨kmin, _, hkmin⟩ := Finset.exists_min_image Finset.univ u ⟨0, Finset.mem_univ 0⟩
    have hbound : ∑ i : Fin 8, (1 / 2 - c i) ^ 2 + 2 * c kmin ≤ 1 := by
      have h1u_sum : ∑ i : Fin 8, (1 - u i) ≤ 4 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        norm_num; linarith
      have h1u2_le : ∑ i : Fin 8, (1 - u i) ^ 2 ≤ (1 - u kmin) * ∑ i : Fin 8, (1 - u i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have hle := hkmin i (Finset.mem_univ i)
        have hi1 := hu1 i
        nlinarith
      have h41u : ∑ i : Fin 8, (1 - u i) ^ 2 ≤ 4 * (1 - u kmin) := by
        have hk1 := hu1 kmin
        nlinarith [h1u2_le, h1u_sum]
      have hcu : ∑ i : Fin 8, (1 - u i) ^ 2 = 4 * ∑ i : Fin 8, (1 / 2 - c i) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp only [u]; ring
      simp only [u] at h41u
      linarith
    let m : Fin 8 → ℤ := fun i => if t i < 1 / 2 then n i else n i + 1
    have hm_err : ∀ i : Fin 8, (y i - (m i : ℝ)) ^ 2 = (1 / 2 - c i) ^ 2 := by
      intro i
      by_cases ht : t i < 1 / 2
      · have hci : c i = 1 / 2 - t i := by
          simp only [c]; rw [abs_of_neg (by linarith)]; ring
        simp only [m, ht, ite_true, hci, t]; ring
      · have hci : c i = t i - 1 / 2 := by
          simp only [c]; exact abs_of_nonneg (by linarith)
        simp only [m, ht, ite_false, Int.cast_add, Int.cast_one, hci, t]; ring
    by_cases heven : (2 : ℤ) ∣ (∑ i : Fin 8, m i)
    · refine ⟨fun i => (m i : ℝ), Or.inl ⟨m, heven, fun _ => rfl⟩, ?_⟩
      simp_rw [hm_err]; linarith [hc0 kmin]
    · -- Flip coordinate `kmin` to the opposite integer endpoint of `[n_i, n_i + 1]`
      let δ : ℤ := if t kmin < 1 / 2 then 1 else -1
      let z : Fin 8 → ℤ := fun i => if i = kmin then m i + δ else m i
      have hz_even : (2 : ℤ) ∣ (∑ i : Fin 8, z i) := by
        have hdiff : (∑ i : Fin 8, z i) = (∑ i : Fin 8, m i) + δ := by
          have h1 : ∀ i : Fin 8, z i = m i + if i = kmin then δ else 0 := by
            intro i; by_cases h : i = kmin <;> simp [z, h]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [hdiff]
        have hδ : δ = 1 ∨ δ = -1 := by simp only [δ]; split_ifs <;> simp
        rcases hδ with h1 | h1 <;> rw [h1] <;> omega
      refine ⟨fun i => (z i : ℝ), Or.inl ⟨z, hz_even, fun _ => rfl⟩, ?_⟩
      have hterm_eq : ∀ i : Fin 8, (y i - (z i : ℝ)) ^ 2 =
          (1 / 2 - c i) ^ 2 + if i = kmin then 2 * c kmin else 0 := by
        intro i
        by_cases hi : i = kmin
        · subst hi
          simp only [z, ite_true, Int.cast_add]
          by_cases ht : t i < 1 / 2
          · have hδ1 : (δ : ℝ) = 1 := by simp only [δ, ht, ite_true, Int.cast_one]
            have hm1 : (m i : ℝ) = (n i : ℝ) := by simp only [m, ht, ite_true]
            have hci : c i = 1 / 2 - t i := by
              simp only [c]; rw [abs_of_neg (by linarith)]; ring
            rw [hδ1, hm1, hci]; simp only [t]; ring
          · have hδm : (δ : ℝ) = -1 := by simp only [δ, ht, ite_false, Int.cast_neg, Int.cast_one]
            have hm1 : (m i : ℝ) = (n i : ℝ) + 1 := by simp only [m, ht, ite_false, Int.cast_add, Int.cast_one]
            have hci : c i = t i - 1 / 2 := by
              simp only [c]; exact abs_of_nonneg (by linarith)
            rw [hδm, hm1, hci]; simp only [t]; ring
        · simp only [z, hi, ite_false, add_zero]; exact hm_err i
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact hbound

/-- Tightness at the canonical deep hole `e_1 = (1, 0, 0, 0, 0, 0, 0, 0)`:
    every `x ∈ E_8` satisfies `‖e_1 - x‖² ≥ 1`, with equality attained at `0 ∈ E_8`. -/
theorem e8_deep_hole_tight :
    let e1 : Fin 8 → ℝ := fun i => if i = 0 then 1 else 0
    (∀ x : Fin 8 → ℝ, InE8Lattice x → 1 ≤ ∑ i : Fin 8, (e1 i - x i) ^ 2) ∧
    (InE8Lattice (fun _ => 0) ∧ ∑ i : Fin 8, (e1 i - (0 : ℝ)) ^ 2 = 1) := by
  intro e1
  refine ⟨?_, ⟨Or.inl ⟨fun _ => 0, by simp, fun _ => by simp⟩, ?_⟩⟩
  · intro x hx
    rcases hx with ⟨z, heven, hxz⟩ | ⟨z, _, hxz⟩
    · -- Integer coset `D_8`: cannot equal `e1` because `∑ e1 = 1` is odd!
      have hne : ∃ k : Fin 8, z k ≠ (if k = 0 then (1 : ℤ) else 0) := by
        by_contra hall
        push_neg at hall
        have hsum : ∑ i : Fin 8, z i = 1 := by
          simp_rw [hall]; decide
        rw [hsum] at heven
        omega
      obtain ⟨k, hk⟩ := hne
      have hk1 : (1 : ℝ) ≤ (e1 k - x k) ^ 2 := by
        rw [hxz k]
        have hdiff : (e1 k - (z k : ℝ)) = (((if k = 0 then (1 : ℤ) else 0) - z k : ℤ) : ℝ) := by
          by_cases hk0 : k = 0 <;> simp [e1, hk0]
        rw [hdiff]
        have hneZ : (if k = 0 then (1 : ℤ) else 0) - z k ≠ 0 := by omega
        have hsqZ : (1 : ℤ) ≤ ((if k = 0 then (1 : ℤ) else 0) - z k) ^ 2 := by
          set dZ : ℤ := (if k = 0 then (1 : ℤ) else 0) - z k
          have hd : dZ ≤ -1 ∨ 1 ≤ dZ := by omega
          rcases hd with h | h <;> nlinarith
        exact_mod_cast hsqZ
      have hle := Finset.single_le_sum (f := fun i : Fin 8 => (e1 i - x i) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ k)
      linarith
    · -- Half-integer coset `D_8 + 1/2`: every coordinate has `|e1_i - x_i| ≥ 1/2`, sum `≥ 8/4 = 2 ≥ 1`
      have hcoord : ∀ i : Fin 8, (1 / 4 : ℝ) ≤ (e1 i - x i) ^ 2 := by
        intro i
        rw [hxz i]
        have hdiff : e1 i - ((z i : ℝ) + 1 / 2) = (((if i = 0 then (1 : ℤ) else 0) - z i : ℤ) : ℝ) - 1 / 2 := by
          by_cases hi0 : i = 0 <;> simp [e1, hi0] <;> ring
        rw [hdiff]
        set m : ℤ := (if i = 0 then (1 : ℤ) else 0) - z i
        have hm : m ≤ 0 ∨ 1 ≤ m := by omega
        rcases hm with h0 | h1
        · have h0R : (m : ℝ) ≤ 0 := by exact_mod_cast h0
          nlinarith
        · have h1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
          nlinarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcoord i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      linarith
  · simp [e1, Fin.sum_univ_eight]

end E8IVM.Module08
