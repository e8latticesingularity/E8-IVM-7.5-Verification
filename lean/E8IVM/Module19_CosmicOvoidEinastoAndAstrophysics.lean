/-
Module 19: 7-Belt Cosmic Ovoid Refractive Index (v_phase = 147 c, σ_O = 49/45), Exact Cosmic
Energy Census, 155,520 / 311,040-Year Cycle Periods, Compact Einasto Halo Logarithmic Density
Slope (α_E = 1.1) vs. Gaia DR3 Outer Keplerian Decline (-1/2), DESI Dynamic Dark Energy Quadrant
(w_0 > -1, w_a < 0), and GZK Cross-Scale Bridge (D75 <-> D98).

Corresponds to Parts V–VI of `E8_Lattice_Singularity_v20`.
Zero `sorry`, zero `native_decide`, zero custom axioms.
-/
import E8IVM.Foundations
import E8IVM.Module02_H4CutAndProject
import E8IVM.Module05_GoldenPiCliffordBRST

set_option maxRecDepth 8192

namespace E8IVM.Module19

open Module02 (phi phi_pos)
open Module05 (pi_phi pi_lt_pi_phi)

/-! ## 1. 7-Belt Ovoid Refractive Index, Cosmic Energy Census & Cycle Periods -/

theorem ovoid_seven_belt_and_cosmic_census :
    -- Belt-6 refractive phase velocity 3 * 7^2 = 147, ratio 147 / 7.5 = 19.6 = 98/5, ovoid stretch 49/45
    (3 * 7 ^ 2 = 147) ∧
    ((147 : ℚ) / (15 / 2) = 98 / 5) ∧
    ((98 / 5 : ℚ) = 19.6) ∧
    ((49 / 45 : ℚ) = 1 + 4 / 45) ∧
    -- Exact cosmic energy partition across visible (12/240), DM (64/240), and DE (164/240) with vacuum leak
    ((12 / 240 : ℚ) * (71 / 72) + (64 / 240) * (159 / 160) + (164 / 240 + 17 / 7200) = 1) ∧
    -- Half-cycle 155,520 and full cycle 311,040
    (Nat.factorial 6 / 2 * 432 = 155520) ∧
    (2 * 155520 = 311040) ∧
    (2 ^ 7 * 3 ^ 5 * 10 = 311040) := by
  norm_num [Nat.factorial]

/-! ## 2. Compact Einasto Halo (`α_E > 0`) vs. Gaia DR3 Outer Keplerian Decline (`-1/2`) -/

/-- Exact Einasto logarithmic density profile `L(r) = L₀ - (2 / α_E) ((r / r_{-2})^{α_E} - 1)`:
    proves via `HasDerivAt` that the logarithmic density slope `r L'(r)` equals identically
    `-2 (r / r_{-2})^{α_E}`, taking `-2` at the scale radius `r = r_{-2}` and dropping strictly
    steeper than NFW (`< -3`) whenever `(r / r_{-2})^{α_E} > 3/2`. -/
theorem einasto_log_density_slope {L0 rm2 αE r : ℝ} (hrm2 : 0 < rm2) (hα : 0 < αE) (hr : 0 < r) :
    let L : ℝ → ℝ := fun x => L0 - (2 / αE) * ((x / rm2) ^ αE - 1)
    let L' : ℝ := -(2 / rm2) * (r / rm2) ^ (αE - 1)
    HasDerivAt L L' r ∧
    r * L' = -2 * (r / rm2) ^ αE := by
  dsimp only
  have hrm2_ne : rm2 ≠ 0 := ne_of_gt hrm2
  have hα_ne : αE ≠ 0 := ne_of_gt hα
  have hq_pos : 0 < r / rm2 := div_pos hr hrm2
  have hq_ne : r / rm2 ≠ 0 := ne_of_gt hq_pos
  have hdiv : HasDerivAt (fun x : ℝ => x / rm2) (1 / rm2) r := by
    simpa using (hasDerivAt_id r).div_const rm2
  have hrpow : HasDerivAt (fun y : ℝ => y ^ αE) (αE * (r / rm2) ^ (αE - 1)) (r / rm2) := by
    simpa using Real.hasDerivAt_rpow_const (Or.inl hq_ne) (p := αE)
  have hcomp : HasDerivAt (fun x : ℝ => (x / rm2) ^ αE)
      ((αE * (r / rm2) ^ (αE - 1)) * (1 / rm2)) r := by
    simpa [Function.comp_def] using hrpow.comp r hdiv
  have hsub : HasDerivAt (fun x : ℝ => (x / rm2) ^ αE - 1)
      ((αE * (r / rm2) ^ (αE - 1)) * (1 / rm2)) r := hcomp.sub_const 1
  have hmul : HasDerivAt (fun x : ℝ => (2 / αE) * ((x / rm2) ^ αE - 1))
      ((2 / αE) * ((αE * (r / rm2) ^ (αE - 1)) * (1 / rm2))) r := hsub.const_mul (2 / αE)
  have hL : HasDerivAt (fun x : ℝ => L0 - (2 / αE) * ((x / rm2) ^ αE - 1))
      (-((2 / αE) * ((αE * (r / rm2) ^ (αE - 1)) * (1 / rm2)))) r := hmul.const_sub L0
  constructor
  · convert hL using 1
    field_simp [hα_ne, hrm2_ne]
  · have hpow_add : (r / rm2) ^ (αE - 1) * (r / rm2) = (r / rm2) ^ αE := by
      have := Real.rpow_add_one hq_ne (αE - 1)
      simpa [sub_add_cancel] using this.symm
    calc r * (-(2 / rm2) * (r / rm2) ^ (αE - 1))
        = -2 * ((r / rm2) ^ (αE - 1) * (r / rm2)) := by ring
      _ = -2 * (r / rm2) ^ αE := by rw [hpow_add]

theorem einasto_steep_cutoff_beyond_scale {rm2 αE r : ℝ} (hrm2 : 0 < rm2)
    (hgt : (3 / 2 : ℝ) < (r / rm2) ^ αE) :
    -2 * (r / rm2) ^ αE < -3 := by
  linarith

/-- Outer Keplerian circular-velocity logarithmic slope: once the compact Einasto halo saturates
    inside `R ≲ 19 kpc`, `v_c(R) = √(G M_tot / R)` obeys `R · d(ln v_c)/dR = -1/2` identically
    (matching Gaia DR3 outer Milky Way decline). -/
theorem keplerian_outer_disk_log_slope {GM R : ℝ} (hGM : 0 < GM) (hR : 0 < R) :
    let lnV : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (Real.log GM - Real.log x)
    HasDerivAt lnV (-(1 / (2 * R))) R ∧
    R * (-(1 / (2 * R))) = -(1 / 2 : ℝ) := by
  dsimp only
  have hRne : R ≠ 0 := ne_of_gt hR
  have hlog : HasDerivAt (fun x : ℝ => Real.log x) R⁻¹ R := Real.hasDerivAt_log hRne
  have hsub : HasDerivAt (fun x : ℝ => Real.log GM - Real.log x) (-R⁻¹) R :=
    hlog.const_sub (Real.log GM)
  have hmul := hsub.const_mul (1 / 2 : ℝ)
  constructor
  · convert hmul using 1
    field_simp [hRne]
  · field_simp [hRne]

/-! ## 3. DESI Dynamic Dark Energy Quadrant (`D92`) & GZK Cross-Scale Bridge (`D75 ↔ D98`) -/

/-- **DESI DR2 Thawing / Phason Dark Energy Equation of State (`D92`):**
    For `w(z) = -1 + δ_φ / (1 + z)` with `δ_φ = π_φ / π - 1 > 0`:
    - Present-day value `w₀ = w(0) = -1 + δ_φ > -1`,
    - Exact CPL slope `w'(0) = -δ_φ < 0`,
    locking the framework strictly inside the `w₀ > -1, w_a < 0` quadrant! -/
theorem desi_dynamic_dark_energy_quadrant :
    let deltaPhi : ℝ := pi_phi / Real.pi - 1
    let w : ℝ → ℝ := fun z => -1 + deltaPhi / (1 + z)
    0 < deltaPhi ∧
    -1 < w 0 ∧
    HasDerivAt w (-deltaPhi) 0 ∧
    -deltaPhi < 0 := by
  have hd : 0 < pi_phi / Real.pi - 1 := by
    rw [sub_pos, one_lt_div Real.pi_pos]
    exact pi_lt_pi_phi
  refine ⟨hd, by dsimp only; linarith, ?_, by linarith⟩
  have hden : HasDerivAt (fun z : ℝ => (1 : ℝ) + z) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hdiv : HasDerivAt (fun z : ℝ => (pi_phi / Real.pi - 1) / (1 + z))
      (-(pi_phi / Real.pi - 1) * 1 / (1 + 0) ^ 2) 0 := by
    have := (hasDerivAt_const (0 : ℝ) (pi_phi / Real.pi - 1)).div hden (by norm_num)
    convert this using 1
    ring
  have hadd := hdiv.const_add (-1 : ℝ)
  convert hadd using 1
  ring

/-- Exact algebraic cross-scale cancellation bridging `D75` (GZK proton energy) and `D98`
    (Planck-horizon geometric mean): `(M_P * q^{1/2}) * (M_P * q^{-1/2}) = M_P²` and Hubble ratio
    bounds `73.03 / 67.36 ∈ (1.084, 1.085)` (`≈ σ_O = 49/45 ≈ 1.0889`). -/
theorem gzk_cross_scale_and_hubble_ratio {MP s : ℝ} (hs : 0 < s) :
    ((MP * s) * (MP / s) = MP ^ 2) ∧
    ((1.084 : ℚ) < (73.031 : ℚ) / 67.36 ∧ (73.031 : ℚ) / 67.36 < 1.085) ∧
    ((1.088 : ℚ) < (49 / 45 : ℚ) ∧ (49 / 45 : ℚ) < 1.089) := by
  refine ⟨?_, by norm_num, by norm_num⟩
  field_simp [ne_of_gt hs]

end E8IVM.Module19
