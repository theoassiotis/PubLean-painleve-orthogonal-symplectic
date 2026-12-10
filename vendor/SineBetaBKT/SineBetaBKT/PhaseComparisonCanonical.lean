module

public import SineBetaBKT.PhaseComparison
public import SineBetaBKT.PhaseTiltJetEquation

/-! Same-noise order for the actual finite phase, with nondecreasing
initial phase and forcing. This is used for finite starts of the entrance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal SineBetaPhaseFinite
open SineBetaBKT.CappedBrownianShift SineBetaBKT.ItoParameterDifferentiation
open SineBetaBKT.PhaseComparison SineBetaBKT.PhaseHigherVariation SineBetaBKT.PhaseSampleJets

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}

local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC

theorem scalarPhaseData_drift_at_clock {a x θ : ℝ} (fam : Family P hB hC hBC a x θ)
    (ell : ℝ) (t : ℝ≥0) (w : ContinuousPairPath) :
    (scalarPhaseData fam ell).drift t w = drift a x ell ![phasePath fam ell t w, (t : ℝ)] 0 := by
  simp [scalarPhaseData, driftJet, parameterJets, sinJet, noiseJet, cosJet, drift]

theorem scalarPhaseData_noise_at_clock {a x θ : ℝ} (fam : Family P hB hC hBC a x θ)
    (ell : ℝ) (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) :
    (scalarPhaseData fam ell).noise j t w = diffusion ![phasePath fam ell t w, (t : ℝ)] 0 j := by
  simp [scalarPhaseData, noiseJet, parameterJets, sinJet, cosJet, diffusion]

theorem forcing_mono_in_x {a x y : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y) (s : ℝ) :
    forcing a x s ≤ forcing a y s := by
  unfold forcing
  gcongr

set_option maxHeartbeats 1200000 in
/-- Same-driver pathwise comparison for canonical finite solutions. It
allows simultaneous ordering of the forcing and initial phase. -/
theorem phasePath_ae_mono {a x y θ ψ : ℝ} (ha : 0 ≤ a) (hxy : x ≤ y) (hθψ : θ ≤ ψ)
    (famX : Family P hB hC hBC a x θ) (famY : Family P hB hC hBC a y ψ) (ell : ℝ) :
    ∀ᵐ w ∂P, ∀ t, phasePath famX ell t w ≤ phasePath famY ell t w := by
  let U := scalarPhaseData famX ell
  let V := scalarPhaseData famY ell
  let Q (s : ℝ) := if s = 0 then U else V
  let Z := ScalarData.quotient Q 0 1
  have hz : Z.SatisfiesEquation continuousDrivers b ba bind := by
    apply ScalarData.quotient_equation
    intro s
    by_cases hs : s = 0
    · simpa only [Q, ite_eq_left hs, U] using scalarPhaseData_equation famX ell
    · simpa only [Q, ite_eq_right hs, V] using scalarPhaseData_equation famY ell
  have hZs (t : ℝ≥0) (w : ContinuousPairPath) :
      Z.state t w = phasePath famY ell t w - phasePath famX ell t w := by
    simp [Z, Q, U, V, ScalarData.quotient, ItoParameterDifferentiation.quotient, scalarPhaseData]
  have hZd (t : ℝ≥0) (w : ContinuousPairPath) : Z.drift t w = V.drift t w - U.drift t w := by
    simp [Z, Q, ScalarData.quotient, ItoParameterDifferentiation.quotient]
  have hZk (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) : Z.noise j t w = V.noise j t w - U.noise j t w := by
    simp [Z, Q, ScalarData.quotient, ItoParameterDifferentiation.quotient]
  have hInit : ∀ᵐ w ∂P, 0 ≤ Z.state 0 w := by
    filter_upwards [famX.initial ell, famY.initial ell] with w hx hy
    rw [hZs]
    have hx₀ : phasePath famX ell 0 w = θ := by simpa [phasePath, initial] using congrFun hx 0
    have hy₀ : phasePath famY ell 0 w = ψ := by simpa [phasePath, initial] using congrFun hy 0
    rw [hx₀, hy₀]
    exact sub_nonneg.mpr hθψ
  let Ca : ℝ≥0 := driftBound a y ell + driftBound a x ell
  have hCa : ∀ᵐ w ∂P, ∀ t, ‖Z.drift t w‖ ≤ (Ca : ℝ) := by
    refine Eventually.of_forall fun w t => ?_
    rw [hZd]
    change ‖(scalarPhaseData famY ell).drift t w - (scalarPhaseData famX ell).drift t w‖ ≤ _
    simp only [scalarPhaseData_drift_at_clock, Ca, NNReal.coe_add]
    exact (norm_sub_le _ _).trans (add_le_add (norm_drift_le _ _ _ _ _) (norm_drift_le _ _ _ _ _))
  have hCk (j : Fin 2) : ∀ᵐ w ∂P, ∀ t, ‖Z.noise j t w‖ ≤ (4 : ℝ) := by
    refine Eventually.of_forall fun w t => ?_
    rw [hZk]
    change ‖(scalarPhaseData famY ell).noise j t w - (scalarPhaseData famX ell).noise j t w‖ ≤ _
    simp only [scalarPhaseData_noise_at_clock]
    calc
      _ ≤ ‖diffusion ![phasePath famY ell t w, (t : ℝ)] 0 j‖ +
            ‖diffusion ![phasePath famX ell t w, (t : ℝ)] 0 j‖ := norm_sub_le _ _
      _ ≤ 2 + 2 := add_le_add (norm_diffusion_le _ _ _) (norm_diffusion_le _ _ _)
      _ = 4 := by norm_num
  let M := |a| + |ell| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hM₁ : 1 ≤ M := by dsimp [M]; linarith [abs_nonneg a, abs_nonneg ell]
  have hD : ∀ᵐ w ∂P, ∀ t, Z.state t w < 0 → -M * ‖Z.state t w‖ ≤ Z.drift t w := by
    refine Eventually.of_forall fun w t _ => ?_
    let u := phasePath famX ell t w
    let v := phasePath famY ell t w
    rw [hZs, hZd]
    change -M * ‖v-u‖ ≤ (scalarPhaseData famY ell).drift t w - (scalarPhaseData famX ell).drift t w
    rw [scalarPhaseData_drift_at_clock, scalarPhaseData_drift_at_clock]
    have he : drift a y ell ![v, (t : ℝ)] 0 - drift a y ell ![u, (t : ℝ)] 0 =
        phaseDriftSecant a ell u v * (v-u) := by
      simpa only [add_zero, zero_mul] using phase_common_clock_drift_difference a y ell 0 (t : ℝ) u v
    have hf : drift a y ell ![u, (t : ℝ)] 0 - drift a x ell ![u, (t : ℝ)] 0 =
        forcing a y (t : ℝ) - forcing a x (t : ℝ) := by
      simp [drift]
    have hb : ‖phaseDriftSecant a ell u v * (v-u)‖ ≤ M * ‖v-u‖ := by
      rw [norm_mul]
      have hs : ‖phaseDriftSecant a ell u v‖ ≤ M :=
        (phaseDriftSecant_bound a ell u v).trans (le_add_of_nonneg_right zero_le_one)
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    have hp := neg_abs_le (phaseDriftSecant a ell u v * (v-u))
    rw [← Real.norm_eq_abs] at hp
    have hg := forcing_mono_in_x ha hxy (t : ℝ)
    change -M * ‖v-u‖ ≤ drift a y ell ![v, (t : ℝ)] 0 - drift a x ell ![u, (t : ℝ)] 0
    linarith only [he, hf, hb, hp, hg]
  have hK (j : Fin 2) : ∀ᵐ w ∂P, ∀ t, ‖Z.noise j t w‖ ≤ M * ‖Z.state t w‖ := by
    refine Eventually.of_forall fun w t => ?_
    rw [hZk, hZs]
    change ‖(scalarPhaseData famY ell).noise j t w - (scalarPhaseData famX ell).noise j t w‖ ≤ _
    rw [scalarPhaseData_noise_at_clock, scalarPhaseData_noise_at_clock, phase_common_clock_noise_difference, norm_mul]
    exact mul_le_mul_of_nonneg_right ((phaseNoiseSecant_bound _ _ _).trans hM₁) (norm_nonneg _)
  have hp := nonnegative_of_one_sided_drift_and_vanishing_noise continuousDrivers b ba bind
    (drivers_cross_increment_indep hBC)
    (drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    Z hz hInit Ca hCa (fun _ => 4) hCk M hM hD hK
  filter_upwards [hp] with w hw t
  exact sub_nonneg.mp (by simpa only [hZs] using hw t)

end SineBetaBKT.CanonicalPhaseFamily
