module

public import SineBetaBKT.PhaseQuotientError
public import SineBetaBKT.PhaseQuotientMoments
public import SineBetaBKT.PhaseJacobianHorizon

/-! Energy bounds for the canonical quotient error. A fixed-step envelope
supplies integrability. The separate square estimates keep the step size
visible for the uniform stability argument. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.PhaseJacobian SineBetaBKT.VariationalMomentEstimate SineBetaBKT.ExponentialIto

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (θ ell p q δ : ℝ)

local notation "Q" => directionalQuotient families θ ell δ p q
local notation "Dq" => directionalQuotientDrift families θ ell δ p q
local notation "Kq" => directionalQuotientNoise families θ ell δ p q
local notation "V" => phaseDirectionalVariation families θ ell p q
local notation "Z" => phaseVariationError families θ ell p q δ
local notation "D" => phaseVariationErrorDrift families θ ell p q δ
local notation "K" => phaseVariationErrorDiffusion families θ ell p q δ
local notation "α" => phasePath (families θ) ell
local notation "A" => |a| + |ell|
local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC

theorem variationSource_norm_le (t : ℝ≥0) (w : ContinuousPairPath) :
    ‖variationSource families θ ell t w‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by
    rw [Real.norm_eq_abs, norm_one]
    linarith [Real.abs_cos_le_one (α t w)])

theorem phaseVariationErrorDrift_sq_le (hδ : δ ≠ 0) (t : ℝ≥0) (w : ContinuousPairPath) :
    D t w ^ 2 ≤ 2*A^2 * Z t w ^ 2 + 4*δ^2 * (A^2 * Q t w ^ 4 + q^2 * Q t w ^ 2) := by
  let R := quotientDriftError families θ ell δ p q t w
  let v := variationRate families θ ell t w
  have he : D t w = v * Z t w + R := phaseVariationErrorDrift_eq families θ ell p q δ t w
  have hv : ‖v‖ ≤ A := variationRate_norm_le families θ ell t w
  have hv2 : (v * Z t w)^2 ≤ A^2 * Z t w^2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg v) hv 2
  have hr := quotientDriftError_norm_le families θ ell δ p q hδ t w
  have hr2 : R^2 ≤ δ^2 * (A * ‖Q t w‖^2 + |q| * ‖Q t w‖)^2 := by
    simpa only [R, Real.norm_eq_abs, mul_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hs : (A * ‖Q t w‖^2 + |q| * ‖Q t w‖)^2 ≤
      2 * (A^2 * Q t w^4 + q^2 * Q t w^2) := by
    calc
      _ ≤ 2 * ((A * ‖Q t w‖^2)^2 + (|q| * ‖Q t w‖)^2) := by
        nlinarith only [sq_nonneg (A * ‖Q t w‖^2 - |q| * ‖Q t w‖)]
      _ = _ := by simp only [mul_pow, Real.norm_eq_abs, sq_abs]; ring
  rw [he]
  nlinarith only [sq_nonneg (v * Z t w - R), hv2, hr2,
    mul_le_mul_of_nonneg_left hs (sq_nonneg δ)]

theorem phaseVariationErrorDiffusion_sq_le (hδ : δ ≠ 0) (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) :
    K j t w ^ 2 ≤ 2 * Z t w ^ 2 + 2*δ^2 * Q t w ^ 4 := by
  let R := quotientNoiseError families θ ell δ p q j t w
  let v := noise α j t w
  have he : K j t w = v * Z t w + R := phaseVariationErrorDiffusion_eq families θ ell p q δ j t w
  have hv : ‖v‖ ≤ 1 := noise_bound α j t w
  have hv2 : (v * Z t w)^2 ≤ Z t w^2 := by
    rw [mul_pow]
    have h : v^2 ≤ 1 := by
      simpa only [Real.norm_eq_abs, sq_abs, one_pow] using pow_le_pow_left₀ (norm_nonneg v) hv 2
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq (one_mul _)
  have hr := quotientNoiseError_norm_le families θ ell δ p q hδ j t w
  have hr2 : R^2 ≤ δ^2 * Q t w^4 := by
    rw [show Q t w^4 = ((Q t w)^2)^2 by ring]
    simpa only [R, Real.norm_eq_abs, mul_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [he]
  nlinarith only [sq_nonneg (v * Z t w - R), hv2, hr2]

private theorem quotient_L2_envelope (hδ : δ ≠ 0) (T : ℝ≥0) :
    ∃ S : ContinuousPairPath → ℝ, MemLp S 2 P ∧ (∀ w, 0 ≤ S w) ∧
      ∀ᵐ w ∂P, ∀ t ≤ T, ‖Q t w‖ ≤ S w := by
  let Cd : ℝ≥0 := ⟨|δ⁻¹| * ((driftBound a x (ell + δ*q) : ℝ) + (driftBound a x ell : ℝ)), by positivity⟩
  let Ck : ℝ≥0 := ⟨4*|δ⁻¹|, by positivity⟩
  have hDa := directionalQuotientDrift_adapted families θ ell δ p q
  have hDc := directionalQuotientDrift_continuous families θ ell δ p q
  have hKa := directionalQuotientNoise_adapted families θ ell δ p q
  have hKc := directionalQuotientNoise_continuous families θ ell δ p q
  have hD s := (bounded_horizon_energy ℱ Dq hDa hDc Cd s
    (Eventually.of_forall fun w t => directionalQuotientDrift_norm_le_raw families θ ell δ p q hδ t w)).1
  have hK j s := (bounded_horizon_energy ℱ (Kq j) (hKa j) (hKc j) Ck s
    (Eventually.of_forall fun w t => directionalQuotientNoise_norm_le_raw families θ ell δ p q j t w)).1
  obtain ⟨S, hm, h0, hi, _, hs⟩ := scalar_residual_maximum_L2 continuousDrivers b ℱ ba bind Q Dq
    (directionalQuotient_adapted families θ ell δ p q) hDa hDc Kq hKa hKc hD hK
    ((memLp_const p).ae_eq (directionalQuotient_initial families θ ell δ p q hδ).symm)
    (directionalQuotient_residual families θ ell δ p q hδ) T
  exact ⟨S, (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hi, h0, hs⟩

/-- Finite separate envelopes for the actual error and its coefficients.
Their sizes may depend on the fixed nonzero step. -/
theorem exists_phaseVariationError_L2_envelope (hδ : δ ≠ 0) (T : ℝ≥0) :
    ∃ S : ContinuousPairPath → ℝ, MemLp S 2 P ∧ ∀ᵐ w ∂P, ∀ t ≤ T,
      ‖Z t w‖ ≤ S w ∧ ‖D t w‖ ≤ S w ∧ ∀ j, ‖K j t w‖ ≤ S w := by
  obtain ⟨U, hU, hU0, hUcap⟩ := quotient_L2_envelope families θ ell p q δ hδ T
  obtain ⟨W, hW, hWcap⟩ := exists_directionalCandidate_L2_envelope continuousDrivers b ℱ ba bind
    (drivers_cross_increment_indep hBC)
    (drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    α (phasePath_adapted (families θ) ell) (phasePath_continuous (families θ) ell) a ell p q T
  let Cd := |δ⁻¹| * ((driftBound a x (ell + δ*q) : ℝ) + (driftBound a x ell : ℝ))
  let Ck := 4*|δ⁻¹|
  let C := Cd + Ck + 2*|q|
  let S := fun w => U w + (1+A) * W w + C
  refine ⟨S, (hU.add (hW.const_mul (1+A))).add (memLp_const C), ?_⟩
  filter_upwards [hUcap, hWcap] with w hu hw
  intro t ht
  have hW0 : 0 ≤ W w := (norm_nonneg _).trans (hw t ht)
  have hAW : 0 ≤ A * W w := by positivity
  have hCd : 0 ≤ Cd := by dsimp [Cd]; positivity
  have hCk : 0 ≤ Ck := by dsimp [Ck]; positivity
  have hQ := directionalQuotientDrift_norm_le_raw families θ ell δ p q hδ t w
  have hD₁ : ‖Dq t w‖ ≤ Cd := hQ
  have hV₀ : ‖variationRate families θ ell t w * V t w‖ ≤ A * W w := by
    rw [norm_mul]
    exact mul_le_mul (variationRate_norm_le families θ ell t w) (hw t ht) (norm_nonneg _) (by positivity)
  have hF : ‖q * variationSource families θ ell t w‖ ≤ 2*|q| := by
    rw [norm_mul, Real.norm_eq_abs q, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (variationSource_norm_le families θ ell t w) (abs_nonneg _)
  refine ⟨(norm_sub_le _ _).trans ?_, (norm_sub_le _ _).trans ?_, ?_⟩
  · change ‖Q t w‖ + ‖V t w‖ ≤ S w
    dsimp only [S, C]
    nlinarith only [hu t ht, hw t ht, hAW, hCd, hCk, abs_nonneg q]
  · change ‖Dq t w‖ + ‖variationRate families θ ell t w * V t w + q * variationSource families θ ell t w‖ ≤ S w
    have hh := norm_add_le (variationRate families θ ell t w * V t w) (q * variationSource families θ ell t w)
    dsimp only [S, C]
    linarith only [hD₁, hh, hV₀, hF, hCk, hW0, hU0 w]
  · intro j
    have hk : ‖Kq j t w‖ ≤ Ck := directionalQuotientNoise_norm_le_raw families θ ell δ p q j t w
    have hKv : ‖noise α j t w * V t w‖ ≤ W w := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (noise_bound α j t w)).trans (hw t ht)
    apply (norm_sub_le _ _).trans
    change ‖Kq j t w‖ + ‖noise α j t w * V t w‖ ≤ S w
    dsimp only [S, C]
    linarith only [hk, hKv, hCd, abs_nonneg q, hU0 w, hAW]

end SineBetaBKT.CanonicalPhaseFamily
