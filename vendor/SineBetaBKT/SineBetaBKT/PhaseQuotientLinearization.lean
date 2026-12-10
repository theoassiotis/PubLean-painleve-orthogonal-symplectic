module

public import SineBetaBKT.PhaseDifferenceQuotient
public import SineBetaBKT.PhaseJacobian

/-! Errors in replacing the exact common-driver secants by the coefficients
of the paper's first variational equations. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (θ ell : ℝ)

/-- State derivative of the drift along the unperturbed phase. -/
def variationRate (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  -a * Real.cos (phasePath (families θ) ell t w) - ell * Real.sin (phasePath (families θ) ell t w)

theorem variationRate_adapted : StronglyAdapted continuousPathFiltration (variationRate families θ ell) := by
  intro t
  have h := phasePath_adapted (families θ) ell t
  exact ((Real.continuous_cos.comp_stronglyMeasurable h).const_mul (-a)).sub
    ((Real.continuous_sin.comp_stronglyMeasurable h).const_mul ell)

theorem variationRate_continuous : ∀ᵐ w ∂P, Continuous (fun t => variationRate families θ ell t w) :=
  (phasePath_continuous (families θ) ell).mono fun _ h =>
    ((Real.continuous_cos.comp h).const_mul (-a)).sub ((Real.continuous_sin.comp h).const_mul ell)

theorem variationRate_norm_le (t : ℝ≥0) (w : ContinuousPairPath) :
    ‖variationRate families θ ell t w‖ ≤ |a| + |ell| := by
  apply (norm_sub_le _ _).trans
  simp only [norm_mul, norm_neg, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))

/-- Derivative of the drift with respect to the constant tilt coordinate. -/
def variationSource (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  Real.cos (phasePath (families θ) ell t w) - 1

theorem variationSource_adapted : StronglyAdapted continuousPathFiltration (variationSource families θ ell) :=
  fun t => (Real.continuous_cos.comp_stronglyMeasurable (phasePath_adapted (families θ) ell t)).sub
    stronglyMeasurable_const

theorem variationSource_continuous : ∀ᵐ w ∂P, Continuous (fun t => variationSource families θ ell t w) :=
  (phasePath_continuous (families θ) ell).mono fun _ h => (Real.continuous_cos.comp h).sub continuous_const

variable (δ p q : ℝ)

/-- Drift forcing in the error between a difference quotient and the first
variation with initial direction `p` and tilt direction `q`. -/
def quotientDriftError (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  directionalQuotientDrift families θ ell δ p q t w -
    variationRate families θ ell t w * directionalQuotient families θ ell δ p q t w -
    q * variationSource families θ ell t w

/-- Diffusion forcing in the error between a difference quotient and the
first variation. -/
def quotientNoiseError (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  directionalQuotientNoise families θ ell δ p q j t w -
    PhaseJacobian.noise (phasePath (families θ) ell) j t w * directionalQuotient families θ ell δ p q t w

theorem quotientDriftError_norm_le (hδ : δ ≠ 0) (t : ℝ≥0) (w : ContinuousPairPath) :
    ‖quotientDriftError families θ ell δ p q t w‖ ≤ |δ| *
      ((|a| + |ell|) * ‖directionalQuotient families θ ell δ p q t w‖ ^ 2 +
        |q| * ‖directionalQuotient families θ ell δ p q t w‖) := by
  let u := phasePath (families θ) ell t w
  let v := phasePath (families (θ + δ*p)) (ell + δ*q) t w
  let D := drift a x (ell + δ*q) ![v, 0] 0 - drift a x ell ![u, 0] 0
  have he : quotientDriftError families θ ell δ p q t w =
      δ⁻¹ * (D - (-a * Real.cos u - ell * Real.sin u) * (v-u) - (δ*q) * (Real.cos u-1)) := by
    rw [quotientDriftError, directionalQuotientDrift_eq_scaled_difference families θ ell δ p q hδ 0]
    change δ⁻¹ * D - (-a * Real.cos u - ell * Real.sin u) * (δ⁻¹ * (v-u)) - q * (Real.cos u-1) = _
    field_simp
  have hn : ‖v-u‖ = |δ| * ‖directionalQuotient families θ ell δ p q t w‖ := by
    change ‖v-u‖ = |δ| * ‖δ⁻¹ * (v-u)‖
    rw [norm_mul, Real.norm_eq_abs δ⁻¹, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hδ), one_mul]
  rw [he, norm_mul, Real.norm_eq_abs δ⁻¹]
  refine (mul_le_mul_of_nonneg_left (phase_tilt_drift_linearization a x ell (δ*q) 0 u v)
    (abs_nonneg δ⁻¹)).trans_eq ?_
  rw [hn, abs_mul, abs_inv]
  field_simp [abs_ne_zero.mpr hδ]

theorem quotientNoiseError_norm_le (hδ : δ ≠ 0) (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) :
    ‖quotientNoiseError families θ ell δ p q j t w‖ ≤
      |δ| * ‖directionalQuotient families θ ell δ p q t w‖ ^ 2 := by
  let u := phasePath (families θ) ell t w
  let v := phasePath (families (θ + δ*p)) (ell + δ*q) t w
  let K := diffusion ![v, (0 : ℝ)] 0 j - diffusion ![u, (0 : ℝ)] 0 j
  have he : quotientNoiseError families θ ell δ p q j t w =
      δ⁻¹ * (K - (if j = 0 then -Real.sin u else Real.cos u) * (v-u)) := by
    rw [quotientNoiseError, directionalQuotientNoise_eq_scaled_difference families θ ell δ p q j 0]
    change δ⁻¹ * K - (if j = 0 then -Real.sin u else Real.cos u) * (δ⁻¹ * (v-u)) = _
    ring
  have hn : ‖v-u‖ = |δ| * ‖directionalQuotient families θ ell δ p q t w‖ := by
    change ‖v-u‖ = |δ| * ‖δ⁻¹ * (v-u)‖
    rw [norm_mul, Real.norm_eq_abs δ⁻¹, abs_inv, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hδ), one_mul]
  rw [he, norm_mul, Real.norm_eq_abs δ⁻¹]
  refine (mul_le_mul_of_nonneg_left (phase_diffusion_linearization 0 u v j)
    (abs_nonneg δ⁻¹)).trans_eq ?_
  rw [hn, abs_inv]
  field_simp [abs_ne_zero.mpr hδ]

end SineBetaBKT.CanonicalPhaseFamily
