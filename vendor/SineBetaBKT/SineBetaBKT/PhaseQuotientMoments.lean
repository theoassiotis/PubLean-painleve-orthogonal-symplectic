module

public import SineBetaBKT.BoundedItoMoments
public import SineBetaBKT.PhaseDifferenceQuotient

/-! A priori moments for a single nonzero common-driver difference quotient.
The raw difference of the bounded phase coefficients is enough for this
initial integrability. The linear equation then gives bounds uniform in the
step size. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.ExponentialIto

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (θ ell δ p q : ℝ)

theorem directionalQuotientDrift_norm_le_raw (hδ : δ ≠ 0)
    (t : ℝ≥0) (w : ContinuousPairPath) :
    ‖directionalQuotientDrift families θ ell δ p q t w‖ ≤
      |δ⁻¹| * ((driftBound a x (ell + δ*q) : ℝ) + (driftBound a x ell : ℝ)) := by
  rw [directionalQuotientDrift_eq_scaled_difference families θ ell δ p q hδ 0,
    norm_mul, Real.norm_eq_abs δ⁻¹]
  gcongr
  apply (norm_sub_le _ _).trans
  exact add_le_add (drift_norm_le_bound _ _ _ _ _) (drift_norm_le_bound _ _ _ _ _)

theorem directionalQuotientNoise_norm_le_raw (j : Fin 2)
    (t : ℝ≥0) (w : ContinuousPairPath) :
    ‖directionalQuotientNoise families θ ell δ p q j t w‖ ≤ 4 * |δ⁻¹| := by
  rw [directionalQuotientNoise_eq_scaled_difference families θ ell δ p q j 0,
    norm_mul, Real.norm_eq_abs δ⁻¹, mul_comm 4]
  gcongr
  refine (norm_sub_le _ _).trans ?_
  have hv := diffusion_norm_le_two ![phasePath (families (θ + δ*p)) (ell + δ*q) t w, (0 : ℝ)] 0 j
  have hu := diffusion_norm_le_two ![phasePath (families θ) ell t w, (0 : ℝ)] 0 j
  linarith only [hv, hu]

/-- Every fixed nonzero difference quotient has finite natural moments, with
a bound uniform in elapsed time on each fixed finite horizon. -/
theorem directionalQuotient_fixed_step_moments (hδ : δ ≠ 0) (t T : ℝ≥0)
    (ht : t ≤ T) (n : ℕ) :
    Integrable (fun w => ‖directionalQuotient families θ ell δ p q t w‖ ^ n) P ∧
      (∫ w, ‖directionalQuotient families θ ell δ p q t w‖ ^ n ∂P) ≤
        (n.factorial : ℝ) * Real.exp (|p| + |δ⁻¹| *
          ((driftBound a x (ell + δ*q) : ℝ) + (driftBound a x ell : ℝ)) * (T : ℝ)) *
        (4 * Real.exp (2 * (4 * |δ⁻¹|)^2 * (T : ℝ))) := by
  let M := |δ⁻¹| * ((driftBound a x (ell + δ*q) : ℝ) + (driftBound a x ell : ℝ))
  let C : ℝ≥0 := ⟨4 * |δ⁻¹|, by positivity⟩
  let K := directionalQuotientNoise families θ ell δ p q
  let J j := continuousLocalIto (continuousDrivers_isBrownian P hB hC j)
    continuousPathFiltration (continuousDrivers_stronglyAdapted j)
    (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC j)
    (K j) (directionalQuotientNoise_adapted families θ ell δ p q j)
    (directionalQuotientNoise_continuous families θ ell δ p q j) t
  have hdom : ∀ᵐ w ∂P, ‖directionalQuotient families θ ell δ p q t w‖ ≤
      (|p| + M * (T : ℝ)) + ∑ j : Fin 2, ‖J j w‖ := by
    filter_upwards [directionalQuotient_equation families θ ell δ p q hδ] with w hw
    let d := ∫ r in Ioc (0 : ℝ) (t : ℝ),
      directionalQuotientDrift families θ ell δ p q r.toNNReal w
    have hd : ‖d‖ ≤ M * (t : ℝ) := by
      have h := norm_setIntegral_le_of_norm_le_const
        (f := fun r : ℝ => directionalQuotientDrift families θ ell δ p q r.toNNReal w)
        (μ := volume) (s := Ioc 0 (t : ℝ)) (C := M)
        (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
        (fun r _ => directionalQuotientDrift_norm_le_raw families θ ell δ p q hδ r.toNNReal w)
      rwa [Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero] at h
    have he : directionalQuotient families θ ell δ p q t w = p + d + ∑ j : Fin 2, J j w := hw t
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl (hd.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by positivity)))))
      (norm_sum_le _ _))
  have hm := bounded_ito_sum_natural_moment continuousDrivers (continuousDrivers_isBrownian P hB hC)
    continuousPathFiltration continuousDrivers_stronglyAdapted
    (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    K (directionalQuotientNoise_adapted families θ ell δ p q)
    (directionalQuotientNoise_continuous families θ ell δ p q) C
    (fun j => Eventually.of_forall fun w s => directionalQuotientNoise_norm_le_raw families θ ell δ p q j s w)
    t (directionalQuotient families θ ell δ p q t)
    ((directionalQuotient_adapted families θ ell δ p q).stronglyMeasurable (i := t)).aestronglyMeasurable
    (|p| + M * (T : ℝ)) hdom n
  have hC : (C : ℝ) = 4 * |δ⁻¹| := rfl
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [hC]
  gcongr

end SineBetaBKT.CanonicalPhaseFamily
