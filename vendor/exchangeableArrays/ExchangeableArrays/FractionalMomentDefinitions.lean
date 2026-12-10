import ExchangeableArrays.SectionFourSecondMoments
import DistinguishedPainleve.Section2Positivity
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! The differential operator in Corollary 1.13 and its right endpoint.
Each regularized difference is the expectation of a nonnegative cosine kernel. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace ExchangeableArrays

noncomputable section

/-- The differential operator of Corollary 1.13 at positive time. -/
def fractionalMomentOperator (s : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (4*(s : ℂ)^2+2)/(t : ℂ)^2 * iteratedDeriv 2 f t -
    12*(s : ℂ)^2/(t : ℂ)^3 * deriv f t - 2/(t : ℂ)^2 * f t

/-- The real part of the operator applied to the limiting characteristic.
At zero its value is the right limit supplied by Corollary 1.12. -/
def fractionalSecondPowerDensity (s : ℕ) (t : ℝ) : ℝ :=
  if t = 0 then (limitingSecondPowerFourier (s : ℝ) (Nat.cast_nonneg s) 2 0).re
  else (fractionalMomentOperator (s : ℝ) (Proposal.limitPhi (s : ℝ) (Nat.cast_nonneg s)) t).re

/-- The numerator in the fractional-moment integral. -/
def fractionalMomentDifference (s : ℕ) (t : ℝ) : ℝ :=
  fractionalSecondPowerDensity s 0 - fractionalSecondPowerDensity s t

/-- The nonnegative moment on the left of Corollary 1.13. -/
def fractionalSecondPowerMoment (s : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ C, ENNReal.ofReal (|Proposal.q 1 C| ^ p * Proposal.q 2 C ^ 2)
    ∂(Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure

/-- The nonnegative time integral in Corollary 1.13, before the scalar constant. -/
def fractionalSecondPowerIntegral (s : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (fractionalMomentDifference s t / t^(p+1))

theorem fractionalSecondPowerDensity_eq_fourier_re (s : ℕ) (hs : 2 ≤ s) {t : ℝ}
    (ht : 0 ≤ t) :
    fractionalSecondPowerDensity s t =
      (limitingSecondPowerFourier (s : ℝ) (Nat.cast_nonneg s) 2 t).re := by
  rcases ht.eq_or_lt with he | hp
  · subst t
    simp [fractionalSecondPowerDensity]
  have hS : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h := limitingSecondPowerSqFourier_eq (s : ℝ) (Nat.cast_nonneg s) (by linarith) t hp
  rw [fractionalSecondPowerDensity, ite_eq_right hp.ne', h]
  rfl

theorem tendsto_fractionalSecondPowerDensity_from_right (s : ℕ) (hs : 2 ≤ s) :
    Tendsto (fractionalSecondPowerDensity s) (𝓝[>] (0 : ℝ))
      (𝓝 (fractionalSecondPowerDensity s 0)) := by
  have hS : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have h := (limitingSecondPowerSqFourier_representsFromRight
    (s : ℝ) (Nat.cast_nonneg s) (by linarith)).2
  have hRe := Complex.continuous_re.continuousAt.tendsto.comp h
  change Tendsto (fun t => (fractionalMomentOperator (s : ℝ)
    (Proposal.limitPhi (s : ℝ) (Nat.cast_nonneg s)) t).re) _
    (𝓝 ((limitingSecondPowerFourier (s : ℝ) (Nat.cast_nonneg s) 2 0).re)) at hRe
  rw [fractionalSecondPowerDensity_eq_fourier_re s hs le_rfl]
  refine hRe.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (ite_eq_right (ne_of_gt (mem_Ioi.mp ht))).symm

theorem measurable_proposal_q (r : ℕ) : Measurable (Proposal.q r) := by
  change Measurable (fun C => Proposal.q r C)
  simp_rw [proposal_q_eq_configurationQ]
  exact measurable_configurationQ r

private theorem integrable_secondPowerFourier_integrand (s : ℕ) (hs : 2 ≤ s) (t : ℝ) :
    Integrable (fun C => Proposal.fourierPhase t (Proposal.q 1 C) * (Proposal.q 2 C : ℂ)^2)
      (Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure := by
  have hN : 0 < Proposal.totalMultiplicity (fun _ : Fin 1 => 2) := by
    simp [Proposal.totalMultiplicity]
  have hS : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hW : (Proposal.weightedDegree (fun _ : Fin 1 => 2) : ℝ) < 2*(s : ℝ)+1 := by
    norm_num [Proposal.weightedDegree, Proposal.order]
    linarith
  have h := (tendsto_proposal_shiftedFiniteMoment_div_power
    (fun _ : Fin 1 => 2) hN (s : ℝ) (Nat.cast_nonneg s) hW t).1
  have he : Proposal.limitObservable (fun _ : Fin 1 => 2) t =
      fun C => Proposal.fourierPhase t (Proposal.q 1 C) * (Proposal.q 2 C : ℂ)^2 := by
    funext C
    simp [Proposal.limitObservable, Proposal.order]
  rwa [he] at h

private theorem fourierPhase_re (t y : ℝ) :
    (Proposal.fourierPhase t y).re = Real.cos (t*y) := by
  have h : -Complex.I * (t : ℂ) * (y : ℂ) = ((-(t*y) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [Proposal.fourierPhase, h, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private theorem secondPowerFourier_integrand_re (t : ℝ) (C : JointMoments.Configuration) :
    (Proposal.fourierPhase t (Proposal.q 1 C) * (Proposal.q 2 C : ℂ)^2).re =
      Real.cos (t*Proposal.q 1 C) * Proposal.q 2 C ^ 2 := by
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.ofReal_re, fourierPhase_re]

private theorem integrable_cos_secondPower (s : ℕ) (hs : 2 ≤ s) (t : ℝ) :
    Integrable (fun C => Real.cos (t*Proposal.q 1 C) * Proposal.q 2 C ^ 2)
      (Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure := by
  have h := (integrable_secondPowerFourier_integrand s hs t).re
  change Integrable (fun C =>
    (Proposal.fourierPhase t (Proposal.q 1 C) * (Proposal.q 2 C : ℂ)^2).re) _ at h
  simpa only [secondPowerFourier_integrand_re] using h

theorem integrable_fractionalMomentCosineDifference (s : ℕ) (hs : 2 ≤ s) (t : ℝ) :
    Integrable (fun C => (1-Real.cos (t*Proposal.q 1 C)) * Proposal.q 2 C ^ 2)
      (Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure := by
  have h := (integrable_cos_secondPower s hs 0).sub (integrable_cos_secondPower s hs t)
  convert h using 1
  funext C
  simp [Pi.sub_apply, sub_mul]

private theorem fractionalSecondPowerDensity_eq_cos_integral (s : ℕ) (hs : 2 ≤ s)
    (u : ℝ) (hu : 0 ≤ u) :
    fractionalSecondPowerDensity s u =
      ∫ C, Real.cos (u*Proposal.q 1 C) * Proposal.q 2 C ^ 2
        ∂(Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure := by
  rw [fractionalSecondPowerDensity_eq_fourier_re s hs hu, limitingSecondPowerFourier]
  calc
    _ = (∫ C, (Proposal.fourierPhase u (Proposal.q 1 C) * (Proposal.q 2 C : ℂ)^2).re
        ∂(Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure) :=
      (integral_re (integrable_secondPowerFourier_integrand s hs u)).symm
    _ = _ := integral_congr_ae (ae_of_all _ (secondPowerFourier_integrand_re u))

theorem fractionalMomentDifference_eq_cosine_integral (s : ℕ) (hs : 2 ≤ s) {t : ℝ}
    (ht : 0 ≤ t) :
    fractionalMomentDifference s t =
      ∫ C, (1-Real.cos (t*Proposal.q 1 C)) * Proposal.q 2 C ^ 2
        ∂(Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure := by
  let h := fractionalSecondPowerDensity_eq_cos_integral s hs
  rw [fractionalMomentDifference, h 0 le_rfl, h t ht,
    ← integral_sub (integrable_cos_secondPower s hs 0) (integrable_cos_secondPower s hs t)]
  simp only [zero_mul, Real.cos_zero, ← sub_mul]

theorem fractionalMomentDifference_eq_cosine_lintegral (s : ℕ) (hs : 2 ≤ s) {t : ℝ}
    (ht : 0 ≤ t) :
    ENNReal.ofReal (fractionalMomentDifference s t) =
      ∫⁻ C, ENNReal.ofReal ((1-Real.cos (t*Proposal.q 1 C)) * Proposal.q 2 C ^ 2)
        ∂(Proposal.pointLaw (s : ℝ) (Nat.cast_nonneg s)).toMeasure := by
  rw [fractionalMomentDifference_eq_cosine_integral s hs ht]
  exact ofReal_integral_eq_lintegral_ofReal (integrable_fractionalMomentCosineDifference s hs t)
    (ae_of_all _ fun C => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))

theorem fractionalMomentDifference_nonneg (s : ℕ) (hs : 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ fractionalMomentDifference s t := by
  rw [fractionalMomentDifference_eq_cosine_integral s hs ht]
  exact integral_nonneg fun C => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)

theorem fractionalMomentDifference_le (s : ℕ) (hs : 2 ≤ s) {t : ℝ} (ht : 0 ≤ t) :
    fractionalMomentDifference s t ≤ 2 * fractionalSecondPowerDensity s 0 := by
  rw [fractionalMomentDifference_eq_cosine_integral s hs ht,
    fractionalSecondPowerDensity_eq_cos_integral s hs 0 le_rfl]
  simp only [zero_mul, Real.cos_zero, one_mul]
  rw [← integral_const_mul]
  apply integral_mono (integrable_fractionalMomentCosineDifference s hs t)
  · have hi := integrable_cos_secondPower s hs 0
    simpa only [zero_mul, Real.cos_zero, one_mul] using hi.const_mul 2
  · intro C
    exact mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (t*Proposal.q 1 C)])
      (sq_nonneg _)

theorem measurable_fractionalMomentDifference (s : ℕ) : Measurable (fractionalMomentDifference s) := by
  unfold fractionalMomentDifference
  apply measurable_const.sub
  unfold fractionalSecondPowerDensity
  apply Measurable.ite (measurableSet_singleton _) measurable_const
  unfold fractionalMomentOperator
  let f := Proposal.limitPhi (s : ℝ) (Nat.cast_nonneg s)
  have h0 : Measurable f := by
    change Measurable (Proposal.limitPhi (s : ℝ) (Nat.cast_nonneg s))
    rw [proposal_limitPhi_eq_distinguishedPhi]
    exact (DistinguishedPainleve.continuous_phi _ _).measurable.comp (by fun_prop)
  have h1 : Measurable (deriv f) := measurable_deriv _
  have h2 : Measurable (iteratedDeriv 2 f) := by
    rw [show (2 : ℕ) = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    exact measurable_deriv _
  change Measurable (fun t : ℝ => ((4*((s : ℝ) : ℂ)^2+2)/(t : ℂ)^2 *
    iteratedDeriv 2 f t - 12*((s : ℝ) : ℂ)^2/(t : ℂ)^3 * deriv f t -
    2/(t : ℂ)^2 * f t).re)
  fun_prop

end
end ExchangeableArrays
