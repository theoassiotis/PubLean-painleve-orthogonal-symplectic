import PainleveOrthogonalSymplectic.Theorem15
import SymplecticOrthogonal.BesselKernelFirstMean
import Mathlib.Tactic

/-! Positive-shape right endpoint slope of the canonical Bessel sigma. -/

open Filter MeasureTheory Set SymplecticOrthogonal
open scoped Topology ENNReal

set_option autoImplicit false

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem tendsto_weighted_laplace_zero_right {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y w : Ω → ℝ} (hY : Measurable Y)
    (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hw : Integrable w μ) :
    Tendsto (fun z : ℝ => ∫ ω, Real.exp (-z * Y ω) * w ω ∂μ) (𝓝[>] 0)
      (𝓝 (∫ ω, w ω ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ω => ‖w ω‖)
  · exact Eventually.of_forall fun z =>
      ((hY.const_mul (-z)).exp).aestronglyMeasurable.mul hw.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz₀ : 0 < z := hz
    filter_upwards [hY₀] with ω hω
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz₀.le) hω)
  · exact hw.norm
  · exact ae_of_all _ fun ω => by
      have h := (show Continuous (fun z : ℝ => Real.exp (-z * Y ω) * w ω) by
        fun_prop).tendsto (0 : ℝ)
      simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
        h.mono_left nhdsWithin_le_nhds

/-- A finite first mean determines the right slope of the scaled logarithmic
derivative of a nonnegative variable's Laplace transform. -/
theorem tendsto_laplaceLogSigma_div_right {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hI : Integrable Y μ) :
    Tendsto (fun z => laplaceLogSigma (laplace μ Y) z / z) (𝓝[>] 0)
      (𝓝 (-(∫ ω, Y ω ∂μ))) := by
  have hnum := tendsto_weighted_laplace_zero_right hY hY₀ hI
  have hden := tendsto_weighted_laplace_zero_right hY hY₀ (integrable_const (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at hden
  have hlim := hnum.neg.div hden (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz₀ : 0 < z := hz
  have hL : AnalyticAt ℝ (laplace μ Y) z ∧ 0 < laplace μ Y z :=
    analyticAt_positiveLaplace hY hY₀ hz₀
  have hd := iteratedDeriv_laplace hY hY₀ 1 hz₀
  simp only [iteratedDeriv_one, pow_one, neg_one_mul] at hd
  rw [laplaceLogSigma, mul_div_cancel_left₀ _ hz₀.ne']
  change -(∫ ω, Real.exp (-z * Y ω) * Y ω ∂μ) / laplace μ Y z =
    deriv (fun u => Real.log (laplace μ Y u)) z
  have hlog : deriv (fun u => Real.log (laplace μ Y u)) z =
      deriv (laplace μ Y) z / laplace μ Y z :=
    deriv.log hL.1.differentiableAt hL.2.ne'
  rw [hlog, hd]
  congr 1
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ω => mul_comm _ _

/-- The checked inverse first mean gives the corrected limit-statistic mean. -/
theorem integrable_limitStatistic_and_mean {a : ℝ} (ha : 0 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) :
    Integrable limitStatistic ν.toMeasure ∧
      (∫ ω, limitStatistic ω ∂ν.toMeasure) = (1 + 2 * a) / (2 * a) := by
  have hmeas : Measurable (fun ω => infinitePowerSumENNReal 1 (besselPoint ω)) :=
    (measurable_infinitePowerSumENNReal 1).comp measurable_besselPoint
  have hmean := bessel_firstInverseMean a ν ha hν
  have hfinite : (∫⁻ ω, infinitePowerSumENNReal 1 (besselPoint ω) ∂ν.toMeasure) ≠ ∞ := by
    rw [hmean]
    exact ENNReal.ofReal_ne_top
  have hI : Integrable (besselPowerSum 1) ν.toMeasure :=
    integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hfinite
  have hmean' : (∫ ω, besselPowerSum 1 ω ∂ν.toMeasure) = 1 / a := by
    change (∫ ω, (infinitePowerSumENNReal 1 (besselPoint ω)).toReal ∂ν.toMeasure) = _
    rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hfinite), hmean,
      ENNReal.toReal_ofReal (by positivity)]
  have hstat : limitStatistic = fun ω => 1 + besselPowerSum 1 ω / 2 := by
    funext ω
    unfold limitStatistic standardBesselInverseSum
    ring
  rw [hstat]
  refine ⟨(integrable_const _).add (hI.div_const 2), ?_⟩
  rw [integral_add (integrable_const _) (hI.div_const 2), integral_div, hmean']
  simp only [integral_const, probReal_univ, one_smul]
  field_simp [ha.ne']
  ring

theorem tendsto_besselLimitSigma_div_right {a : ℝ} (ha : 0 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) :
    Tendsto (fun z => besselLimitSigma ν z / z) (𝓝[>] 0)
      (𝓝 (-(1 + 2 * a) / (2 * a))) := by
  have h := tendsto_laplaceLogSigma_div_right (μ := ν.toMeasure) measurable_limitStatistic
    (ae_of_all _ fun ω => zero_le_one.trans (one_le_limitStatistic ω))
    (integrable_limitStatistic_and_mean ha hν).1
  rw [(integrable_limitStatistic_and_mean ha hν).2] at h
  rw [besselLimitSigma_eq_laplaceLogSigma]
  change Tendsto (fun z => laplaceLogSigma (laplace ν.toMeasure limitStatistic) z / z)
    (𝓝[>] 0) (𝓝 (-(1 + 2 * a) / (2 * a)))
  simpa only [neg_div] using h

/-- The positive-shape boundary slope in Proposition 1.10, in the corrected scale. -/
theorem tendsto_canonicalBesselSigma_div_right {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z => canonicalBesselSigma a z / z) (𝓝[>] 0)
      (𝓝 (-(1 + 2 * a) / (2 * a))) := by
  obtain ⟨ν, hν⟩ := bessel_lawExists a (by linarith)
  rw [canonicalBesselSigma_eq (by linarith) hν]
  exact tendsto_besselLimitSigma_div_right ha hν

theorem tendsto_canonicalBesselSigma_zero_right {a : ℝ} (ha : 0 < a) :
    Tendsto (canonicalBesselSigma a) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_canonicalBesselSigma_div_right ha).mul
    (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact div_mul_cancel₀ _ (ne_of_gt hz)

private theorem tendsto_laplaceLogSigma_zero_right_without_mean
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y : Ω → ℝ} (hY : Measurable Y) (hY₀ : ∀ᵐ ω ∂μ, 0 ≤ Y ω) :
    Tendsto (laplaceLogSigma (laplace μ Y)) (𝓝[>] 0) (𝓝 0) := by
  have hnum : Tendsto (fun z : ℝ => ∫ ω, (z * Y ω) * Real.exp (-z * Y ω) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun z =>
        ((hY.const_mul z).mul ((hY.const_mul (-z)).exp)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz₀ : 0 < z := hz
      filter_upwards [hY₀] with ω hω
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hz₀.le hω) (Real.exp_nonneg _))]
      have h := mul_le_mul_of_nonneg_right
        (show z * Y ω ≤ Real.exp (z * Y ω) by linarith [Real.add_one_le_exp (z * Y ω)])
        (Real.exp_nonneg (-(z * Y ω)))
      simpa only [neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] using h
    · exact integrable_const _
    · exact ae_of_all _ fun ω => by
        have h := (show Continuous (fun z : ℝ => (z * Y ω) * Real.exp (-z * Y ω)) by
          fun_prop).tendsto (0 : ℝ)
        simpa only [zero_mul] using h.mono_left nhdsWithin_le_nhds
  simp only [integral_zero] at hnum
  have hden := tendsto_weighted_laplace_zero_right hY hY₀ (integrable_const (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at hden
  have hlim := hnum.neg.div hden (by norm_num : (1 : ℝ) ≠ 0)
  simp only [neg_zero, zero_div] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz₀ : 0 < z := hz
  have hL : AnalyticAt ℝ (laplace μ Y) z ∧ 0 < laplace μ Y z :=
    analyticAt_positiveLaplace hY hY₀ hz₀
  have hlog : deriv (fun u => Real.log (laplace μ Y u)) z =
      deriv (laplace μ Y) z / laplace μ Y z :=
    deriv.log hL.1.differentiableAt hL.2.ne'
  have hd := iteratedDeriv_laplace hY hY₀ 1 hz₀
  simp only [iteratedDeriv_one, pow_one, neg_one_mul] at hd
  change -(∫ ω, (z * Y ω) * Real.exp (-z * Y ω) ∂μ) / laplace μ Y z =
    z * deriv (fun u => Real.log (laplace μ Y u)) z
  rw [hlog, hd]
  have hscale : (∫ ω, (z * Y ω) * Real.exp (-z * Y ω) ∂μ) =
      z * ∫ ω, Y ω * Real.exp (-z * Y ω) ∂μ := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun ω => mul_assoc _ _ _
  rw [hscale]
  ring

/-- The canonical Bessel sigma tends to zero throughout the full admissible
shape range, without a finite inverse first moment. -/
theorem tendsto_canonicalBesselSigma_zero_right_all {a : ℝ} (ha : -1 < a) :
    Tendsto (canonicalBesselSigma a) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ν, hν⟩ := bessel_lawExists a ha
  rw [canonicalBesselSigma_eq ha hν, besselLimitSigma_eq_laplaceLogSigma]
  exact tendsto_laplaceLogSigma_zero_right_without_mean (μ := ν.toMeasure)
    measurable_limitStatistic (ae_of_all _ fun ω => zero_le_one.trans (one_le_limitStatistic ω))

end
end PainleveOrthogonalSymplectic
