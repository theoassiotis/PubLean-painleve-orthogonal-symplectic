module

public import PainleveOrthogonalSymplectic.Statements
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! Absolute convergence and analytic decomposition of the origin Cauchy factor. -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The density in (30) after replacing the negative variable by its opposite. -/
def rhOriginPositiveDensity (a x v : ℝ) : ℝ :=
  v ^ a * Real.exp (-v - 2 * x / v)

/-- The density remaining after removing the regular exponential on the cutoff interval. -/
def rhOriginCutoffDensity (a x v : ℝ) : ℝ :=
  v ^ a * Real.exp (-(2 * x / v))

theorem measurable_rhOriginPositiveDensity (a x : ℝ) :
    Measurable (rhOriginPositiveDensity a x) := by
  unfold rhOriginPositiveDensity
  exact (measurable_id.pow_const a).mul
    ((measurable_id.neg.sub (measurable_const.div measurable_id)).exp)

theorem measurable_rhOriginCutoffDensity (a x : ℝ) : Measurable (rhOriginCutoffDensity a x) := by
  unfold rhOriginCutoffDensity
  exact (measurable_id.pow_const a).mul ((measurable_const.div measurable_id).neg.exp)

theorem integrableOn_rhOriginPositiveDensity {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) :
    IntegrableOn (rhOriginPositiveDensity a x) (Ioi 0) := by
  have hI : IntegrableOn (fun v : ℝ => Real.exp (-v) * v ^ a) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using
      (Real.GammaIntegral_convergent (s := a + 1) (by linarith))
  refine hI.mono' (measurable_rhOriginPositiveDensity a x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  have hv' : 0 < v := hv
  unfold rhOriginPositiveDensity
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv'.le _) (Real.exp_nonneg _)), mul_comm (v ^ a)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hv'.le _)
  exact Real.exp_le_exp.mpr (sub_le_self _ (div_nonneg (by positivity) hv'.le))

theorem integrableOn_rhOriginCutoffDensity {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) :
    IntegrableOn (rhOriginCutoffDensity a x) (Ioc 0 1) := by
  have hI : IntegrableOn (fun v : ℝ => v ^ a) (Ioc 0 1) :=
    (intervalIntegral.intervalIntegrable_rpow' ha).1
  refine hI.mono' (measurable_rhOriginCutoffDensity a x).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
  unfold rhOriginCutoffDensity
  have hp := Real.rpow_nonneg hv.1.le a
  rw [Real.norm_of_nonneg (mul_nonneg hp (Real.exp_nonneg _))]
  exact mul_le_of_le_one_right hp (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (by positivity) hv.1.le)))

private theorem cauchyDenom_separated {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    ∃ d > (0 : ℝ), ∀ v ≥ (0 : ℝ), d ≤ ‖(v : ℂ) + ξ‖ := by
  rcases Complex.mem_slitPlane_iff.mp hξ with hre | him
  · refine ⟨ξ.re, hre, fun v hv => ?_⟩
    have h := Complex.abs_re_le_norm ((v : ℂ) + ξ)
    rw [Complex.add_re, Complex.ofReal_re, abs_of_nonneg (add_nonneg hv hre.le)] at h
    linarith
  · refine ⟨|ξ.im|, abs_pos.mpr him, fun v _ => ?_⟩
    simpa only [Complex.add_im, Complex.ofReal_im, zero_add] using
      Complex.abs_im_le_norm ((v : ℂ) + ξ)

private theorem integrable_weight_div_add {μ : Measure ℝ} {w : ℝ → ℂ} (hw : Integrable w μ)
    {d : ℝ} (hd : 0 < d) {ξ : ℂ} (hsep : ∀ᵐ (v : ℝ) ∂μ, d ≤ ‖(v : ℂ) + ξ‖) :
    Integrable (fun v : ℝ => w v / ((v : ℂ) + ξ)) μ := by
  have hM : Measurable (fun v : ℝ => (v : ℂ) + ξ) := Complex.continuous_ofReal.measurable.add_const _
  refine (hw.norm.div_const d).mono' (hw.1.aemeasurable.div hM.aemeasurable).aestronglyMeasurable ?_
  filter_upwards [hsep] with v hv
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hd hv

private theorem hasDerivAt_integral_weight_div_add {μ : Measure ℝ} {w : ℝ → ℂ} (hw : Integrable w μ)
    {d : ℝ} (hd : 0 < d) {ξ : ℂ} (hsep : ∀ᵐ (v : ℝ) ∂μ, d ≤ ‖(v : ℂ) + ξ‖) :
    HasDerivAt (fun ζ : ℂ => ∫ v : ℝ, w v / ((v : ℂ) + ζ) ∂μ)
      (∫ v : ℝ, -(w v) / ((v : ℂ) + ξ) ^ 2 ∂μ) ξ := by
  have hH : 0 < d / 2 := half_pos hd
  let F (ζ : ℂ) (v : ℝ) := w v / ((v : ℂ) + ζ)
  let F' (ζ : ℂ) (v : ℝ) := -(w v) / ((v : ℂ) + ζ) ^ 2
  let B (v : ℝ) := ‖w v‖ / (d / 2) ^ 2
  have hM (ζ : ℂ) : Measurable (fun v : ℝ => (v : ℂ) + ζ) :=
    Complex.continuous_ofReal.measurable.add_const _
  have hball : ∀ᵐ (v : ℝ) ∂μ, ∀ ζ ∈ Metric.ball ξ (d / 2), d / 2 ≤ ‖(v : ℂ) + ζ‖ := by
    filter_upwards [hsep] with v hv ζ hζ
    have hdist := Metric.mem_ball.mp hζ
    rw [dist_eq_norm] at hdist
    have ht := norm_add_le ((v : ℂ) + ζ) (ξ - ζ)
    rw [show (v : ℂ) + ζ + (ξ - ζ) = (v : ℂ) + ξ by ring, norm_sub_rev] at ht
    linarith
  have hDeriv : ∀ᵐ v ∂μ, ∀ ζ ∈ Metric.ball ξ (d / 2), HasDerivAt (F · v) (F' ζ v) ζ := by
    filter_upwards [hball] with v hv ζ hζ
    have hne : (v : ℂ) + ζ ≠ 0 := norm_pos_iff.mp (hH.trans_le (hv ζ hζ))
    simpa [F, F'] using (hasDerivAt_const ζ (w v)).fun_div ((hasDerivAt_id ζ).const_add (v : ℂ)) hne
  have hbound : ∀ᵐ v ∂μ, ∀ ζ ∈ Metric.ball ξ (d / 2), ‖F' ζ v‖ ≤ B v := by
    filter_upwards [hball] with v hv ζ hζ
    dsimp only [F', B]
    rw [norm_div, norm_neg, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hH)
      (pow_le_pow_left₀ hH.le (hv ζ hζ) 2)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ξ hH)
    (Eventually.of_forall fun ζ => (hw.1.aemeasurable.div (hM ζ).aemeasurable).aestronglyMeasurable)
    (integrable_weight_div_add hw hd hsep)
    (hw.1.aemeasurable.neg.div ((hM ξ).pow_const (2 : ℕ)).aemeasurable).aestronglyMeasurable
    hbound (hw.norm.div_const _) hDeriv).2

/-- The unnormalized Cauchy integral on positive variables. -/
def rhOriginPositiveIntegral (a x : ℝ) (ξ : ℂ) : ℂ :=
  ∫ v : ℝ in Ioi 0, (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ)

theorem integrableOn_rhOriginPositiveCauchy {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    IntegrableOn (fun v : ℝ => (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ)) (Ioi 0) := by
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hξ
  apply integrable_weight_div_add (integrableOn_rhOriginPositiveDensity ha hx).ofReal hd
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  exact hsep v (le_of_lt hv)

theorem analyticOnNhd_rhOriginPositiveIntegral {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) :
    AnalyticOnNhd ℂ (rhOriginPositiveIntegral a x) Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro ξ hξ
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hξ
  have hw : IntegrableOn (fun v : ℝ => (rhOriginPositiveDensity a x v : ℂ)) (Ioi 0) :=
    (integrableOn_rhOriginPositiveDensity ha hx).ofReal
  have hbound : ∀ᵐ (v : ℝ) ∂volume.restrict (Ioi (0 : ℝ)), d ≤ ‖(v : ℂ) + ξ‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact hsep v (le_of_lt hv)
  exact (hasDerivAt_integral_weight_div_add hw hd hbound).differentiableAt.differentiableWithinAt

private theorem reflect_rhOrigin_integrand (a x v : ℝ) (ξ : ℂ) :
    ((Real.rpow (-(-v)) a * Real.exp (-v + 2 * x / (-v)) : ℝ) : ℂ) /
        (((-v : ℝ) : ℂ) - ξ) = -((rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ)) := by
  unfold rhOriginPositiveDensity
  rw [neg_neg, div_neg, ← sub_eq_add_neg, Complex.ofReal_neg,
    show -(v : ℂ) - ξ = -((v : ℂ) + ξ) by ring, div_neg]
  rfl

theorem integrableOn_rhOriginCauchyIntegrand {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    IntegrableOn (fun u : ℝ => ((Real.rpow (-u) a * Real.exp (u + 2 * x / u) : ℝ) : ℂ) /
      ((u : ℂ) - ξ)) (Iio 0) := by
  have hp := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding).mpr (integrableOn_rhOriginPositiveCauchy ha hx hξ).neg
  rw [show (fun u : ℝ => -u) ⁻¹' Ioi (0 : ℝ) = Iio 0 by ext u; simp] at hp
  refine hp.congr_fun (fun u _ => ?_) measurableSet_Iio
  simp only [Function.comp_apply, Pi.neg_apply]
  simpa only [neg_neg] using (reflect_rhOrigin_integrand a x (-u) ξ).symm

/-- The sign from the denominator in (30) after reflecting the integration variable. -/
theorem rhOriginCauchy_eq_positiveIntegral (a x : ℝ) (ξ : ℂ) :
    rhOriginCauchy a x ξ = -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I)) *
      rhOriginPositiveIntegral a x ξ := by
  unfold rhOriginCauchy rhOriginPositiveIntegral
  let F (u : ℝ) := ((Real.rpow (-u) a * Real.exp (u + 2 * x / u) : ℝ) : ℂ) / ((u : ℂ) - ξ)
  have h := integral_comp_neg_Ioi (0 : ℝ) F
  rw [neg_zero, integral_Iic_eq_integral_Iio] at h
  change Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I) * (∫ u in Iio 0, F u) = _
  rw [← h]
  have hF (v : ℝ) : F (-v) = -((rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ)) :=
    reflect_rhOrigin_integrand a x v ξ
  simp_rw [hF, integral_neg]
  ring

theorem analyticOnNhd_rhOriginCauchy {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) :
    AnalyticOnNhd ℂ (rhOriginCauchy a x) Complex.slitPlane := by
  intro ξ hξ
  have h : AnalyticAt ℂ (fun ζ : ℂ =>
      -(Complex.exp (-ζ) / (2 * (Real.pi : ℂ) * Complex.I))) ξ := by fun_prop
  exact (h.mul (analyticOnNhd_rhOriginPositiveIntegral ha hx ξ hξ)).congr
    (Eventually.of_forall fun ζ => (rhOriginCauchy_eq_positiveIntegral a x ζ).symm)

/-- The removable quotient `(exp(-w)-1)/w`, taking its derivative value at zero. -/
def expNegDividedDifference (w : ℂ) : ℂ := dslope (fun z : ℂ => Complex.exp (-z)) 0 w

theorem expNegDividedDifference_eq {w : ℂ} (hw : w ≠ 0) :
    expNegDividedDifference w = (Complex.exp (-w) - 1) / w := by
  rw [expNegDividedDifference, dslope_of_ne _ hw, slope]
  simp only [neg_zero, Complex.exp_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm, vsub_eq_sub]

theorem expNegDividedDifference_zero : expNegDividedDifference 0 = -1 := by
  rw [expNegDividedDifference, dslope_same]
  have h := ((hasDerivAt_neg' (0 : ℂ)).cexp).deriv
  simpa only [neg_zero, Complex.exp_zero, one_mul, mul_one] using h

theorem analyticAt_expNegDividedDifference (z : ℂ) : AnalyticAt ℂ expNegDividedDifference z := by
  have hf (w : ℂ) : AnalyticAt ℂ (fun ζ : ℂ => Complex.exp (-ζ)) w := by fun_prop
  have h0 : AnalyticAt ℂ expNegDividedDifference 0 := by
    obtain ⟨p, hp⟩ := hf 0
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  have hd : Differentiable ℂ expNegDividedDifference := by
    intro w
    by_cases hw : w = 0
    · rw [hw]
      exact h0.differentiableAt
    · exact (differentiableAt_dslope_of_ne hw).mpr ((hf w).differentiableAt)
  exact (hd.differentiableOn.analyticOnNhd isOpen_univ) z (mem_univ z)

/-- Even on the cancelled diagonal the analytic extension takes the value `-exp(-v)`. -/
def rhOriginExpDividedDifference (v : ℝ) (ξ : ℂ) : ℂ :=
  Complex.exp ξ * expNegDividedDifference ((v : ℂ) + ξ)

theorem rhOriginExpDividedDifference_eq {v : ℝ} {ξ : ℂ} (h : (v : ℂ) + ξ ≠ 0) :
    rhOriginExpDividedDifference v ξ = (Complex.exp (-(v : ℂ)) - Complex.exp ξ) / ((v : ℂ) + ξ) := by
  unfold rhOriginExpDividedDifference
  rw [expNegDividedDifference_eq h, ← mul_div_assoc, mul_sub, mul_one, ← Complex.exp_add]
  rw [show ξ + -((v : ℂ) + ξ) = -(v : ℂ) by ring]

theorem rhOriginExpDividedDifference_at_cancelled_pole (v : ℝ) :
    rhOriginExpDividedDifference v (-(v : ℂ)) = -Complex.exp (-(v : ℂ)) := by
  simp [rhOriginExpDividedDifference, expNegDividedDifference_zero]

private theorem integrable_hasDerivAt_weight_translate {μ : Measure ℝ} {w : ℝ → ℂ} {H : ℂ → ℂ}
    (hw : Integrable w μ) (hH : ∀ ζ, AnalyticAt ℂ H ζ)
    {M : ℝ} (hM : ∀ᵐ (v : ℝ) ∂μ, |v| ≤ M) (ξ : ℂ) :
    Integrable (fun v : ℝ => w v * H ((v : ℂ) + ξ)) μ ∧
      HasDerivAt (fun ζ : ℂ => ∫ v : ℝ, w v * H ((v : ℂ) + ζ) ∂μ)
        (∫ v : ℝ, w v * deriv H ((v : ℂ) + ξ) ∂μ) ξ := by
  let F (ζ : ℂ) (v : ℝ) := w v * H ((v : ℂ) + ζ)
  let F' (ζ : ℂ) (v : ℝ) := w v * deriv H ((v : ℂ) + ζ)
  let S := Metric.closedBall (0 : ℂ) (M + ‖ξ‖ + 1)
  have hcont : Continuous H := continuous_iff_continuousAt.mpr fun ζ => (hH ζ).continuousAt
  have hcont' : Continuous (deriv H) :=
    continuous_iff_continuousAt.mpr fun ζ => (hH ζ).deriv.continuousAt
  have hS : IsCompact S := isCompact_closedBall _ _
  obtain ⟨B₀, hB₀⟩ := (hS.image hcont).isBounded.exists_norm_le
  obtain ⟨B₁, hB₁⟩ := (hS.image hcont').isBounded.exists_norm_le
  have hBall : ∀ᵐ (v : ℝ) ∂μ, ∀ ζ ∈ Metric.ball ξ (1 : ℝ), (v : ℂ) + ζ ∈ S := by
    filter_upwards [hM] with v hv ζ hζ
    have hdist := Metric.mem_ball.mp hζ
    rw [dist_eq_norm] at hdist
    have hz := norm_add_le (ζ - ξ) ξ
    rw [sub_add_cancel] at hz
    change (v : ℂ) + ζ ∈ Metric.closedBall 0 _
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht := norm_add_le (v : ℂ) ζ
    rw [Complex.norm_real, Real.norm_eq_abs] at ht
    linarith
  have hF (ζ : ℂ) : AEStronglyMeasurable (F ζ) μ :=
    hw.1.mul (hcont.comp (Complex.continuous_ofReal.add continuous_const)).measurable.aestronglyMeasurable
  have hF' : AEStronglyMeasurable (F' ξ) μ :=
    hw.1.mul (hcont'.comp (Complex.continuous_ofReal.add continuous_const)).measurable.aestronglyMeasurable
  have hInt : Integrable (F ξ) μ := by
    refine (hw.norm.mul_const B₀).mono' (hF ξ) ?_
    filter_upwards [hBall] with v hv
    dsimp only [F]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB₀ _ ⟨_, hv ξ (Metric.mem_ball_self zero_lt_one), rfl⟩) (norm_nonneg _)
  refine ⟨hInt, (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ξ (by norm_num : (0 : ℝ) < 1)) (Eventually.of_forall hF)
    hInt hF' ?_ (hw.norm.mul_const B₁) ?_).2⟩
  · filter_upwards [hBall] with v hv ζ hζ
    dsimp only [F']
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hB₁ _ ⟨_, hv ζ hζ, rfl⟩) (norm_nonneg _)
  · exact Eventually.of_forall fun v ζ _ => by
      have hd := (hH ((v : ℂ) + ζ)).differentiableAt.hasDerivAt.comp ζ
        ((hasDerivAt_id ζ).const_add (v : ℂ))
      simpa only [F, F', Function.comp_apply, mul_one] using hd.const_mul (w v)

/-- The singular integral in the corrected (31). Its prefactor has no residual exponential. -/
def rhOriginSingularIntegral (a x : ℝ) (ξ : ℂ) : ℂ :=
  ∫ v : ℝ in Ioc 0 1, (rhOriginCutoffDensity a x v : ℂ) / ((v : ℂ) + ξ)

theorem hasDerivAt_rhOriginSingularIntegral {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (rhOriginSingularIntegral a x)
      (∫ v : ℝ in Ioc 0 1, -(rhOriginCutoffDensity a x v : ℂ) / ((v : ℂ) + ξ) ^ 2) ξ := by
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hξ
  apply hasDerivAt_integral_weight_div_add (integrableOn_rhOriginCutoffDensity ha hx).ofReal hd
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
  exact hsep v hv.1.le

theorem integrableOn_rhOriginSingularIntegrand {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    IntegrableOn (fun v : ℝ => (rhOriginCutoffDensity a x v : ℂ) / ((v : ℂ) + ξ)) (Ioc 0 1) := by
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hξ
  apply integrable_weight_div_add (integrableOn_rhOriginCutoffDensity ha hx).ofReal hd
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
  exact hsep v hv.1.le

theorem integrableOn_rhOriginSingularDerivIntegrand {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    IntegrableOn (fun v : ℝ => -(rhOriginCutoffDensity a x v : ℂ) / ((v : ℂ) + ξ) ^ 2) (Ioc 0 1) := by
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hξ
  have hw : IntegrableOn (fun v : ℝ => (rhOriginCutoffDensity a x v : ℂ)) (Ioc 0 1) :=
    (integrableOn_rhOriginCutoffDensity ha hx).ofReal
  have hM : Measurable (fun v : ℝ => (v : ℂ) + ξ) := Complex.continuous_ofReal.measurable.add_const _
  refine (hw.norm.div_const (d ^ 2)).mono'
    (hw.1.aemeasurable.neg.div ((hM.pow_const (2 : ℕ)).aemeasurable)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
  rw [norm_div, norm_neg, norm_pow]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hd)
    (pow_le_pow_left₀ hd.le (hsep v hv.1.le) 2)

/-- The inverse-variable substitution in the singular term of corrected (31). -/
theorem rhOriginSingularIntegral_eq_reciprocal {a x : ℝ} (hx : 0 < x) (ξ : ℂ) :
    rhOriginSingularIntegral a x ξ = (((2 * x) ^ (a + 1) : ℝ) : ℂ) *
      ∫ u : ℝ in Ici (2 * x), ((u ^ (-(a + 1)) * Real.exp (-u) : ℝ) : ℂ) /
        ((2 * (x : ℂ)) + ξ * (u : ℂ)) := by
  let c := 2 * x
  have hc : 0 < c := mul_pos zero_lt_two hx
  have himage : (fun u : ℝ => c / u) '' Ici c = Ioc 0 1 := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : 0 < u := hc.trans_le hu
      exact ⟨div_pos hc hu', (div_le_one₀ hu').mpr hu⟩
    · intro hv
      have huv : c ≤ c / v := (le_div_iff₀ hv.1).mpr (mul_le_of_le_one_right hc.le hv.2)
      exact ⟨c / v, huv, div_div_cancel₀ hc.ne'⟩
  have hd : ∀ u ∈ Ici c, HasDerivWithinAt (fun u : ℝ => c / u) (-c / u ^ 2) (Ici c) u := by
    intro u hu
    simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
      ((hasDerivAt_inv (hc.trans_le hu).ne').const_mul c).hasDerivWithinAt
  have hi : InjOn (fun u : ℝ => c / u) (Ici c) := by
    intro u hu v hv he
    simpa only [div_div_cancel₀ hc.ne'] using congrArg (fun y : ℝ => c / y) he
  let G (v : ℝ) := (rhOriginCutoffDensity a x v : ℂ) / ((v : ℂ) + ξ)
  change (∫ v : ℝ in Ioc 0 1, G v) = _
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ici hd hi G, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ici
  intro u hu
  have hu' : 0 < u := hc.trans_le hu
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu'.ne'
  have huP : (((u ^ (a + 1)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hu' _).ne'
  have hpow : c / u ^ 2 * (c / u) ^ a = c ^ (a + 1) / u ^ (a + 2) := by
    rw [Real.div_rpow hc.le hu'.le, Real.rpow_add_one hc.ne',
      show a + 2 = a + (2 : ℝ) by rfl, Real.rpow_add hu', Real.rpow_ofNat]
    ring
  have hdenom : (((c / u : ℝ) : ℂ) + ξ) = ((c : ℂ) + ξ * (u : ℂ)) / (u : ℂ) := by
    push_cast
    field_simp [huC]
  dsimp only [G, rhOriginCutoffDensity]
  change |(-c / u ^ 2)| • ((((c / u) ^ a * Real.exp (-(c / (c / u))) : ℝ) : ℂ) / ((↑(c / u) : ℂ) + ξ)) = _
  rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hc.le (sq_nonneg _)), div_div_cancel₀ hc.ne',
    Complex.real_smul, Complex.ofReal_mul, ← mul_div_assoc, ← mul_assoc, ← Complex.ofReal_mul, hpow,
    Real.rpow_neg hu'.le, hdenom, div_div_eq_mul_div]
  have hcC : (c : ℂ) = 2 * (x : ℂ) := by norm_num [c]
  rw [← hcC]
  have hC : ((↑(c ^ (a + 1) / u ^ (a + 2)) : ℂ) * (Real.exp (-u) : ℂ)) * (u : ℂ) =
      ((c ^ (a + 1) : ℝ) : ℂ) * ↑((u ^ (a + 1))⁻¹ * Real.exp (-u)) := by
    rw [show a + 2 = (a + 1) + 1 by ring, Real.rpow_add_one hu'.ne']
    push_cast
    field_simp [huC, huP]
  rw [hC, mul_div_assoc]

/-- The analytic remainder in the corrected (31), including the integral above the cutoff. -/
def rhOriginAnalyticRemainder (a x : ℝ) (ξ : ℂ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ((∫ v : ℝ in Ioc 0 1, (rhOriginCutoffDensity a x v : ℂ) * expNegDividedDifference ((v : ℂ) + ξ)) +
      Complex.exp (-ξ) * ∫ v : ℝ in Ioi 1, (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ))

private theorem integrable_hasDerivAt_rhOriginDividedDifference {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    (ξ : ℂ) :
    IntegrableOn (fun v : ℝ => (rhOriginCutoffDensity a x v : ℂ) * expNegDividedDifference ((v : ℂ) + ξ))
      (Ioc 0 1) ∧ HasDerivAt (fun ζ : ℂ => ∫ v : ℝ in Ioc 0 1,
        (rhOriginCutoffDensity a x v : ℂ) * expNegDividedDifference ((v : ℂ) + ζ))
      (∫ v : ℝ in Ioc 0 1, (rhOriginCutoffDensity a x v : ℂ) * deriv expNegDividedDifference ((v : ℂ) + ξ)) ξ := by
  refine integrable_hasDerivAt_weight_translate (integrableOn_rhOriginCutoffDensity ha hx).ofReal
    analyticAt_expNegDividedDifference (M := 1) ?_ ξ
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
  rw [abs_of_nonneg hv.1.le]
  exact hv.2

private theorem analyticOnNhd_rhOriginUpperTail {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) :
    AnalyticOnNhd ℂ (fun ξ => ∫ v : ℝ in Ioi 1, (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ))
      (Metric.ball 0 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro ξ hξ
  have hn := Metric.mem_ball.mp hξ
  rw [dist_zero_right] at hn
  have hd : 0 < 1 - ‖ξ‖ := sub_pos.mpr hn
  have hw : IntegrableOn (fun v : ℝ => (rhOriginPositiveDensity a x v : ℂ)) (Ioi 1) :=
    (integrableOn_rhOriginPositiveDensity ha hx).ofReal.mono_set (Ioi_subset_Ioi zero_le_one)
  have hsep : ∀ᵐ (v : ℝ) ∂volume.restrict (Ioi (1 : ℝ)), 1 - ‖ξ‖ ≤ ‖(v : ℂ) + ξ‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv' : (1 : ℝ) < v := hv
    have ht := norm_add_le ((v : ℂ) + ξ) (-ξ)
    rw [add_neg_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hv'.le),
      norm_neg] at ht
    linarith
  exact (hasDerivAt_integral_weight_div_add hw hd hsep).differentiableAt.differentiableWithinAt

theorem analyticOnNhd_rhOriginAnalyticRemainder {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x) :
    AnalyticOnNhd ℂ (rhOriginAnalyticRemainder a x) (Metric.ball 0 1) := by
  intro ξ hξ
  have hd : Differentiable ℂ (fun ζ : ℂ => ∫ v : ℝ in Ioc 0 1,
      (rhOriginCutoffDensity a x v : ℂ) * expNegDividedDifference ((v : ℂ) + ζ)) :=
    fun ζ => (integrable_hasDerivAt_rhOriginDividedDifference ha hx ζ).2.differentiableAt
  have hA := (hd.differentiableOn.analyticOnNhd isOpen_univ) ξ (mem_univ ξ)
  have hE : AnalyticAt ℂ (fun ζ : ℂ => Complex.exp (-ζ)) ξ := by fun_prop
  exact analyticAt_const.mul (hA.add (hE.mul (analyticOnNhd_rhOriginUpperTail ha hx ξ hξ)))

private theorem rhOriginPositiveDensity_eq_cutoff_mul (a x v : ℝ) :
    rhOriginPositiveDensity a x v = rhOriginCutoffDensity a x v * Real.exp (-v) := by
  unfold rhOriginPositiveDensity rhOriginCutoffDensity
  rw [sub_eq_add_neg, Real.exp_add]
  ring

/-- The corrected identity (31) before the inverse-variable substitution. -/
theorem rhOriginCauchy_eq_singular_add_analyticRemainder {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    rhOriginCauchy a x ξ = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * rhOriginSingularIntegral a x ξ +
      rhOriginAnalyticRemainder a x ξ := by
  let W (v : ℝ) : ℂ := (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ)
  let D (v : ℝ) : ℂ := (rhOriginCutoffDensity a x v : ℂ) / ((v : ℂ) + ξ)
  let R (v : ℝ) : ℂ := (rhOriginCutoffDensity a x v : ℂ) * expNegDividedDifference ((v : ℂ) + ξ)
  have hw : IntegrableOn W (Ioi 0) := integrableOn_rhOriginPositiveCauchy ha hx hξ
  have hw₀ := hw.mono_set (Ioc_subset_Ioi_self : Ioc (0 : ℝ) 1 ⊆ Ioi 0)
  have hw₁ := hw.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
  have hR : IntegrableOn R (Ioc 0 1) := (integrable_hasDerivAt_rhOriginDividedDifference ha hx ξ).1
  obtain ⟨d, hd, hsep⟩ := cauchyDenom_separated hξ
  have hD : IntegrableOn D (Ioc 0 1) := integrableOn_rhOriginSingularIntegrand ha hx hξ
  have hsplit : (∫ v in Ioi 0, W v) = (∫ v in Ioc 0 1, W v) + ∫ v in Ioi 1, W v := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
    exact setIntegral_union (disjoint_left.mpr fun _ hv ht => (lt_irrefl 1) (ht.trans_le hv.2))
      measurableSet_Ioi hw₀ hw₁
  have hmain : Complex.exp (-ξ) * (∫ v in Ioc 0 1, W v) =
      (∫ v in Ioc 0 1, D v) + ∫ v in Ioc 0 1, R v := by
    rw [← integral_const_mul, ← integral_add hD hR]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    have hne : (v : ℂ) + ξ ≠ 0 := norm_pos_iff.mp (hd.trans_le (hsep v hv.1.le))
    have he : Complex.exp (-ξ) * (Real.exp (-v) : ℂ) = Complex.exp (-((v : ℂ) + ξ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add]
      congr 1
      ring

    change Complex.exp (-ξ) * W v = D v + R v
    dsimp only [W, D, R]
    rw [rhOriginPositiveDensity_eq_cutoff_mul, Complex.ofReal_mul, expNegDividedDifference_eq hne]
    calc
      _ = (rhOriginCutoffDensity a x v : ℂ) *
          (Complex.exp (-ξ) * (Real.exp (-v) : ℂ)) / ((v : ℂ) + ξ) := by ring
      _ = _ := by rw [he]; ring
  rw [rhOriginCauchy_eq_positiveIntegral]
  change -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ v in Ioi 0, W v) = _
  rw [hsplit]
  calc
    _ = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        (Complex.exp (-ξ) * (∫ v in Ioc 0 1, W v) + Complex.exp (-ξ) * ∫ v in Ioi 1, W v) := by ring
    _ = _ := by
      rw [hmain]
      unfold rhOriginSingularIntegral rhOriginAnalyticRemainder
      change _ = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (∫ v in Ioc 0 1, D v) +
        -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ((∫ v in Ioc 0 1, R v) + Complex.exp (-ξ) * ∫ v in Ioi 1, W v)
      ring

private def rhOriginComplexDensity (a x : ℝ) (z : ℂ) : ℂ :=
  z ^ (a : ℂ) * Complex.exp (-z - 2 * (x : ℂ) / z)

private theorem rhOriginComplexDensity_ofReal (a x : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    rhOriginComplexDensity a x (v : ℂ) = (rhOriginPositiveDensity a x v : ℂ) := by
  simp only [rhOriginComplexDensity, rhOriginPositiveDensity, Complex.ofReal_mul, Complex.ofReal_exp,
    Complex.ofReal_cpow hv, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]

private theorem analyticAt_rhOriginComplexDensity (a x : ℝ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (rhOriginComplexDensity a x) z := by
  have hpow : AnalyticAt ℂ (fun w : ℂ => w ^ (a : ℂ)) z := analyticAt_id.cpow analyticAt_const hz
  have hdiv : AnalyticAt ℂ (fun w : ℂ => 2 * (x : ℂ) / w) z :=
    analyticAt_const.div analyticAt_id (Complex.slitPlane_ne_zero hz)
  exact hpow.mul ((analyticAt_id.neg.sub hdiv).cexp)

private theorem ae_dslope_rhOriginComplexDensity_eq (a x : ℝ) {r : ℝ} (hr : 0 < r) (ξ : ℂ) :
    (fun v : ℝ => dslope (rhOriginComplexDensity a x) (v : ℂ) (-ξ)) =ᵐ[volume.restrict
      (Ioc (r / 2) (3 * r / 2))]
    (fun v : ℝ => ((rhOriginPositiveDensity a x v : ℂ) - rhOriginComplexDensity a x (-ξ)) / ((v : ℂ) + ξ)) := by
  have hsingleton : ∀ᵐ (v : ℝ) ∂volume, v ≠ (-ξ).re :=
    ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae hsingleton, ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv hvI
  have hv' : 0 < v := (half_pos hr).trans hvI.1
  have hne : -ξ ≠ (v : ℂ) := fun h => hv (by rw [h, Complex.ofReal_re])
  rw [dslope_of_ne _ hne, slope, ← rhOriginComplexDensity_ofReal a x hv'.le, vsub_eq_sub, smul_eq_mul]
  rw [show -ξ - (v : ℂ) = -((v : ℂ) + ξ) by ring, inv_neg]
  ring

private theorem continuousAt_integral_rhOriginDensityDslope (a x : ℝ) {r : ℝ} (hr : 0 < r) :
    ContinuousAt (fun ξ : ℂ => ∫ v : ℝ in Ioc (r / 2) (3 * r / 2),
      dslope (rhOriginComplexDensity a x) (v : ℂ) (-ξ)) (-(r : ℂ)) := by
  let H := rhOriginComplexDensity a x
  let S := Metric.closedBall (r : ℂ) (3 * r / 4)
  have hS : ∀ z ∈ S, z ∈ Complex.slitPlane := by
    intro z hz
    have hd := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hd
    have h := Complex.abs_re_le_norm (z - (r : ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    exact Or.inl (by linarith [neg_abs_le (z.re - r)])
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (r : ℂ) (3 * r / 4)).image_of_continuousOn
    (fun z hz => ((analyticAt_rhOriginComplexDensity a x (hS z hz)).deriv.continuousAt).continuousWithinAt)).isBounded.exists_norm_le
  have hderiv : ∀ z ∈ S, ‖deriv H z‖ ≤ B := fun z hz => hB _ ⟨z, hz, rfl⟩
  have hdiff : ∀ z ∈ S, DifferentiableAt ℂ H z := fun z hz =>
    (analyticAt_rhOriginComplexDensity a x (hS z hz)).differentiableAt
  have hvS : ∀ v ∈ Ioc (r / 2) (3 * r / 2), (v : ℂ) ∈ S := by
    intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hcount : IsFiniteMeasure (volume.restrict (Ioc (r / 2) (3 * r / 2))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let _ := hcount
  apply continuousAt_of_dominated (bound := fun _ => B)
  · apply Eventually.of_forall
    intro ξ
    have hm := (Complex.continuous_ofReal.measurable.comp (measurable_rhOriginPositiveDensity a x)).sub
      (measurable_const (a := H (-ξ)))
    exact (hm.div (Complex.continuous_ofReal.measurable.add measurable_const)).aestronglyMeasurable.congr
      (ae_dslope_rhOriginComplexDensity_eq a x hr ξ).symm
  · filter_upwards [Metric.ball_mem_nhds (-(r : ℂ)) (by linarith : 0 < 3 * r / 4)] with ξ hξ
    have hζ : -ξ ∈ S := by
      apply Metric.mem_closedBall.mpr
      calc
        dist (-ξ) (r : ℂ) = dist ξ (-(r : ℂ)) := by
          rw [dist_eq_norm, dist_eq_norm, show -ξ - (r : ℂ) = -(ξ - -(r : ℂ)) by ring, norm_neg]
        _ ≤ _ := (Metric.mem_ball.mp hξ).le
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    change ‖dslope H (v : ℂ) (-ξ)‖ ≤ B
    by_cases h : -ξ = (v : ℂ)
    · rw [h, dslope_same]
      exact hderiv _ (hvS _ hv)
    · have hb := (convex_closedBall (r : ℂ) (3 * r / 4)).norm_image_sub_le_of_norm_deriv_le
        hdiff hderiv (hvS _ hv) hζ
      rw [dslope_of_ne _ h, slope, norm_smul, vsub_eq_sub, norm_inv, ← div_eq_inv_mul]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mpr hb
  · exact integrable_const B
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    have hrS : (r : ℂ) ∈ S := Metric.mem_closedBall_self (by linarith)
    have hc : ContinuousAt (dslope H (v : ℂ)) (r : ℂ) := by
      by_cases h : (r : ℂ) = v
      · rw [h]
        exact continuousAt_dslope_same.mpr (hdiff _ (hvS _ hv))
      · exact (continuousAt_dslope_of_ne h).mpr (hdiff _ hrS).continuousAt
    exact hc.comp_of_eq (continuous_neg.continuousAt) (neg_neg _)

private theorem setIntegral_inv_add_eq_log_sub {p q : ℝ} (hpq : p ≤ q) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    (∫ v : ℝ in Ioc p q, ((v : ℂ) + ξ)⁻¹) = Complex.log ((q : ℂ) + ξ) - Complex.log ((p : ℂ) + ξ) := by
  have hslit (v : ℝ) : (v : ℂ) + ξ ∈ Complex.slitPlane := Or.inr (by simpa using hξ)
  have hD (v : ℝ) : HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + ξ)) ((v : ℂ) + ξ)⁻¹ v := by
    exact ((Complex.hasDerivAt_log (hslit v)).comp_add_const (v : ℂ) ξ).comp_ofReal
  have hI : IntervalIntegrable (fun v : ℝ => ((v : ℂ) + ξ)⁻¹) volume p q :=
    ((Complex.continuous_ofReal.add continuous_const).inv₀ fun v =>
      Complex.slitPlane_ne_zero (hslit v)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le hpq]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    (fun v _ => (hD v).continuousAt.continuousWithinAt) (fun v _ => hD v) hI

private theorem tendsto_rhOriginLogDifference {r : ℝ} (hr : 0 < r) :
    let L := fun ξ : ℂ => Complex.log ((3 * r / 2 : ℝ) + ξ) - Complex.log ((r / 2 : ℝ) + ξ)
    Tendsto L (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ))) (𝓝 (-((Real.pi : ℂ) * Complex.I))) ∧
      Tendsto L (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) (𝓝 ((Real.pi : ℂ) * Complex.I)) := by
  dsimp only
  have hp : ((r / 2 : ℝ) : ℂ) + -(r : ℂ) = -((r / 2 : ℝ) : ℂ) := by push_cast; ring
  have hq : ((3 * r / 2 : ℝ) : ℂ) + -(r : ℂ) = ((r / 2 : ℝ) : ℂ) := by push_cast; ring
  have hpRe : (-((r / 2 : ℝ) : ℂ)).re < 0 := by simpa using hr
  have hpIm : (-((r / 2 : ℝ) : ℂ)).im = 0 := by simp
  have hpNorm : ‖-((r / 2 : ℝ) : ℂ)‖ = r / 2 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  have hqSlit : ((r / 2 : ℝ) : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using half_pos hr)
  have hqCont : ContinuousAt (fun ξ : ℂ => Complex.log (((3 * r / 2 : ℝ) : ℂ) + ξ)) (-(r : ℂ)) :=
    (continuousAt_clog (by rw [hq]; exact hqSlit)).comp (continuous_const.add continuous_id).continuousAt
  have hqVal : Complex.log (((3 * r / 2 : ℝ) : ℂ) + -(r : ℂ)) = (Real.log (r / 2) : ℂ) := by
    rw [hq, ← Complex.ofReal_log (half_pos hr).le]
  have hpPos : Tendsto (fun ξ : ℂ => (((r / 2 : ℝ) : ℂ) + ξ))
      (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ))) (𝓝[{z : ℂ | 0 ≤ z.im}] (-((r / 2 : ℝ) : ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [← hp]
      exact (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using (show 0 < z.im from hz).le
  have hpNeg : Tendsto (fun ξ : ℂ => (((r / 2 : ℝ) : ℂ) + ξ))
      (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) (𝓝[{z : ℂ | z.im < 0}] (-((r / 2 : ℝ) : ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · rw [← hp]
      exact (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using (show z.im < 0 from hz)
  have hP := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hpRe hpIm).comp hpPos
  have hN := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hpRe hpIm).comp hpNeg
  rw [hpNorm] at hP hN
  have hQ := hqCont.tendsto
  rw [hqVal] at hQ
  constructor
  · convert (hQ.mono_left nhdsWithin_le_nhds).sub hP using 2 <;> first | rfl | ring
  · convert (hQ.mono_left nhdsWithin_le_nhds).sub hN using 2 <;> first | rfl | ring

private theorem continuousAt_rhOriginCutComplement {a x r : ℝ} (ha : -1 < a) (hx : 0 ≤ x) (hr : 0 < r) :
    ContinuousAt (fun ξ : ℂ => ∫ v : ℝ in Ioi 0 \ Ioc (r / 2) (3 * r / 2),
      (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ)) (-(r : ℂ)) := by
  have hw : IntegrableOn (fun v : ℝ => (rhOriginPositiveDensity a x v : ℂ))
      (Ioi 0 \ Ioc (r / 2) (3 * r / 2)) :=
    (integrableOn_rhOriginPositiveDensity ha hx).ofReal.mono_set sdiff_subset
  refine (hasDerivAt_integral_weight_div_add hw (half_pos hr) ?_).continuousAt
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi.diff measurableSet_Ioc)] with v hv
  rw [← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine le_abs.mpr ?_
  rcases not_and_or.mp hv.2 with hlow | hhigh
  · right
    have h : v ≤ r / 2 := le_of_not_gt hlow
    linarith
  · left
    have h : 3 * r / 2 < v := lt_of_not_ge hhigh
    linarith

private theorem rhOriginPositiveIntegral_eq_localParts {a x r : ℝ} (ha : -1 < a) (hx : 0 ≤ x) (hr : 0 < r)
    {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    rhOriginPositiveIntegral a x ξ =
      ((∫ v : ℝ in Ioi 0 \ Ioc (r / 2) (3 * r / 2), (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ)) +
        ∫ v : ℝ in Ioc (r / 2) (3 * r / 2), dslope (rhOriginComplexDensity a x) (v : ℂ) (-ξ)) +
      rhOriginComplexDensity a x (-ξ) *
        (Complex.log (((3 * r / 2 : ℝ) : ℂ) + ξ) - Complex.log (((r / 2 : ℝ) : ℂ) + ξ)) := by
  let S := Ioc (r / 2) (3 * r / 2)
  let W (v : ℝ) : ℂ := (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ)
  let H := rhOriginComplexDensity a x
  have hS : S ⊆ Ioi 0 := fun v hv => (half_pos hr).trans hv.1
  have hW : IntegrableOn W (Ioi 0) := integrableOn_rhOriginPositiveCauchy ha hx (Or.inr hξ)
  have hV : IntegrableOn (fun v : ℝ => ((v : ℂ) + ξ)⁻¹) S := by
    have hc : Continuous fun v : ℝ => ((v : ℂ) + ξ)⁻¹ :=
      (Complex.continuous_ofReal.add continuous_const).inv₀ fun v =>
        Complex.slitPlane_ne_zero (Or.inr (by simpa using hξ))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hD : IntegrableOn (fun v : ℝ => dslope H (v : ℂ) (-ξ)) S := by
    apply Integrable.congr ((hW.mono_set hS).sub (hV.const_mul _))
    filter_upwards [ae_dslope_rhOriginComplexDensity_eq a x hr ξ] with v hv
    change W v - H (-ξ) * ((v : ℂ) + ξ)⁻¹ = dslope H (v : ℂ) (-ξ)
    rw [hv]
    dsimp only [W, H]
    ring
  have hsplit : (∫ v in Ioi 0, W v) = (∫ v in Ioi 0 \ S, W v) + ∫ v in S, W v := by
    calc
      _ = ∫ v in (Ioi 0 \ S) ∪ S, W v := by rw [sdiff_union_of_subset hS]
      _ = _ := setIntegral_union disjoint_sdiff_left measurableSet_Ioc
        (hW.mono_set sdiff_subset) (hW.mono_set hS)
  have hmiddle : (∫ v in S, W v) = (∫ v : ℝ in S, dslope H (v : ℂ) (-ξ)) +
      H (-ξ) * (∫ v : ℝ in S, ((v : ℂ) + ξ)⁻¹) := by
    rw [← integral_const_mul, ← integral_add hD (hV.const_mul _)]
    apply integral_congr_ae
    filter_upwards [ae_dslope_rhOriginComplexDensity_eq a x hr ξ] with v hv
    change W v = dslope H (v : ℂ) (-ξ) + H (-ξ) * ((v : ℂ) + ξ)⁻¹
    rw [hv]
    dsimp only [W, H]
    ring
  change (∫ v in Ioi 0, W v) = _
  rw [hsplit, hmiddle, setIntegral_inv_add_eq_log_sub (by linarith [hr] : r / 2 ≤ 3 * r / 2) hξ,
    add_assoc]

/-- The two traces on the open negative axis exist. Their upper-minus-lower jump is the density
with the exponential prefactor in (30) cancelled. -/
theorem rhOriginCauchy_trace_jump {a x r : ℝ} (ha : -1 < a) (hx : 0 ≤ x) (hr : 0 < r) :
    ∃ U L : ℂ,
      Tendsto (rhOriginCauchy a x) (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ))) (𝓝 U) ∧
      Tendsto (rhOriginCauchy a x) (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) (𝓝 L) ∧
      U - L = (rhOriginCutoffDensity a x r : ℂ) := by
  let H := rhOriginComplexDensity a x
  let F := fun ξ : ℂ => (∫ v : ℝ in Ioi 0 \ Ioc (r / 2) (3 * r / 2),
      (rhOriginPositiveDensity a x v : ℂ) / ((v : ℂ) + ξ)) +
    ∫ v : ℝ in Ioc (r / 2) (3 * r / 2), dslope H (v : ℂ) (-ξ)
  let M := fun ξ : ℂ => -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I))
  let T := fun ξ : ℂ => Complex.log (((3 * r / 2 : ℝ) : ℂ) + ξ) - Complex.log (((r / 2 : ℝ) : ℂ) + ξ)
  let z₀ := -(r : ℂ)
  have hF : ContinuousAt F z₀ := (continuousAt_rhOriginCutComplement ha hx hr).add
    (continuousAt_integral_rhOriginDensityDslope a x hr)
  have hM : ContinuousAt M z₀ := by dsimp only [M]; fun_prop
  have hH : ContinuousAt (fun z : ℂ => H (-z)) z₀ := by
    have hc : ContinuousAt H (r : ℂ) :=
      (analyticAt_rhOriginComplexDensity a x (z := (r : ℂ)) (Or.inl (by simpa))).continuousAt
    exact hc.comp_of_eq continuous_neg.continuousAt (neg_neg (r : ℂ))
  obtain ⟨hU, hL⟩ := tendsto_rhOriginLogDifference hr
  have heq (ξ : ℂ) (hξ : ξ.im ≠ 0) : rhOriginCauchy a x ξ =
      M ξ * (F ξ + H (-ξ) * T ξ) := by
    rw [rhOriginCauchy_eq_positiveIntegral, rhOriginPositiveIntegral_eq_localParts ha hx hr hξ]
  refine ⟨M z₀ * (F z₀ + H (-z₀) * -((Real.pi : ℂ) * Complex.I)),
    M z₀ * (F z₀ + H (-z₀) * ((Real.pi : ℂ) * Complex.I)), ?_, ?_, ?_⟩
  · apply ((hM.tendsto.mono_left nhdsWithin_le_nhds).mul ((hF.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hH.tendsto.mono_left nhdsWithin_le_nhds).mul hU))).congr'
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact (heq ξ (ne_of_gt hξ)).symm
  · apply ((hM.tendsto.mono_left nhdsWithin_le_nhds).mul ((hF.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hH.tendsto.mono_left nhdsWithin_le_nhds).mul hL))).congr'
    filter_upwards [self_mem_nhdsWithin] with ξ hξ
    exact (heq ξ (ne_of_lt hξ)).symm
  · have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI := Complex.I_ne_zero
    simp only [M, z₀, neg_neg]
    rw [show H (r : ℂ) = (rhOriginPositiveDensity a x r : ℂ) from rhOriginComplexDensity_ofReal a x hr.le,
      rhOriginPositiveDensity_eq_cutoff_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
    rw [show Complex.exp (-(r : ℂ)) = (Complex.exp (r : ℂ))⁻¹ from Complex.exp_neg _]
    field_simp [Complex.exp_ne_zero]
    ring

end

end PainleveOrthogonalSymplectic
