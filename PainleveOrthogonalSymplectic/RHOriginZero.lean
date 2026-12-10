module

public import PainleveOrthogonalSymplectic.RHOriginJump
import PainleveOrthogonalSymplectic.ModifiedBessel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! The zero-time scalar origin factor. The singular cutoff integral satisfies
a first-order Euler equation, obtained by integrating the exact derivative of
`v^(a+1)/(v+ξ)` on `(0,1]`. -/

open Filter MeasureTheory Set FormalMultilinearSeries
open scoped Topology NNReal ENNReal

@[expose] public section

namespace PainleveOrthogonalSymplectic

theorem rhOriginCutoffDensity_zero_time (a v : ℝ) :
    rhOriginCutoffDensity a 0 v = v ^ a := by
  simp [rhOriginCutoffDensity]

private theorem ofReal_add_ne_zero {v : ℝ} (hv : 0 ≤ v) {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    (v : ℂ) + ξ ≠ 0 := by
  rcases Complex.mem_slitPlane_iff.mp hξ with hre | him
  · intro he
    have := congrArg Complex.re he
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at this
    linarith
  · intro he
    apply him
    simpa only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.zero_im] using
      congrArg Complex.im he

/-- The exact zero-time equation for the cutoff singular term of (31). -/
theorem rhOriginSingularIntegral_zero_time_euler {a : ℝ} (ha : -1 < a)
    {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    ξ * deriv (rhOriginSingularIntegral a 0) ξ =
      (a : ℂ) * rhOriginSingularIntegral a 0 ξ - 1 / (1 + ξ) := by
  let P (v : ℝ) : ℂ := ((v ^ (a + 1) : ℝ) : ℂ) / ((v : ℂ) + ξ)
  let f (v : ℝ) : ℂ := (rhOriginCutoffDensity a 0 v : ℂ) / ((v : ℂ) + ξ)
  let g (v : ℝ) : ℂ := -(rhOriginCutoffDensity a 0 v : ℂ) / ((v : ℂ) + ξ) ^ 2
  let D (v : ℝ) : ℂ := (a : ℂ) * f v - ξ * g v
  have hira : 0 < a + 1 := by linarith
  have hPderiv (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : HasDerivAt P (D v) v := by
    have hv₀ := hv.1
    have hden : HasDerivAt (fun u : ℝ => (u : ℂ) + ξ) 1 v := by
      simpa only [Complex.ofReal_one, id_eq] using ((hasDerivAt_id v).ofReal_comp.add_const ξ)
    have hd := ((Real.hasDerivAt_rpow_const (p := a + 1) (Or.inl hv₀.ne')).ofReal_comp).div
      hden (ofReal_add_ne_zero hv₀.le hξ)
    convert hd using 1
    dsimp [D, f, g]
    rw [rhOriginCutoffDensity_zero_time, show a + 1 - 1 = a by ring,
      Real.rpow_add_one hv₀.ne', Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_one]
    field_simp [ofReal_add_ne_zero hv₀.le hξ]
    ring
  have hf : IntegrableOn f (Ioc 0 1) := integrableOn_rhOriginSingularIntegrand ha le_rfl hξ
  have hg : IntegrableOn g (Ioc 0 1) := integrableOn_rhOriginSingularDerivIntegrand ha le_rfl hξ
  have hi : IntervalIntegrable D volume 0 1 :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mpr
      ((hf.const_mul (a : ℂ)).sub (hg.const_mul ξ))
  have hPcontinuous (v : ℝ) (hv : 0 ≤ v) : ContinuousAt P v :=
    (Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_rpow_const v (a + 1) (Or.inr hira.le))).div
      (Complex.continuous_ofReal.continuousAt.add continuousAt_const) (ofReal_add_ne_zero hv hξ)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hPderiv hi ((hPcontinuous 0 le_rfl).tendsto.mono_left nhdsWithin_le_nhds)
    ((hPcontinuous 1 zero_le_one).tendsto.mono_left nhdsWithin_le_nhds)
  have hP0 : P 0 = 0 := by simp [P, Real.zero_rpow hira.ne']
  have hP1 : P 1 = 1 / (1 + ξ) := by simp [P]
  rw [hP1, hP0, sub_zero, intervalIntegral.integral_of_le zero_le_one] at hFTC
  change (∫ v in Ioc (0 : ℝ) 1, (a : ℂ) * f v - ξ * g v) = 1 / (1 + ξ) at hFTC
  rw [integral_sub (hf.const_mul _) (hg.const_mul _), integral_const_mul,
    integral_const_mul] at hFTC
  change (a : ℂ) * rhOriginSingularIntegral a 0 ξ - ξ * (∫ v in Ioc (0 : ℝ) 1, g v) = _ at hFTC
  rw [(hasDerivAt_rhOriginSingularIntegral ha le_rfl hξ).deriv]
  linear_combination -hFTC

private noncomputable def originEulerCoeff (a : ℝ) (n : ℕ) : ℂ :=
  -((-1 : ℂ) ^ n) / ((n : ℂ) - a)

private noncomputable def originEulerTaylor (a : ℝ) : ℂ → ℂ :=
  (ofScalars ℂ (originEulerCoeff a)).sum

private theorem originEulerTaylor_radius (a : ℝ) :
    (1 : ℝ≥0∞) ≤ (ofScalars ℂ (originEulerCoeff a)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  apply le_radius_of_summable_norm
  have hr' : (r : ℝ) < 1 := by exact_mod_cast hr
  refine (summable_geometric_of_lt_one r.coe_nonneg hr').of_norm_bounded_eventually_nat ?_
  have ht : ∀ᶠ n : ℕ in atTop, a + 1 ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually_ge_atTop _
  filter_upwards [ht] with n hn
  rw [norm_mul, norm_pow, Real.norm_of_nonneg r.coe_nonneg, ofScalars_norm]
  refine mul_le_of_le_one_left (pow_nonneg r.coe_nonneg n) ?_
  have hden : 1 ≤ ‖(n : ℂ) - (a : ℂ)‖ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
    linarith
  simp only [originEulerCoeff, norm_div, norm_neg, norm_pow, norm_one, one_pow,
    Real.norm_of_nonneg (norm_nonneg _)]
  exact (div_le_one (zero_lt_one.trans_le hden)).mpr hden

private theorem enorm_lt_one {ξ : ℂ} (hξ : ‖ξ‖ < 1) : ‖ξ‖ₑ < 1 := by
  rwa [← ENNReal.coe_one, enorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

private theorem analyticAt_originEulerTaylor (a : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    AnalyticAt ℂ (originEulerTaylor a) ξ := by
  let p := ofScalars ℂ (originEulerCoeff a)
  have hr : (0 : ℝ≥0∞) < p.radius := zero_lt_one.trans_le (originEulerTaylor_radius a)
  apply (p.hasFPowerSeriesOnBall hr).analyticAt_of_mem
  rw [Metric.mem_eball, edist_zero_right]
  exact (enorm_lt_one hξ).trans_le (originEulerTaylor_radius a)

private theorem hasSum_originEulerTaylor (a : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    HasSum (fun n : ℕ => originEulerCoeff a n * ξ ^ n) (originEulerTaylor a ξ) := by
  let p := ofScalars ℂ (originEulerCoeff a)
  have hr : ξ ∈ Metric.eball 0 p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact (enorm_lt_one hξ).trans_le (originEulerTaylor_radius a)
  have h (n : ℕ) : p n (fun _ => ξ) = originEulerCoeff a n * ξ ^ n := by
    rw [show p = ofScalars ℂ (originEulerCoeff a) from rfl, ofScalars_apply_eq]
    rfl
  simpa only [h, show p.sum = originEulerTaylor a from rfl] using p.hasSum hr

private theorem hasSum_originEulerTaylor_deriv (a : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    HasSum (fun n : ℕ => ξ ^ n * ((n : ℂ) + 1) * originEulerCoeff a (n + 1))
      (deriv (originEulerTaylor a) ξ) := by
  let p := ofScalars ℂ (originEulerCoeff a)
  have hr : ‖ξ‖ₑ < p.radius :=
    (enorm_lt_one hξ).trans_le (originEulerTaylor_radius a)
  have hdr : ξ ∈ Metric.eball 0 p.derivSeries.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    exact hr.trans_le p.radius_le_radius_derivSeries
  have he (n : ℕ) : p.derivSeries n (fun _ => ξ) 1 =
      ξ ^ n * ((n : ℂ) + 1) * originEulerCoeff a (n + 1) := by
    rw [fderivSeries_apply_one, show p.coeff (n + 1) = originEulerCoeff a (n + 1) by
      change (ofScalars ℂ (originEulerCoeff a)) (n + 1) (fun _ => (1 : ℂ)) = _
      simp]
    ring
  rw [← fderiv_apply_one_eq_deriv, show originEulerTaylor a = p.sum from rfl,
    FormalMultilinearSeries.fderiv_sum hr]
  have hs := (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).hasSum (p.derivSeries.hasSum hdr)
  simpa only [ContinuousLinearMap.apply_apply, he] using hs

private theorem hasSum_originEulerTaylor_euler (a : ℝ) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℂ) - a) * originEulerCoeff a n * ξ ^ n)
      (ξ * deriv (originEulerTaylor a) ξ - (a : ℂ) * originEulerTaylor a ξ) := by
  have hD := (hasSum_originEulerTaylor_deriv a hξ).mul_left ξ
  have hD' : HasSum (fun n : ℕ => (n : ℂ) * originEulerCoeff a n * ξ ^ n)
      (ξ * deriv (originEulerTaylor a) ξ) := by
    apply (hasSum_nat_add_iff' 1).mp
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    convert hD using 1
    ext n
    push_cast
    rw [pow_succ]
    ring
  have hA := (hasSum_originEulerTaylor a hξ).mul_left (a : ℂ)
  convert hD'.sub hA using 1
  ext n
  ring

private theorem originEulerTaylor_euler_noninteger {a : ℝ} (ha : ¬ isNonnegativeInteger a)
    {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    ξ * deriv (originEulerTaylor a) ξ - (a : ℂ) * originEulerTaylor a ξ = -1 / (1 + ξ) := by
  have h := hasSum_originEulerTaylor_euler a hξ
  have hgeo := (hasSum_geometric_of_norm_lt_one (show ‖-ξ‖ < 1 by simpa using hξ)).neg
  have he (n : ℕ) : ((n : ℂ) - a) * originEulerCoeff a n * ξ ^ n = -((-ξ) ^ n) := by
    have hn : (n : ℂ) - (a : ℂ) ≠ 0 := by
      intro hzero
      apply ha
      refine ⟨n, ?_⟩
      exact_mod_cast (sub_eq_zero.mp hzero).symm
    unfold originEulerCoeff
    rw [mul_comm ((n : ℂ) - a), div_mul_cancel₀ _ hn, neg_mul, ← mul_pow, neg_one_mul]
  simp only [he] at h
  rw [h.unique hgeo]
  simp [sub_eq_add_neg, div_eq_mul_inv]

private theorem originEulerTaylor_euler_integer (m : ℕ) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    ξ * deriv (originEulerTaylor m) ξ - (m : ℂ) * originEulerTaylor m ξ =
      -1 / (1 + ξ) + (-ξ) ^ m := by
  have h := hasSum_originEulerTaylor_euler (m : ℝ) hξ
  have hgeo := (hasSum_geometric_of_norm_lt_one (show ‖-ξ‖ < 1 by simpa using hξ)).neg
  have hsingle : HasSum (fun n : ℕ => if n = m then (-ξ) ^ m else 0) ((-ξ) ^ m) :=
    hasSum_ite_eq m ((-ξ) ^ m)
  have he (n : ℕ) : ((n : ℂ) - (m : ℝ)) * originEulerCoeff m n * ξ ^ n =
      -((-ξ) ^ n) + if n = m then (-ξ) ^ m else 0 := by
    by_cases hm : n = m
    · subst n
      simp
    · have hn : (n : ℂ) - ((m : ℝ) : ℂ) ≠ 0 := by
        simpa [sub_eq_zero, ← Complex.ofReal_natCast] using hm
      unfold originEulerCoeff
      rw [mul_comm ((n : ℂ) - (m : ℝ)), div_mul_cancel₀ _ hn, neg_mul, ← mul_pow, neg_one_mul,
        ite_eq_right hm, add_zero]
  simp only [he] at h
  have heq := h.unique (hgeo.add hsingle)
  simpa [sub_eq_add_neg, div_eq_mul_inv] using heq

private def originSlitDisk : Set ℂ := Metric.ball 0 1 ∩ Complex.slitPlane

private theorem isOpen_originSlitDisk : IsOpen originSlitDisk :=
  Metric.isOpen_ball.inter Complex.isOpen_slitPlane

private theorem isPreconnected_originSlitDisk : IsPreconnected originSlitDisk := by
  let p : ℂ := 1 / 2
  have hp : p ∈ originSlitDisk := by
    constructor
    · simp [p, Metric.mem_ball]
      norm_num
    · apply Complex.mem_slitPlane_iff.mpr
      left
      norm_num [p, Complex.div_re]
  suffices hs : StarConvex ℝ p originSlitDisk from (hs.isPathConnected hp).isConnected.isPreconnected
  intro z hz u v hu hv huv
  refine ⟨(convex_ball (0 : ℂ) 1) hp.1 hz.1 hu hv huv, ?_⟩
  rcases eq_or_lt_of_le hv with hzero | hpos
  · have hu' : u = 1 := by linarith
    rw [← hzero, hu', one_smul, zero_smul, add_zero]
    exact hp.2
  · rw [Complex.mem_slitPlane_iff] at *
    rcases hz.2 with hre | him
    · left
      rw [Complex.add_re, Complex.smul_re, Complex.smul_re]
      have hpR : 0 ≤ p.re := by norm_num [p, Complex.div_re]
      exact add_pos_of_nonneg_of_pos (mul_nonneg hu hpR) (mul_pos hpos hre)
    · right
      rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
      have hpI : p.im = 0 := by norm_num [p, Complex.div_im]
      rw [hpI, smul_eq_mul, smul_eq_mul, mul_zero, zero_add]
      exact mul_ne_zero hpos.ne' him

private theorem hasDerivAt_cpow_origin {a : ℝ} {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (fun z : ℂ => z ^ (a : ℂ))
      ((a : ℂ) * ξ ^ (a : ℂ) / ξ) ξ := by
  have h := ((Complex.hasDerivAt_log hξ).mul_const (a : ℂ)).cexp
  have heq : (fun z : ℂ => Complex.exp (Complex.log z * (a : ℂ))) =ᶠ[𝓝 ξ]
      fun z => z ^ (a : ℂ) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hξ] with z hz
    exact (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hz) _).symm
  refine (h.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [← Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hξ)]
  ring

private theorem exists_originEulerHomogeneousCoeff {a : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F originSlitDisk)
    (hEuler : ∀ ξ ∈ originSlitDisk, ξ * deriv F ξ = (a : ℂ) * F ξ) :
    ∃ c : ℂ, ∀ ξ ∈ originSlitDisk, F ξ = c * ξ ^ (a : ℂ) := by
  let H (ξ : ℂ) := F ξ / ξ ^ (a : ℂ)
  have hH (ξ : ℂ) (hξ : ξ ∈ originSlitDisk) : HasDerivAt H 0 ξ := by
    have hzero := Complex.slitPlane_ne_zero hξ.2
    have hp : ξ ^ (a : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hzero)
    have hD := (hF.differentiableAt (isOpen_originSlitDisk.mem_nhds hξ)).hasDerivAt
    have h := hD.div (hasDerivAt_cpow_origin hξ.2) hp
    have he : deriv F ξ = (a : ℂ) * F ξ / ξ := by
      apply (eq_div_iff hzero).mpr
      rw [mul_comm, hEuler ξ hξ]
    convert h using 1
    rw [he]
    ring
  obtain ⟨c, hc⟩ := isOpen_originSlitDisk.exists_is_const_of_deriv_eq_zero
    isPreconnected_originSlitDisk (fun ξ hξ => (hH ξ hξ).differentiableAt.differentiableWithinAt)
    (fun ξ hξ => (hH ξ hξ).deriv)
  refine ⟨c, fun ξ hξ => ?_⟩
  have hp : ξ ^ (a : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hξ.2))
  exact (div_eq_iff hp).mp (hc ξ hξ)

private noncomputable def originCauchyMultiplier : ℂ := -(1 / (2 * (Real.pi : ℂ) * Complex.I))

private theorem analyticOnNhd_rhOriginSingularIntegral_zero {a : ℝ} (ha : -1 < a) :
    AnalyticOnNhd ℂ (rhOriginSingularIntegral a 0) Complex.slitPlane := by
  apply DifferentiableOn.analyticOnNhd _ Complex.isOpen_slitPlane
  intro ξ hξ
  exact (hasDerivAt_rhOriginSingularIntegral ha le_rfl hξ).differentiableAt.differentiableWithinAt

private theorem exists_rhOriginCauchy_zero_noninteger_aux {a : ℝ} (ha : -1 < a)
    (hnat : ¬ isNonnegativeInteger a) :
    ∃ (A : ℂ → ℂ) (c : ℂ), AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      ∀ ξ ∈ originSlitDisk, rhOriginCauchy a 0 ξ = A ξ + c * ξ ^ (a : ℂ) := by
  let F := rhOriginSingularIntegral a 0 - originEulerTaylor a
  have hA : AnalyticOnNhd ℂ (originEulerTaylor a) (Metric.ball 0 1) := fun ξ hξ =>
    analyticAt_originEulerTaylor a (by simpa only [Metric.mem_ball, dist_zero_right] using hξ)
  have hF : DifferentiableOn ℂ F originSlitDisk :=
    (((analyticOnNhd_rhOriginSingularIntegral_zero ha).mono inter_subset_right).sub
      (hA.mono inter_subset_left)).differentiableOn
  have hEuler (ξ : ℂ) (hξ : ξ ∈ originSlitDisk) : ξ * deriv F ξ = (a : ℂ) * F ξ := by
    have hnorm : ‖ξ‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hξ.1
    simp only [F, deriv_sub ((analyticOnNhd_rhOriginSingularIntegral_zero ha) ξ hξ.2).differentiableAt
      (hA ξ hξ.1).differentiableAt, Pi.sub_apply]
    linear_combination rhOriginSingularIntegral_zero_time_euler ha hξ.2 -
      originEulerTaylor_euler_noninteger hnat hnorm
  obtain ⟨c, hc⟩ := exists_originEulerHomogeneousCoeff hF hEuler
  let A := fun ξ => rhOriginAnalyticRemainder a 0 ξ + originCauchyMultiplier * originEulerTaylor a ξ
  refine ⟨A, originCauchyMultiplier * c, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · exact ((analyticOnNhd_rhOriginAnalyticRemainder ha le_rfl) ξ hξ).add
      (analyticAt_const.mul (hA ξ hξ))
  · have he : rhOriginSingularIntegral a 0 ξ = originEulerTaylor a ξ + c * ξ ^ (a : ℂ) := by
      rw [← hc ξ hξ]
      simp [F]
    rw [rhOriginCauchy_eq_singular_add_analyticRemainder ha le_rfl hξ.2, he]
    unfold A originCauchyMultiplier
    ring

/-- At integer order the zero-time Cauchy term has an analytic part and an
explicit principal logarithmic shear. -/
theorem exists_rhOriginCauchy_zero_integer (m : ℕ) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      ∀ ξ ∈ Metric.ball 0 1 ∩ Complex.slitPlane,
        rhOriginCauchy m 0 ξ = A ξ - Complex.I / (2 * (Real.pi : ℂ)) *
          (-ξ) ^ m * Complex.log ξ := by
  let T (ξ : ℂ) := originEulerTaylor m ξ - (-ξ) ^ m * Complex.log ξ
  let F := rhOriginSingularIntegral m 0 - T
  have hm : (-1 : ℝ) < m := (by norm_num : (-1 : ℝ) < 0).trans_le (Nat.cast_nonneg m)
  have hA : AnalyticOnNhd ℂ (originEulerTaylor m) (Metric.ball 0 1) := fun ξ hξ =>
    analyticAt_originEulerTaylor (m : ℝ) (by simpa only [Metric.mem_ball, dist_zero_right] using hξ)
  have hLog (ξ : ℂ) (hξ : ξ ∈ Complex.slitPlane) :
      HasDerivAt (fun u : ℂ => (-u) ^ m * Complex.log u)
        (((m : ℂ) * (-ξ) ^ m / ξ) * Complex.log ξ + (-ξ) ^ m * ξ⁻¹) ξ := by
    have hp := hasDerivAt_cpow_origin (a := (m : ℝ)) hξ
    simp only [Complex.ofReal_natCast, Complex.cpow_natCast] at hp
    have hp' : HasDerivAt (fun u : ℂ => (-u) ^ m) ((m : ℂ) * (-ξ) ^ m / ξ) ξ := by
      convert hp.const_mul ((-1 : ℂ) ^ m) using 1
      · funext u
        rw [← mul_pow, neg_one_mul]
      · rw [← neg_one_mul ξ, mul_pow]
        ring
    exact hp'.mul (Complex.hasDerivAt_log hξ)
  have hT (ξ : ℂ) (hξ : ξ ∈ originSlitDisk) :=
    (hA ξ hξ.1).differentiableAt.hasDerivAt.sub (hLog ξ hξ.2)
  have hF (ξ : ℂ) (hξ : ξ ∈ originSlitDisk) :=
    (hasDerivAt_rhOriginSingularIntegral hm le_rfl hξ.2).sub (hT ξ hξ)
  have hEuler (ξ : ℂ) (hξ : ξ ∈ originSlitDisk) :
      ξ * deriv F ξ = ((m : ℝ) : ℂ) * F ξ := by
    have hz := Complex.slitPlane_ne_zero hξ.2
    have hnorm : ‖ξ‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hξ.1
    have hEqLog : ξ * (((m : ℂ) * (-ξ) ^ m / ξ) * Complex.log ξ + (-ξ) ^ m * ξ⁻¹) -
        (m : ℂ) * ((-ξ) ^ m * Complex.log ξ) = (-ξ) ^ m := by
      field_simp [hz]
      ring
    have hE := rhOriginSingularIntegral_zero_time_euler hm hξ.2
    rw [(hasDerivAt_rhOriginSingularIntegral hm le_rfl hξ.2).deriv] at hE
    have hF' := (hF ξ hξ).deriv
    change deriv F ξ = _ at hF'
    rw [hF']
    simp only [F, T, Pi.sub_apply, Complex.ofReal_natCast] at *
    linear_combination hE - originEulerTaylor_euler_integer m hnorm + hEqLog
  obtain ⟨c, hc⟩ := exists_originEulerHomogeneousCoeff
    (fun ξ hξ => (hF ξ hξ).differentiableAt.differentiableWithinAt) hEuler
  let A (ξ : ℂ) := rhOriginAnalyticRemainder m 0 ξ +
    originCauchyMultiplier * (originEulerTaylor m ξ + c * ξ ^ m)
  refine ⟨A, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · exact ((analyticOnNhd_rhOriginAnalyticRemainder hm le_rfl) ξ hξ).add
      (analyticAt_const.mul ((hA ξ hξ).add (analyticAt_const.mul (analyticAt_id.pow m))))
  · have he : rhOriginSingularIntegral m 0 ξ = T ξ + c * ξ ^ m := by
      have h := hc ξ hξ
      simp only [Complex.ofReal_natCast, Pi.sub_apply, Complex.cpow_natCast] at h
      linear_combination h
    rw [rhOriginCauchy_eq_singular_add_analyticRemainder hm le_rfl hξ.2, he]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hM : originCauchyMultiplier = Complex.I / (2 * (Real.pi : ℂ)) := by
      unfold originCauchyMultiplier
      field_simp
      simp [Complex.I_sq]
    change originCauchyMultiplier * (T ξ + c * ξ ^ m) + _ = _
    unfold A T
    rw [hM]
    ring

private theorem neBot_nhdsWithin_upper (r : ℝ) :
    NeBot (𝓝[{z : ℂ | 0 < z.im}] (-(r : ℂ))) := by
  let F (t : ℝ) := -(r : ℂ) + (t : ℂ) * Complex.I
  have hF : Continuous F := by unfold F; fun_prop
  have ht : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (-(r : ℂ))) := by
    simpa [F] using (hF.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hside : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t ∈ {z : ℂ | 0 < z.im} := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [F, Complex.add_im, Complex.mul_im] using ht
  exact (tendsto_nhdsWithin_iff.mpr ⟨ht, hside⟩).neBot

private theorem neBot_nhdsWithin_lower (r : ℝ) :
    NeBot (𝓝[{z : ℂ | z.im < 0}] (-(r : ℂ))) := by
  let F (t : ℝ) := -(r : ℂ) - (t : ℂ) * Complex.I
  have hF : Continuous F := by unfold F; fun_prop
  have ht : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (-(r : ℂ))) := by
    simpa [F] using (hF.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  have hside : ∀ᶠ t in 𝓝[>] (0 : ℝ), F t ∈ {z : ℂ | z.im < 0} := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [F, Complex.sub_im, Complex.mul_im] using ht
  exact (tendsto_nhdsWithin_iff.mpr ⟨ht, hside⟩).neBot

private theorem zero_time_cpowTraceDifference {a r : ℝ} (hr : 0 < r) :
    Complex.exp (((Real.log r : ℂ) + (Real.pi : ℂ) * Complex.I) * (a : ℂ)) -
      Complex.exp (((Real.log r : ℂ) - (Real.pi : ℂ) * Complex.I) * (a : ℂ)) =
      ((r ^ a : ℝ) : ℂ) * (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * (a : ℂ))) := by
  have hR : Complex.exp ((Real.log r : ℂ) * (a : ℂ)) = ((r ^ a : ℝ) : ℂ) := by
    rw [Complex.ofReal_log hr.le, ← Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
      ← Complex.ofReal_cpow hr.le]
  rw [add_mul, sub_mul, Complex.exp_add, Complex.exp_sub, hR, div_eq_mul_inv, ← Complex.exp_neg]
  unfold Complex.sin
  rw [show (Real.pi : ℂ) * Complex.I * (a : ℂ) = (Real.pi : ℂ) * (a : ℂ) * Complex.I by ring,
    show -((Real.pi : ℂ) * (a : ℂ)) * Complex.I = -((Real.pi : ℂ) * (a : ℂ) * Complex.I) by ring]
  ring_nf
  simp [Complex.I_sq, sub_eq_add_neg]

/-- The constant in the noninteger zero-time singularity is fixed by the
oriented Cauchy jump. The analytic part can be used as the subtraction in (35). -/
theorem exists_rhOriginCauchy_zero_noninteger {a : ℝ} (ha : -1 < a)
    (hSin : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) :
    ∃ A : ℂ → ℂ, AnalyticOnNhd ℂ A (Metric.ball 0 1) ∧
      ∀ ξ ∈ Metric.ball 0 1 ∩ Complex.slitPlane,
        rhOriginCauchy a 0 ξ = A ξ - Complex.I / (2 * Complex.sin ((Real.pi : ℂ) * (a : ℂ))) *
          ξ ^ (a : ℂ) := by
  have hnat : ¬ isNonnegativeInteger a := by
    rintro ⟨m, rfl⟩
    apply hSin
    rw [Complex.ofReal_natCast, mul_comm, Complex.sin_nat_mul_pi]
  obtain ⟨A, c, hA, he⟩ := exists_rhOriginCauchy_zero_noninteger_aux ha hnat
  let r : ℝ := 1 / 2
  let ξ₀ : ℂ := -(r : ℂ)
  let fUpper : Filter ℂ := 𝓝[{z : ℂ | 0 < z.im}] ξ₀
  let fLower : Filter ℂ := 𝓝[{z : ℂ | z.im < 0}] ξ₀
  letI : NeBot fUpper := neBot_nhdsWithin_upper r
  letI : NeBot fLower := neBot_nhdsWithin_lower r
  have hr : 0 < r := by norm_num [r]
  have hξ₀ : ξ₀ ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_zero_right, show ‖ξ₀‖ = r by simp [ξ₀, abs_of_pos hr]]
    norm_num [r]
  have hB (f : Filter ℂ) (hf : f ≤ 𝓝 ξ₀) : ∀ᶠ z in f, z ∈ Metric.ball (0 : ℂ) 1 :=
    hf (Metric.isOpen_ball.mem_nhds hξ₀)
  have hAUpper : Tendsto A fUpper (𝓝 (A ξ₀)) :=
    (hA _ hξ₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hALower : Tendsto A fLower (𝓝 (A ξ₀)) :=
    (hA _ hξ₀).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨hPowUpper, hPowLower⟩ := tendsto_cpow_at_neg hr (a : ℂ)
  obtain ⟨U, L, hU, hL, hJump⟩ := rhOriginCauchy_trace_jump ha (le_refl 0) hr
  have hEUpper : (fun z => A z + c * z ^ (a : ℂ)) =ᶠ[fUpper] rhOriginCauchy a 0 := by
    have hs : ∀ᶠ z in fUpper, 0 < z.im := self_mem_nhdsWithin
    filter_upwards [hB fUpper nhdsWithin_le_nhds, hs] with z hz him
    exact (he z ⟨hz, Complex.mem_slitPlane_iff.mpr (Or.inr him.ne')⟩).symm
  have hELower : (fun z => A z + c * z ^ (a : ℂ)) =ᶠ[fLower] rhOriginCauchy a 0 := by
    have hs : ∀ᶠ z in fLower, z.im < 0 := self_mem_nhdsWithin
    filter_upwards [hB fLower nhdsWithin_le_nhds, hs] with z hz him
    exact (he z ⟨hz, Complex.mem_slitPlane_iff.mpr (Or.inr him.ne)⟩).symm
  have hUpper := tendsto_nhds_unique hU ((hAUpper.add (hPowUpper.const_mul c)).congr' hEUpper)
  have hLower := tendsto_nhds_unique hL ((hALower.add (hPowLower.const_mul c)).congr' hELower)
  rw [hUpper, hLower, add_sub_add_left_eq_sub, ← mul_sub, zero_time_cpowTraceDifference hr,
    rhOriginCutoffDensity_zero_time] at hJump
  have hrpow : ((r ^ a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne'
  have hC : c * (2 * Complex.I * Complex.sin ((Real.pi : ℂ) * (a : ℂ))) = 1 := by
    apply mul_right_cancel₀ hrpow
    linear_combination hJump
  have hc : c = -(Complex.I / (2 * Complex.sin ((Real.pi : ℂ) * (a : ℂ)))) := by
    apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero) hSin)
    rw [hC]
    field_simp
    simp [Complex.I_sq]
  refine ⟨A, hA, fun ξ hξ => ?_⟩
  rw [he ξ hξ, hc, neg_mul, sub_eq_add_neg]

end PainleveOrthogonalSymplectic
