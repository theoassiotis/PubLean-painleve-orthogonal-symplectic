import DistinguishedPainleve.Section2
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open Filter MeasureTheory Set
open scoped Convolution FourierTransform Topology

namespace DistinguishedPainleve

noncomputable section

private def gammaLaplaceIntegrand (a r : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ (a - 1) * Complex.exp (-r * (y : ℂ))

private theorem gammaLaplaceIntegrand_continuousOn (a r : ℂ) :
    ContinuousOn (gammaLaplaceIntegrand a r) (Ioi 0) := by
  refine ContinuousOn.mul ?_ (by fun_prop)
  intro y hy
  exact ((continuousAt_cpow_const
    (Complex.ofReal_mem_slitPlane.mpr hy)).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt

private theorem norm_gammaLaplaceIntegrand {a r : ℂ} {y : ℝ} (hy : 0 < y) :
    ‖gammaLaplaceIntegrand a r y‖ = y ^ (a.re - 1) * Real.exp (-r.re * y) := by
  simp [gammaLaplaceIntegrand, Complex.norm_cpow_eq_rpow_re_of_pos hy,
    Complex.norm_exp, Complex.mul_re]

private theorem gammaLaplaceIntegrand_integrableOn {a r : ℂ}
    (ha : 0 < a.re) (hr : 0 < r.re) :
    IntegrableOn (gammaLaplaceIntegrand a r) (Ioi 0) := by
  have hint : IntegrableOn (fun y : ℝ => y ^ (a.re - 1) * Real.exp (-r.re * y)) (Ioi 0) := by
    simpa only [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < a.re - 1)
        zero_lt_one hr
  refine hint.mono' ((gammaLaplaceIntegrand_continuousOn a r).aestronglyMeasurable
    measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
  exact (norm_gammaLaplaceIntegrand hy).le

private theorem gammaLaplace_differentiableOn {a : ℂ} (ha : 0 < a.re) :
    DifferentiableOn ℂ (fun r : ℂ => ∫ y in Ioi 0, gammaLaplaceIntegrand a r y)
      rightHalfPlane := by
  intro r hr
  change 0 < r.re at hr
  let lower : ℝ := r.re / 2
  have hlower : 0 < lower := half_pos hr
  have hnhds : {z : ℂ | lower < z.re} ∈ 𝓝 r :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      change lower < r.re
      dsimp [lower]
      linarith)
  let D (z : ℂ) (y : ℝ) := -(y : ℂ) * gammaLaplaceIntegrand a z y
  let bound (y : ℝ) := y ^ a.re * Real.exp (-lower * y)
  have hbound_int : IntegrableOn bound (Ioi 0) := by
    simpa only [bound, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < a.re)
        zero_lt_one hlower
  have hmeas (z : ℂ) :
      AEStronglyMeasurable (gammaLaplaceIntegrand a z) (volume.restrict (Ioi 0)) :=
    (gammaLaplaceIntegrand_continuousOn a z).aestronglyMeasurable measurableSet_Ioi
  have hD_meas : AEStronglyMeasurable (D r) (volume.restrict (Ioi 0)) :=
    (Complex.continuous_ofReal.neg.aestronglyMeasurable.mul (hmeas r))
  have hle : ∀ᵐ y ∂volume.restrict (Ioi 0), ∀ z ∈ {z : ℂ | lower < z.re},
      ‖D z y‖ ≤ bound y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy z hz
    change 0 < y at hy
    change lower < z.re at hz
    dsimp only [D]
    have hpow : y * y ^ (a.re - 1) = y ^ a.re := by
      conv_lhs => arg 1; rw [← Real.rpow_one y]
      rw [← Real.rpow_add hy, show (1 : ℝ) + (a.re - 1) = a.re by ring]
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hy.le,
      norm_gammaLaplaceIntegrand hy, ← mul_assoc, hpow]
    dsimp [bound]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hy.le _)
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hdiff : ∀ᵐ y ∂volume.restrict (Ioi 0), ∀ z ∈ {z : ℂ | lower < z.re},
      HasDerivAt (fun w => gammaLaplaceIntegrand a w y) (D z y) z := by
    refine ae_of_all _ fun y z _ => ?_
    have hz : HasDerivAt (fun w : ℂ => -w * (y : ℂ)) (-(y : ℂ)) z := by
      simpa using ((hasDerivAt_id z).neg.mul_const (y : ℂ))
    convert (hz.cexp.const_mul ((y : ℂ) ^ (a - 1))) using 1
    · rfl
    · simp [D, gammaLaplaceIntegrand]
      ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hnhds
    (Eventually.of_forall hmeas) (gammaLaplaceIntegrand_integrableOn ha hr)
    hD_meas hle hbound_int hdiff).2.differentiableAt.differentiableWithinAt

/-- The complex-rate Gamma transform used in the Fourier entry in (41).
The positive real-rate Euler integral extends to the open right half-plane. -/
theorem gammaLaplace_complexRate {a r : ℂ} (ha : 0 < a.re) (hr : 0 < r.re) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (a - 1) * Complex.exp (-r * (y : ℂ)) =
      r ^ (-a) * Complex.Gamma a := by
  change (∫ y in Ioi 0, gammaLaplaceIntegrand a r y) = _
  have hopen : IsOpen rightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hL := (gammaLaplace_differentiableOn ha).analyticOnNhd hopen
  have hR : AnalyticOnNhd ℂ (fun z : ℂ => z ^ (-a) * Complex.Gamma a) rightHalfPlane := by
    apply DifferentiableOn.analyticOnNhd _ hopen
    intro z hz
    exact (((differentiableAt_id (𝕜 := ℂ) (x := z)).cpow_const
      (Or.inl hz)).mul_const _).differentiableWithinAt
  have hreal (x : ℝ) (hx : 0 < x) :
      (∫ y in Ioi 0, gammaLaplaceIntegrand a (x : ℂ) y) =
        (x : ℂ) ^ (-a) * Complex.Gamma a := by
    have harg : (x : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hx.le]
      exact Real.pi_pos.ne
    simpa only [gammaLaplaceIntegrand, neg_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, one_div, Complex.inv_cpow _ _ harg,
      Complex.cpow_neg]
      using Complex.integral_cpow_mul_exp_neg_mul_Ioi ha hx
  have hfreqReal : ∃ᶠ x : ℝ in 𝓝[≠] (1 : ℝ),
      (∫ y in Ioi 0, gammaLaplaceIntegrand a (x : ℂ) y) =
        (x : ℂ) ^ (-a) * Complex.Gamma a :=
    (((eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds).mono fun x hx => hreal x hx).frequently
  have hfreq : ∃ᶠ z : ℂ in 𝓝[≠] (1 : ℂ),
      (∫ y in Ioi 0, gammaLaplaceIntegrand a z y) = z ^ (-a) * Complex.Gamma a := by
    rw [frequently_iff_seq_forall] at hfreqReal ⊢
    obtain ⟨xs, hxs, heq⟩ := hfreqReal
    refine ⟨fun n => (xs n : ℂ), ?_, heq⟩
    rw [tendsto_nhdsWithin_iff] at hxs ⊢
    constructor
    · simpa only [Function.comp_def, Complex.ofReal_one] using
        (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hxs.1
    · simpa using hxs.2
  exact AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hL hR
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
    (z₀ := 1) (by change 0 < (1 : ℂ).re; norm_num) hfreq hr

private def gammaKernel (a : ℂ) : ℝ → ℂ :=
  (Ioi 0).indicator (gammaLaplaceIntegrand a 1)

private theorem gammaKernel_of_pos (a : ℂ) {y : ℝ} (hy : 0 < y) :
    gammaKernel a y = gammaLaplaceIntegrand a 1 y :=
  indicator_of_mem hy _

private theorem gammaKernel_integrable {a : ℂ} (ha : 0 < a.re) :
    Integrable (gammaKernel a) :=
  (integrable_indicator_iff measurableSet_Ioi).mpr
    (gammaLaplaceIntegrand_integrableOn ha (by norm_num))

private theorem gammaKernel_continuousAt (a : ℂ) {y : ℝ} (hy : 0 < y) :
    ContinuousAt (gammaKernel a) y := by
  have hn : Ioi (0 : ℝ) ∈ 𝓝 y := Ioi_mem_nhds hy
  exact (((gammaLaplaceIntegrand_continuousOn a 1) y hy).continuousAt hn).congr
    ((show ∀ᶠ u in 𝓝 y, u ∈ Ioi (0 : ℝ) from hn).mono fun _ hx =>
      (gammaKernel_of_pos a hx).symm)

private theorem gammaKernel_norm_bounded (a : ℂ) {lower : ℝ} (hlower : 0 < lower) :
    ∃ bound : ℝ, ∀ y ≥ lower, ‖gammaKernel a y‖ ≤ bound := by
  have ht : Tendsto (fun y => ‖gammaKernel a y‖) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a.re - 1) 1 zero_lt_one
    refine (tendsto_congr' ?_).mpr h
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    simp only [gammaKernel_of_pos a hy, norm_gammaLaplaceIntegrand hy, Complex.one_re]
  obtain ⟨upper, hupper⟩ := eventually_atTop.mp
    (ht.eventually_lt tendsto_const_nhds (show (0 : ℝ) < 1 by norm_num))
  have hC : ContinuousOn (fun y => ‖gammaKernel a y‖) (Icc lower upper) := by
    intro y hy
    exact (gammaKernel_continuousAt a (hlower.trans_le hy.1)).norm.continuousWithinAt
  obtain ⟨bound, hbound⟩ := isCompact_Icc.bddAbove_image hC
  refine ⟨max 1 bound, fun y hy => ?_⟩
  rcases le_total upper y with hy' | hy'
  · exact (hupper y hy').le.trans (le_max_left _ _)
  · exact (hbound ⟨y, ⟨hy, hy'⟩, rfl⟩).trans (le_max_right _ _)

private def gammaDifferenceKernel (a b : ℂ) : ℝ → ℂ :=
  (fun y : ℝ => gammaKernel b (-y)) ⋆[ContinuousLinearMap.mul ℂ ℂ] gammaKernel a

private theorem gammaDifferenceKernel_integrable {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) :
    Integrable (gammaDifferenceKernel a b) :=
  (gammaKernel_integrable hb).comp_neg.integrable_convolution _
    (gammaKernel_integrable ha)

private theorem gammaDifferenceKernel_eq_integral (a b : ℂ) (t : ℝ) :
    gammaDifferenceKernel a b t =
      ∫ y in Ioi (0 : ℝ), gammaLaplaceIntegrand b 1 y * gammaKernel a (t + y) := by
  rw [gammaDifferenceKernel, convolution_mul]
  simp only [sub_eq_add_neg]
  rw [integral_neg_eq_self (fun y : ℝ => gammaKernel b y * gammaKernel a (t + y)) volume]
  rw [← integral_indicator measurableSet_Ioi]
  congr 1
  funext y
  by_cases hy : y ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hy, gammaKernel_of_pos b hy]
  · simp [gammaKernel, indicator_of_notMem hy]

private theorem gammaDifferenceKernel_continuousAt {a b : ℂ}
    (hb : 0 < b.re) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (gammaDifferenceKernel a b) t := by
  simp_rw [show gammaDifferenceKernel a b = fun u =>
      ∫ y in Ioi (0 : ℝ), gammaLaplaceIntegrand b 1 y * gammaKernel a (u + y) from
    funext (gammaDifferenceKernel_eq_integral a b)]
  obtain ⟨bound, hbound⟩ := gammaKernel_norm_bounded a (half_pos ht)
  have hbInt : IntegrableOn (gammaLaplaceIntegrand b 1) (Ioi 0) :=
    gammaLaplaceIntegrand_integrableOn hb (by norm_num)
  have hnear : ∀ᶠ u in 𝓝 t, t / 2 < u := eventually_gt_nhds (by linarith)
  refine continuousAt_of_dominated ?_ ?_ (hbInt.norm.mul_const bound) ?_
  · filter_upwards [hnear] with u hu
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    refine (gammaLaplaceIntegrand_continuousOn b 1).mul ?_
    intro y hy
    have hpos : 0 < u + y := by
      change 0 < y at hy
      linarith
    exact ((gammaKernel_continuousAt a hpos).comp
      (continuousAt_const.add continuousAt_id)).continuousWithinAt
  · filter_upwards [hnear] with u hu
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply hbound
    change 0 < y at hy
    linarith
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    have hpos : 0 < t + y := add_pos ht hy
    have hshift : ContinuousAt (fun u : ℝ => u + y) t := by fun_prop
    have hC : ContinuousAt (gammaKernel a ∘ fun u : ℝ => u + y) t :=
      (gammaKernel_continuousAt a hpos).comp_of_eq hshift rfl
    exact continuousAt_const.mul hC

private def winnRate (x : ℝ) : ℂ := 1 + Complex.I * (x : ℂ)

private theorem winnRate_re (x : ℝ) : (winnRate x).re = 1 := by
  simp [winnRate, Complex.mul_re]

private theorem winnRate_ne_zero (x : ℝ) : winnRate x ≠ 0 :=
  fun h => by simpa [h] using winnRate_re x

private theorem fourier_gammaKernel {a : ℂ} (ha : 0 < a.re) (x : ℝ) :
    𝓕 (gammaKernel a) x = (winnRate (2 * Real.pi * x)) ^ (-a) * Complex.Gamma a := by
  have hr : 0 < (winnRate (2 * Real.pi * x)).re := by rw [winnRate_re]; norm_num
  rw [← gammaLaplace_complexRate ha hr, Real.fourier_eq']
  let phase (y : ℝ) := Complex.exp (↑(-2 * Real.pi * inner ℝ y x) * Complex.I)
  change (∫ y, phase y * gammaKernel a y) = _
  have hsupport : (fun y => phase y * gammaKernel a y) =
      (Ioi (0 : ℝ)).indicator (fun y => phase y * gammaLaplaceIntegrand a 1 y) := by
    funext y
    exact (indicator_mul_right _ phase _).symm
  rw [hsupport, integral_indicator measurableSet_Ioi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  dsimp only [phase, gammaLaplaceIntegrand]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast [Real.inner_apply]
  simp only [winnRate, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private def winnFrequencyFactor (a b : ℂ) (x : ℝ) : ℂ :=
  winnRate x ^ (-a) * winnRate (-x) ^ (-b)

private theorem fourier_gammaDifferenceKernel {a b : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (x : ℝ) :
    𝓕 (gammaDifferenceKernel a b) x =
      (Complex.Gamma a * Complex.Gamma b) * winnFrequencyFactor a b (2 * Real.pi * x) := by
  rw [gammaDifferenceKernel,
    Real.fourier_mul_convolution_eq (gammaKernel_integrable hb).comp_neg (gammaKernel_integrable ha)]
  have hneg : 𝓕 (fun y : ℝ => gammaKernel b (-y)) x =
      𝓕 (gammaKernel b) (-x) :=
    Real.fourier_comp_linearIsometry (LinearIsometryEquiv.neg ℝ) (gammaKernel b) x
  rw [hneg, fourier_gammaKernel ha, fourier_gammaKernel hb, winnFrequencyFactor]
  rw [mul_neg]
  ring

private theorem norm_cpow_neg_le {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    ‖z ^ (-a)‖ ≤ ‖z‖ ^ (-a.re) * Real.exp (Real.pi * |a.im|) := by
  rw [Complex.norm_cpow_of_ne_zero hz, Complex.neg_re, Complex.neg_im,
    div_eq_mul_inv, ← Real.exp_neg]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  calc
    -(z.arg * -a.im) = z.arg * a.im := by ring
    _ ≤ |z.arg * a.im| := le_abs_self _
    _ ≤ Real.pi * |a.im| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)

private theorem winnRate_norm_sq (x : ℝ) : ‖winnRate x‖ ^ 2 = 1 + ‖x‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, winnRate_re, Real.norm_eq_abs, sq_abs]
  have hIm : (winnRate x).im = x := by simp [winnRate, Complex.mul_im]
  rw [hIm]
  ring

private theorem winnFrequencyFactor_integrable {a b : ℂ} (hab : 1 < a.re + b.re) :
    Integrable (winnFrequencyFactor a b) := by
  let bound := Real.exp (Real.pi * |a.im|) * Real.exp (Real.pi * |b.im|)
  have hi : Integrable (fun x : ℝ => (1 + ‖x‖ ^ 2) ^ (-(a.re + b.re) / 2)) := by
    apply integrable_rpow_neg_one_add_norm_sq
    simpa using hab
  have hc (x : ℝ) (c : ℂ) : ContinuousAt (fun y => winnRate y ^ c) x := by
    have hrate : ContinuousAt winnRate x := by unfold winnRate; fun_prop
    exact (continuousAt_cpow_const (Or.inl (by simp [winnRate_re]))).comp hrate
  refine (hi.mul_const bound).mono' (continuous_iff_continuousAt.mpr
    (fun x => (hc x (-a)).mul ((hc (-x) (-b)).comp continuous_neg.continuousAt))).aestronglyMeasurable ?_
  filter_upwards with x
  have hn : ‖winnRate (-x)‖ = ‖winnRate x‖ := by
    have h := winnRate_norm_sq (-x)
    rw [norm_neg, ← winnRate_norm_sq] at h
    nlinarith [norm_nonneg (winnRate (-x)), norm_nonneg (winnRate x)]
  have hpow : ‖winnRate x‖ ^ (-a.re) * ‖winnRate x‖ ^ (-b.re) =
      (1 + ‖x‖ ^ 2) ^ (-(a.re + b.re) / 2) := by
    rw [← Real.rpow_add (norm_pos_iff.mpr (winnRate_ne_zero x)), ← winnRate_norm_sq,
      ← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  calc
    ‖winnFrequencyFactor a b x‖ ≤
        (‖winnRate x‖ ^ (-a.re) * Real.exp (Real.pi * |a.im|)) *
        (‖winnRate (-x)‖ ^ (-b.re) * Real.exp (Real.pi * |b.im|)) := by
      rw [winnFrequencyFactor, norm_mul]
      exact mul_le_mul (norm_cpow_neg_le (winnRate_ne_zero x) a)
        (norm_cpow_neg_le (winnRate_ne_zero (-x)) b) (norm_nonneg _) (by positivity)
    _ = (1 + ‖x‖ ^ 2) ^ (-(a.re + b.re) / 2) * bound := by
      rw [hn, ← hpow]
      dsimp [bound]
      ring

/-- The mixed Cauchy factors in the Andréief calculation of (40) are integrable. -/
theorem winnCauchyEntry_integrable {a b : ℂ} (hab : 1 < a.re + b.re) (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) /
      ((1 + Complex.I * (x : ℂ)) ^ a * (1 - Complex.I * (x : ℂ)) ^ b)) := by
  let phase (x : ℝ) := Complex.exp (Complex.I * (t : ℂ) * (x : ℂ))
  have hphase : AEStronglyMeasurable phase volume := by unfold phase; fun_prop
  have hnorm : ∀ᵐ x ∂volume, ‖phase x‖ ≤ 1 := by
    refine ae_of_all _ fun x => ?_
    simpa only [phase, Complex.ofReal_mul, ← mul_assoc] using
      (Complex.norm_exp_I_mul_ofReal (t * x)).le
  refine ((winnFrequencyFactor_integrable hab).mul_bdd hphase hnorm).congr ?_
  filter_upwards with x
  simp [phase, winnFrequencyFactor, winnRate, Complex.cpow_neg, sub_eq_add_neg,
    div_eq_mul_inv, mul_comm, mul_left_comm]

/-- The mixed Laguerre factors obtained from (41) are integrable on the positive half-line. -/
theorem winnLaguerreEntry_integrableOn (a : ℂ) {b : ℂ} (hb : 0 < b.re)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun y : ℝ => ((y : ℂ) + 2 * (t : ℂ)) ^ (a - 1) *
      (y : ℂ) ^ (b - 1) * Complex.exp (-(y : ℂ))) (Ioi 0) := by
  let A (y : ℝ) := ((y : ℂ) + 2 * (t : ℂ)) ^ (a - 1) * Complex.exp (-(1 / 2 : ℂ) * y)
  let B := gammaLaplaceIntegrand b (1 / 2)
  obtain ⟨bound, hbound⟩ := gammaKernel_norm_bounded a ht
  have hA (y : ℝ) (hy : 0 < y) :
      A y = ((2 : ℂ) ^ (a - 1) * Complex.exp (t : ℂ)) * gammaKernel a (y / 2 + t) := by
    have hpos : 0 < y / 2 + t := by linarith
    rw [gammaKernel_of_pos a hpos]
    dsimp only [A, gammaLaplaceIntegrand]
    rw [show (y : ℂ) + 2 * (t : ℂ) =
        ((2 : ℝ) : ℂ) * ((y / 2 + t : ℝ) : ℂ) by push_cast; ring,
      Complex.mul_cpow_ofReal_nonneg (by norm_num) hpos.le]
    simp only [Complex.ofReal_ofNat, neg_mul, one_mul]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
  have hAC : ContinuousOn A (Ioi 0) := by
    intro y hy
    have hpos : 0 < y / 2 + t := by change 0 < y at hy; linarith
    have hshift : ContinuousAt (fun z : ℝ => z / 2 + t) y := by fun_prop
    have hc : ContinuousAt (gammaKernel a ∘ fun z : ℝ => z / 2 + t) y :=
      (gammaKernel_continuousAt a hpos).comp_of_eq hshift rfl
    exact (hc.const_mul (((2 : ℂ) ^ (a - 1)) * Complex.exp (t : ℂ))).continuousWithinAt.congr
      (fun z hz => hA z hz) (hA y hy)
  have hB : IntegrableOn B (Ioi 0) :=
    gammaLaplaceIntegrand_integrableOn hb (by norm_num [Complex.div_re])
  have hprod := hB.mul_bdd (hAC.aestronglyMeasurable measurableSet_Ioi)
    (c := ‖(2 : ℂ) ^ (a - 1) * Complex.exp (t : ℂ)‖ * bound)
    (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
      rw [hA y hy, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact hbound _ (by change 0 < y at hy; linarith))
  apply hprod.congr
  filter_upwards with y
  dsimp [A, B, gammaLaplaceIntegrand]
  rw [mul_mul_mul_comm, ← Complex.exp_add, mul_comm ((y : ℂ) ^ (b - 1))]
  congr 1
  ring_nf

private theorem gammaDifferenceKernel_eval (a b : ℂ) {t : ℝ} (ht : 0 < t) :
    gammaDifferenceKernel a b t =
      (2 : ℂ) ^ (1 - a - b) * Complex.exp (-(t : ℂ)) *
        ∫ y in Ioi (0 : ℝ), ((y : ℂ) + 2 * (t : ℂ)) ^ (a - 1) *
          (y : ℂ) ^ (b - 1) * Complex.exp (-(y : ℂ)) := by
  let W (y : ℝ) :=
    ((y : ℂ) + 2 * (t : ℂ)) ^ (a - 1) * (y : ℂ) ^ (b - 1) * Complex.exp (-(y : ℂ))
  change _ = _ * ∫ y in Ioi (0 : ℝ), W y
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hscale :
      (∫ y in Ioi (0 : ℝ), W (2 * y)) = (2 : ℂ)⁻¹ * ∫ y in Ioi (0 : ℝ), W y := by
    simpa only [mul_zero, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat] using
      integral_comp_mul_left_Ioi W 0 (by norm_num : (0 : ℝ) < 2)
  have hp : (2 : ℂ) ^ (a - 1) * (2 : ℂ) ^ (b - 1) = (2 : ℂ) ^ (a + b - 2) := by
    rw [← Complex.cpow_add _ _ h2]
    congr 1
    ring
  have hp' : (2 : ℂ) ^ (2 - a - b) * (2 : ℂ) ^ (a + b - 2) = 1 := by
    rw [← Complex.cpow_add _ _ h2, show (2 : ℂ) - a - b + (a + b - 2) = 0 by ring,
      Complex.cpow_zero]
  calc
    gammaDifferenceKernel a b t =
        Complex.exp (-(t : ℂ)) * ∫ y in Ioi (0 : ℝ), (2 : ℂ) ^ (2 - a - b) * W (2 * y) := by
      rw [gammaDifferenceKernel_eq_integral, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have hpos : 0 < t + y := add_pos ht hy
      have hA : ((↑((2 : ℝ) * y) : ℂ) + 2 * (t : ℂ)) ^ (a - 1) =
          (2 : ℂ) ^ (a - 1) * ((t + y : ℝ) : ℂ) ^ (a - 1) := by
        rw [show (↑((2 : ℝ) * y) : ℂ) + 2 * (t : ℂ) =
            ((2 : ℝ) : ℂ) * ((t + y : ℝ) : ℂ) by push_cast; ring]
        exact Complex.mul_cpow_ofReal_nonneg (by norm_num) hpos.le _
      have hB : (↑((2 : ℝ) * y) : ℂ) ^ (b - 1) = (2 : ℂ) ^ (b - 1) * (y : ℂ) ^ (b - 1) := by
        rw [Complex.ofReal_mul]
        exact Complex.mul_cpow_ofReal_nonneg (by norm_num) (le_of_lt hy) _
      dsimp only
      rw [gammaKernel_of_pos a hpos]
      simp only [W, gammaLaplaceIntegrand, neg_mul, one_mul, hA, hB]
      have hexp : Complex.exp (-(y : ℂ)) * Complex.exp (-(↑(t + y) : ℂ)) =
          Complex.exp (-(t : ℂ)) * Complex.exp (-(↑((2 : ℝ) * y) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hpow : (2 : ℂ) ^ (2 - a - b) * ((2 : ℂ) ^ (a - 1) * (2 : ℂ) ^ (b - 1)) = 1 := by
        rw [hp, hp']
      linear_combination
        ((y : ℂ) ^ (b - 1) * (↑(t + y) : ℂ) ^ (a - 1)) * hexp -
        ((y : ℂ) ^ (b - 1) * (↑(t + y) : ℂ) ^ (a - 1) *
          Complex.exp (-(t : ℂ)) * Complex.exp (-(↑((2 : ℝ) * y) : ℂ))) * hpow
    _ = _ := by
      rw [integral_const_mul, hscale]
      have hs : (2 : ℂ) ^ (2 - a - b) * (2 : ℂ)⁻¹ = (2 : ℂ) ^ (1 - a - b) := by
        rw [← Complex.cpow_neg_one, ← Complex.cpow_add _ _ h2]
        congr 1
        ring
      rw [← mul_assoc ((2 : ℂ) ^ (2 - a - b)), hs]
      ring

/-- The Fourier entry for Proposition 2.2, equation (41), with the Gamma and dilation factors. -/
theorem winnEntry : WinnEntry := by
  intro a b t ha hb hab ht
  let frequency (x : ℝ) :=
    Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * winnFrequencyFactor a b x
  have hfrequency (x : ℝ) :
      Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) /
          ((1 + Complex.I * (x : ℂ)) ^ a * (1 - Complex.I * (x : ℂ)) ^ b) = frequency x := by
    simp [frequency, winnFrequencyFactor, winnRate, Complex.cpow_neg, sub_eq_add_neg,
      div_eq_mul_inv, mul_comm]
  simp_rw [hfrequency]
  let scale : ℝ := 2 * Real.pi
  have hscale : 0 < scale := mul_pos (by norm_num) Real.pi_pos
  let mass := Complex.Gamma a * Complex.Gamma b
  have hmass : mass ≠ 0 :=
    mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos ha) (Complex.Gamma_ne_zero_of_re_pos hb)
  have hf : Integrable (𝓕 (gammaDifferenceKernel a b)) := by
    rw [funext (fourier_gammaDifferenceKernel ha hb)]
    exact ((winnFrequencyFactor_integrable hab).comp_mul_left' hscale.ne').const_mul mass
  have hInv := (gammaDifferenceKernel_integrable ha hb).fourierInv_fourier_eq hf
    (gammaDifferenceKernel_continuousAt hb ht)
  have hInvScale : 𝓕⁻ (𝓕 (gammaDifferenceKernel a b)) t =
      mass * (scale : ℂ)⁻¹ * ∫ x, frequency x := by
    rw [Real.fourierInv_eq']
    simp_rw [fourier_gammaDifferenceKernel ha hb, smul_eq_mul]
    calc
      _ = ∫ x, mass * frequency (scale * x) := by
        congr 1
        funext x
        unfold frequency
        rw [mul_left_comm]
        congr 1
        congr 1
        simp only [scale, Real.inner_apply, Complex.ofReal_mul]
        congr 1
        ring
      _ = _ := by
        rw [integral_const_mul, Measure.integral_comp_mul_left frequency scale,
          abs_of_pos (inv_pos.mpr hscale), Complex.real_smul, Complex.ofReal_inv, mul_assoc]
        unfold mass
        ring
  rw [hInvScale, gammaDifferenceKernel_eval a b ht] at hInv
  have hsC : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale.ne'
  have hfac : (mass * (scale : ℂ)⁻¹) ≠ 0 := mul_ne_zero hmass (inv_ne_zero hsC)
  apply (mul_left_cancel₀ hfac)
  rw [hInv]
  have hval : (scale : ℂ) = 2 * (Real.pi : ℂ) := by simp [scale]
  rw [← hval]
  change _ = (mass * (scale : ℂ)⁻¹) * ((scale : ℂ) * _ / mass * _ * _)
  field_simp

end

end DistinguishedPainleve
