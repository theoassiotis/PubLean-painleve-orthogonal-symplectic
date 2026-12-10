module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.LinearCombination

/-! The scalar fractional-moment identity for the cosine transform.
A positive Gamma representation permits exchanging the two integrations. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ExchangeableArrays

/-- The fractional-moment constant in Corollary 1.13. -/
def fractionalCosineConstant (p : ℝ) : ℝ :=
  2 * Real.Gamma (1+p) * Real.sin (Real.pi*p/2) / Real.pi

@[simp] theorem fractionalCosineConstant_one :
    fractionalCosineConstant 1 = 2 / Real.pi := by
  simp [fractionalCosineConstant, Real.Gamma_add_one one_ne_zero, Real.sin_pi_div_two]

/-- The cosine kernel on positive times. -/
def fractionalCosineKernel (p t y : ℝ) : ℝ :=
  (1 - Real.cos (t*y)) / t^(p+1)

@[fun_prop] theorem measurable_fractionalCosineKernel (p : ℝ) :
    Measurable (fun z : ℝ × ℝ => fractionalCosineKernel p z.1 z.2) := by
  unfold fractionalCosineKernel
  fun_prop

theorem fractionalCosineKernel_nonneg (p t y : ℝ) (ht : 0 ≤ t) :
    0 ≤ fractionalCosineKernel p t y :=
  div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (Real.rpow_nonneg ht _)

private theorem sin_fractional_pos {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    0 < Real.sin (Real.pi*p/2) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem fractionalCosineConstant_pos {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    0 < fractionalCosineConstant p := by
  have hs := sin_fractional_pos hp hp2
  unfold fractionalCosineConstant
  positivity

private theorem integral_beta_reflection {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (∫ x in Ioo (0 : ℝ) 1, x^(s-1) * (1-x)^(-s)) = Real.pi / Real.sin (Real.pi*s) := by
  have he : ((↑(1-s : ℝ) : ℂ) - 1) = (↑(-s : ℝ) : ℂ) := by push_cast; ring
  have hB : Complex.betaIntegral (s : ℂ) ((1-s : ℝ) : ℂ) =
      ↑(∫ x in Ioo (0 : ℝ) 1, x^(s-1) * (1-x)^(-s)) := by
    rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
      ← restrict_Ioo_eq_restrict_Ioc, ← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    dsimp only
    rw [he, Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
      Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
    push_cast
    rfl
  have hsum : (s : ℂ) + ((1-s : ℝ) : ℂ) = 1 := by push_cast; ring
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hs)
    (by simpa using sub_pos.mpr hs1), hsum, Complex.Gamma_one, div_one,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    Complex.ofReal_inj] at hB
  rw [← hB, Real.Gamma_mul_Gamma_one_sub]

private theorem integral_ray_beta {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    (∫ v in Ioi (0 : ℝ), v^(s-1) / (1+v)) = Real.pi / Real.sin (Real.pi*s) := by
  let f (x : ℝ) := x / (1-x)
  have hImg : f '' Ioo (0 : ℝ) 1 = Ioi (0 : ℝ) := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact div_pos hx.1 (sub_pos.mpr hx.2)
    · intro hv
      have hv' : 0 < v := hv
      have hv1 : 0 < 1+v := by positivity
      refine ⟨v/(1+v), ⟨by positivity, (div_lt_one hv1).mpr (by linarith)⟩, ?_⟩
      have hden : 1-v/(1+v) = 1/(1+v) := by field_simp; ring
      simp only [f, hden]
      field_simp
  have hd (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt f (1 / (1-x)^2) (Ioo 0 1) x := by
    have h := (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) (sub_ne_zero.mpr hx.2.ne')
    apply h.hasDerivWithinAt.congr_deriv
    dsimp
    ring
  have hinj : InjOn f (Ioo (0 : ℝ) 1) := by
    intro x hx y hy he
    have h := (div_eq_div_iff (sub_ne_zero.mpr hx.2.ne') (sub_ne_zero.mpr hy.2.ne')).mp he
    nlinarith
  rw [← hImg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj,
    ← integral_beta_reflection hs hs1]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  let d := 1-x
  have hdpos : 0 < d := sub_pos.mpr hx.2
  have hdne : d ≠ 0 := hdpos.ne'
  have hpowpos : 0 < d^(s-1) := Real.rpow_pos_of_pos hdpos _
  have hden : 1 + x/d = 1/d := by
    apply (eq_div_iff hdne).mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hdne]
    dsimp [d]
    ring
  have hpow : d^(-s) * d^(s-1) * d = 1 := by
    rw [← Real.rpow_add hdpos, show -s+(s-1) = -1 by ring, Real.rpow_neg_one,
      inv_mul_cancel₀ hdne]
  change |1 / d^2| • ((x/d)^(s-1) / (1+x/d)) = x^(s-1) * d^(-s)
  rw [abs_of_pos (by positivity), smul_eq_mul, Real.div_rpow hx.1.le hdpos.le, hden]
  calc
    _ = x^(s-1) / (d * d^(s-1)) := by field_simp [hdne, hpowpos.ne']
    _ = _ := by
      apply (div_eq_iff (mul_ne_zero hdne hpowpos.ne')).mpr
      linear_combination -x^(s-1) * hpow

private def rayCosineWeight (p u : ℝ) : ℝ :=
  u^(p-1) / (1+u^2)

private theorem integral_rayCosineWeight {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    (∫ u in Ioi (0 : ℝ), rayCosineWeight p u) = Real.pi / (2 * Real.sin (Real.pi*p/2)) := by
  let g (v : ℝ) := v^(p/2-1) / (1+v)
  have hs : 0 < p/2 := by positivity
  have hs1 : p/2 < 1 := by linarith
  have h := integral_comp_rpow_Ioi_of_pos (g := g) (by norm_num : (0 : ℝ) < 2)
  calc
    (∫ u in Ioi (0 : ℝ), rayCosineWeight p u) =
        (1/2 : ℝ) * (∫ u in Ioi (0 : ℝ), (2 * u^((2 : ℝ)-1)) • g (u^(2 : ℝ))) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      have hu' : 0 < u := hu
      have hpw : u * (u^(2 : ℝ))^(p/2-1) = u^(p-1) := by
        rw [← Real.rpow_mul hu'.le]
        conv_lhs => arg 1; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu']
        congr 1
        ring
      simp only [show (2 : ℝ)-1 = 1 by norm_num, Real.rpow_one, smul_eq_mul, g]
      rw [← mul_assoc, one_div, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0),
        ← mul_div_assoc, hpw, Real.rpow_ofNat]
      rfl
    _ = _ := by
      rw [h, show (∫ v in Ioi (0 : ℝ), g v) = Real.pi / Real.sin (Real.pi*(p/2)) from
        integral_ray_beta hs hs1]
      rw [show Real.pi*(p/2) = Real.pi*p/2 by ring]
      ring

private theorem integrableOn_rayCosineWeight {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    IntegrableOn (rayCosineWeight p) (Ioi 0) := by
  by_contra h
  have hs := sin_fractional_pos hp hp2
  have he := integral_rayCosineWeight hp hp2
  rw [integral_undef h] at he
  exact (ne_of_gt (by positivity : 0 < Real.pi / (2 * Real.sin (Real.pi*p/2)))) he.symm

private def cosineLaplaceKernel (u t : ℝ) : ℝ :=
  Real.exp (-u*t) * (1 - Real.cos t)

private theorem cosineLaplace {u : ℝ} (hu : 0 < u) :
    IntegrableOn (cosineLaplaceKernel u) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), cosineLaplaceKernel u t) = 1 / (u * (1+u^2)) := by
  let a : ℂ := -(u : ℂ) + Complex.I
  have ha : a.re < 0 := by simpa [a] using neg_neg_of_pos hu
  have hInt := integrableOn_exp_mul_complex_Ioi ha 0
  have hRe (t : ℝ) :
      (Complex.exp (a*(t : ℂ))).re = Real.exp (-u*t) * Real.cos t := by
    simp [a, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hCosInt : IntegrableOn (fun t => Real.exp (-u*t) * Real.cos t) (Ioi 0) :=
    hInt.re.congr_fun (fun t _ => hRe t) measurableSet_Ioi
  have hExpInt := integrableOn_exp_mul_Ioi (neg_neg_of_pos hu) 0
  have hsub : cosineLaplaceKernel u = fun t => Real.exp (-u*t) - Real.exp (-u*t) * Real.cos t := by
    funext t
    simp only [cosineLaplaceKernel, mul_sub, mul_one]
  refine ⟨hsub ▸ hExpInt.sub hCosInt, ?_⟩
  have hCos :
      (∫ t in Ioi (0 : ℝ), Real.exp (-u*t) * Real.cos t) = u / (1+u^2) := by
    simp_rw [← hRe]
    change (∫ t in Ioi (0 : ℝ), RCLike.re (Complex.exp (a*(t : ℂ)))) = _
    rw [integral_re hInt, RCLike.re_to_complex, integral_exp_mul_complex_Ioi ha,
      Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, neg_div, one_div, Complex.neg_re, Complex.inv_re,
      Complex.normSq_apply]
    simp only [a, Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.I_re,
      add_zero, Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.I_im,
      zero_add, neg_mul_neg, one_mul, neg_div, neg_neg]
    rw [pow_two, add_comm]
  rw [hsub, integral_sub hExpInt hCosInt, integral_exp_mul_Ioi (neg_neg_of_pos hu),
    mul_zero, Real.exp_zero, hCos]
  field_simp [hu.ne']
  ring

private theorem gammaLaplace_lintegral {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u^p * Real.exp (-(t*u)))) =
      ENNReal.ofReal (Real.Gamma (p+1) / t^(p+1)) := by
  have hi : IntegrableOn (fun u : ℝ => u^p * Real.exp (-(t*u))) (Ioi 0) := by
    simpa only [Real.rpow_one, neg_mul] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p) (b := t)
        (by linarith) zero_lt_one ht
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun u : ℝ => u^p * Real.exp (-(t*u))) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := p+1) (r := t) (by positivity) ht
  rw [add_sub_cancel_right, one_div, Real.inv_rpow ht.le, ← div_eq_inv_mul] at h
  rw [h]

private theorem measurable_fractionalCosineKernel_fixed (p y : ℝ) :
    Measurable (fun t : ℝ => fractionalCosineKernel p t y) := by
  unfold fractionalCosineKernel
  fun_prop

private def gammaCosineIntegrand (p t u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - Real.cos t) * (u^p * Real.exp (-(t*u))))

private theorem lintegral_gammaCosineIntegrand_right {p t : ℝ}
    (hp : 0 < p) (ht : 0 < t) :
    (∫⁻ u in Ioi (0 : ℝ), gammaCosineIntegrand p t u) =
      ENNReal.ofReal (Real.Gamma (p+1)) * ENNReal.ofReal (fractionalCosineKernel p t 1) := by
  have hcos := sub_nonneg.mpr (Real.cos_le_one t)
  have hmeas : Measurable (fun u : ℝ => ENNReal.ofReal (u^p * Real.exp (-(t*u)))) := by fun_prop
  simp only [gammaCosineIntegrand, ENNReal.ofReal_mul hcos]
  rw [lintegral_const_mul _ hmeas, gammaLaplace_lintegral hp ht, ← ENNReal.ofReal_mul hcos,
    ← ENNReal.ofReal_mul (Real.Gamma_pos_of_pos (by positivity : 0 < p+1)).le]
  simp only [fractionalCosineKernel, mul_one]
  congr 1
  ring

private theorem lintegral_gammaCosineIntegrand_left (p : ℝ) {u : ℝ} (hu : 0 < u) :
    (∫⁻ t in Ioi (0 : ℝ), gammaCosineIntegrand p t u) = ENNReal.ofReal (rayCosineWeight p u) := by
  have hmeas : Measurable (fun t => ENNReal.ofReal (cosineLaplaceKernel u t)) := by
    unfold cosineLaplaceKernel
    fun_prop
  have he (t : ℝ) :
      gammaCosineIntegrand p t u = ENNReal.ofReal (u^p) * ENNReal.ofReal (cosineLaplaceKernel u t) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    unfold gammaCosineIntegrand cosineLaplaceKernel
    rw [mul_comm t u, neg_mul]
    congr 1
    ac_rfl
  simp_rw [he]
  have hcos := cosineLaplace hu
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] cosineLaplaceKernel u := ae_of_all _ fun t =>
    mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.cos_le_one t))
  rw [lintegral_const_mul _ hmeas, ← ofReal_integral_eq_lintegral_ofReal hcos.1 hn,
    hcos.2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  congr 1
  rw [rayCosineWeight, Real.rpow_sub_one hu.ne']
  simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
  ring

private theorem fractionalCosine_gamma_mul_lintegral {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ENNReal.ofReal (Real.Gamma (p+1)) *
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (fractionalCosineKernel p t 1)) =
      ENNReal.ofReal (Real.pi / (2*Real.sin (Real.pi*p/2))) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hm : Measurable (Function.uncurry (gammaCosineIntegrand p)) := by
    unfold gammaCosineIntegrand Function.uncurry
    fun_prop
  have hTon := lintegral_lintegral_swap (μ := μ) (ν := μ) (f := gammaCosineIntegrand p) hm.aemeasurable
  have hL : (∫⁻ t, ∫⁻ u, gammaCosineIntegrand p t u ∂μ ∂μ) =
      ENNReal.ofReal (Real.Gamma (p+1)) * ∫⁻ t, ENNReal.ofReal (fractionalCosineKernel p t 1) ∂μ := by
    rw [← lintegral_const_mul _ (measurable_fractionalCosineKernel_fixed p 1).ennreal_ofReal]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact lintegral_gammaCosineIntegrand_right hp ht
  have hR : (∫⁻ u, ∫⁻ t, gammaCosineIntegrand p t u ∂μ ∂μ) =
      ENNReal.ofReal (Real.pi / (2*Real.sin (Real.pi*p/2))) := by
    have hn : 0 ≤ᵐ[μ] rayCosineWeight p := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
      exact div_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (by positivity)
    rw [← integral_rayCosineWeight hp hp2,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_rayCosineWeight hp hp2) hn]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact lintegral_gammaCosineIntegrand_left p hu
  exact hL.symm.trans (hTon.trans hR)

private theorem fractionalCosine_lintegral_unit {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ENNReal.ofReal (fractionalCosineConstant p) *
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (fractionalCosineKernel p t 1)) = 1 := by
  let S := Real.sin (Real.pi*p/2)
  have hS : 0 < S := sin_fractional_pos hp hp2
  have hfac : fractionalCosineConstant p = (2*S/Real.pi) * Real.Gamma (p+1) := by
    unfold fractionalCosineConstant
    rw [add_comm 1 p]
    dsimp only [S]
    ring
  rw [hfac, ENNReal.ofReal_mul (by positivity), mul_assoc, fractionalCosine_gamma_mul_lintegral hp hp2,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*S/Real.pi)]
  change ENNReal.ofReal ((2*S/Real.pi) * (Real.pi/(2*S))) = 1
  rw [show (2*S/Real.pi) * (Real.pi/(2*S)) = 1 by field_simp, ENNReal.ofReal_one]

private theorem integrableOn_fractionalCosine_unit {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    IntegrableOn (fun t => fractionalCosineKernel p t 1) (Ioi 0) := by
  have hm := measurable_fractionalCosineKernel_fixed p 1
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => fractionalCosineKernel p t 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact fractionalCosineKernel_nonneg p t 1 (le_of_lt ht)
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr (lt_top_iff_ne_top.mpr ?_)⟩
  intro htop
  have h := fractionalCosine_lintegral_unit hp hp2
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr
    (fractionalCosineConstant_pos hp hp2))] at h
  exact ENNReal.top_ne_one h

private theorem integral_fractionalCosine_unit {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    (∫ t in Ioi (0 : ℝ), fractionalCosineKernel p t 1) = 1 / fractionalCosineConstant p := by
  have hc := fractionalCosineConstant_pos hp hp2
  have h := fractionalCosine_lintegral_unit hp hp2
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => fractionalCosineKernel p t 1) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact fractionalCosineKernel_nonneg p t 1 (le_of_lt ht)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_fractionalCosine_unit hp hp2) hn] at h
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn), ENNReal.toReal_one] at he
  exact (eq_div_iff hc.ne').mpr (by rw [mul_comm]; exact he)

private theorem fractionalCosineKernel_scale {p y t : ℝ} (ht : 0 < t) :
    fractionalCosineKernel p t y =
      |y|^(p+1) * fractionalCosineKernel p (|y| * t) 1 := by
  have hcos : Real.cos (t*y) = Real.cos (|y| * t) := by
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy, mul_comm]
    · rw [abs_of_nonpos hy, neg_mul, Real.cos_neg, mul_comm]
  by_cases hy : y = 0
  · simp [hy, fractionalCosineKernel]
  have ha : 0 < |y| := abs_pos.mpr hy
  rw [fractionalCosineKernel, fractionalCosineKernel, mul_one, hcos,
    Real.mul_rpow ha.le ht.le]
  field_simp [(Real.rpow_pos_of_pos ha (p+1)).ne', (Real.rpow_pos_of_pos ht (p+1)).ne']

/-- The real integral, with the scale dependence retained at zero as well. -/
theorem integral_fractionalCosineKernel {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (y : ℝ) :
    (∫ t in Ioi (0 : ℝ), fractionalCosineKernel p t y) = |y|^p / fractionalCosineConstant p := by
  by_cases hy : y = 0
  · simp [hy, fractionalCosineKernel, Real.zero_rpow hp.ne']
  have ha : 0 < |y| := abs_pos.mpr hy
  have h := integral_comp_mul_left_Ioi (fun t => fractionalCosineKernel p t 1) 0 ha
  simp only [mul_zero, smul_eq_mul] at h
  calc
    _ = |y|^(p+1) * (∫ t in Ioi (0 : ℝ), fractionalCosineKernel p (|y| * t) 1) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht => fractionalCosineKernel_scale ht
    _ = _ := by
      rw [h, integral_fractionalCosine_unit hp hp2, Real.rpow_add_one ha.ne', ← mul_assoc,
        mul_assoc (|y|^p), mul_inv_cancel₀ ha.ne', mul_one, div_eq_mul_inv, one_mul]
      exact (div_eq_mul_inv _ _).symm

/-- For every fixed displacement the scalar cosine kernel is integrable. -/
theorem integrableOn_fractionalCosineKernel {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (y : ℝ) :
    IntegrableOn (fun t => fractionalCosineKernel p t y) (Ioi 0) := by
  by_cases hy : y = 0
  · simp [hy, fractionalCosineKernel]
  by_contra h
  have he := integral_fractionalCosineKernel hp hp2 y
  rw [integral_undef h] at he
  exact (ne_of_gt (div_pos (Real.rpow_pos_of_pos (abs_pos.mpr hy) _)
    (fractionalCosineConstant_pos hp hp2))) he.symm

/-- The scaled scalar identity in extended nonnegative reals, suitable for Tonelli. -/
theorem lintegral_fractionalCosineKernel {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (y : ℝ) :
    ENNReal.ofReal (|y|^p) = ENNReal.ofReal (fractionalCosineConstant p) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.cos (t*y)) / t^(p+1)) := by
  have hc := fractionalCosineConstant_pos hp hp2
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => fractionalCosineKernel p t y) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact fractionalCosineKernel_nonneg p t y (le_of_lt ht)
  change ENNReal.ofReal (|y|^p) = ENNReal.ofReal (fractionalCosineConstant p) *
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (fractionalCosineKernel p t y)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_fractionalCosineKernel hp hp2 y) hn,
    integral_fractionalCosineKernel hp hp2 y, ← ENNReal.ofReal_mul hc.le,
    mul_div_cancel₀ _ hc.ne']

end ExchangeableArrays
