module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Fourier entrance weights from the Section 4 integral representation. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology

namespace SineBetaBKT

noncomputable def entranceWeightBase (θ : ℝ) : ℝ := |Real.sin (θ / 2)|

/-- Complex power of the sine base, assigned zero at its zeros. -/
noncomputable def entranceWeightKernel (a : ℂ) (θ : ℝ) : ℂ :=
  if entranceWeightBase θ = 0 then 0 else
    Complex.exp ((2 * a) * (Real.log (entranceWeightBase θ) : ℂ))

/-- The Fourier integrand; integer modes use the normalized angular coordinate. -/
noncomputable def entranceFourierKernel (a : ℂ) (n : ℤ) (θ : ℝ) : ℂ :=
  entranceWeightKernel a θ * Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))

/-- The source Fourier coefficient `ψₙ(a)`, with probability Haar normalization. -/
noncomputable def entranceFourierWeight (a : ℂ) (n : ℤ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ θ in Ioc 0 (2 * Real.pi), entranceFourierKernel a n θ

theorem entranceWeightBase_nonneg (θ : ℝ) : 0 ≤ entranceWeightBase θ := abs_nonneg _

theorem entranceWeightBase_le_one (θ : ℝ) : entranceWeightBase θ ≤ 1 :=
  abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

theorem continuous_entranceWeightBase : Continuous entranceWeightBase := by
  unfold entranceWeightBase
  fun_prop

theorem measurable_entranceWeightKernel (a : ℂ) : Measurable (entranceWeightKernel a) := by
  unfold entranceWeightKernel
  apply Measurable.ite
    (isClosed_eq continuous_entranceWeightBase continuous_const).measurableSet measurable_const
  exact Complex.continuous_exp.measurable.comp (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp
      (Real.measurable_log.comp continuous_entranceWeightBase.measurable)))

theorem measurable_entranceFourierKernel (a : ℂ) (n : ℤ) :
    Measurable (entranceFourierKernel a n) := by
  apply (measurable_entranceWeightKernel a).mul
  exact (by fun_prop : Continuous (fun θ : ℝ =>
    Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))).measurable

theorem norm_entranceFourierKernel (a : ℂ) (n : ℤ) (θ : ℝ) :
    ‖entranceFourierKernel a n θ‖ = ‖entranceWeightKernel a θ‖ := by
  simp [entranceFourierKernel, Complex.norm_exp]

/-- Uniform domination of the complex power by the sine base. -/
theorem norm_entranceWeightKernel_le_base {a : ℂ} (ha : 1 < a.re) (θ : ℝ) :
    ‖entranceWeightKernel a θ‖ ≤ entranceWeightBase θ := by
  by_cases hb : entranceWeightBase θ = 0
  · simp [entranceWeightKernel, hb]
  have hbpos : 0 < entranceWeightBase θ :=
    lt_of_le_of_ne (entranceWeightBase_nonneg θ) (Ne.symm hb)
  have hlog : Real.log (entranceWeightBase θ) ≤ 0 :=
    Real.log_nonpos (entranceWeightBase_nonneg θ) (entranceWeightBase_le_one θ)
  rw [entranceWeightKernel, ite_eq_right hb, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, mul_zero, sub_zero]
  calc
    _ ≤ Real.exp (Real.log (entranceWeightBase θ)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    _ = _ := Real.exp_log hbpos

/-- The kernel's derivative with respect to its complex parameter. -/
theorem hasDerivAt_entranceWeightKernel (a : ℂ) (θ : ℝ) :
    HasDerivAt (fun b : ℂ => entranceWeightKernel b θ)
      (entranceWeightKernel a θ * (2 * (Real.log (entranceWeightBase θ) : ℂ))) a := by
  by_cases hb : entranceWeightBase θ = 0
  · simpa only [entranceWeightKernel, hb, ite_true, zero_mul] using hasDerivAt_const a (0 : ℂ)
  · simp only [entranceWeightKernel, hb, ite_false]
    convert (((hasDerivAt_id a).const_mul 2).mul_const
      (Real.log (entranceWeightBase θ) : ℂ)).cexp using 1 <;> simp only [id_eq, mul_one]

/-- A constant bound for the parameter derivative, including the zeros of the base. -/
theorem norm_entranceWeightKernel_deriv_le_two {a : ℂ} (ha : 1 < a.re) (θ : ℝ) :
    ‖entranceWeightKernel a θ * (2 * (Real.log (entranceWeightBase θ) : ℂ))‖ ≤ 2 := by
  by_cases hb : entranceWeightBase θ = 0
  · simp [entranceWeightKernel, hb]
  have hbpos : 0 < entranceWeightBase θ :=
    lt_of_le_of_ne (entranceWeightBase_nonneg θ) (Ne.symm hb)
  have hlog : Real.log (entranceWeightBase θ) ≤ 0 :=
    Real.log_nonpos (entranceWeightBase_nonneg θ) (entranceWeightBase_le_one θ)
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hbpos)
  rw [Real.log_inv] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv hbpos.le
  rw [mul_sub, mul_inv_cancel₀ hb, mul_one] at hmul
  have hnorm := norm_entranceWeightKernel_le_base ha θ
  rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos hlog]
  nlinarith [norm_nonneg (entranceWeightKernel a θ)]

theorem integrableOn_entranceFourierKernel {a : ℂ} (ha : 1 < a.re) (n : ℤ) :
    IntegrableOn (entranceFourierKernel a n) (Ioc 0 (2 * Real.pi)) := by
  apply (integrableOn_const (C := (1 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
    (measurable_entranceFourierKernel a n).aestronglyMeasurable
  exact Eventually.of_forall (fun θ => by
    rw [norm_entranceFourierKernel]
    exact (norm_entranceWeightKernel_le_base ha θ).trans (entranceWeightBase_le_one θ))

/-- All source Fourier coefficients have modulus at most one on the holomorphic half-plane. -/
theorem norm_entranceFourierWeight_le_one {a : ℂ} (ha : 1 < a.re) (n : ℤ) :
    ‖entranceFourierWeight a n‖ ≤ 1 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hi := norm_setIntegral_le_of_norm_le_const (f := entranceFourierKernel a n)
    (μ := (volume : Measure ℝ)) (s := Ioc 0 (2 * Real.pi)) (C := (1 : ℝ))
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) (fun θ _ => by
      rw [norm_entranceFourierKernel]
      exact (norm_entranceWeightKernel_le_base ha θ).trans (entranceWeightBase_le_one θ))
  rw [Real.volume_real_Ioc_of_le hπ.le, sub_zero, one_mul] at hi
  rw [entranceFourierWeight, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hπ]
  exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hπ.le)).trans_eq
    (inv_mul_cancel₀ hπ.ne')

noncomputable def entranceFourierKernelDeriv (a : ℂ) (n : ℤ) (θ : ℝ) : ℂ :=
  (entranceWeightKernel a θ * (2 * (Real.log (entranceWeightBase θ) : ℂ))) *
    Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))

theorem hasDerivAt_entranceFourierKernel (a : ℂ) (n : ℤ) (θ : ℝ) :
    HasDerivAt (fun b : ℂ => entranceFourierKernel b n θ)
      (entranceFourierKernelDeriv a n θ) a :=
  (hasDerivAt_entranceWeightKernel a θ).mul_const _

theorem measurable_entranceFourierKernelDeriv (a : ℂ) (n : ℤ) :
    Measurable (entranceFourierKernelDeriv a n) := by
  apply ((measurable_entranceWeightKernel a).mul (measurable_const.mul
    (Complex.continuous_ofReal.measurable.comp
      (Real.measurable_log.comp continuous_entranceWeightBase.measurable)))).mul
  exact (by fun_prop : Continuous (fun θ : ℝ =>
    Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)))).measurable

theorem norm_entranceFourierKernelDeriv_le_two {a : ℂ} (ha : 1 < a.re) (n : ℤ) (θ : ℝ) :
    ‖entranceFourierKernelDeriv a n θ‖ ≤ 2 := by
  have hphase : ‖Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  rw [entranceFourierKernelDeriv, norm_mul, hphase, mul_one]
  exact norm_entranceWeightKernel_deriv_le_two ha θ

/-- Differentiation of the Fourier integral with respect to the complex entrance parameter. -/
theorem hasDerivAt_entranceFourierWeight {a : ℂ} (ha : 1 < a.re) (n : ℤ) :
    HasDerivAt (fun b : ℂ => entranceFourierWeight b n)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ θ in Ioc 0 (2 * Real.pi), entranceFourierKernelDeriv a n θ) a := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := (volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi)))
    (F := fun b θ => entranceFourierKernel b n θ)
    (F' := fun b θ => entranceFourierKernelDeriv b n θ)
    (bound := fun _ => (2 : ℝ))
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ha)
    (Eventually.of_forall (fun b => (measurable_entranceFourierKernel b n).aestronglyMeasurable))
    (integrableOn_entranceFourierKernel ha n)
    (measurable_entranceFourierKernelDeriv a n).aestronglyMeasurable
    (Eventually.of_forall (fun θ b hb => norm_entranceFourierKernelDeriv_le_two hb n θ))
    (integrableOn_const (C := (2 : ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (Eventually.of_forall (fun θ b _ => hasDerivAt_entranceFourierKernel b n θ))
  exact h.2.const_mul _

/-- Holomorphy of every Fourier entrance coefficient on the source half-plane. -/
theorem analyticOnNhd_entranceFourierWeight (n : ℤ) :
    AnalyticOnNhd ℂ (fun a => entranceFourierWeight a n) {a : ℂ | 1 < a.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
  intro a ha
  exact (hasDerivAt_entranceFourierWeight ha n).differentiableAt.differentiableWithinAt

/-- On the positive real axis the complex power agrees with the usual real power,
including the zero-base convention. -/
theorem entranceWeightKernel_ofReal {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    entranceWeightKernel (a : ℂ) θ = ((entranceWeightBase θ ^ (2 * a) : ℝ) : ℂ) := by
  by_cases hb : entranceWeightBase θ = 0
  · simp [entranceWeightKernel, hb, Real.zero_rpow (by linarith : 2 * a ≠ 0)]
  have hbpos : 0 < entranceWeightBase θ :=
    lt_of_le_of_ne (entranceWeightBase_nonneg θ) (Ne.symm hb)
  rw [entranceWeightKernel, ite_eq_right hb, Real.rpow_def_of_pos hbpos, Complex.ofReal_exp]
  push_cast
  congr 1
  ring

/-- A real-integral expression for the zeroth Fourier coefficient on the positive real axis. -/
theorem entranceFourierWeight_zero_ofReal_eq {a : ℝ} (ha : 0 < a) :
    entranceFourierWeight (a : ℂ) 0 =
      ((((2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi),
        entranceWeightBase θ ^ (2 * a)) : ℝ) : ℂ) := by
  simp only [entranceFourierWeight, entranceFourierKernel, Int.cast_zero,
    mul_zero, zero_mul, Complex.exp_zero, mul_one]
  simp_rw [entranceWeightKernel_ofReal ha]
  rw [integral_complex_ofReal]
  push_cast
  rfl

/-- The zeroth coefficient is strictly positive for real entrance parameter. -/
theorem entranceFourierWeight_zero_re_pos {a : ℝ} (ha : 0 < a) :
    0 < (entranceFourierWeight (a : ℂ) 0).re := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hcont : Continuous (fun θ : ℝ => entranceWeightBase θ ^ (2 * a)) :=
    continuous_entranceWeightBase.rpow_const (fun _ => Or.inr (by linarith))
  have hint : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi), entranceWeightBase θ ^ (2 * a) := by
    apply intervalIntegral.integral_pos hπ hcont.continuousOn
      (fun θ _ => Real.rpow_nonneg (entranceWeightBase_nonneg θ) _)
    refine ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [entranceWeightBase, Real.sin_pi_div_two, abs_one, Real.one_rpow, zero_lt_one]
  rw [intervalIntegral.integral_of_le hπ.le] at hint
  rw [entranceFourierWeight_zero_ofReal_eq ha, Complex.ofReal_re]
  exact mul_pos (inv_pos.mpr hπ) hint

/-- In particular, the normalization coefficient does not vanish on the source real half-line. -/
theorem entranceFourierWeight_zero_ne_zero {a : ℝ} (ha : 1 < a) :
    entranceFourierWeight (a : ℂ) 0 ≠ 0 := by
  intro h
  have hpos := entranceFourierWeight_zero_re_pos (by linarith : 0 < a)
  simp only [h, Complex.zero_re, lt_self_iff_false] at hpos

/-- The zero-base convention makes the angular weight continuous on the whole real line. -/
theorem continuous_entranceWeightKernel {a : ℂ} (ha : 1 < a.re) :
    Continuous (entranceWeightKernel a) := by
  rw [continuous_iff_continuousAt]
  intro θ
  by_cases hb : entranceWeightBase θ = 0
  · change Tendsto (entranceWeightKernel a) (𝓝 θ) (𝓝 (entranceWeightKernel a θ))
    simp only [entranceWeightKernel, hb, ite_true]
    exact squeeze_zero_norm (norm_entranceWeightKernel_le_base ha)
      (by simpa only [hb] using continuous_entranceWeightBase.continuousAt.tendsto (x := θ))
  · have heq : entranceWeightKernel a =ᶠ[𝓝 θ] (fun t =>
        Complex.exp ((2 * a) * (Real.log (entranceWeightBase t) : ℂ))) := by
      filter_upwards [continuous_entranceWeightBase.continuousAt.eventually_ne hb] with t ht
      simp only [entranceWeightKernel, ht, ite_false]
    have hc : ContinuousAt (fun t =>
        Complex.exp ((2 * a) * (Real.log (entranceWeightBase t) : ℂ))) θ := by
      exact (Complex.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp
          (continuous_entranceWeightBase.continuousAt.log hb))))
    exact hc.congr_of_eventuallyEq heq

theorem entranceWeightKernel_zero (a : ℂ) : entranceWeightKernel a 0 = 0 := by
  simp [entranceWeightKernel, entranceWeightBase]

theorem entranceWeightKernel_two_pi (a : ℂ) : entranceWeightKernel a (2 * Real.pi) = 0 := by
  have h : (2 * Real.pi) / 2 = Real.pi := by ring
  simp [entranceWeightKernel, entranceWeightBase, h]

/-- Angular differentiation on the interior of the principal interval. -/
theorem hasDerivAt_entranceWeightKernel_theta (a : ℂ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    HasDerivAt (entranceWeightKernel a)
      (entranceWeightKernel a θ * a * (Real.cos (θ / 2) : ℂ) /
        (Real.sin (θ / 2) : ℂ)) θ := by
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hs := ((hasDerivAt_id θ).div_const 2).sin
  have heq : entranceWeightKernel a =ᶠ[𝓝 θ] (fun t : ℝ =>
      Complex.exp ((2 * a) * (Real.log (Real.sin (t / 2)) : ℂ))) := by
    filter_upwards [hs.continuousAt.tendsto.eventually (eventually_gt_nhds hsin)] with t ht
    change 0 < Real.sin (t / 2) at ht
    simp only [entranceWeightKernel, entranceWeightBase, abs_of_pos ht,
      ne_of_gt ht, ite_false]
  have hd := (((hs.log hsin.ne').ofReal_comp).const_mul (2 * a)).cexp
  have hd' := hd.congr_of_eventuallyEq heq
  convert hd' using 1
  simp only [entranceWeightKernel, entranceWeightBase, abs_of_pos hsin, ne_of_gt hsin,
    ite_false, id_eq, one_div, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

theorem continuous_entranceFourierKernel {a : ℂ} (ha : 1 < a.re) (n : ℤ) :
    Continuous (entranceFourierKernel a n) := by
  apply (continuous_entranceWeightKernel ha).mul
  fun_prop

/-- The elementary half-angle identity which removes the cotangent singularity in the
angular integration by parts. -/
theorem entrance_half_angle_identity (θ : ℝ) :
    (1 - Complex.exp (-Complex.I * (θ : ℂ))) * (Real.cos (θ / 2) : ℂ) =
      Complex.I * (1 + Complex.exp (-Complex.I * (θ : ℂ))) * (Real.sin (θ / 2) : ℂ) := by
  have ht : 2 * (θ / 2) = θ := by ring
  have hcos := Real.cos_two_mul (θ / 2)
  have hsin := Real.sin_two_mul (θ / 2)
  rw [ht] at hcos hsin
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.exp_re, Complex.exp_im, zero_mul, mul_zero, one_mul, sub_zero,
      zero_sub, zero_add, neg_zero, neg_one_mul, Real.exp_zero, Real.cos_neg, Real.sin_neg] <;>
    rw [hcos, hsin] <;>
    nlinarith [congrArg (fun t : ℝ => t * Real.cos (θ / 2)) (Real.sin_sq_add_cos_sq (θ / 2))]

theorem entrance_phase_add_one (n : ℤ) (θ : ℝ) :
    Complex.exp (-Complex.I * ((n + 1 : ℤ) : ℂ) * (θ : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) *
        Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Differentiating the primitive whose endpoint values vanish gives the adjacent-mode
relation without a singular angular derivative. -/
theorem hasDerivAt_entrance_recurrence_primitive (a : ℂ) (n : ℤ) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 (2 * Real.pi)) :
    HasDerivAt (fun t : ℝ => (1 - Complex.exp (-Complex.I * (t : ℂ))) *
      entranceFourierKernel a n t)
      (Complex.I * ((a - (n : ℂ)) * entranceFourierKernel a n θ +
        (a + (n : ℂ) + 1) * entranceFourierKernel a (n + 1) θ)) θ := by
  have hsin : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hsinC : (Real.sin (θ / 2) : ℂ) ≠ 0 := by exact_mod_cast hsin.ne'
  have hcot : (1 - Complex.exp (-Complex.I * (θ : ℂ))) *
      (Real.cos (θ / 2) : ℂ) / (Real.sin (θ / 2) : ℂ) =
        Complex.I * (1 + Complex.exp (-Complex.I * (θ : ℂ))) :=
    (div_eq_iff hsinC).mpr (entrance_half_angle_identity θ)
  have he1 := (((hasDerivAt_id θ).ofReal_comp).const_mul (-Complex.I)).cexp
  have hen := (((hasDerivAt_id θ).ofReal_comp).const_mul (-Complex.I * (n : ℂ))).cexp
  have hd := ((hasDerivAt_const θ (1 : ℂ)).sub he1).mul
    ((hasDerivAt_entranceWeightKernel_theta a hθ).mul hen)
  convert hd using 1
  · rfl
  · simp only [entranceFourierKernel, entrance_phase_add_one, Pi.mul_apply, Pi.sub_apply,
      id_eq, Complex.ofReal_one, mul_one, zero_sub]
    linear_combination -(entranceWeightKernel a θ * a *
      Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ))) * hcot

/-- The adjacent Fourier-coefficient recurrence follows from angular integration by parts
for the source integral itself. -/
theorem entranceFourierWeight_recurrence {a : ℂ} (ha : 1 < a.re) (n : ℤ) :
    ((n : ℂ) + a + 1) * entranceFourierWeight a (n + 1) =
      ((n : ℂ) - a) * entranceFourierWeight a n := by
  have hπ : 0 < 2 * Real.pi := by positivity
  let H : ℝ → ℂ := fun θ => (1 - Complex.exp (-Complex.I * (θ : ℂ))) *
    entranceFourierKernel a n θ
  have hcontH : Continuous H := by
    apply Continuous.mul _ (continuous_entranceFourierKernel ha n)
    fun_prop
  have hcontD : Continuous (fun θ : ℝ =>
      Complex.I * ((a - (n : ℂ)) * entranceFourierKernel a n θ +
        (a + (n : ℂ) + 1) * entranceFourierKernel a (n + 1) θ)) :=
    continuous_const.mul ((continuous_const.mul (continuous_entranceFourierKernel ha n)).add
      (continuous_const.mul (continuous_entranceFourierKernel ha (n + 1))))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hπ.le hcontH.continuousOn
    (fun θ hθ => hasDerivAt_entrance_recurrence_primitive a n hθ)
    (hcontD.intervalIntegrable 0 (2 * Real.pi))
  have hH0 : H 0 = 0 := by
    simp only [H, entranceFourierKernel, entranceWeightKernel_zero, zero_mul, mul_zero]
  have hH2 : H (2 * Real.pi) = 0 := by
    simp only [H, entranceFourierKernel, entranceWeightKernel_two_pi, zero_mul, mul_zero]
  rw [hH2, hH0, sub_self] at hFTC
  have hin := (continuous_entranceFourierKernel ha n).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hin1 := (continuous_entranceFourierKernel ha (n + 1)).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hin.const_mul _) (hin1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
  have hrel := (mul_eq_zero.mp hFTC).resolve_left Complex.I_ne_zero
  simp only [entranceFourierWeight, ← intervalIntegral.integral_of_le hπ.le]
  linear_combination (((2 * Real.pi : ℝ) : ℂ)⁻¹) * hrel

end SineBetaBKT
