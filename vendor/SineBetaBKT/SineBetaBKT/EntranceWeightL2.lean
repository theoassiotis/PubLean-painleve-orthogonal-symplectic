module

public import SineBetaBKT.EntranceWeights
public import Mathlib.Analysis.Fourier.AddCircle

/-! Finite Parseval bounds for the entrance Fourier coefficients, as in Section 4 (26). -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SineBetaBKT

/-- A normalized finite Bessel bound for a measurable bounded angular function. -/
theorem finite_angular_fourier_sq_bound
    {f : ℝ → ℂ} {B : ℝ} (hf : Measurable f) (hB : 0 ≤ B)
    (hbound : ∀ θ, ‖f θ‖ ≤ B) (s : Finset ℤ) :
    ∑ n ∈ s, ‖fourierCoeffOn (show 0 < 2 * Real.pi by positivity) f n‖ ^ 2 ≤ B ^ 2 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hL2 : MemLp f 2 ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))) :=
    MemLp.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hbound)
  have hnormint : IntervalIntegrable (fun θ => ‖f θ‖ ^ 2) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le).mpr
      (hL2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0))
  have hsum := hasSum_sq_fourierCoeffOn hπ hL2
  have hfinite := sum_le_hasSum s (fun n _ => sq_nonneg ‖fourierCoeffOn hπ f n‖) hsum
  have hint : (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2) ≤ (2 * Real.pi) * B ^ 2 := by
    calc
      _ ≤ ∫ _θ in (0 : ℝ)..(2 * Real.pi), B ^ 2 :=
        intervalIntegral.integral_mono hπ.le hnormint intervalIntegrable_const
          (fun θ => sq_le_sq₀ (norm_nonneg _) hB |>.mpr (hbound θ))
      _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  simp only [sub_zero, smul_eq_mul] at hfinite
  exact hfinite.trans ((mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hπ.le)).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ hπ.ne', one_mul]))

/-- The actual angular derivative of the entrance kernel on the open principal interval. -/
noncomputable def entranceAngularDerivative (a : ℂ) (θ : ℝ) : ℂ :=
  entranceWeightKernel a θ * a * (Real.cos (θ / 2) : ℂ) / (Real.sin (θ / 2) : ℂ)

theorem measurable_entranceAngularDerivative (a : ℂ) : Measurable (entranceAngularDerivative a) := by
  apply (((measurable_entranceWeightKernel a).mul measurable_const).mul
    (by fun_prop : Measurable (fun θ : ℝ => (Real.cos (θ / 2) : ℂ)))).div
  fun_prop

/-- The apparent cotangent singularity is canceled by the entrance power. -/
theorem norm_entranceAngularDerivative_le {a : ℂ} (ha : 1 < a.re) (θ : ℝ) :
    ‖entranceAngularDerivative a θ‖ ≤ ‖a‖ := by
  by_cases hb : entranceWeightBase θ = 0
  · simp [entranceAngularDerivative, entranceWeightKernel, hb]
  have hbpos : 0 < entranceWeightBase θ :=
    lt_of_le_of_ne (entranceWeightBase_nonneg θ) (Ne.symm hb)
  have hc : |Real.cos (θ / 2)| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  rw [entranceAngularDerivative, norm_div, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  change ‖entranceWeightKernel a θ‖ * ‖a‖ * |Real.cos (θ / 2)| / entranceWeightBase θ ≤ ‖a‖
  apply (div_le_iff₀ hbpos).mpr
  calc
    _ ≤ entranceWeightBase θ * ‖a‖ * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right (norm_entranceWeightKernel_le_base ha θ) (norm_nonneg _))
        hc (abs_nonneg _) (mul_nonneg (entranceWeightBase_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The chosen source Fourier integral agrees with Mathlib's interval Fourier coefficient. -/
theorem entranceFourierWeight_eq_fourierCoeffOn (a : ℂ) (n : ℤ) :
    entranceFourierWeight a n =
      fourierCoeffOn (show 0 < 2 * Real.pi by positivity) (entranceWeightKernel a) n := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hπC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, one_div, Complex.real_smul, Complex.ofReal_inv]
  rw [intervalIntegral.integral_of_le hπ.le]
  unfold entranceFourierWeight
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro θ _
  dsimp only
  rw [fourier_coe_apply]
  simp only [sub_zero]
  have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (θ : ℂ) /
      ((2 * Real.pi : ℝ) : ℂ)) = Complex.exp (-Complex.I * (n : ℂ) * (θ : ℂ)) := by
    congr 1
    push_cast
    field_simp
  rw [hexp, smul_eq_mul]
  exact mul_comm _ _

/-- The source angular derivative is integrable on the principal interval. -/
theorem integrableOn_entranceAngularDerivative {a : ℂ} (ha : 1 < a.re) :
    IntegrableOn (entranceAngularDerivative a) (Ioc 0 (2 * Real.pi)) := by
  apply (integrableOn_const (C := ‖a‖)
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
    (measurable_entranceAngularDerivative a).aestronglyMeasurable
  exact Eventually.of_forall (norm_entranceAngularDerivative_le ha)

/-- The nonzero Fourier modes of the angular derivative are `i n ψₙ`. -/
theorem fourierCoeffOn_entranceAngularDerivative {a : ℂ} (ha : 1 < a.re)
    {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn (show 0 < 2 * Real.pi by positivity) (entranceAngularDerivative a) n =
      Complex.I * (n : ℂ) * entranceFourierWeight a n := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hDint : IntervalIntegrable (entranceAngularDerivative a) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le).mpr
      (integrableOn_entranceAngularDerivative ha)
  have h := fourierCoeffOn_of_hasDerivAt_Ioo hπ hn
    (continuous_entranceWeightKernel ha).continuousOn
    (fun θ hθ => hasDerivAt_entranceWeightKernel_theta a (by
      simpa only [min_eq_left hπ.le, max_eq_right hπ.le] using hθ)) hDint
  rw [entranceWeightKernel_two_pi, entranceWeightKernel_zero, sub_self,
    mul_zero, zero_sub] at h
  have hfun : (fun θ : ℝ => entranceWeightKernel a θ * a *
      (Real.cos (θ / 2) : ℂ) / (Real.sin (θ / 2) : ℂ)) = entranceAngularDerivative a := by
    funext θ
    rfl
  rw [hfun] at h
  have h' : fourierCoeffOn hπ (entranceWeightKernel a) n =
      1 / (-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) *
        -((2 * (Real.pi : ℂ)) * fourierCoeffOn hπ (entranceAngularDerivative a) n) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, sub_zero] using h
  rw [entranceFourierWeight_eq_fourierCoeffOn, h']
  field_simp

/-- The unweighted finite Parseval bound, valid for every finite integer mode set. -/
theorem entranceFourierWeight_l2_bound {a : ℂ} (ha : 1 < a.re) (s : Finset ℤ) :
    ∑ n ∈ s, ‖entranceFourierWeight a n‖ ^ 2 ≤ 1 := by
  simp only [entranceFourierWeight_eq_fourierCoeffOn]
  simpa only [one_pow] using finite_angular_fourier_sq_bound
    (measurable_entranceWeightKernel a) zero_le_one
    (fun θ => (norm_entranceWeightKernel_le_base ha θ).trans (entranceWeightBase_le_one θ)) s

/-- The weighted finite Parseval bound for the entrance derivative, as in equation (26). -/
theorem entranceFourierWeight_weighted_l2_bound {a : ℂ} (ha : 1 < a.re) (s : Finset ℤ) :
    ∑ n ∈ s, (n : ℝ) ^ 2 * ‖entranceFourierWeight a n‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  apply le_trans (Finset.sum_le_sum (fun n _ => ?_))
    (finite_angular_fourier_sq_bound (measurable_entranceAngularDerivative a)
      (norm_nonneg a) (norm_entranceAngularDerivative_le ha) s)
  by_cases hn : n = 0
  · subst n
    simpa only [Int.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
      sq_nonneg ‖fourierCoeffOn (show 0 < 2 * Real.pi by positivity) (entranceAngularDerivative a) 0‖
  · rw [fourierCoeffOn_entranceAngularDerivative ha hn]
    simp only [norm_mul, Complex.norm_I, Complex.norm_intCast, one_mul, mul_pow, sq_abs,
      le_refl]

/-- Positive-rank specialization of the first bound in equation (26). -/
theorem entranceFourierWeight_positive_rank_l2_bound {a : ℂ} (ha : 1 < a.re) (R : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (R : ℤ), ‖entranceFourierWeight a n‖ ^ 2 ≤ 1 :=
  entranceFourierWeight_l2_bound ha _

/-- Positive-rank specialization of the derivative bound in equation (26). -/
theorem entranceFourierWeight_positive_rank_weighted_l2_bound {a : ℂ}
    (ha : 1 < a.re) (R : ℕ) :
    ∑ n ∈ Finset.Icc (1 : ℤ) (R : ℤ), (n : ℝ) ^ 2 * ‖entranceFourierWeight a n‖ ^ 2 ≤ ‖a‖ ^ 2 :=
  entranceFourierWeight_weighted_l2_bound ha _

end SineBetaBKT
