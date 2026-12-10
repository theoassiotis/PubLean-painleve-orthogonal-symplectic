module

public import PainleveOrthogonalSymplectic.LaplaceMoment
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Absolute Mellin integrability from a finite complex moment.
The nonnegative product kernel is integrated first in the time variable;
the Gamma integral then reduces product integrability to the given moment. -/

open MeasureTheory Set
open scoped Classical

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The real Gamma evaluation of the absolute Mellin kernel. -/
theorem mellin_abs_kernel_integral {y : ℝ} (hy : 0 < y) (r : ℝ) (n : ℕ)
    (hn : r < n) :
    (∫ z : ℝ in Ioi 0, z ^ ((n : ℝ) - r - 1) *
      (y ^ n * Real.exp (-z * y))) = Real.Gamma ((n : ℝ) - r) * y ^ r := by
  have ha : 0 < (n : ℝ) - r := sub_pos.mpr hn
  calc
    _ = y ^ n * ∫ z : ℝ in Ioi 0, z ^ (((n : ℝ) - r) - 1) * Real.exp (-(y * z)) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      dsimp only
      rw [show -(y * z) = -z * y by ring]
      ring
    _ = y ^ n * ((1 / y) ^ ((n : ℝ) - r) * Real.Gamma ((n : ℝ) - r)) := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hy]
    _ = _ := by
      rw [one_div, Real.inv_rpow hy.le, ← Real.rpow_neg hy.le,
        ← Real.rpow_natCast y n]
      calc
        _ = Real.Gamma ((n : ℝ) - r) * (y ^ (n : ℝ) * y ^ (-((n : ℝ) - r))) := by ring
        _ = _ := by rw [← Real.rpow_add hy]; congr 2; ring

theorem integrableOn_mellin_abs_kernel {y : ℝ} (hy : 0 < y) (r : ℝ) (n : ℕ)
    (hn : r < n) :
    IntegrableOn (fun z : ℝ => z ^ ((n : ℝ) - r - 1) *
      (y ^ n * Real.exp (-z * y))) (Ioi 0) := by
  have hs : -1 < (n : ℝ) - r - 1 := by linarith
  have hI : IntegrableOn (fun z : ℝ => y ^ n *
      (z ^ ((n : ℝ) - r - 1) * Real.exp (-y * z ^ (1 : ℝ)))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs (p := 1) zero_lt_one hy).const_mul (y ^ n)
  refine hI.congr_fun (fun z hz => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_one, show -y * z = -z * y by ring]
  ring

/-- A finite complex moment implies the absolute integrability condition of
Lemma 6.2. Positivity is only required almost surely, and the measure is finite. -/
theorem integrableOn_mellin_laplace_of_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY₀ : ∀ᵐ ω ∂μ, 0 < Y ω) (h : ℂ) (n : ℕ) (hn : h.re < n)
    (hMoment : Integrable (fun ω => positiveCpow (Y ω) h) μ) :
    IntegrableOn (fun z : ℝ => z ^ ((n : ℝ) - h.re - 1) *
      |iteratedDeriv n (laplace μ Y) z|) (Ioi 0) := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let K (p : Ω × ℝ) : ℝ := p.2 ^ ((n : ℝ) - h.re - 1) *
    (Y p.1 ^ n * Real.exp (-p.2 * Y p.1))
  have hKm : Measurable K :=
    (measurable_snd.pow_const _).mul (((hY.comp measurable_fst).pow_const n).mul
      (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul (hY.comp measurable_fst))))
  have hPower : Integrable (fun ω => Y ω ^ h.re) μ := by
    refine hMoment.norm.congr ?_
    filter_upwards [hY₀] with ω hω
    exact norm_positiveCpow hω h
  have hKprod : Integrable K (μ.prod ν) := by
    apply (integrable_prod_iff hKm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hY₀] with ω hω
      exact integrableOn_mellin_abs_kernel hω h.re n hn
    · refine (hPower.const_mul (Real.Gamma ((n : ℝ) - h.re))).congr ?_
      filter_upwards [hY₀] with ω hω
      rw [← mellin_abs_kernel_integral hω h.re n hn]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
      exact (Real.norm_of_nonneg
        (mul_nonneg (Real.rpow_nonneg hz.le _) (mul_nonneg (pow_nonneg hω.le _) (Real.exp_nonneg _)))).symm
  have hYnonneg := hY₀.mono fun _ hω => hω.le
  have houter := hKprod.integral_prod_right
  refine houter.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with z hz
  have hsign : |iteratedDeriv n (laplace μ Y) z| =
      ∫ ω, Y ω ^ n * Real.exp (-z * Y ω) ∂μ := by
    rw [iteratedDeriv_laplace hY hYnonneg n hz, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
    apply abs_of_nonneg
    exact integral_nonneg_of_ae (hYnonneg.mono fun ω hω =>
      mul_nonneg (pow_nonneg hω _) (Real.exp_nonneg _))
  rw [hsign]
  simp only [K, integral_const_mul]

/-- For a positive random variable and a finite measure, the absolute Mellin
condition is equivalent to finiteness of the corresponding complex moment. -/
theorem integrableOn_mellin_laplace_iff_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY₀ : ∀ᵐ ω ∂μ, 0 < Y ω) (h : ℂ) (n : ℕ) (hn : h.re < n) :
    IntegrableOn (fun z : ℝ => z ^ ((n : ℝ) - h.re - 1) *
      |iteratedDeriv n (laplace μ Y) z|) (Ioi 0) ↔
      Integrable (fun ω => positiveCpow (Y ω) h) μ := by
  constructor
  · intro hAbs
    exact (laplace_moment_identity hY hY₀ h n hn hAbs).1
  · exact integrableOn_mellin_laplace_of_moment hY hY₀ h n hn

/-- The Mellin representation with its absolute integrability discharged by
the given finite moment, rather than imposed as a separate transform hypothesis. -/
theorem laplace_moment_identity_of_moment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY₀ : ∀ᵐ ω ∂μ, 0 < Y ω) (h : ℂ) (n : ℕ) (hn : h.re < n)
    (hMoment : Integrable (fun ω => positiveCpow (Y ω) h) μ) :
    IntegrableOn (fun z : ℝ => z ^ ((n : ℝ) - h.re - 1) *
      |iteratedDeriv n (laplace μ Y) z|) (Ioi 0) ∧
    IntegrableOn (fun z : ℝ => positiveCpow z ((n : ℂ) - h - 1) *
      ((iteratedDeriv n (laplace μ Y) z : ℝ) : ℂ)) (Ioi 0) ∧
    (∫ ω, positiveCpow (Y ω) h ∂μ) = laplaceMoment (laplace μ Y) h n := by
  have hAbs := integrableOn_mellin_laplace_of_moment hY hY₀ h n hn hMoment
  exact ⟨hAbs, (laplace_moment_identity hY hY₀ h n hn hAbs).2⟩

end

end PainleveOrthogonalSymplectic
