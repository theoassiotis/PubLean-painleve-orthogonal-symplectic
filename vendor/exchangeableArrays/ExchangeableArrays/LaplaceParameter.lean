module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Holomorphic dependence on the exponent of a positive weight in Lemma 4.1. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace ExchangeableArrays

/-- The unnormalised integral of an observable against an exponential weight. -/
noncomputable def laplaceWeightedIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g : Ω → ℝ) (f : Ω → ℂ) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (-z * (g x : ℂ)) * f x ∂μ

private theorem norm_exp_neg_mul_real (z : ℂ) (u : ℝ) :
    ‖Complex.exp (-z * (u : ℂ))‖ = Real.exp (-z.re * u) := by
  rw [Complex.norm_exp, Complex.mul_re]
  simp

/-- Bounds on the closed half-plane follow from the real weight at its left edge. -/
theorem norm_laplaceWeightedIntegral_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {g : Ω → ℝ} (hg : ∀ x, 0 ≤ g x) (f : Ω → ℂ) {b : ℝ} {z : ℂ}
    (hz : b ≤ z.re) (hi : Integrable (fun x => Real.exp (-b * g x) * ‖f x‖) μ) :
    ‖laplaceWeightedIntegral μ g f z‖ ≤ ∫ x, Real.exp (-b * g x) * ‖f x‖ ∂μ := by
  apply norm_integral_le_of_norm_le hi
  apply ae_of_all
  intro x
  rw [norm_mul, norm_exp_neg_mul_real]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hz) (hg x))) (norm_nonneg _)

/-- Domination on every real line in an open right half-plane permits complex
differentiation there. A line strictly to the left absorbs the logarithmic
factor introduced by differentiating a positive weight. -/
theorem differentiableOn_laplaceWeightedIntegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {g : Ω → ℝ} {f : Ω → ℂ} {a : ℝ} (hg : Measurable g)
    (hgn : ∀ x, 0 ≤ g x) (hf : Measurable f)
    (hInt : ∀ b : ℝ, a < b → Integrable (fun x => Real.exp (-b * g x) * ‖f x‖) μ) :
    DifferentiableOn ℂ (laplaceWeightedIntegral μ g f) {z | a < z.re} := by
  intro z hz
  change a < z.re at hz
  let b := (a + z.re) / 2
  let ε := (z.re - b) / 2
  have hab : a < b := by dsimp only [b]; linarith
  have hε : 0 < ε := by dsimp only [ε, b]; linarith
  have hz' : b + ε < z.re := by dsimp only [ε, b]; linarith
  let S : Set ℂ := {w | b + ε < w.re}
  have hS : S ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz'
  let F (w : ℂ) (x : Ω) : ℂ := Complex.exp (-w * (g x : ℂ)) * f x
  let F' (w : ℂ) (x : Ω) : ℂ := Complex.exp (-w * (g x : ℂ)) * (-(g x : ℂ)) * f x
  have hgC : Measurable (fun x => (g x : ℂ)) := Complex.continuous_ofReal.measurable.comp hg
  have hF (w : ℂ) : Measurable (F w) :=
    (Complex.continuous_exp.measurable.comp (measurable_const.mul hgC)).mul hf
  have hF' : Measurable (F' z) :=
    ((Complex.continuous_exp.measurable.comp (measurable_const.mul hgC)).mul hgC.neg).mul hf
  have hIntF : Integrable (F z) μ := by
    apply (hInt b hab).mono' (hF z).aestronglyMeasurable
    apply ae_of_all
    intro x
    dsimp only [F]
    rw [norm_mul, norm_exp_neg_mul_real]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith) (hgn x))) (norm_nonneg _)
  have hbnd : ∀ᵐ x ∂μ, ∀ w ∈ S, ‖F' w x‖ ≤
      (Real.exp (-b * g x) * ‖f x‖) * ε⁻¹ := by
    apply ae_of_all
    intro x w hw
    change b + ε < w.re at hw
    have hDecay : g x * Real.exp (-(ε * g x)) ≤ ε⁻¹ := by
      have h := (Real.mul_exp_neg_le_exp_neg_one (ε * g x)).trans
        (Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0))
      rw [inv_eq_one_div]
      apply (le_div_iff₀ hε).mpr
      simpa only [mul_assoc, mul_left_comm, mul_comm] using h
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_neg, norm_exp_neg_mul_real, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hgn x)]
    calc
      _ ≤ Real.exp (-(b + ε) * g x) * g x * ‖f x‖ := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) (hgn x))) (hgn x)) (norm_nonneg _)
      _ = (Real.exp (-b * g x) * ‖f x‖) * (g x * Real.exp (-(ε * g x))) := by
        rw [show -(b + ε) * g x = -b * g x + -(ε * g x) by ring, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDecay (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
  have hDiff : ∀ᵐ x ∂μ, ∀ w ∈ S, HasDerivAt (fun u => F u x) (F' w x) w := by
    apply ae_of_all
    intro x w _
    have h := (((hasDerivAt_id w).neg.mul_const (g x : ℂ)).cexp.mul_const (f x))
    simpa [F, F'] using h
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS
    (Eventually.of_forall fun w => (hF w).aestronglyMeasurable) hIntF hF'.aestronglyMeasurable
    hbnd ((hInt b hab).mul_const _) hDiff).2.differentiableAt.differentiableWithinAt

end ExchangeableArrays
