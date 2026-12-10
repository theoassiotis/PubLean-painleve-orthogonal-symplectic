module

public import SineBetaBKT.WeightedMoments
public import SineBetaBKT.ScalarDecay
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The first-mode correction at complex coupling, equations (36) and (37). -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.Fourier

open Complex

/-- Complex exponent with the real logarithm, used only at positive times. -/
noncomputable def timePower (p : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (p * (Real.log x : ℂ))

noncomputable def weightedIntegratingFactor (p : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-I * (x : ℂ)) * timePower p x

theorem norm_timePower (p : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖timePower p x‖ = x ^ p.re := by
  rw [timePower, Complex.norm_exp, Complex.mul_re]
  simp [Real.rpow_def_of_pos hx, mul_comm]

theorem norm_weightedIntegratingFactor (p : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖weightedIntegratingFactor p x‖ = x ^ p.re := by
  simp [weightedIntegratingFactor, Complex.norm_exp, Complex.mul_re,
    norm_timePower p hx]

theorem weightedIntegratingFactor_ofReal (p : ℝ) {x : ℝ} (hx : 0 < x) :
    weightedIntegratingFactor (p : ℂ) x = scalarIntegratingFactor 1 p x := by
  rw [weightedIntegratingFactor, timePower, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
    mul_comm p (Real.log x), ← Real.rpow_def_of_pos hx]
  simp [scalarIntegratingFactor]

theorem timePower_sub_two (p : ℂ) {x : ℝ} (hx : 0 < x) :
    timePower (p - 2) x = timePower p x * ((x : ℂ)⁻¹) ^ 2 := by
  have hexp : Complex.exp ((Real.log x : ℝ) : ℂ) = (x : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hx]
  rw [timePower, sub_mul, Complex.exp_sub, show (2 : ℂ) = (2 : ℕ) by norm_num, Complex.exp_nat_mul,
    hexp, timePower]
  rw [div_eq_mul_inv, inv_pow]

theorem hasDerivAt_weightedIntegratingFactor (p : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (weightedIntegratingFactor p)
      (weightedIntegratingFactor p x * (p * (x : ℂ)⁻¹ - I)) x := by
  have ht := ((Real.hasDerivAt_log hx.ne').ofReal_comp.const_mul p).cexp
  have he := ((hasDerivAt_id x).ofReal_comp.const_mul (-I)).cexp
  convert he.mul ht using 1
  · rfl
  · simp only [weightedIntegratingFactor, timePower, id_eq, Complex.ofReal_inv,
      Complex.ofReal_one, mul_one]
    ring

/-- The corrected first mode in equation (36). -/
noncomputable def weightedFirstCorrection (p ψ₀ : ℂ) (z : ℝ → ℕ → ℂ) (x : ℝ) : ℂ :=
  z x 0 + I * (x : ℂ)⁻¹ * (ψ₀ + (1 + p) * z x 1)

/-- The linear combination of the first three weighted modes in (37). -/
noncomputable def weightedCorrectionForcing (p : ℂ) (u : ℕ → ℂ) : ℂ :=
  I * (1 + p) * ((p - 2) * u 0 - (3 * p + 1) * u 1 + (3 * p + 2) * u 2)

/-- The two relevant rows of (25) give the corrected scalar differential equation. -/
theorem hasDerivAt_weightedFirstCorrection {p ψ₀ : ℂ} {z : ℝ → ℕ → ℂ}
    {x : ℝ} (hx : 0 < x)
    (hz₁ : HasDerivAt (fun t => z t 0)
      (I * z x 0 + (x : ℂ)⁻¹ * (-p * z x 0 - ψ₀ + (1 + p) * z x 1)) x)
    (hz₂ : HasDerivAt (fun t => z t 1)
      (2 * I * z x 1 + (x : ℂ)⁻¹ *
        (-4 * p * z x 1 + (p - 2) * z x 0 + (3 * p + 2) * z x 2)) x) :
    HasDerivAt (weightedFirstCorrection p ψ₀ z)
      ((I - p * (x : ℂ)⁻¹) * weightedFirstCorrection p ψ₀ z x +
        ((x : ℂ)⁻¹) ^ 2 * (I * (p - 1) * ψ₀ + weightedCorrectionForcing p (z x))) x := by
  have hInv : HasDerivAt (fun t : ℝ => (t : ℂ)⁻¹) (-((x : ℂ)⁻¹) ^ 2) x := by
    convert ((hasDerivAt_id x).inv hx.ne').ofReal_comp using 1
    · funext t
      simp
    · simp only [id_eq, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_pow]
      rw [inv_pow]
      ring
  convert hz₁.add ((hInv.const_mul I).mul ((hz₂.const_mul (1 + p)).const_add ψ₀)) using 1
  · rfl
  · unfold weightedFirstCorrection weightedCorrectionForcing
    linear_combination ((x : ℂ)⁻¹ * (ψ₀ - (1 + p) * z x 1)) * Complex.I_sq

/-- The differentiated integrating-factor identity, equation (37). -/
theorem hasDerivAt_weightedCorrectedAmplitude {p ψ₀ : ℂ} {z : ℝ → ℕ → ℂ}
    {x : ℝ} (hx : 0 < x)
    (hz₁ : HasDerivAt (fun t => z t 0)
      (I * z x 0 + (x : ℂ)⁻¹ * (-p * z x 0 - ψ₀ + (1 + p) * z x 1)) x)
    (hz₂ : HasDerivAt (fun t => z t 1)
      (2 * I * z x 1 + (x : ℂ)⁻¹ *
        (-4 * p * z x 1 + (p - 2) * z x 0 + (3 * p + 2) * z x 2)) x) :
    HasDerivAt (fun t => weightedIntegratingFactor p t * weightedFirstCorrection p ψ₀ z t)
      (weightedIntegratingFactor (p - 2) x *
        (I * (p - 1) * ψ₀ + weightedCorrectionForcing p (z x))) x := by
  convert (hasDerivAt_weightedIntegratingFactor p hx).mul
    (hasDerivAt_weightedFirstCorrection hx hz₁ hz₂) using 1
  unfold weightedIntegratingFactor
  rw [timePower_sub_two p hx]
  ring

end SineBetaBKT.Fourier
