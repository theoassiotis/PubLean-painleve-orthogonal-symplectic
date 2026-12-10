module

public import SineBetaBKT.WeightedCorrection
public import SineBetaBKT.ConditionalTheorem11
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Identification of the corrected weighted physical limit in Step 4 of Lemma 4.1. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.Fourier

open Complex Filter
open scoped Topology

private theorem entranceFourierWeight_one {a : ℝ} (ha : 1 < a) :
    entranceFourierWeight a 1 = entranceFourierWeight a 0 * (fourierWeight a 1 : ℂ) := by
  have ha' : 1 < (a : ℂ).re := by simpa using ha
  have hrec := entranceFourierWeight_recurrence ha' 0
  simp only [Int.cast_zero, zero_add, zero_sub] at hrec
  have hne : (a : ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith
  rw [fourierWeight_one, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add,
    Complex.ofReal_one]
  field_simp [hne]
  linear_combination hrec

private theorem entrance_weight_mul_first_coefficient {a : ℝ} (ha : 1 < a) :
    entranceFourierWeight a 1 * coefficient a 1 1 = -I * entranceFourierWeight a 0 := by
  have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hane' : (a : ℂ) + 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    linarith
  rw [entranceFourierWeight_one ha, fourierWeight_one, coefficient_one_at_one]
  push_cast
  field_simp [hane, hane']

/-- The mode-two piece of the complex-coupling correction vanishes after the physical scaling. -/
theorem tendsto_weighted_second_correction_zero {a : ℝ} (ha : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x, 1 ≤ x → q x 0 = 1)
    (hdecay : HasAllPowerBounds q 0) :
    Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x * (x : ℂ)⁻¹ * q x 2)
      atTop (𝓝 0) := by
  obtain ⟨γ, hγ, h⟩ := supercritical_higher_decay ha hq hq0 hdecay
  obtain ⟨C, hC, hbound⟩ := h 0
  have hrate : 0 < γ + 1 - decay a := by linarith
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hrate).const_mul C)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  rw [norm_mul, norm_mul, norm_scalarIntegratingFactor 1 (decay a) hxpos.le,
    norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos]
  have h₂ := hbound x hx 2 (by norm_num)
  rw [pow_zero, one_mul] at h₂
  calc
    _ ≤ x ^ decay a * x⁻¹ * (C * x ^ (-γ)) :=
      mul_le_mul_of_nonneg_left h₂ (mul_nonneg (Real.rpow_nonneg hxpos.le _) (inv_nonneg.mpr hxpos.le))
    _ = C * x ^ (-(γ + 1 - decay a)) := by
      rw [← Real.rpow_neg_one x]
      calc
        _ = C * (x ^ decay a * x ^ (-1 : ℝ) * x ^ (-γ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
          congr 2
          ring

/-- After the correction, the physical weighted amplitude is exactly ψ₀ times U. -/
theorem tendsto_physical_weighted_amplitude {q : ℝ → ℝ → Modes} {U : ℝ → ℂ}
    (hdata : HasSineBetaFourierData q) (hdecay : HasUniformFourierDecay q)
    (hU : HasFirstModeAmplitude q U) {a : ℝ} (ha : 1 < a) :
    Tendsto (fun x => weightedIntegratingFactor (2 / (a : ℂ)) x *
      weightedFirstCorrection (2 / (a : ℂ)) (entranceFourierWeight a 0)
        (fun t => projectModes (weightedMode a (q a t))) x)
      atTop (𝓝 (entranceFourierWeight (a : ℂ) 0 * U a)) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  obtain ⟨hq, hq0, _, _⟩ := hdata a ha0
  obtain ⟨L, hL, ht⟩ := hU a ha
  have hsecond := tendsto_weighted_second_correction_zero ha hq
    (fun x hx => hq0 x (zero_lt_one.trans_le hx)) (hdecay a ha0)
  let ψ : ℤ → ℂ := entranceFourierWeight a
  let p : ℂ := 2 / (a : ℂ)
  have hp : p = (decay a : ℂ) := by simp [p, decay]
  have ht' := (tendsto_const_nhds (x := ψ 1)).mul ht
  have hs' := (tendsto_const_nhds (x := I * (1 + p) * ψ 2)).mul hsecond
  have hsum := ht'.add hs'
  have hcoeff : ψ 1 * L = ψ 0 * U a := by
    change entranceFourierWeight a 1 * L = _
    rw [entranceFourierWeight_one ha, mul_assoc, hL]
  rw [mul_zero, add_zero, hcoeff] at hsum
  apply hsum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change _ = weightedIntegratingFactor p x *
    weightedFirstCorrection p (ψ 0) (fun t => projectModes (weightedMode a (q a t))) x
  rw [show weightedIntegratingFactor p x = scalarIntegratingFactor 1 (decay a) x by
    rw [hp, weightedIntegratingFactor_ofReal _ hx]]
  have hψ : ψ 1 * coefficient a 1 1 = -I * ψ 0 := entrance_weight_mul_first_coefficient ha
  simp only [weightedFirstCorrection, projectModes, weightedMode, Nat.cast_zero, Nat.cast_one,
    zero_add, one_add_one_eq_two]
  change _ = scalarIntegratingFactor 1 (decay a) x *
    (ψ 1 * q a x 1 + I * (x : ℂ)⁻¹ * (ψ 0 + (1 + p) * (ψ 2 * q a x 2)))
  linear_combination
    -scalarIntegratingFactor 1 (decay a) x * (x : ℂ)⁻¹ * hψ

end SineBetaBKT.Fourier
