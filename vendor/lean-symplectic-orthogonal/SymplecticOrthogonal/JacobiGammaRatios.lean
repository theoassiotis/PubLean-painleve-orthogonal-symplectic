module

public import InverseWishart.GammaRatios

/-! Fixed Gamma shifts in the pure USp and SO torus moments. -/

open Filter
open scoped Topology

public noncomputable section

namespace SymplecticOrthogonal

private theorem tendsto_gammaRatio_normalized_of_pos (c s : ℝ) (hc : 0 < c) (hs : 0 < c + s) :
    Tendsto (fun N : ℕ => Real.Gamma ((N : ℝ) + c + s) /
      Real.Gamma ((N : ℝ) + c) / (N : ℝ) ^ s) atTop (𝓝 1) := by
  have h1 := InverseWishart.tendsto_gammaFactorialRatio (c + s - 1) (by linarith)
  have h2 := InverseWishart.tendsto_gammaFactorialRatio (c - 1) (by linarith)
  have H := h1.div h2 one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hg : 0 < Real.Gamma ((N : ℝ) + c) := Real.Gamma_pos_of_pos (by linarith)
  change (Real.Gamma ((N : ℝ) + (c + s - 1) + 1) / (N.factorial * (N : ℝ) ^ (c + s - 1))) /
      (Real.Gamma ((N : ℝ) + (c - 1) + 1) / (N.factorial * (N : ℝ) ^ (c - 1))) = _
  rw [show (N : ℝ) + (c + s - 1) + 1 = (N : ℝ) + c + s by ring,
    show (N : ℝ) + (c - 1) + 1 = (N : ℝ) + c by ring,
    show c + s - 1 = (c - 1) + s by ring, Real.rpow_add hp]
  have hf : (N.factorial : ℝ) ≠ 0 := by positivity
  field_simp [hg.ne', hf, (Real.rpow_pos_of_pos hp (c - 1)).ne', (Real.rpow_pos_of_pos hp s).ne']

/-- All fixed nonnegative base shifts, including the orthogonal integer endpoint. -/
theorem tendsto_gammaRatio_normalized (c s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ => Real.Gamma ((N : ℝ) + c + s) /
      Real.Gamma ((N : ℝ) + c) / (N : ℝ) ^ s) atTop (𝓝 1) := by
  rcases eq_or_lt_of_le hc with hr | hc
  · subst c
    have H := tendsto_gammaRatio_normalized_of_pos 1 s zero_lt_one (by linarith)
    have hsN : Tendsto (fun N : ℕ => s / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat s
    have hI : Tendsto (fun N : ℕ => (1 + s / (N : ℝ))⁻¹) atTop (𝓝 1) := by
      have ht := (hsN.const_add 1)
      simpa using ht.inv₀ (by norm_num)
    have H' := H.mul hI
    rw [mul_one] at H'
    refine H'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hps : 0 < (N : ℝ) + s := by linarith
    change (Real.Gamma ((N : ℝ) + 1 + s) / Real.Gamma ((N : ℝ) + 1) / (N : ℝ) ^ s) *
      (1 + s / (N : ℝ))⁻¹ = _
    rw [show (N : ℝ) + 1 + s = ((N : ℝ) + s) + 1 by ring,
      Real.Gamma_add_one hps.ne', Real.Gamma_add_one hp.ne', add_zero]
    field_simp [hp.ne', hps.ne', (Real.Gamma_pos_of_pos hp).ne',
      (Real.rpow_pos_of_pos hp s).ne']
  · exact tendsto_gammaRatio_normalized_of_pos c s hc (by linarith)

end SymplecticOrthogonal
