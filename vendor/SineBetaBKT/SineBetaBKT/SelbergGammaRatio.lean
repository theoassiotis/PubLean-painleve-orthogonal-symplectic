module

public import SineBetaBKT.SelbergLaguerreLimit

/-! The fixed-shift Gamma ratio in the Laguerre limit follows from the same
exponential domination and the ordinary beta integral. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace SineBetaBKT.Selberg.Corners

private theorem realBetaIntegral_eq {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, (1-t)^(b-1) * t^(s-1)) =
      Real.Gamma s * Real.Gamma b / Real.Gamma (s+b) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (s:ℂ) (b:ℂ)
    (by simpa only [Complex.ofReal_re] using hs)
    (by simpa only [Complex.ofReal_re] using hb)
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_div, Complex.ofReal_mul,
    ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal,
    Complex.ofReal_add, ← h, Complex.betaIntegral]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  have ht' : 0 ≤ 1-t := sub_nonneg.mpr ht.2.le
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht', Complex.ofReal_cpow ht.1.le,
    Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private theorem integral_cutoff_tendsto {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    Tendsto (fun N : ℕ => ∫ t in Ioi (0 : ℝ), betaCutoff N d t * t^(s-1))
      atTop (𝓝 (Real.Gamma s)) := by
  rw [Real.Gamma_eq_integral hs]
  have hm (N : ℕ) : Measurable (fun t : ℝ => betaCutoff N d t * t^(s-1)) :=
    (measurable_betaCutoff N d).mul (by fun_prop)
  apply tendsto_integral_of_dominated_convergence (fun t : ℝ => Real.exp (-t) * t^(s-1))
    (fun N => (hm N).aestronglyMeasurable) (Real.GammaIntegral_convergent hs)
  · intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    have hpt : 0 ≤ t^(s-1) := Real.rpow_nonneg ht' _
    have hb := betaCutoff_bounds (N := N) hd ht'
    rw [Real.norm_of_nonneg (mul_nonneg hb.1 hpt)]
    exact mul_le_mul_of_nonneg_right hb.2 hpt
  · exact ae_of_all _ (fun t => (betaCutoff_tendsto d t).mul_const _)

private theorem integral_cutoff_eq {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) {N : ℕ} (hN : 0 < N) :
    (∫ t in Ioi (0 : ℝ), betaCutoff N d t * t^(s-1)) =
      (N : ℝ)^s * (Real.Gamma s * Real.Gamma ((N : ℝ)+d+1) / Real.Gamma (s+((N : ℝ)+d+1))) := by
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let F := fun t : ℝ => (1-t)^((N:ℝ)+d) * t^(s-1)
  have cut : (∫ t in Ioi (0 : ℝ), betaCutoff N d t * t^(s-1)) =
      ∫ t in Ioo (0 : ℝ) N, (N:ℝ)^(s-1) * F ((N:ℝ)⁻¹*t) := by
    have hi : Ioi (0 : ℝ) ∩ Ioo 0 (N:ℝ) = Ioo 0 (N:ℝ) :=
      inter_eq_right.mpr Ioo_subset_Ioi_self
    conv_rhs => rw [← hi, ← setIntegral_indicator measurableSet_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 < t := ht
    dsimp only
    by_cases htN : t < (N:ℝ)
    · rw [indicator_of_mem (show t ∈ Ioo 0 (N:ℝ) from ⟨ht', htN⟩), betaCutoff, ite_eq_left htN]
      have hbi : 0 < 1-(N:ℝ)⁻¹*t := by
        rw [← div_eq_inv_mul]
        exact sub_pos.mpr ((div_lt_one hNR).mpr htN)
      dsimp only [F]
      rw [← div_eq_inv_mul, ← Real.rpow_natCast _ N,
        ← Real.rpow_add (show 0 < 1-t/(N:ℝ) from by rwa [div_eq_inv_mul]),
        Real.div_rpow ht'.le hNR.le]
      have hdN : (N:ℝ)^(s-1) ≠ 0 := (Real.rpow_pos_of_pos hNR _).ne'
      field_simp
    · have hout : t ∉ Ioo 0 (N:ℝ) := fun h => htN h.2
      rw [indicator_of_notMem hout, betaCutoff, ite_eq_right htN, zero_mul]
  rw [cut, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hNR.le,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left (f := F)
      (inv_ne_zero hNR.ne')]
  simp only [mul_zero, inv_mul_cancel₀ hNR.ne', inv_inv, smul_eq_mul]
  have hF : (∫ t in (0 : ℝ)..1, F t) =
      Real.Gamma s * Real.Gamma ((N:ℝ)+d+1) / Real.Gamma (s+((N:ℝ)+d+1)) := by
    simpa only [add_sub_cancel_right] using realBetaIntegral_eq hs (show 0 < (N:ℝ)+d+1 by linarith)
  have hpower : (N:ℝ)^(s-1)*(N:ℝ) = (N:ℝ)^s := by
    simpa only [sub_add_cancel, Real.rpow_one] using (Real.rpow_add hNR (s-1) 1).symm
  rw [hF, ← mul_assoc, hpower]

/-- Fixed positive difference and nonnegative offset in the Gamma ratio that
appears when taking the Laguerre limit of the Selberg product. -/
theorem tendsto_scaled_gamma_ratio {s d : ℝ} (hs : 0 < s) (hd : 0 ≤ d) :
    Tendsto (fun N : ℕ => (N:ℝ)^s * (Real.Gamma ((N:ℝ)+d+1) / Real.Gamma (s+((N:ℝ)+d+1))))
      atTop (𝓝 1) := by
  have hΓ : Real.Gamma s ≠ 0 := (Real.Gamma_pos_of_pos hs).ne'
  have h := (integral_cutoff_tendsto hs hd).div_const (Real.Gamma s)
  rw [div_self hΓ] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [integral_cutoff_eq hs hd hN]
  field_simp

end SineBetaBKT.Selberg.Corners
