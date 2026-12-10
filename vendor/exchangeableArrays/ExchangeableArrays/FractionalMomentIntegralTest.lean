import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A power comparison test for a positive integrand with a linear asymptotic at zero. -/

open Filter MeasureTheory Set
open scoped Topology

namespace ExchangeableArrays

private theorem measurable_div_rpow {g : ℝ → ℝ} (hg : Measurable g) (p : ℝ) :
    Measurable (fun t : ℝ => g t / t ^ (p + 1)) :=
  hg.div (measurable_id.pow_const _)

private theorem div_rpow_nonneg {g : ℝ → ℝ} {p t : ℝ}
    (hg : 0 ≤ g t) (ht : 0 < t) : 0 ≤ g t / t ^ (p + 1) :=
  div_nonneg hg (Real.rpow_nonneg ht.le _)

/-- Boundedness controls the tail of the fractional-moment integral for every positive exponent. -/
theorem integrableOn_div_rpow_tail {g : ℝ → ℝ} {p δ B : ℝ}
    (hg : Measurable g) (hδ : 0 < δ) (hp : 0 < p)
    (h_nonneg : ∀ t > δ, 0 ≤ g t) (h_bound : ∀ t > δ, g t ≤ B) :
    IntegrableOn (fun t : ℝ => g t / t ^ (p + 1)) (Ioi δ) := by
  have h_power := integrableOn_Ioi_rpow_of_lt (a := -(p + 1)) (by linarith) hδ
  apply (h_power.const_mul B).mono' (measurable_div_rpow hg p).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht₀ : 0 < t := hδ.trans ht
  rw [Real.norm_of_nonneg (div_rpow_nonneg (h_nonneg t ht) ht₀),
    div_eq_mul_inv, ← Real.rpow_neg ht₀.le]
  exact mul_le_mul_of_nonneg_right (h_bound t ht) (Real.rpow_nonneg ht₀.le _)

private theorem div_rpow_eq_mul_rpow {g : ℝ → ℝ} {p t : ℝ} (ht : 0 < t) :
    g t / t ^ (p + 1) = (g t / t) * t ^ (-p) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg ht.le, show -(p + 1) = -1 + -p by ring,
    Real.rpow_add ht, Real.rpow_neg_one]
  ring

private theorem integrableOn_div_rpow_near_zero_iff {g : ℝ → ℝ} {p δ c C : ℝ}
    (hg : Measurable g) (hδ : 0 < δ) (hc : 0 < c)
    (h_nonneg : ∀ t ∈ Ioo 0 δ, 0 ≤ g t)
    (h_compare : ∀ t ∈ Ioo 0 δ, c ≤ g t / t ∧ g t / t ≤ C) :
    IntegrableOn (fun t : ℝ => g t / t ^ (p + 1)) (Ioo 0 δ) ↔ p < 1 := by
  have h_power := intervalIntegral.integrableOn_Ioo_rpow_iff (s := -p) hδ
  constructor
  · intro h
    have hb : IntegrableOn (fun t : ℝ => c * t ^ (-p)) (Ioo 0 δ) := by
      apply h.mono' (by fun_prop)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg hc.le (Real.rpow_nonneg ht.1.le _)),
        div_rpow_eq_mul_rpow ht.1]
      exact mul_le_mul_of_nonneg_right (h_compare t ht).1 (Real.rpow_nonneg ht.1.le _)
    have hr : IntegrableOn (fun t : ℝ => t ^ (-p)) (Ioo 0 δ) := by
      simpa only [IntegrableOn, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hb.const_mul c⁻¹
    linarith [h_power.mp hr]
  · intro hp
    have hr := (h_power.mpr (by linarith)).const_mul C
    apply hr.mono' (measurable_div_rpow hg p).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (div_rpow_nonneg (h_nonneg t ht) ht.1),
      div_rpow_eq_mul_rpow ht.1]
    exact mul_le_mul_of_nonneg_right (h_compare t ht).2 (Real.rpow_nonneg ht.1.le _)

/-- A positive finite limit of `g t / t` at zero makes the local threshold exact,
and boundedness of `g` supplies the integrable tail. -/
theorem integrableOn_div_rpow_iff_of_tendsto_div {g : ℝ → ℝ} {p a : ℝ}
    (hg : Measurable g) (h_nonneg : ∀ t > 0, 0 ≤ g t)
    (h_bound : ∃ B : ℝ, ∀ t > 0, g t ≤ B)
    (h_limit : Tendsto (fun t : ℝ => g t / t) (𝓝[>] (0 : ℝ)) (𝓝 a))
    (ha : 0 < a) (hp : 0 < p) :
    IntegrableOn (fun t : ℝ => g t / t ^ (p + 1)) (Ioi 0) ↔ p < 1 := by
  have h_a : a ∈ Ioo (a / 2) (a + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hδ'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (h_limit.eventually (Ioo_mem_nhds h_a.1 h_a.2))
  have h_near := integrableOn_div_rpow_near_zero_iff (p := p) hg hδ (by positivity : 0 < a / 2)
    (fun t ht => h_nonneg t ht.1) (fun _ ht => ⟨(hδ' ht).1.le, (hδ' ht).2.le⟩)
  constructor
  · intro h
    exact h_near.mp (h.mono_set Ioo_subset_Ioi_self)
  · intro h
    obtain ⟨B, hB⟩ := h_bound
    have h_tail := integrableOn_div_rpow_tail hg hδ hp
      (fun t ht => h_nonneg t (hδ.trans ht)) (fun t ht => hB t (hδ.trans ht))
    rw [← Ioc_union_Ioi_eq_Ioi hδ.le]
    exact ((h_near.mpr h).congr_set_ae Ioo_ae_eq_Ioc.symm).union h_tail

/-- The positive-half-axis fractional-moment integral is finite exactly below exponent one. -/
theorem lintegral_ofReal_div_rpow_lt_top_iff_of_tendsto_div {g : ℝ → ℝ} {p a : ℝ}
    (hg : Measurable g) (h_nonneg : ∀ t > 0, 0 ≤ g t)
    (h_bound : ∃ B : ℝ, ∀ t > 0, g t ≤ B)
    (h_limit : Tendsto (fun t : ℝ => g t / t) (𝓝[>] (0 : ℝ)) (𝓝 a))
    (ha : 0 < a) (hp : 0 < p) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t / t ^ (p + 1))) < ⊤ ↔ p < 1 := by
  rw [lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable
    (measurable_div_rpow hg p).aestronglyMeasurable]
  · exact integrableOn_div_rpow_iff_of_tendsto_div hg h_nonneg h_bound h_limit ha hp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact div_rpow_nonneg (h_nonneg t ht) ht

end ExchangeableArrays
