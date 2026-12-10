module

public import SineBetaBKT.FangSelbergTrace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Uniform one-coordinate bounds for the integrable collision singularities
in the actual Selberg flux. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Fang
open Selberg

lemma intervalIntegrable_abs_sub_rpow {q c : ℝ} (hq : 0 < q)
    (hc : c ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t : ℝ => |t-c|^(q-1)) volume 0 1 := by
  have hp : -1 < q-1 := by linarith
  have hl : IntervalIntegrable (fun t : ℝ => (c-t)^(q-1)) volume 0 c := by
    simpa using ((intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) hp).comp_sub_left c).symm
  have hr : IntervalIntegrable (fun t : ℝ => (t-c)^(q-1)) volume c 1 := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1-c) hp).comp_sub_right c
  have hl' : IntervalIntegrable (fun t : ℝ => |t-c|^(q-1)) volume 0 c := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.1).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le hc.1).mp hl).congr_fun _ measurableSet_Ioo
    intro t ht
    dsimp only
    rw [abs_of_neg (sub_neg.mpr ht.2),neg_sub]
  have hr' : IntervalIntegrable (fun t : ℝ => |t-c|^(q-1)) volume c 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hc.2).mpr
    apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le hc.2).mp hr).congr_fun _ measurableSet_Ioo
    intro t ht
    dsimp only
    rw [abs_of_pos (sub_pos.mpr ht.1)]
  exact hl'.trans hr'

lemma integral_abs_sub_rpow {q c : ℝ} (hq : 0 < q) (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, |t-c|^(q-1))=(c^q+(1-c)^q)/q := by
  have hi := intervalIntegrable_abs_sub_rpow hq hc
  have hl : (∫ t in (0 : ℝ)..c, |t-c|^(q-1))=∫ t in (0 : ℝ)..c, (c-t)^(q-1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hc.1] at ht
    have ht' : t ≤ c := ht.2
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr ht'),neg_sub]
  have hr : (∫ t in c..1, |t-c|^(q-1))=∫ t in c..1, (t-c)^(q-1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hc.2] at ht
    have ht' : c ≤ t := ht.1
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr ht')]
  have hi₁ : IntervalIntegrable (fun t : ℝ => |t-c|^(q-1)) volume 0 c := hi.mono_set (by simpa only [uIcc_of_le zero_le_one,uIcc_of_le hc.1] using Icc_subset_Icc le_rfl hc.2)
  have hi₂ : IntervalIntegrable (fun t : ℝ => |t-c|^(q-1)) volume c 1 := hi.mono_set (by simpa only [uIcc_of_le zero_le_one,uIcc_of_le hc.2] using Icc_subset_Icc hc.1 le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,hl,hr,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y^(q-1)) c,
    intervalIntegral.integral_comp_sub_right (fun y : ℝ => y^(q-1)) c]
  simp only [sub_self,sub_zero]
  rw [integral_rpow (Or.inl (by linarith : -1 < q-1)),
    integral_rpow (Or.inl (by linarith : -1 < q-1))]
  rw [show q-1+1=q by ring,Real.zero_rpow hq.ne']
  ring

/-- Uniform collision-kernel L1 bound, including endpoint collision values. -/
lemma integral_abs_sub_rpow_le {q c : ℝ} (hq : 0 < q) (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, |t-c|^(q-1)) ≤ 2/q := by
  rw [integral_abs_sub_rpow hq hc]
  apply (div_le_div_iff_of_pos_right hq).mpr
  have h1 := Real.rpow_le_one hc.1 hc.2 hq.le
  have h2 := Real.rpow_le_one (sub_nonneg.mpr hc.2) (by linarith [hc.1] : 1-c ≤ 1) hq.le
  linarith

lemma integral_selberg_collision_le {m : ℕ} (hm : 0 < m) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, |t-c|^(differenceExponent m-1)) ≤ (m : ℝ) := by
  have hh := integral_abs_sub_rpow_le (q := differenceExponent m) (by unfold differenceExponent; positivity) hc
  convert hh using 1
  unfold differenceExponent
  field_simp

end SineBetaBKT.Fang
