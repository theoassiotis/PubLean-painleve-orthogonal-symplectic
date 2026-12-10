module

public import SineBetaBKT.Statements
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UrysohnsLemma

/-! Uniqueness of the continuous factorial two-point representative from §1.1. -/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set
open scoped CompactlySupported

namespace SineBetaBKT

/-- An inequality on nonnegative compact tests gives a pointwise inequality for continuous
real densities for a measure that is finite on compacts and positive on nonempty open sets. -/
theorem continuous_le_of_nonneg_compact_integrals_measure
    {X : Type*} [TopologicalSpace X] [RegularSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {r s : X → ℝ} (hr : Continuous r) (hs : Continuous s)
    (hle : ∀ f : X →C_c ℝ, (∀ z, 0 ≤ f z) →
      (∫ z, f z * r z ∂μ) ≤
        ∫ z, f z * s z ∂μ) : ∀ z, r z ≤ s z := by
  intro z
  by_contra hnot
  have hz : s z < r z := lt_of_not_ge hnot
  let U : Set X := {w | s w < r w}
  have hU : IsOpen U := isOpen_lt hs hr
  obtain ⟨g, hg_one, hg_zero, hg_comp, hg_range⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton : IsCompact {z})
      hU.isClosed_compl (by
        rw [disjoint_compl_right_iff_subset]
        exact singleton_subset_iff.mpr hz)
  let f : X →C_c ℝ := ⟨g, hg_comp⟩
  have hf : ∀ w, 0 ≤ f w := fun w => (hg_range w).1
  have hprod : Continuous (fun w => f w * (r w - s w)) :=
    g.continuous.mul (hr.sub hs)
  have hcomp : HasCompactSupport (fun w => f w * (r w - s w)) :=
    hg_comp.mul_right
  have hnonneg : 0 ≤ (fun w => f w * (r w - s w)) := by
    intro w
    by_cases hw : w ∈ U
    · exact mul_nonneg (hf w) (sub_nonneg.mpr (le_of_lt hw))
    · have hzero : f w = 0 := hg_zero hw
      simp only [hzero, zero_mul, Pi.zero_apply, le_refl]
  have hpos : 0 < ∫ w, f w * (r w - s w) ∂μ :=
    hprod.integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp hnonneg (by
      have hone : f z = 1 := hg_one (mem_singleton z)
      rw [hone, one_mul]
      exact sub_ne_zero.mpr (ne_of_gt hz))
  have hr_int : Integrable (fun w => f w * r w) μ :=
    (g.continuous.mul hr).integrable_of_hasCompactSupport hg_comp.mul_right
  have hs_int : Integrable (fun w => f w * s w) μ :=
    (g.continuous.mul hs).integrable_of_hasCompactSupport hg_comp.mul_right
  have hnonpos : (∫ w, f w * (r w - s w) ∂μ) ≤ 0 := by
    simp_rw [mul_sub]
    rw [integral_sub hr_int hs_int]
    exact sub_nonpos.mpr (hle f hf)
  exact (not_lt_of_ge hnonpos) hpos

/-- An inequality on nonnegative compact tests gives a pointwise inequality for continuous
real densities. The strict positivity step uses positivity of product Lebesgue measure on every
nonempty open set. -/
theorem continuous_le_of_nonneg_compact_integrals
    {r s : ℝ × ℝ → ℝ} (hr : Continuous r) (hs : Continuous s)
    (hle : ∀ f : (ℝ × ℝ) →C_c ℝ, (∀ z, 0 ≤ f z) →
      (∫ z, f z * r z ∂((volume : Measure ℝ).prod volume)) ≤
        ∫ z, f z * s z ∂((volume : Measure ℝ).prod volume)) : ∀ z, r z ≤ s z :=
  continuous_le_of_nonneg_compact_integrals_measure ((volume : Measure ℝ).prod volume) hr hs hle

/-- Nonnegative compact tests determine a continuous real density, pointwise. -/
theorem continuous_eq_of_nonneg_compact_integrals
    {ρ σ : ℝ × ℝ → ℝ} (hρ : Continuous ρ) (hσ : Continuous σ)
    (h : ∀ f : (ℝ × ℝ) →C_c ℝ, (∀ z, 0 ≤ f z) →
      (∫ z, f z * ρ z ∂((volume : Measure ℝ).prod volume)) =
        ∫ z, f z * σ z ∂((volume : Measure ℝ).prod volume)) : ρ = σ := by
  exact funext fun z => le_antisymm
    (continuous_le_of_nonneg_compact_integrals hρ hσ (fun f hf => (h f hf).le) z)
    (continuous_le_of_nonneg_compact_integrals hσ hρ (fun f hf => (h f hf).ge) z)

/-- The factorial two-point identity uniquely determines its continuous representative. -/
theorem IsContinuousFactorialTwoPoint.unique {P : Measure Configuration}
    {ρ σ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint P ρ)
    (hσ : IsContinuousFactorialTwoPoint P σ) : ρ = σ := by
  apply continuous_eq_of_nonneg_compact_integrals hρ.1 hσ.1
  intro f hf
  exact (hρ.2 f hf).2.symm.trans (hσ.2 f hf).2

/-- A continuous factorial two-point density is nonnegative everywhere. -/
theorem IsContinuousFactorialTwoPoint.nonneg {P : Measure Configuration}
    {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint P ρ) : ∀ z, 0 ≤ ρ z := by
  apply continuous_le_of_nonneg_compact_integrals continuous_const hρ.1
  intro f hf
  simp only [mul_zero, integral_zero]
  rw [← (hρ.2 f hf).2]
  apply integral_nonneg
  intro c
  exact tsum_nonneg (fun z => hf _)

end SineBetaBKT
