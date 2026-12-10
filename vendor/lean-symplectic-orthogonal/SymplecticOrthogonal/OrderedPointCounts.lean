module

public import SymplecticOrthogonal.BesselSupport
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! Recovering monotone point prefixes from their lower-interval counts. -/

open Filter Finset MeasureTheory Set
open scoped Topology

public section

namespace SymplecticOrthogonal

theorem measurable_ncard_preimages {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ι : Type*} [Countable ι] {f : ι → X → Y} (hf : ∀ j, Measurable (f j))
    {s : Set Y} (hs : MeasurableSet s) :
    Measurable (fun x => ({j | f j x ∈ s} : Set ι).ncard) :=
  measurable_ncard.comp (Measurable.of_eval fun j => hs.mem.comp (hf j))

theorem monotone_fin_le_iff_sublevel_count {N : ℕ} {x : Fin N → ℝ} (hx : Monotone x)
    (j : Fin N) (u : ℝ) :
    x j ≤ u ↔ j.val < (Finset.univ.filter fun i => x i ≤ u).card := by
  constructor
  · intro hj
    have hsubset : Finset.Iic j ⊆ Finset.univ.filter (fun i => x i ≤ u) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hx (Finset.mem_Iic.mp hi)).trans hj⟩
    have h := Finset.card_le_card hsubset
    rw [Fin.card_Iic] at h
    exact h
  · intro hc
    by_contra hn
    have hsubset : Finset.univ.filter (fun i => x i ≤ u) ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge fun hj => hn ((hx hj).trans (Finset.mem_filter.mp hi).2)
    exact (not_le_of_gt hc) (Fin.card_Iio j ▸ Finset.card_le_card hsubset)

theorem finite_sublevel_of_tendsto_atTop {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (u : ℝ) :
    {j | x j ≤ u}.Finite := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (hx.eventually (eventually_gt_atTop u))
  refine (range n).finite_toSet.subset fun i hi => ?_
  exact mem_range.mpr (lt_of_not_ge fun hin => (not_le_of_gt (hn i hin)) hi)

theorem monotone_nat_le_iff_sublevel_count {x : ℕ → ℝ} (hx : Monotone x)
    (j : ℕ) (u : ℝ) (hf : {i | x i ≤ u}.Finite) :
    x j ≤ u ↔ j < hf.toFinset.card := by
  classical
  constructor
  · intro hj
    have hsubset : Finset.Iic j ⊆ hf.toFinset := by
      intro i hi
      exact hf.mem_toFinset.mpr ((hx (Finset.mem_Iic.mp hi)).trans hj)
    have h := Finset.card_le_card hsubset
    rw [Nat.card_Iic] at h
    exact h
  · intro hc
    by_contra hn
    have hsubset : hf.toFinset ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge fun hj => hn ((hx hj).trans (hf.mem_toFinset.mp hi))
    exact (not_le_of_gt hc) (Nat.card_Iio j ▸ Finset.card_le_card hsubset)

/-- Quarter-scale Bessel particles leave each bounded interval eventually. -/
theorem ae_tendsto_besselPoint_atTop {a : ℝ} (ha : -1 < a)
    {ν : MeasureTheory.ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) :
    ∀ᵐ ω ∂ν.toMeasure, Tendsto (besselPoint ω) atTop atTop := by
  filter_upwards [ae_alphaPlus_pos_of_isBesselLaw ha hν] with ω hω
  have hs : Tendsto (fun j => InverseWishart.alphaPlus ω j ^ 2) atTop (𝓝 0) :=
    ω.property.2.2.2.2.1.tendsto_atTop_zero
  have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs
  rw [Real.sqrt_zero] at h
  have hα : Tendsto (InverseWishart.alphaPlus ω) atTop (𝓝 0) :=
    h.congr fun j => Real.sqrt_sq (hω j).le
  have hα' : Tendsto (InverseWishart.alphaPlus ω) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hα, Eventually.of_forall hω⟩
  have ht : Tendsto (fun j => (InverseWishart.alphaPlus ω j)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hα'
  refine (ht.atTop_mul_const (by norm_num : (0 : ℝ) < 2)).congr fun j => ?_
  unfold besselPoint
  rw [div_eq_mul_inv, mul_comm]

end SymplecticOrthogonal
