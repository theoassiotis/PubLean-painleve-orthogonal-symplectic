module

public import SymplecticOrthogonal.Ensembles
public import SymplecticOrthogonal.MinorMoments
import Mathlib.Data.Finset.Sort

/-! The exchangeable minor formula with the order and indexing conventions
of Proposition 1.4. -/

open Finset MeasureTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

open ExchangeableArrays

private theorem prod_over_positive_exponents {m : ℕ} (h : Fin m → ℕ) (f : Fin m → ℝ)
    (S : Finset (Fin m)) (hS : ∀ j, j ∈ S ↔ h j ≠ 0)
    (e : Fin S.card ≃ S) :
    ∏ i : Fin S.card, f (e i).val ^ h (e i).val = ∏ j, f j ^ h j := by
  calc
    _ = ∏ j : S, f j.val ^ h j.val := Equiv.prod_comp e _
    _ = ∏ j ∈ S, f j ^ h j := Finset.prod_coe_sort S (fun j => f j ^ h j)
    _ = _ := by
      have hset : S = univ.filter (fun j => h j ≠ 0) := by
        ext j
        simp [hS j]
      rw [hset, prod_filter]
      apply prod_congr rfl
      intro j _
      by_cases hj : h j = 0 <;> simp [hj]

private theorem sum_over_positive_exponents {m : ℕ} (h : Fin m → ℕ) {M : Type*}
    [AddCommMonoid M] (f : Fin m → M) (hf : ∀ j, h j = 0 → f j = 0)
    (S : Finset (Fin m)) (hS : ∀ j, j ∈ S ↔ h j ≠ 0)
    (e : Fin S.card ≃ S) :
    ∑ i : Fin S.card, f (e i).val = ∑ j, f j := by
  calc
    _ = ∑ j : S, f j.val := Equiv.sum_comp e _
    _ = ∑ j ∈ S, f j := Finset.sum_coe_sort _ _
    _ = _ := by
      have hset : S = univ.filter (fun j => h j ≠ 0) := by
        ext j
        simp [hS j]
      rw [hset, sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases hj : h j = 0 <;> simp [hj, hf j]

/-- The terms of rank smaller than the largest active order vanish. The
remaining ranks are exactly the range in Proposition 1.4. -/
theorem exchangeable_elementaryMoment_fin_diff_with_integrability
    (μ : Measure InfiniteHermitian) [IsProbabilityMeasure μ]
    (hμ : IsPermutationInvariant μ) (m : ℕ) (h : Fin (m + 1) → ℕ)
    (hlast : h (Fin.last m) ≠ 0)
    (hLp : ∀ j, h j ≠ 0 → MemLp (fun H => (corner (j.val + 1) H).det.re)
      (∑ j, (h j : ℝ≥0∞)) μ) :
    let Q := elementaryWeight h
    Integrable (fun H =>
      ∏ j, (symmetricLimit μ (j.val + 1) H / ((j.val + 1).factorial : ℝ)) ^ h j) μ ∧
    (∫ H, ∏ j, (symmetricLimit μ (j.val + 1) H / ((j.val + 1).factorial : ℝ)) ^ h j ∂μ) =
      (1 / (Q.factorial : ℝ)) *
        ∑ N ∈ Icc (m + 1) Q, (-1 : ℝ) ^ (N + Q) * (Q.choose N : ℝ) *
          (∫ H, ∏ j, elementaryOfCorner N (j.val + 1) H ^ h j ∂μ) := by
  classical
  intro Q
  let S := (univ : Finset (Fin (m + 1))).filter (fun j => h j ≠ 0)
  have hS (j : Fin (m + 1)) : j ∈ S ↔ h j ≠ 0 := by simp [S]
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨Fin.last m, (hS _).2 hlast⟩
  let e : Fin S.card ≃ S := Fin.revPerm.trans (S.orderIsoOfFin rfl).toEquiv
  let d (i : Fin S.card) := (e i).val.val + 1
  let r (i : Fin S.card) := h (e i).val
  have hd : StrictAnti d := by
    intro i j hij
    have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    have H := (S.orderIsoOfFin rfl).strictMono hrev
    exact Nat.succ_lt_succ H
  have hr (i : Fin S.card) : 0 < d i ∧ 0 < r i :=
    ⟨Nat.succ_pos _, Nat.pos_of_ne_zero ((hS _).1 (e i).property)⟩
  have hE : (∑ i, (r i : ℝ≥0∞)) = ∑ j, (h j : ℝ≥0∞) :=
    sum_over_positive_exponents h (fun j => (h j : ℝ≥0∞))
      (fun j hj => by simp [hj]) S hS e
  have hW : (∑ i, r i * d i) = Q := by
    simpa [d, r, Q, elementaryWeight, mul_comm] using
      sum_over_positive_exponents h (fun j => h j * (j.val + 1))
        (fun j hj => by simp [hj]) S hS e
  have hmem (i : Fin S.card) :
      MemLp (fun H => (corner (d i) H).det.re) (∑ j, (r j : ℝ≥0∞)) μ :=
    hE.symm ▸ hLp (e i).val ((hS _).1 (e i).property)
  have hF := exchangeable_minor_moment_formula μ hμ S.card d r hSpos hd hr hmem
  dsimp only at hF
  rw [hW] at hF
  have hL (H : InfiniteHermitian) :
      (∏ i, (symmetricLimit μ (d i) H / ((d i).factorial : ℝ)) ^ r i) =
        ∏ j, (symmetricLimit μ (j.val + 1) H / ((j.val + 1).factorial : ℝ)) ^ h j :=
    prod_over_positive_exponents h
      (fun j => symmetricLimit μ (j.val + 1) H / ((j.val + 1).factorial : ℝ)) S hS e
  have hR (N : ℕ) (H : InfiniteHermitian) :
      (∏ i, elementaryOfCorner N (d i) H ^ r i) =
        ∏ j, elementaryOfCorner N (j.val + 1) H ^ h j :=
    prod_over_positive_exponents h (fun j => elementaryOfCorner N (j.val + 1) H) S hS e
  have hI : Integrable (fun H =>
      ∏ i, (symmetricLimit μ (d i) H / ((d i).factorial : ℝ)) ^ r i) μ := by
    simpa only [div_pow, prod_div_distrib] using
      ((proposition2_12 μ hμ S.card d r hSpos hd hr hmem).2.1).div_const
        (∏ i, ((d i).factorial : ℝ) ^ r i)
  refine ⟨hI.congr (Filter.Eventually.of_forall hL), ?_⟩
  simp_rw [hL, hR] at hF
  rw [hF]
  congr 1
  have he : (Icc (m + 1) Q : Finset ℕ) ⊆ range (Q + 1) := by
    intro N hN
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hN).2)
  symm
  apply sum_subset he
  intro N hN hnot
  have hsmall : N < m + 1 := by
    have hNQ := Nat.le_of_lt_succ (mem_range.mp hN)
    by_contra! hge
    exact hnot (mem_Icc.mpr ⟨hge, hNQ⟩)
  have hvanish (H : InfiniteHermitian) : elementaryOfCorner N (m + 1) H = 0 := by
    unfold elementaryOfCorner
    rw [powersetCard_eq_empty.mpr (by simpa using hsmall), sum_empty]
  have hprod (H : InfiniteHermitian) : (∏ j, elementaryOfCorner N (j.val + 1) H ^ h j) = 0 := by
    apply prod_eq_zero (mem_univ (Fin.last m))
    simpa only [Fin.val_last, hvanish] using zero_pow hlast
  simp_rw [hprod, integral_zero, mul_zero]

/-- The forward-difference part of the exchangeable formula in the
normalization of Proposition 1.4. -/
theorem exchangeable_elementaryMoment_fin_diff
    (μ : Measure InfiniteHermitian) [IsProbabilityMeasure μ]
    (hμ : IsPermutationInvariant μ) (m : ℕ) (h : Fin (m + 1) → ℕ)
    (hlast : h (Fin.last m) ≠ 0)
    (hLp : ∀ j, h j ≠ 0 → MemLp (fun H => (corner (j.val + 1) H).det.re)
      (∑ j, (h j : ℝ≥0∞)) μ) :
    let Q := elementaryWeight h
    (∫ H, ∏ j, (symmetricLimit μ (j.val + 1) H / ((j.val + 1).factorial : ℝ)) ^ h j ∂μ) =
      (1 / (Q.factorial : ℝ)) *
        ∑ N ∈ Icc (m + 1) Q, (-1 : ℝ) ^ (N + Q) * (Q.choose N : ℝ) *
          (∫ H, ∏ j, elementaryOfCorner N (j.val + 1) H ^ h j ∂μ) :=
  (exchangeable_elementaryMoment_fin_diff_with_integrability μ hμ m h hlast hLp).2

end

end SymplecticOrthogonal
