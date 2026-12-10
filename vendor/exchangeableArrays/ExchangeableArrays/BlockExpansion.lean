module

public import ExchangeableArrays.BlockCounting
public import ExchangeableArrays.InclusionExclusion
public import ExchangeableArrays.MatrixMinors
public import ExchangeableArrays.UStatisticFinite
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The inclusion–exclusion expansion over configurations of principal-minor blocks. -/

@[expose] public section

open MeasureTheory Finset
open scoped BigOperators

namespace ExchangeableArrays

/-- The alternating sum over intermediate sets containing a fixed union. -/
theorem sum_sign_supersets {α : Type*} [DecidableEq α] {s U : Finset α} (hU : U ⊆ s) :
    (∑ T ∈ s.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card + s.card)) =
      if U = s then 1 else 0 := by
  have hbij : (∑ T ∈ (s \ U).powerset, (-1 : ℝ) ^ ((T ∪ U).card + s.card)) =
      ∑ T ∈ s.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card + s.card) := by
    refine sum_bij (fun T _ => T ∪ U) ?_ ?_ ?_ (fun T hT => rfl)
    · intro T hT
      exact mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset ((mem_powerset.mp hT).trans sdiff_subset) hU), subset_union_right⟩
    · intro T hT R hR h
      have hT' : Disjoint T U := disjoint_of_subset_left (mem_powerset.mp hT) disjoint_sdiff_self_left
      have hR' : Disjoint R U := disjoint_of_subset_left (mem_powerset.mp hR) disjoint_sdiff_self_left
      simpa only [union_sdiff_cancel_right hT', union_sdiff_cancel_right hR'] using
        congrArg (fun A : Finset α => A \ U) h
    · intro R hR
      obtain ⟨hR, hUR⟩ := mem_filter.mp hR
      refine ⟨R \ U, mem_powerset.mpr ?_, sdiff_union_of_subset hUR⟩
      intro x hx
      exact mem_sdiff.mpr ⟨mem_powerset.mp hR (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  rw [← hbij]
  calc
    _ = (∑ T ∈ (s \ U).powerset, (-1 : ℝ) ^ T.card) * (-1 : ℝ) ^ (U.card + s.card) := by
      rw [sum_mul]
      refine sum_congr rfl fun T hT => ?_
      rw [card_union_of_disjoint (disjoint_of_subset_left (mem_powerset.mp hT) disjoint_sdiff_self_left),
        Nat.add_assoc, pow_add]
    _ = _ := by
      have hh : (∑ T ∈ (s \ U).powerset, (-1 : ℝ) ^ T.card) = if s \ U = ∅ then 1 else 0 := by
        exact_mod_cast (sum_powerset_neg_one_pow_card (x := s \ U))
      rw [hh]
      by_cases h : U = s
      · subst U
        simp [← two_mul, pow_mul]
      · have hn : s \ U ≠ ∅ := fun he => h (Subset.antisymm hU (sdiff_eq_empty_iff_subset.mp he))
        simp [h, hn]

/-- Summing over all prefixes cancels each block configuration whose union
misses a label. The support calculation uses subsets of one fixed set. -/
theorem sum_blockConfigurations_cancel {ι α : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq α]
    (s : Finset α) (d : ι → ℕ) (W : (ι → Finset α) → ℝ) :
    (∑ T ∈ s.powerset, (-1 : ℝ) ^ (T.card + s.card) *
        ∑ K ∈ Fintype.piFinset (fun i => T.powersetCard (d i)), W K) =
      ∑ K ∈ (Fintype.piFinset (fun i => s.powersetCard (d i))).filter
        (fun K => univ.biUnion K = s), W K := by
  classical
  let F := Fintype.piFinset (fun i => s.powersetCard (d i))
  have hu (K : ι → Finset α) (T : Finset α) : univ.biUnion K ⊆ T ↔ ∀ i, K i ⊆ T := by
    simp only [biUnion_subset, mem_univ, forall_const]
  have hT (T : Finset α) (hTs : T ∈ s.powerset) :
      Fintype.piFinset (fun i => T.powersetCard (d i)) =
        F.filter (fun K => univ.biUnion K ⊆ T) := by
    ext K
    simp only [F, Fintype.mem_piFinset, mem_filter, mem_powersetCard, hu]
    exact ⟨fun h => ⟨fun i => ⟨(h i).1.trans (mem_powerset.mp hTs), (h i).2⟩, fun i => (h i).1⟩,
      fun h i => ⟨h.2 i, (h.1 i).2⟩⟩
  change _ = ∑ K ∈ F.filter (fun K => univ.biUnion K = s), W K
  calc
    _ = ∑ T ∈ s.powerset, ∑ K ∈ F,
        if univ.biUnion K ⊆ T then (-1 : ℝ) ^ (T.card + s.card) * W K else 0 := by
      refine sum_congr rfl fun T hmem => ?_
      rw [hT T hmem, sum_filter, mul_sum]
      refine sum_congr rfl fun K _ => ?_
      split_ifs <;> simp
    _ = ∑ K ∈ F, ∑ T ∈ s.powerset,
        if univ.biUnion K ⊆ T then (-1 : ℝ) ^ (T.card + s.card) * W K else 0 :=
      sum_comm
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun K hK => ?_
      have hU : univ.biUnion K ⊆ s := (hu K s).2 fun i =>
        (mem_powersetCard.mp (Fintype.mem_piFinset.mp hK i)).1
      rw [← sum_filter, ← sum_mul, sum_sign_supersets hU]
      split_ifs <;> simp

private theorem integral_principalMinor_sum_eq_corner {ι : Type*} [Fintype ι]
    (μ : Measure InfiniteHermitian) (hμ : IsPermutationInvariant μ)
    (T : Finset ℕ) (d : ι → ℕ) :
    (∫ H, ∏ i, (∑ J ∈ T.powersetCard (d i), principalMinor J H) ∂μ) =
      ∫ H, ∏ i, elementaryOfCorner T.card (d i) H ∂μ := by
  let P := range T.card
  let b := T.sup id + T.card + 1
  have hT : T ⊆ range b := fun j hj => mem_range.mpr
    (lt_of_le_of_lt (le_sup (f := id) hj) (by dsimp only [b]; omega))
  have hP : P ⊆ range b := range_mono (by dsimp only [b]; omega)
  obtain ⟨σ, hσ, hTP⟩ := exists_prefixPermutation T P hT hP (by simp [P])
  let f (H : InfiniteHermitian) : ℝ := ∏ i, ∑ J ∈ T.powersetCard (d i), principalMinor J H
  have hfm : Measurable f :=
    Finset.measurable_fun_prod _ fun i _ =>
      Finset.measurable_fun_sum _ fun J _ => measurable_principalMinor J
  have hsym : MeasurePreserving (matrixRelabel σ) μ μ :=
    ⟨measurable_matrixRelabel σ, hμ _ _ hσ⟩
  change (∫ H, f H ∂μ) = _
  calc
    _ = ∫ H, f (matrixRelabel σ H) ∂μ := by
      conv_lhs => rw [← hsym.map_eq]
      exact integral_map hsym.aemeasurable hfm.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro H
      refine prod_congr rfl fun i _ => ?_
      rw [elementaryOfCorner_eq_sum_principalMinor]
      change (∑ J ∈ T.powersetCard (d i), principalMinor J (matrixRelabel σ H)) =
        ∑ J ∈ P.powersetCard (d i), principalMinor J H
      rw [← hTP, powersetCard_map, sum_map]
      exact sum_congr rfl fun J _ => principalMinor_matrixRelabel σ J H

/-- The signed sum of the finite expectations equals the sum of the expectations
over configurations whose blocks cover all labels. This is the expansion and
cancellation in Proposition 2.12 before counting the surviving configurations. -/
theorem sum_elementaryOfCorner_eq_coveringBlocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : Measure InfiniteHermitian) (hμ : IsPermutationInvariant μ) (d : ι → ℕ)
    (hInt : ∀ K : ι → Finset ℕ, (∀ i, (K i).card = d i) →
      Integrable (fun H => ∏ i, principalMinor (K i) H) μ) :
    let L := ∑ i, d i
    (∑ N ∈ range (L + 1), (-1 : ℝ) ^ (N + L) * (L.choose N : ℝ) *
      (∫ H, ∏ i, elementaryOfCorner N (d i) H ∂μ)) =
      ∑ K ∈ coveringBlocks (range L) d, ∫ H, ∏ i, principalMinor (K i) H ∂μ := by
  intro L
  let F (N : ℕ) : ℝ := (-1 : ℝ) ^ (N + L) * ∫ H, ∏ i, elementaryOfCorner N (d i) H ∂μ
  let W (K : ι → Finset ℕ) : ℝ := ∫ H, ∏ i, principalMinor (K i) H ∂μ
  let s := range L
  have hcard : s.card = L := card_range L
  calc
    _ = ∑ N ∈ range (s.card + 1), s.card.choose N • F N := by
      rw [hcard]
      refine sum_congr rfl fun N _ => ?_
      rw [nsmul_eq_mul]
      dsimp only [F]
      ac_rfl
    _ = ∑ T ∈ s.powerset, F T.card := sum_powerset_apply_card F |>.symm
    _ = ∑ T ∈ s.powerset, (-1 : ℝ) ^ (T.card + s.card) *
        ∑ K ∈ Fintype.piFinset (fun i => T.powersetCard (d i)), W K := by
      refine sum_congr rfl fun T _ => ?_
      dsimp only [F, W]
      rw [hcard, ← integral_principalMinor_sum_eq_corner μ hμ T d]
      congr 1
      simp_rw [prod_univ_sum]
      exact integral_finsetSum _ fun K hK =>
        hInt K fun i => (mem_powersetCard.mp (Fintype.mem_piFinset.mp hK i)).2
    _ = _ := sum_blockConfigurations_cancel s d W

end ExchangeableArrays
