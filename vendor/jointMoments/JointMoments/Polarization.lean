module

public import JointMoments.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Ring

/-! Polarization identity (26) from arXiv:2005.13961v2, p. 25.

The paper expands every power into monomials indexed by maps `Fin m → Fin m`.
Alternating over subsets cancels maps with proper image by toggling a missing index;
surjective maps are permutations, whose monomials are all the same product and occur
`m!` times. -/

public section
noncomputable section

open scoped BigOperators

namespace JointMoments

private theorem alternating_superset_sum {α : Type*} [DecidableEq α]
    (U R : Finset α) :
    (∑ S ∈ U.powerset, if R ⊆ S then (-1 : ℝ) ^ (U.card - S.card) else 0) =
      if R = U then 1 else 0 := by
  classical
  by_cases hEq : R = U
  · subst R
    rw [Finset.sum_eq_single U]
    · simp
    · intro S hS hne
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      have hUS : ¬ U ⊆ S := fun h => hne (Finset.Subset.antisymm hSU h)
      simp [hUS]
    · simp
  · by_cases hRU : R ⊆ U
    · have hcard : R.card < U.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hRU, hEq⟩)
      obtain ⟨a, haU, haR⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      let V := U.erase a
      have haV : a ∉ V := by simp [V]
      have hU : insert a V = U := Finset.insert_erase haU
      rw [← hU, Finset.sum_powerset_insert haV]
      have hEq' : R ≠ insert a V := by simpa [hU] using hEq
      have hcancel (T : Finset α) (hT : T ∈ V.powerset) :
          (if R ⊆ T then (-1 : ℝ) ^ (U.card - T.card) else 0) +
            (if R ⊆ insert a T then (-1 : ℝ) ^ (U.card - (insert a T).card) else 0) = 0 := by
        by_cases hRT : R ⊆ T
        · have hRT' : R ⊆ insert a T := (Finset.subset_insert_iff_of_notMem haR).2 hRT
          rw [if_pos hRT, if_pos hRT']
          have hcardT : T.card ≤ V.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
          have hcardU : U.card = V.card + 1 := by simp [V, Finset.card_erase_add_one haU]
          have haT : a ∉ T := fun h => haV (Finset.mem_powerset.mp hT h)
          have hcardIns : (insert a T).card = T.card + 1 := Finset.card_insert_of_notMem haT
          rw [hcardU, hcardIns]
          have hexp : V.card + 1 - (T.card + 1) = V.card - T.card := by omega
          rw [hexp]
          have hexp' : V.card + 1 - T.card = (V.card - T.card) + 1 := by omega
          rw [hexp']
          simp [pow_succ]
        · have hRT' : ¬ R ⊆ insert a T := by
            intro h
            exact hRT ((Finset.subset_insert_iff_of_notMem haR).1 h)
          simp [hRT, hRT']
      simp only [if_neg hEq']
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro T hT
      simpa [hU] using hcancel T hT
    · simp only [if_neg hEq]
      apply Finset.sum_eq_zero
      intro S hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      have : ¬ R ⊆ S := fun h => hRU (h.trans hSU)
      simp [this]

private theorem sum_finset_pow_as_maps {m : ℕ} (x : Fin m → ℝ) (S : Finset (Fin m)) :
    (∑ i ∈ S, x i) ^ m =
      ∑ f : Fin m → Fin m, (if (∀ k, f k ∈ S) then ∏ k : Fin m, x (f k) else 0) := by
  classical
  rw [Finset.sum_pow']
  rw [← Finset.sum_filter]
  congr 1
  ext f
  simp [Fintype.mem_piFinset]

private theorem sum_surjective_maps_eq_factorial_product {m : ℕ} (x : Fin m → ℝ) :
    (∑ f : Fin m → Fin m,
      if Function.Surjective f then ∏ k : Fin m, x (f k) else 0) =
      (m.factorial : ℝ) * ∏ i : Fin m, x i := by
  classical
  let P := {f : Fin m → Fin m // Function.Surjective f}
  let e : P ≃ Equiv.Perm (Fin m) := {
    toFun := fun f => Equiv.ofBijective f.1
      ⟨(Finite.injective_iff_surjective).2 f.2, f.2⟩
    invFun := fun σ => ⟨σ, σ.surjective⟩
    left_inv := by intro f; apply Subtype.ext; rfl
    right_inv := by intro σ; ext i; rfl
  }
  have hsurj :
      (∑ f : Fin m → Fin m,
        if Function.Surjective f then ∏ k : Fin m, x (f k) else 0) =
        ∑ f : P, ∏ k : Fin m, x (f.1 k) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype (p := fun f : Fin m → Fin m => Function.Surjective f)
      (Finset.univ.filter fun f : Fin m → Fin m => Function.Surjective f)
      (by intro f; simp)]
  have hperm := Fintype.sum_equiv e
    (fun f : P => ∏ k : Fin m, x (f.1 k))
    (fun σ : Equiv.Perm (Fin m) => ∏ k : Fin m, x (σ k))
    (by intro f; rfl)
  rw [hsurj, hperm]
  simp_rw [Equiv.prod_comp]
  simp [Fintype.card_perm, Nat.cast_smul_eq_nsmul]

/-- Polarization identity, equation (26) in arXiv:2005.13961v2, p. 25.

Expanding each power into maps `Fin m → Fin m`, alternating over subsets cancels every
map whose image misses an index. The surviving maps are the `m!` permutations. -/
theorem polarization_finite_tuple {m : ℕ} (x : Fin m → ℝ) :
    (m.factorial : ℝ) * ∏ i : Fin m, x i =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powerset,
        (-1 : ℝ) ^ (m - S.card) * (∑ i ∈ S, x i) ^ m := by
  classical
  let U : Finset (Fin m) := Finset.univ
  let mon : (Fin m → Fin m) → ℝ := fun f => ∏ k : Fin m, x (f k)
  have himage (f : Fin m → Fin m) :
      Finset.univ.image f = U ↔ Function.Surjective f := by
    simp [U, Function.Surjective, Finset.ext_iff]
  have hRhs := calc
    (∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) * (∑ i ∈ S, x i) ^ m) =
        ∑ S ∈ U.powerset, (-1 : ℝ) ^ (U.card - S.card) *
          (∑ f : Fin m → Fin m,
            if (∀ k : Fin m, f k ∈ S) then mon f else 0) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [sum_finset_pow_as_maps]
    _ = ∑ S ∈ U.powerset, ∑ f : Fin m → Fin m,
          (if (∀ k : Fin m, f k ∈ S) then
            (-1 : ℝ) ^ (U.card - S.card) * mon f else 0) := by
      apply Finset.sum_congr rfl
      intro S hS
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro f hf
      by_cases h : ∀ k : Fin m, f k ∈ S <;> simp [h]
    _ = ∑ f : Fin m → Fin m, ∑ S ∈ U.powerset,
          (if (∀ k : Fin m, f k ∈ S) then
            (-1 : ℝ) ^ (U.card - S.card) * mon f else 0) := Finset.sum_comm
    _ = ∑ f : Fin m → Fin m, mon f *
          (∑ S ∈ U.powerset,
            if Finset.univ.image f ⊆ S then (-1 : ℝ) ^ (U.card - S.card) else 0) := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      have hcond : (∀ k : Fin m, f k ∈ S) ↔ Finset.univ.image f ⊆ S := by
        simp [Finset.image_subset_iff]
      by_cases h : ∀ k : Fin m, f k ∈ S
      · have hs : Finset.univ.image f ⊆ S := hcond.mp h
        rw [if_pos h, if_pos hs]
        ring
      · have hs : ¬ Finset.univ.image f ⊆ S := fun hs => h (hcond.mpr hs)
        simp [h, hs]
    _ = ∑ f : Fin m → Fin m, if Finset.univ.image f = U then mon f else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [alternating_superset_sum U (Finset.univ.image f)]
      by_cases h : Finset.univ.image f = U <;> simp [h]
    _ = ∑ f : Fin m → Fin m, if Function.Surjective f then mon f else 0 := by
      apply Finset.sum_congr rfl
      intro f hf
      simp only [himage f]
    _ = (m.factorial : ℝ) * ∏ i : Fin m, x i :=
      sum_surjective_maps_eq_factorial_product x
  simpa only [U, mon, Finset.card_univ, Fintype.card_fin] using hRhs.symm

end JointMoments
end
