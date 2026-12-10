module

public import ExchangeableArrays.PrefixCycle
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Logic.Equiv.Fintype

/-! Finitely supported relabellings implementing a map on finitely many labels. -/

@[expose] public section

namespace ExchangeableArrays

/-- Two injections from a finite type into the labels are related by a finitely
supported permutation. -/
theorem exists_finitePermutation_extending_pair {ι : Type*} [Finite ι]
    (f g : ι → ℕ) (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (N : ℕ) (σ : Equiv.Perm ℕ), FixesFrom N σ ∧ ∀ i, σ (f i) = g i := by
  obtain ⟨F, hF⟩ := (Set.finite_range f).bddAbove
  obtain ⟨G, hG⟩ := (Set.finite_range g).bddAbove
  let N := max F G + 1
  let f' (i : ι) : Fin N := ⟨f i, Nat.lt_succ_of_le ((hF (Set.mem_range_self i)).trans (le_max_left _ _))⟩
  let g' (i : ι) : Fin N := ⟨g i, Nat.lt_succ_of_le ((hG (Set.mem_range_self i)).trans (le_max_right _ _))⟩
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f' g'
    (fun _ _ hij => hf (congrArg Fin.val hij)) (fun _ _ hij => hg (congrArg Fin.val hij))
  let emb : Fin N ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  refine ⟨N, σ.viaEmbedding emb, ?_, ?_⟩
  · intro i hi
    apply Equiv.Perm.viaEmbedding_apply_of_notMem
    rintro ⟨j, rfl⟩
    exact (not_lt_of_ge hi) j.isLt
  · intro i
    change σ.viaEmbedding emb (emb (f' i)) = emb (g' i)
    rw [Equiv.Perm.viaEmbedding_apply, hσ]

theorem relabel_apply_congr {k : ℕ} {V : Type*} (a : Array k V) (J : Index k)
    {e f : ℕ ↪ ℕ} (h : ∀ i ∈ J.val, e i = f i) :
    relabel e a J = relabel f a J := by
  apply congrArg a
  apply Subtype.ext
  ext i
  simp only [Index.val_map, Finset.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, (h j hj).symm⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, h j hj⟩

end ExchangeableArrays
