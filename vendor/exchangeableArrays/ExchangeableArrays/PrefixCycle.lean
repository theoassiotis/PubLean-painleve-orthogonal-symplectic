module

public import ExchangeableArrays.Array

/-! The finite cycle used to compare a prefix cylinder with its shift in Proposition 2.6. -/

@[expose] public section

open Set

namespace ExchangeableArrays

/-- Rotate `0, …, N` by one step and fix the remaining labels. -/
def prefixCycle (N : ℕ) : Equiv.Perm ℕ where
  toFun i := if i < N then i + 1 else if i = N then 0 else i
  invFun i := if i = 0 then N else if i ≤ N then i - 1 else i
  left_inv i := by
    dsimp only
    by_cases hi : i < N
    · simp [hi, show i + 1 ≤ N by omega]
    · by_cases he : i = N
      · simp [he]
      · simp [hi, he, show i ≠ 0 by omega, show ¬ i ≤ N by omega]
  right_inv i := by
    dsimp only
    split_ifs <;> omega

theorem prefixCycle_fixesFrom (N : ℕ) : FixesFrom (N + 1) (prefixCycle N) := by
  intro i hi
  change (if i < N then i + 1 else if i = N then 0 else i) = i
  split_ifs <;> omega

theorem prefixCycle_apply_of_lt {N i : ℕ} (hi : i < N) : prefixCycle N i = i + 1 :=
  ite_eq_left hi

/-- The cycle acts exactly as the one-step shift on coordinates whose labels
all lie in the first `N` positions. -/
theorem relabel_prefixCycle_eq_shift {k N : ℕ} {V : Type*} (a : Array k V) (J : Index k)
    (hJ : J.val ⊆ Finset.range N) :
    relabel (prefixCycle N).toEmbedding a J = relabel (shiftEmbedding 1) a J := by
  apply congrArg a
  apply Subtype.ext
  ext j
  simp only [Index.val_map, Finset.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (prefixCycle_apply_of_lt (Finset.mem_range.mp (hJ hi))).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, prefixCycle_apply_of_lt (Finset.mem_range.mp (hJ hi))⟩

/-- Array indices using only the first `N` labels. -/
abbrev PrefixIndex (k N : ℕ) := {J : Index k // J.val ⊆ Finset.range N}

def prefixProjection {k : ℕ} {V : Type*} (N : ℕ) (a : Array k V) :
    PrefixIndex k N → V :=
  fun J => a J.val

theorem measurable_prefixProjection {k : ℕ} {V : Type*} [MeasurableSpace V] (N : ℕ) :
    Measurable (prefixProjection (k := k) (V := V) N) :=
  measurable_pi_iff.mpr fun J => measurable_pi_apply J.val

/-- On a prefix cylinder, the inverse image under the shift equals the
inverse image under the finite permutation in the proof of Proposition 2.6. -/
theorem preimage_shift_eq_prefixCycle {k : ℕ} {V : Type*} (N : ℕ)
    (B : Set (PrefixIndex k N → V)) :
    relabel (shiftEmbedding 1) ⁻¹' (prefixProjection N ⁻¹' B) =
      relabel (prefixCycle N).toEmbedding ⁻¹' (prefixProjection N ⁻¹' B) := by
  ext a
  change prefixProjection N (relabel (shiftEmbedding 1) a) ∈ B ↔
    prefixProjection N (relabel (prefixCycle N).toEmbedding a) ∈ B
  have heq : prefixProjection N (relabel (shiftEmbedding 1) a) =
      prefixProjection N (relabel (prefixCycle N).toEmbedding a) :=
    funext fun J => (relabel_prefixCycle_eq_shift a J.val J.property).symm
  rw [heq]

end ExchangeableArrays
