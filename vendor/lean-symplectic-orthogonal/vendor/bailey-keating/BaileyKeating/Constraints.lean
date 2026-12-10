import BaileyKeating.RowWeights
import Mathlib.Data.Finite.Card

/-!
# The constrained symplectic bijection

The `k` equations are expressed in their original block order. On a reduced
array, zero padding makes the same three-row formula valid on both sides of
the diamond. `PrintedConstraints.lean` relates this uniform encoding to the
even/odd presentation in Definition 4.1(4).
-/

namespace BaileyKeating

open Finset

/-- Sum of weights with one-based indices `a+1, …, a+β`. -/
def block (x : Grid) (a β : ℕ) : ℤ := ∑ t ∈ range β, weight x (a + t + 1)

/-- The `k` weight-balance equations in Proposition 4.1. -/
def Balanced (k β : ℕ) (x : Grid) : Prop :=
  ∀ i, i < k → block x (2 * i * β) β = block x ((2 * i + 1) * β) β

theorem block_restore {q N : ℕ} {y : Grid} (h : ReducedPattern (2 * q) N y)
    {a β : ℕ} (ha : a + β ≤ 2 * q) :
    block (restore (2 * q) N y) a β = block y a β := by
  apply sum_congr rfl
  intro t ht
  exact weight_restore h (by omega) (by have := mem_range.mp ht; omega)

theorem block_end_le {k β i : ℕ} (hi : i < k) : (2 * i + 1) * β + β ≤ 2 * (k * β) := by
  have h := Nat.mul_le_mul_right β (show 2 * i + 2 ≤ 2 * k by omega)
  simp only [Nat.add_mul, Nat.mul_assoc] at *
  omega

theorem balanced_restore {k β N : ℕ} {y : Grid}
    (h : ReducedPattern (2 * (k * β)) N y) :
    Balanced k β (restore (2 * (k * β)) N y) ↔ Balanced k β y := by
  have eqs : ∀ (i : ℕ) (_ : i < k),
      (block (restore (2 * (k * β)) N y) (2 * i * β) β =
          block (restore (2 * (k * β)) N y) ((2 * i + 1) * β) β) ↔
        (block y (2 * i * β) β = block y ((2 * i + 1) * β) β) := by
    intro i hi
    have hb := block_end_le (β := β) hi
    have ha : 2 * i * β + β ≤ 2 * (k * β) := by
      simp only [Nat.add_mul] at hb
      omega
    rw [block_restore h ha, block_restore h hb]
  exact forall_congr' fun i => imp_congr_right fun hi => eqs i hi

abbrev GTSp (N k β : ℕ) :=
  {x : {x : Grid // RectPattern (2 * (k * β)) N x} // Balanced k β x.val}

/-- Reduced arrays, with the equivalent uniform form of Definition 4.1(4). -/
abbrev ISp (N k β : ℕ) :=
  {y : {y : Grid // ReducedPattern (2 * (k * β)) N y} // Balanced k β y.val}

/-- Equation (19): the constrained pattern/array equivalence. -/
def gtSpArrayEquiv (N k β : ℕ) : GTSp N k β ≃ ISp N k β :=
  (rectReducedEquiv (2 * (k * β)) N).subtypeEquiv fun x => by
    have h := balanced_restore (restrict_valid x.property)
    rw [restore_restrict x.property] at h
    exact h

theorem count_eq (N k β : ℕ) : Nat.card (GTSp N k β) = Nat.card (ISp N k β) :=
  Nat.card_congr (gtSpArrayEquiv N k β)

end BaileyKeating
