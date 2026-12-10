import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! # Splitting ordered finite pairs into the diagonal and unordered pairs -/

namespace BaileyKeating
open Finset

variable {A : Type*} [AddCommMonoid A]

theorem sum_pairs_diagonal_Ioi (m : ℕ) (f : Fin m → Fin m → A) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + ∑ i, ∑ j ∈ Finset.Ioi i, (f i j + f j i) := by
  have hI (i : Fin m) : Finset.Ioi i = Finset.univ.filter (i < ·) := by ext j; simp
  have hs : (∑ i, ∑ j, if j < i then f i j else 0) =
      ∑ i, ∑ j, if i < j then f j i else 0 := Finset.sum_comm
  have hd : (∑ i, ∑ j, if i = j then f i j else 0) = ∑ i, f i i := by simp
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i j else 0) +
        (if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rcases lt_trichotomy i j with h | h | h
      · simp [h, ne_of_lt h, not_lt_of_ge (le_of_lt h)]
      · subst j; simp
      · simp [h, Ne.symm (ne_of_lt h), not_lt_of_ge (le_of_lt h)]
    _ = _ := by
      simp only [Finset.sum_add_distrib, hd]
      rw [hs]
      simp only [hI, Finset.sum_filter, add_assoc]

end BaileyKeating
