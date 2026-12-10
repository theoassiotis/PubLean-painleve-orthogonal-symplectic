import BaileyKeating.ReducedPatterns

/-!
# Row sums and preservation of the symplectic weights

Row numbers in `rowSum` are one-based, as in the paper; row zero has empty sum.
All subtraction takes place in `ℤ`, even though entries are nonnegative.
-/

namespace BaileyKeating

open Finset

def rowSum (x : Grid) (t : ℕ) : ℤ :=
  ∑ j ∈ range ((t + 1) / 2), (x (t - 1) j : ℤ)

@[simp] theorem rowSum_zero (x : Grid) : rowSum x 0 = 0 := by
  simp [rowSum]

/-- The exponent of the `j`th variable in Definition 2.4 (`j ≥ 1`). -/
def weight (x : Grid) (j : ℕ) : ℤ :=
  rowSum x (2 * j) - 2 * rowSum x (2 * j - 1) + rowSum x (2 * j - 2)

theorem rowSum_restore {m N : ℕ} {y : Grid} (h : ReducedPattern m N y)
    {t : ℕ} (ht : t ≤ 2 * m) :
    rowSum (restore m N y) t = ((t - m : ℕ) : ℤ) * N + rowSum y t := by
  by_cases hz : t = 0
  · subst t
    simp only [rowSum_zero, Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero]
  have ha : t - m ≤ (t + 1) / 2 := by omega
  have hs : shift m (t - 1) = t - m := by unfold shift; omega
  have split_sum : rowSum (restore m N y) t =
      ((t - m : ℕ) : ℤ) * N +
        ∑ j ∈ range ((t + 1) / 2 - (t - m)), (y (t - 1) j : ℤ) := by
    unfold rowSum
    conv_lhs => arg 1; arg 1; rw [← Nat.add_sub_of_le ha]
    rw [sum_range_add]
    have hfirst : (∑ j ∈ range (t - m), (restore m N y (t - 1) j : ℤ)) =
        ((t - m : ℕ) : ℤ) * N := by
      calc
        _ = ∑ _j ∈ range (t - m), (N : ℤ) := by
          apply sum_congr rfl
          intro j hj
          have hc : FullCell (2 * m) (t - 1) j := by
            simp only [mem_range] at hj
            unfold FullCell
            omega
          simp only [restore, if_pos hc, hs, if_pos (mem_range.mp hj)]
        _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]
    rw [hfirst]
    congr 1
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have hc : FullCell (2 * m) (t - 1) (t - m + j) := by unfold FullCell; omega
    have hf : ¬ t - m + j < t - m := by omega
    simp only [restore, if_pos hc, hs, if_neg hf, Nat.add_sub_cancel_left]
  rw [split_sum]
  congr 1
  apply sum_subset (range_mono (Nat.sub_le _ _))
  intro j hj hjn
  have hj' := mem_range.mp hj
  have hjn' : (t + 1) / 2 - (t - m) ≤ j := by
    simpa only [mem_range, not_lt] using hjn
  have hc : ¬ FreeCell m (t - 1) j := by unfold FreeCell; omega
  rw [h.padding _ _ hc, Nat.cast_zero]

/-- Even rectangular width makes every removed forced-row contribution cancel. -/
theorem weight_restore {q N : ℕ} {y : Grid} (h : ReducedPattern (2 * q) N y)
    {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 2 * q) :
    weight (restore (2 * q) N y) j = weight y j := by
  unfold weight
  rw [rowSum_restore h (by omega), rowSum_restore h (by omega),
    rowSum_restore h (by omega)]
  have ha : (((2 * j - 2 * q : ℕ) : ℤ) -
      2 * ((2 * j - 1 - 2 * q : ℕ) : ℤ) +
      ((2 * j - 2 - 2 * q : ℕ) : ℤ)) = 0 := by
    omega
  linear_combination ha * (N : ℤ)

end BaileyKeating
