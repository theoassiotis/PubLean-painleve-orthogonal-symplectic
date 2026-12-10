module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Basic.Real.Basic

/-! Truncated inclusion–exclusion for the probability of an exact particle count. -/

open Finset
open scoped BigOperators

public section

namespace SymplecticOrthogonal

/-- The alternating expansion of the indicator of an exact count, truncated
at order `k+m`, has error bounded by the next factorial term. -/
theorem countIndicator_sub_choose_sum_le (n k m : ℕ) :
    |(∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (n.choose (k + j) : ℝ) * ((k + j).choose k : ℝ)) -
      (if n = k then 1 else 0)| ≤
      (n.choose (k + (m + 1)) : ℝ) * ((k + (m + 1)).choose k : ℝ) := by
  have hmul (j : ℕ) : (n.choose (k + j) : ℝ) * ((k + j).choose k : ℝ) =
      (n.choose k : ℝ) * ((n - k).choose j : ℝ) := by
    exact_mod_cast (by simpa only [Nat.add_sub_cancel_left] using
      (Nat.choose_mul (n := n) (s := k) (Nat.le_add_right k j)))
  simp_rw [mul_assoc, hmul]
  rw [show (∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((n.choose k : ℝ) * ((n - k).choose j : ℝ))) =
      (n.choose k : ℝ) * ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((n - k).choose j : ℝ) by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _]
  rcases lt_trichotomy n k with hnk | rfl | hkn
  · simp [Nat.choose_eq_zero_of_lt hnk, hnk.ne]
  · have hsum : (∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((0 : ℕ).choose j : ℝ)) = 1 := by
      rw [sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
      · simp
    simp [hsum]
  · let d := n - k - 1
    have hd : n - k = d + 1 := by dsimp [d]; omega
    have hsum : (∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((d + 1).choose j : ℝ)) =
        (-1 : ℝ) ^ m * (d.choose m : ℝ) := by
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := d) (m := m))
    rw [hd, hsum, ite_eq_right hkn.ne', sub_zero, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact_mod_cast (show d.choose m ≤ (d + 1).choose (m + 1) by
      rw [Nat.choose_succ_succ]
      omega)

end SymplecticOrthogonal
