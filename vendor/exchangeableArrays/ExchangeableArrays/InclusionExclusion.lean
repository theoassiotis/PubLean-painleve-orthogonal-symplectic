module

public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! The cancellation by union size in the proof of Proposition 2.12. -/

open Finset
open scoped BigOperators

public section

namespace ExchangeableArrays

/-- The coefficient of a configuration using exactly `u` labels in the
inclusion–exclusion sum on a set of size `L`. -/
theorem inclusionExclusion_choose (L u : ℕ) (hu : u ≤ L) :
    (∑ m ∈ range (L + 1), (-1 : ℤ) ^ (m + L) * (L.choose m : ℤ) * (m.choose u : ℤ)) =
      if u = L then 1 else 0 := by
  let e : ℕ ↪ ℕ := ⟨fun j => j + u, fun _ _ h => Nat.add_right_cancel h⟩
  let term (m : ℕ) : ℤ := (-1 : ℤ) ^ (m + L) * (L.choose m : ℤ) * (m.choose u : ℤ)
  have hset : (range (L + 1)).filter (u ≤ ·) = (range (L - u + 1)).map e := by
    ext m
    simp only [mem_filter, mem_range, mem_map]
    change m < L + 1 ∧ u ≤ m ↔ ∃ j, j < L - u + 1 ∧ j + u = m
    constructor
    · rintro ⟨hml, hum⟩
      exact ⟨m - u, by omega, Nat.sub_add_cancel hum⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  have hcut :
      (∑ m ∈ range (L + 1), term m) = ∑ m ∈ (range (L + 1)).filter (u ≤ ·), term m := by
    rw [sum_filter]
    refine sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · rfl
    · simp [term, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hm)]
  change (∑ m ∈ range (L + 1), term m) = _
  rw [hcut, hset, sum_map]
  by_cases heq : u = L
  · subst u
    have he0 : e 0 = L := Nat.zero_add L
    simp [term, he0, ← two_mul, pow_mul]
  · rw [ite_eq_right heq]
    calc
      _ = ((-1 : ℤ) ^ (u + L) * (L.choose u : ℤ)) *
          (∑ j ∈ range (L - u + 1), (-1 : ℤ) ^ j * ((L - u).choose j : ℤ)) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have hchoose := congrArg (fun n : ℕ => (n : ℤ))
          (Nat.choose_mul (n := L) (k := j + u) (s := u) (Nat.le_add_left u j))
        push_cast at hchoose
        rw [Nat.add_sub_cancel] at hchoose
        change (-1 : ℤ) ^ (j + u + L) * (L.choose (j + u) : ℤ) * ((j + u).choose u : ℤ) = _
        rw [Nat.add_assoc, pow_add, mul_assoc, hchoose]
        ring
      _ = 0 := by
        rw [Int.alternating_sum_range_choose_of_ne (by omega : L - u ≠ 0), mul_zero]

end ExchangeableArrays
