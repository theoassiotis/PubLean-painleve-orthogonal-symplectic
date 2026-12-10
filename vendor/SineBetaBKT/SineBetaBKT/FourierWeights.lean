module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The actual Pochhammer coefficients of §2 of arXiv:2610.13484v1.
Absolute summability is proved by telescoping the tail, including integer a
where a numerator factor vanishes. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.Fourier

open scoped BigOperators

/-- `(-a)_n / (1+a)_n`, written as the finite product of successive ratios. -/
noncomputable def fourierWeight (a : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, ((k : ℝ) - a) / ((k : ℝ) + 1 + a)

@[simp] theorem fourierWeight_zero (a : ℝ) : fourierWeight a 0 = 1 := by
  simp [fourierWeight]

/-- The ratio identity holds without division by a possibly zero weight. -/
theorem fourierWeight_succ (a : ℝ) (n : ℕ) :
    fourierWeight a (n + 1) = fourierWeight a n *
      (((n : ℝ) - a) / ((n : ℝ) + 1 + a)) := by
  unfold fourierWeight
  exact Finset.prod_range_succ _ _

@[simp] theorem fourierWeight_one (a : ℝ) :
    fourierWeight a 1 = -a / (a + 1) := by
  rw [fourierWeight_succ]
  simp [add_comm]

@[simp] theorem fourierWeight_two (a : ℝ) :
    fourierWeight a 2 = a * (a - 1) / ((a + 1) * (a + 2)) := by
  rw [show 2 = 1 + 1 from rfl, fourierWeight_succ, fourierWeight_one]
  push_cast
  rw [← mul_div_mul_comm]
  congr 1 <;> ring

/-- At an integer parameter the Pochhammer series terminates. -/
theorem fourierWeight_eq_zero_of_nat_lt (m n : ℕ) (hmn : m < n) :
    fourierWeight (m : ℝ) n = 0 := by
  apply Finset.prod_eq_zero (Finset.mem_range.mpr hmn)
  simp

/-- The positive tail ratio in a form suitable for telescoping. -/
theorem abs_fourierWeight_succ_mul {a : ℝ} (ha : 0 < a)
    {n : ℕ} (hn : a ≤ (n : ℝ)) :
    ((n : ℝ) + 1 + a) * |fourierWeight a (n + 1)| =
      ((n : ℝ) - a) * |fourierWeight a n| := by
  have hd : 0 < (n : ℝ) + 1 + a := by positivity
  rw [fourierWeight_succ, abs_mul, abs_div,
    abs_of_nonneg (sub_nonneg.mpr hn), abs_of_pos hd]
  field_simp

/-- Exact tail telescope; its final term is nonnegative. -/
theorem fourierWeight_tail_telescope {a : ℝ} (ha : 0 < a)
    {N : ℕ} (hN : a ≤ (N : ℝ)) (n : ℕ) :
    2 * a * (∑ k ∈ Finset.range n, |fourierWeight a (N + k)|) =
      ((N : ℝ) + a) * |fourierWeight a N| -
        ((N + n : ℕ) + a) * |fourierWeight a (N + n)| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hidx : a ≤ ((N + n : ℕ) : ℝ) := by
      push_cast
      exact hN.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
    have hs := abs_fourierWeight_succ_mul ha hidx
    rw [Finset.sum_range_succ]
    push_cast at hs ⊢
    push_cast at ih
    rw [Nat.add_assoc] at hs
    nlinarith

/-- Absolute summability of the full coefficient sequence at every a > 0. -/
theorem summable_abs_fourierWeight {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => |fourierWeight a n|) := by
  obtain ⟨N, hN⟩ := exists_nat_ge a
  have htail : Summable (fun n : ℕ => |fourierWeight a (N + n)|) := by
    apply summable_of_sum_range_le (fun n => abs_nonneg _)
      (c := ((N : ℝ) + a) * |fourierWeight a N| / (2 * a))
    intro n
    have ht := fourierWeight_tail_telescope ha hN n
    apply (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr
    have hp : 0 ≤ (((N + n : ℕ) : ℝ) + a) *
        |fourierWeight a (N + n)| := by positivity
    nlinarith
  exact (summable_nat_add_iff (f := fun n : ℕ => |fourierWeight a n|) N).mp (by simpa [Nat.add_comm] using htail)

/-- The positive-mode series used in §2 and Proposition 3.3 is absolutely summable. -/
theorem summable_abs_fourierWeight_succ {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ => |fourierWeight a (n + 1)|) :=
  (summable_nat_add_iff (f := fun n : ℕ => |fourierWeight a n|) 1).mpr (summable_abs_fourierWeight ha)

end SineBetaBKT.Fourier
