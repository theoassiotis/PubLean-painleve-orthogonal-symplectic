module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! The Appendix matrix `B`, and its inverse from [69, Lemma 16]. -/

@[expose] public section

open Finset
open scoped BigOperators

namespace ExchangeableArrays.HankelAppendix

noncomputable section

/-- The Appendix matrix. The explicit last-column formula takes precedence. -/
def B (l : ℕ) : Matrix (Fin l) (Fin l) ℂ := fun i j =>
  if j.val+1 = l then (-1 : ℂ)^i.val / (l : ℂ)
  else if i.val ≤ j.val then
    (-1 : ℂ)^(i.val+j.val+1) / ((j.val+1 : ℕ) * (j.val+2 : ℕ) : ℂ)
  else if j.val+1 = i.val then -1 / (i.val+1 : ℕ) else 0

def hookPrefixSum (f : ℕ → ℂ) (q : ℕ) : ℂ := ∑ r ∈ range q, f r

def hookPrefixDifference (f : ℕ → ℂ) (q : ℕ) : ℂ := hookPrefixSum f q - (q : ℂ)*f q

/-- Selected rows of the larger inverse, with the common sign on its nonlast rows. -/
def shiftedSignedHookCombination (l r : ℕ) (f : ℕ → ℂ) (j : Fin l) : ℂ :=
  if j.val+1 = l then hookPrefixSum f (l+r)
  else (-1 : ℂ)^(j.val+1)*hookPrefixDifference f (j.val+1+r)

/-- The inverse's action written via signed prefix sums of the input. -/
def signedHookCombination (l : ℕ) (f : ℕ → ℂ) : Fin l → ℂ :=
  shiftedSignedHookCombination l 0 f

private theorem prefix_succ (f : ℕ → ℂ) (q : ℕ) :
    hookPrefixSum f (q+1) = hookPrefixSum f q + f q := sum_range_succ f q

private theorem sum_row_shift (g : ℕ → ℂ) (n i : ℕ) (hi : i ≤ n) :
    (∑ j ∈ range n,
        (if i ≤ j then g (j+1) / (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))
        else if j+1 = i then -g i/((i+1 : ℕ) : ℂ) else 0)) =
      (∑ j ∈ Ico i n, g (j+1) / (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))) -
      (if i = 0 then 0 else g i/((i+1 : ℕ) : ℂ)) := by
  rw [← sum_range_add_sum_Ico _ hi, sub_eq_add_neg, add_comm]
  congr 1
  · apply sum_congr rfl
    intro j hj
    exact ite_eq_left (mem_Ico.mp hj).1
  · cases i with
    | zero => simp
    | succ i =>
      rw [sum_range_succ]
      have hZ : (∑ j ∈ range i,
          (if i+1 ≤ j then g (j+1) / (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))
          else if j+1 = i+1 then -g (i+1)/((i+2 : ℕ) : ℂ) else 0)) = 0 := by
        apply sum_eq_zero
        intro j hj
        have hj' := mem_range.mp hj
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [hZ, ite_eq_right (by omega), ite_eq_left rfl, zero_add, neg_div, ite_eq_right (by omega)]

private theorem B_row_sum (n : ℕ) (i : Fin (n+1)) (g : ℕ → ℂ) (z : ℂ) :
    ((B (n+1)).mulVec (fun j => if j.val+1 = n+1 then z else (-1 : ℂ)^(j.val+1)*g (j.val+1))) i =
    (-1 : ℂ)^i.val * ((∑ j ∈ Ico i.val n,
      g (j+1) / (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))) -
      (if i.val = 0 then 0 else g i.val/((i.val+1 : ℕ) : ℂ)) + z/((n+1 : ℕ) : ℂ)) := by
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    have hSign (r : ℕ) : (-1 : ℂ)^r * (-1 : ℂ)^r = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    have hcast (j : Fin n) : j.val+1 ≠ n+1 := by have := j.isLt; omega
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [B, Fin.val_castSucc, Fin.val_last, hcast, ite_false, ite_true, Nat.cast_succ]
    have hRow (j : Fin n) :
        (if i.val ≤ j.val then (-1 : ℂ)^(i.val+j.val+1) / ((j.val + 1) * (j.val + 1 + 1))
        else if j.val+1 = i.val then -1 / (i.val + 1) else 0) *
          ((-1 : ℂ)^(j.val+1)*g (j.val+1)) =
        (-1 : ℂ)^i.val * (if i.val ≤ j.val then
          g (j.val+1) / (((j.val+1 : ℕ) : ℂ)*((j.val+2 : ℕ) : ℂ))
        else if j.val+1 = i.val then -g i.val/((i.val+1 : ℕ) : ℂ) else 0) := by
      split_ifs with hj hj'
      · rw [show i.val+j.val+1 = i.val+(j.val+1) by omega, pow_add]
        push_cast
        simp only [div_eq_mul_inv]
        calc
          _ = (-1 : ℂ)^i.val * ((-1 : ℂ)^(j.val+1)*(-1 : ℂ)^(j.val+1)) *
                (g (j.val+1) * (((j.val : ℂ)+1)*((j.val : ℂ)+2))⁻¹) := by ring
          _ = _ := by rw [hSign, mul_one]
      · rw [hj']
        push_cast
        ring
      · ring
    simp_rw [hRow, ← mul_sum]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if i.val ≤ j then
      g (j+1) / (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))
      else if j+1 = i.val then -g i.val/((i.val+1 : ℕ) : ℂ) else 0) n,
      sum_row_shift g n i.val hi]
    push_cast
    ring

private theorem shiftedPrefixDifference_div (f : ℕ → ℂ) (r q : ℕ) (hq : 0 < q) :
    hookPrefixDifference f (q+r) / ((q : ℂ)*((q+1 : ℕ) : ℂ)) =
      hookPrefixSum f (q+r)/(q : ℂ) - hookPrefixSum f (q+1+r)/((q+1 : ℕ) : ℂ) -
      (r : ℂ)*f (q+r)/((q : ℂ)*((q+1 : ℕ) : ℂ)) := by
  unfold hookPrefixDifference
  rw [show q+1+r = q+r+1 by omega, prefix_succ]
  push_cast
  have hq₀ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hq₁ : (q : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  field_simp [hq₀, hq₁]
  ring

private theorem sum_shiftedPrefixDifference_div (f : ℕ → ℂ) (r a b : ℕ) (hab : a ≤ b) :
    (∑ j ∈ Ico a b, hookPrefixDifference f (j+1+r) / (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))) =
      hookPrefixSum f (a+1+r)/((a+1 : ℕ) : ℂ) - hookPrefixSum f (b+1+r)/((b+1 : ℕ) : ℂ) -
      ∑ j ∈ Ico a b, (r : ℂ)*f (j+1+r) / (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ)) := by
  induction hab with
  | refl => simp
  | @step b hab ih =>
    rw [sum_Ico_succ_top hab, ih, shiftedPrefixDifference_div f r (b+1) (Nat.succ_pos b),
      sum_Ico_succ_top hab]
    ring

private theorem B_mulVec_shiftedSignedHookCombination (n r : ℕ) (f : ℕ → ℂ) (i : Fin (n+1)) :
    ((B (n+1)).mulVec (shiftedSignedHookCombination (n+1) r f)) i =
      (-1 : ℂ)^i.val * ((if i.val = 0 then hookPrefixSum f (r+1) else
        (((i.val+r+1 : ℕ) : ℂ)/((i.val+1 : ℕ) : ℂ))*f (i.val+r)) -
        ∑ j ∈ Ico i.val n, (r : ℂ)*f (j+1+r) / (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))) := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  change ((B (n+1)).mulVec (fun j => if j.val+1 = n+1 then hookPrefixSum f (n+1+r)
    else (-1 : ℂ)^(j.val+1)*hookPrefixDifference f (j.val+1+r))) i = _
  rw [B_row_sum n i (fun j => hookPrefixDifference f (j+r)) (hookPrefixSum f (n+1+r))]
  rw [sum_shiftedPrefixDifference_div f r i.val n hi]
  congr 1
  have he : i.val+1+r = i.val+r+1 := by omega
  rw [he, prefix_succ f (i.val+r)]
  by_cases hZ : i.val = 0
  · simp only [hZ, ite_true, Nat.zero_add, Nat.cast_one, div_one, sub_zero]
    rw [prefix_succ]
    ring
  · simp only [hZ, ite_false, hookPrefixDifference]
    push_cast
    ring

/-- The Appendix matrix exactly recovers the hook vector from its signed combinations. -/
theorem B_mulVec_signedHookCombination (l : ℕ) (f : ℕ → ℂ) :
    (B l).mulVec (signedHookCombination l f) = fun i => (-1 : ℂ)^i.val * f i.val := by
  cases l with
  | zero => funext i; exact Fin.elim0 i
  | succ n =>
    funext i
    have h := B_mulVec_shiftedSignedHookCombination n 0 f i
    simp only [Nat.add_zero, Nat.cast_zero, zero_mul, zero_div, sum_const_zero, sub_zero] at h
    have hz : ((i.val+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    rw [div_self hz, one_mul] at h
    by_cases hi : i.val = 0
    · simpa only [signedHookCombination, hi, ite_true, zero_add, hookPrefixSum, sum_range_one] using h
    · simpa only [signedHookCombination, hi, ite_false] using h

/-- The inverse presented in [69, Lemma 16], acting on an arbitrary hook vector. -/
def hookCombination (l : ℕ) (v : Fin l → ℂ) : Fin l → ℂ :=
  signedHookCombination l (fun i => if hi : i < l then (-1 : ℂ)^i*v ⟨i, hi⟩ else 0)

theorem B_mulVec_hookCombination (l : ℕ) (v : Fin l → ℂ) :
    (B l).mulVec (hookCombination l v) = v := by
  rw [hookCombination, B_mulVec_signedHookCombination]
  funext i
  rw [dite_eq_left i.isLt, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

/-- The Appendix matrix Q_{r+2} for the higher-shift terms, where r ≥ 1. -/
def higherQ (l r : ℕ) : Matrix (Fin l) (Fin (l+r)) ℂ := fun i j =>
  if i.val = 0 ∧ j.val ≤ r then (-1 : ℂ)^(r-j.val)
  else if i.val+r < j.val then
    (-1 : ℂ)^(i.val+j.val+r) * (-(r : ℂ)) /
      (((j.val-r : ℕ) : ℂ)*((j.val-r+1 : ℕ) : ℂ))
  else if j.val = i.val+r ∧ i.val ≠ 0 then
    ((i.val+r+1 : ℕ) : ℂ)/((i.val+1 : ℕ) : ℂ)
  else 0

private theorem sign_mul_sign (i j : ℕ) : (-1 : ℂ)^(i+j)*(-1 : ℂ)^j = (-1 : ℂ)^i := by
  rw [pow_add, mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]

private theorem sign_mul_higherQ (n r : ℕ) (i : Fin (n+1)) (j : Fin (n+1+r)) (f : ℕ → ℂ) :
    (-1 : ℂ)^r * (higherQ (n+1) r i j * ((-1 : ℂ)^j.val * f j.val)) =
      (-1 : ℂ)^i.val * (
        (if i.val = 0 ∧ j.val ≤ r then f j.val else 0) +
        (if j.val = i.val+r ∧ i.val ≠ 0 then
          (((i.val+r+1 : ℕ) : ℂ)/((i.val+1 : ℕ) : ℂ))*f (i.val+r) else 0) -
        (if i.val+r < j.val then (r : ℂ)*f j.val /
          (((j.val-r : ℕ) : ℂ)*((j.val-r+1 : ℕ) : ℂ)) else 0)) := by
  unfold higherQ
  by_cases hp : i.val = 0 ∧ j.val ≤ r
  · have ht : ¬ i.val+r < j.val := by omega
    have hd : ¬ (j.val = i.val+r ∧ i.val ≠ 0) := by omega
    have he : r-j.val+j.val = r := Nat.sub_add_cancel hp.2
    simp only [ite_eq_left hp, ite_eq_right ht, ite_eq_right hd, add_zero, sub_zero]
    rw [hp.1, pow_zero, one_mul]
    calc
      _ = (-1 : ℂ)^r * ((-1 : ℂ)^(r-j.val+j.val)) * f j.val := by rw [pow_add]; ring
      _ = _ := by rw [he, ← mul_pow, neg_mul_neg]; simp
  · by_cases ht : i.val+r < j.val
    · have hd : ¬ (j.val = i.val+r ∧ i.val ≠ 0) := by omega
      simp only [ite_eq_right hp, ite_eq_left ht, ite_eq_right hd, zero_add, zero_sub]
      have hSign : (-1 : ℂ)^r * (-1 : ℂ)^(i.val+j.val+r) * (-1 : ℂ)^j.val = (-1 : ℂ)^i.val := by
        rw [show i.val+j.val+r = r+(i.val+j.val) by omega, pow_add, ← mul_assoc, ← mul_pow,
          neg_mul_neg, one_mul, one_pow, one_mul, sign_mul_sign]
      simp only [div_eq_mul_inv]
      linear_combination (-(r : ℂ) * f j.val * (((j.val-r : ℕ) : ℂ)*((j.val-r+1 : ℕ) : ℂ))⁻¹) * hSign
    · by_cases hd : j.val = i.val+r ∧ i.val ≠ 0
      · simp only [ite_eq_right hp, ite_eq_right ht, ite_eq_left hd, zero_add, sub_zero]
        rw [hd.1]
        have hSign : (-1 : ℂ)^r * (-1 : ℂ)^(i.val+r) = (-1 : ℂ)^i.val := by
          rw [mul_comm, sign_mul_sign]
        simp only [div_eq_mul_inv]
        linear_combination (((i.val+r+1 : ℕ) : ℂ) * ((i.val+1 : ℕ) : ℂ)⁻¹ * f (i.val+r)) * hSign
      · simp only [ite_eq_right hp, ite_eq_right ht, ite_eq_right hd, mul_zero, zero_add, sub_zero, zero_mul]

private theorem higherQ_prefix_sum (n r : ℕ) (i : Fin (n+1)) (f : ℕ → ℂ) :
    (∑ j ∈ range (n+1+r), if i.val = 0 ∧ j ≤ r then f j else 0) =
      if i.val = 0 then hookPrefixSum f (r+1) else 0 := by
  by_cases hi : i.val = 0
  · simp only [hi, true_and, ite_true, hookPrefixSum, ← sum_filter]
    congr 1
    ext j
    simp only [mem_filter, mem_range]
    omega
  · simp [hi]

private theorem higherQ_diagonal_sum (n r : ℕ) (i : Fin (n+1)) (f : ℕ → ℂ) :
    (∑ j ∈ range (n+1+r), if j = i.val+r ∧ i.val ≠ 0 then
      (((i.val+r+1 : ℕ) : ℂ)/((i.val+1 : ℕ) : ℂ))*f (i.val+r) else 0) =
      if i.val = 0 then 0 else (((i.val+r+1 : ℕ) : ℂ)/((i.val+1 : ℕ) : ℂ))*f (i.val+r) := by
  by_cases hi : i.val = 0
  · simp [hi]
  · rw [ite_eq_right hi]
    simp_rw [show ∀ j : ℕ, (j = i.val+r ∧ i.val ≠ 0) ↔ j = i.val+r from fun _ => and_iff_left hi]
    rw [sum_eq_single (i.val+r)]
    · rw [ite_eq_left rfl]
    · intro j _ hne
      rw [ite_eq_right hne]
    · intro hn
      have hil := i.isLt
      simp only [mem_range] at hn
      omega

private theorem higherQ_upper_sum (n r : ℕ) (i : Fin (n+1)) (f : ℕ → ℂ) :
    (∑ j ∈ range (n+1+r), if i.val+r < j then
      (r : ℂ)*f j / (((j-r : ℕ) : ℂ)*((j-r+1 : ℕ) : ℂ)) else 0) =
    ∑ j ∈ Ico i.val n, (r : ℂ)*f (j+1+r) / (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ)) := by
  have hSet : (range (n+1+r)).filter (fun j => i.val+r < j) = Ico (i.val+(1+r)) (n+(1+r)) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [← sum_filter, hSet, ← sum_Ico_add']
  apply sum_congr rfl
  intro j _
  have hs : j+(1+r)-r = j+1 := by omega
  rw [hs, ← Nat.add_assoc j 1 r]

/-- The higher-shift Appendix product, with the sign used in Proposition 4.11.
The shift r corresponds to the paper's m−2. -/
theorem B_mulVec_shiftedSignedHookCombination_eq_higherQ (l r : ℕ) (f : ℕ → ℂ) :
    (B l).mulVec (shiftedSignedHookCombination l r f) =
      (-1 : ℂ)^r • ((higherQ l r).mulVec fun j => (-1 : ℂ)^j.val*f j.val) := by
  cases l with
  | zero => funext i; exact Fin.elim0 i
  | succ n =>
    funext i
    rw [B_mulVec_shiftedSignedHookCombination, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, mul_sum]
    simp_rw [sign_mul_higherQ, ← mul_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      (if i.val = 0 ∧ j ≤ r then f j else 0) +
      (if j = i.val+r ∧ i.val ≠ 0 then
        (((i.val+r+1 : ℕ) : ℂ)/((i.val+1 : ℕ) : ℂ))*f (i.val+r) else 0) -
      (if i.val+r < j then (r : ℂ)*f j /
        (((j-r : ℕ) : ℂ)*((j-r+1 : ℕ) : ℂ)) else 0)) (n+1+r)]
    rw [sum_sub_distrib, sum_add_distrib, higherQ_prefix_sum, higherQ_diagonal_sum,
      higherQ_upper_sum]
    by_cases hi : i.val = 0 <;> simp [hi]

/-- The signed prefix combination when the nonfinal rows are delayed by `b` columns.
The extra sequence accounts for a weighted boundary contribution. -/
def delayedHookDifference (f : ℕ → ℂ) (b : ℕ) (g : ℕ → ℂ) (q : ℕ) : ℂ :=
  if b ≤ q then hookPrefixDifference f (q-b) + g (q-b) else 0

/-- The row combinations for the two lower shifts in Proposition 4.11. -/
def lowerSignedHookCombination (l b : ℕ) (g : ℕ → ℂ) (f : ℕ → ℂ) (j : Fin l) : ℂ :=
  if j.val+1 = l then hookPrefixSum f (l-b)
  else (-1 : ℂ)^(j.val+1)*delayedHookDifference f b g (j.val+1)

private theorem delayedHookDifference_div (f : ℕ → ℂ) (b q : ℕ) (g : ℕ → ℂ) (h₀ : 0 < q)
    (hbq : b ≤ q) :
    delayedHookDifference f b g q / ((q : ℂ)*((q+1 : ℕ) : ℂ)) =
      hookPrefixSum f (q-b)/(q : ℂ) - hookPrefixSum f (q+1-b)/((q+1 : ℕ) : ℂ) +
      ((b : ℂ)*f (q-b)+g (q-b))/((q : ℂ)*((q+1 : ℕ) : ℂ)) := by
  rw [delayedHookDifference, ite_eq_left hbq, show q+1-b = (q-b)+1 by omega, prefix_succ]
  unfold hookPrefixDifference
  rw [Nat.cast_sub hbq]
  push_cast
  have hq₀ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h₀.ne'
  have hq₁ : (q : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  field_simp [hq₀, hq₁]
  ring

private theorem sum_delayedHookDifference_div (f : ℕ → ℂ) (b a c : ℕ) (g : ℕ → ℂ)
    (hab : a ≤ c) (hba : b ≤ a+1) :
    (∑ j ∈ Ico a c, delayedHookDifference f b g (j+1) /
        (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))) =
      hookPrefixSum f (a+1-b)/((a+1 : ℕ) : ℂ) - hookPrefixSum f (c+1-b)/((c+1 : ℕ) : ℂ) +
      ∑ j ∈ Ico a c, ((b : ℂ)*f (j+1-b)+g (j+1-b))/(((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ)) := by
  induction hab with
  | refl => simp
  | @step c hac ih =>
    rw [sum_Ico_succ_top hac, ih, delayedHookDifference_div f b (c+1) g (Nat.succ_pos c) (hba.trans (Nat.succ_le_succ hac)),
      sum_Ico_succ_top hac]
    ring

/-- The lower-shift row action telescopes to a single boundary term and an upper sum. -/
theorem B_mulVec_lowerSignedHookCombination (n b : ℕ) (hb : 0 < b) (hbn : b ≤ n)
    (g : ℕ → ℂ) (f : ℕ → ℂ) (i : Fin (n+1)) :
    ((B (n+1)).mulVec (lowerSignedHookCombination (n+1) b g f)) i =
      (-1 : ℂ)^i.val * ((if b ≤ i.val then
        (((i.val-b+1 : ℕ) : ℂ)*f (i.val-b)-g (i.val-b))/((i.val+1 : ℕ) : ℂ) else 0) +
        ∑ j ∈ Ico (max i.val (b-1)) n,
          ((b : ℂ)*f (j+1-b)+g (j+1-b))/(((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))) := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  let c := max i.val (b-1)
  have hcn : c ≤ n := max_le hi (by omega)
  have hbc : b ≤ c+1 := by dsimp [c]; omega
  change ((B (n+1)).mulVec (fun j => if j.val+1 = n+1 then hookPrefixSum f (n+1-b)
    else (-1 : ℂ)^(j.val+1)*delayedHookDifference f b g (j.val+1))) i = _
  rw [B_row_sum n i (delayedHookDifference f b g) (hookPrefixSum f (n+1-b))]
  have hsum : (∑ j ∈ Ico i.val n, delayedHookDifference f b g (j+1) /
        (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))) =
      (∑ j ∈ Ico c n, delayedHookDifference f b g (j+1) /
        (((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))) := by
    symm
    apply sum_subset (Ico_subset_Ico_left (le_max_left _ _))
    intro j hj hj'
    have hJ := mem_Ico.mp hj
    have hjn : j < c := by
      by_contra! hz
      exact hj' (mem_Ico.mpr ⟨hz, hJ.2⟩)
    have hbad : ¬ b ≤ j+1 := by dsimp [c] at hjn; omega
    rw [delayedHookDifference, ite_eq_right hbad, zero_div]
  rw [hsum, sum_delayedHookDifference_div f b c n g hcn hbc]
  congr 1
  by_cases hbi : b ≤ i.val
  · have hc : c = i.val := max_eq_left (by omega)
    have hi₀ : i.val ≠ 0 := by omega
    have hs : i.val+1-b = i.val-b+1 := by omega
    simp only [hc, max_eq_left (show b-1 ≤ i.val by omega), ite_eq_right hi₀,
      delayedHookDifference, ite_eq_left hbi,
      hookPrefixDifference, hs, prefix_succ]
    push_cast
    ring
  · have hc : c = b-1 := max_eq_right (by omega)
    have hs : c+1-b = 0 := by dsimp [c]; omega
    rw [hs, ite_eq_right hbi]
    simp only [hookPrefixSum, range_zero, sum_empty, zero_div, zero_sub,
      delayedHookDifference, ite_eq_right hbi, ite_self, sub_zero, zero_add]
    ring

/-- The unweighted lower-shift combination, with the constant zero-shift contribution. -/
def delayedSignedHookCombination (l b : ℕ) (A : ℂ) (f : ℕ → ℂ) : Fin l → ℂ :=
  lowerSignedHookCombination l b (fun q => A*f q) f

end
end ExchangeableArrays.HankelAppendix
