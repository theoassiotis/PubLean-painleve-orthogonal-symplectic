import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic

/-! A finite telescoping decomposition of the Cauchy moment kernel. -/

open Finset Polynomial
open scoped BigOperators

namespace ExchangeableArrays

/-- The kernel `a / (a + n + m)` is a sum of products of falling-to-rising ratios. -/
theorem cauchyKernel_eq_sum_telescoping {a : ℝ} (ha : 0 < a) (n m : ℕ) :
    a / (a + (n : ℝ) + (m : ℝ)) =
      ∑ k ∈ range (min n m + 1),
        (a * (a + 2 * (k : ℝ)) / ((a + (n : ℝ) + (k : ℝ)) *
          (a + (m : ℝ) + (k : ℝ)))) *
        ∏ j ∈ range k, (((n : ℝ) - (j : ℝ)) / (a + (n : ℝ) + (j : ℝ))) *
          (((m : ℝ) - (j : ℝ)) / (a + (m : ℝ) + (j : ℝ))) := by
  let P (k : ℕ) : ℝ :=
    ∏ j ∈ range k, (((n : ℝ) - (j : ℝ)) / (a + (n : ℝ) + (j : ℝ))) *
      (((m : ℝ) - (j : ℝ)) / (a + (m : ℝ) + (j : ℝ)))
  let R (k : ℕ) : ℝ := (a / (a + (n : ℝ) + (m : ℝ))) * P k
  let T (k : ℕ) : ℝ := (a * (a + 2 * (k : ℝ)) /
    ((a + (n : ℝ) + (k : ℝ)) * (a + (m : ℝ) + (k : ℝ)))) * P k
  have h_step (k : ℕ) : R k - R (k + 1) = T k := by
    have h₀ : a + (n : ℝ) + (m : ℝ) ≠ 0 := by positivity
    have hₙ : a + (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have hₘ : a + (m : ℝ) + (k : ℝ) ≠ 0 := by positivity
    simp only [R, T, P, Finset.prod_range_succ]
    field_simp [h₀, hₙ, hₘ]
    ring
  have h_end : R (min n m + 1) = 0 := by
    rcases le_total n m with h | h
    · rw [min_eq_left h]
      simp [R, P, Finset.prod_range_succ]
    · rw [min_eq_right h]
      simp [R, P, Finset.prod_range_succ]
  change _ = ∑ k ∈ range (min n m + 1), T k
  calc
    _ = R 0 - R (min n m + 1) := by simp [R, P, h_end]
    _ = ∑ k ∈ range (min n m + 1), (R k - R (k + 1)) := by
      rw [Finset.sum_range_sub']
    _ = _ := Finset.sum_congr rfl (fun k _ => h_step k)

private theorem asc_eval_eq_prod (a : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval a = ∏ j ∈ range n, (a + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]

private theorem asc_eval_add (a : ℝ) (n m : ℕ) :
    (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ m).eval (a + (n : ℝ)) =
      (ascPochhammer ℝ (n + m)).eval a := by
  simpa only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_natCast] using
    congrArg (Polynomial.eval a) (ascPochhammer_mul ℝ n m)

private theorem prod_falling_div_rising (a : ℝ) (n k : ℕ) :
    (∏ j ∈ range k, ((n : ℝ) - (j : ℝ)) / (a + (n : ℝ) + (j : ℝ))) =
      (n.descFactorial k : ℝ) / (ascPochhammer ℝ k).eval (a + (n : ℝ)) := by
  rw [Finset.prod_div_distrib, ← descPochhammer_eval_eq_prod_range,
    descPochhammer_eval_eq_descFactorial, asc_eval_eq_prod]

private theorem asc_eval_combine (a : ℝ) {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer ℝ n).eval a *
      ((ascPochhammer ℝ k).eval (a + (n : ℝ)) * (a + (n : ℝ) + (k : ℝ))) =
      (ascPochhammer ℝ (2 * k + 1)).eval a *
        (ascPochhammer ℝ (n - k)).eval (a + 2 * (k : ℝ) + 1) := by
  rw [← ascPochhammer_succ_eval, asc_eval_add,
    show n + (k + 1) = (2 * k + 1) + (n - k) by omega, ← asc_eval_add]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_assoc]

/-- The reciprocal factorial and rising factorial attached to a monomial coefficient. -/
noncomputable def cauchyKernelMonomialWeight (a : ℝ) (n : ℕ) : ℝ :=
  ((n.factorial : ℝ) * (ascPochhammer ℝ n).eval a)⁻¹

private theorem monomialWeight_mul_falling_div_rising {a : ℝ} (ha : 0 < a) {n k : ℕ}
    (hk : k ≤ n) :
    cauchyKernelMonomialWeight a n *
      (∏ j ∈ range k, ((n : ℝ) - (j : ℝ)) / (a + (n : ℝ) + (j : ℝ))) /
        (a + (n : ℝ) + (k : ℝ)) =
      cauchyKernelMonomialWeight (a + 2 * (k : ℝ) + 1) (n - k) /
        (ascPochhammer ℝ (2 * k + 1)).eval a := by
  have h_factorial :
      ((n - k).factorial : ℝ) * (n.descFactorial k : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  have h_desc : (n.descFactorial k : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h_factorial
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) h_factorial.symm
  calc
    _ = (n.descFactorial k : ℝ) /
        (((n.factorial : ℝ) * (ascPochhammer ℝ n).eval a) *
          ((ascPochhammer ℝ k).eval (a + (n : ℝ)) * (a + (n : ℝ) + (k : ℝ)))) := by
      rw [cauchyKernelMonomialWeight, prod_falling_div_rising]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = (n.descFactorial k : ℝ) / ((n.factorial : ℝ) *
          ((ascPochhammer ℝ (2 * k + 1)).eval a *
            (ascPochhammer ℝ (n - k)).eval (a + 2 * (k : ℝ) + 1))) := by
      rw [mul_assoc, asc_eval_combine a hk]
    _ = _ := by
      have h_short := (ascPochhammer_pos (2 * k + 1) a ha).ne'
      have h_tail := (ascPochhammer_pos (n - k) (a + 2 * (k : ℝ) + 1) (by positivity)).ne'
      rw [cauchyKernelMonomialWeight, ← h_factorial]
      field_simp [h_desc, h_short, h_tail]

/-- The rising-factorial version of the kernel decomposition, in the normalization of
monomial coefficients. -/
theorem cauchyKernel_monomial_eq_sum {a : ℝ} (ha : 0 < a) (n m : ℕ) :
    (a / (a + (n : ℝ) + (m : ℝ))) *
        cauchyKernelMonomialWeight a n * cauchyKernelMonomialWeight a m =
      ∑ k ∈ range (min n m + 1),
        (a * (a + 2 * (k : ℝ)) / ((ascPochhammer ℝ (2 * k + 1)).eval a)^2) *
          cauchyKernelMonomialWeight (a + 2 * (k : ℝ) + 1) (n - k) *
          cauchyKernelMonomialWeight (a + 2 * (k : ℝ) + 1) (m - k) := by
  rw [cauchyKernel_eq_sum_telescoping ha, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkn := hkm.trans (min_le_left n m)
  have hkm := hkm.trans (min_le_right n m)
  rw [Finset.prod_mul_distrib]
  calc
    _ = (a * (a + 2 * (k : ℝ))) *
          (cauchyKernelMonomialWeight a n *
            (∏ j ∈ range k, ((n : ℝ) - (j : ℝ)) / (a + (n : ℝ) + (j : ℝ))) /
              (a + (n : ℝ) + (k : ℝ))) *
          (cauchyKernelMonomialWeight a m *
            (∏ j ∈ range k, ((m : ℝ) - (j : ℝ)) / (a + (m : ℝ) + (j : ℝ))) /
              (a + (m : ℝ) + (k : ℝ))) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [monomialWeight_mul_falling_div_rising ha hkn,
        monomialWeight_mul_falling_div_rising ha hkm]
      simp only [pow_two, div_eq_mul_inv, mul_inv]
      ring

/-- The product of successive rank factors for the shifted covariance. -/
noncomputable def cauchyKernelRankWeight (a : ℝ) (k : ℕ) : ℝ :=
  ∏ j ∈ range k, 1 / ((a + 2 * (j : ℝ)) * (a + 2 * (j : ℝ) + 2))

theorem cauchyKernelRankWeight_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < cauchyKernelRankWeight a k :=
  Finset.prod_pos fun _ _ => by positivity

/-- The rank product written as a ratio of rising factorials. -/
theorem cauchyKernel_rankWeight_div_pow_eq {s : ℝ} (hs : (1 / 2 : ℝ) < s) (k : ℕ) :
    let a := 2 * s - 1
    cauchyKernelRankWeight a k / (4 : ℝ)^k =
      (a * (a + 2 * (k : ℝ)) * ((ascPochhammer ℝ k).eval s)^2) /
        ((ascPochhammer ℝ (2 * k + 1)).eval a)^2 := by
  intro a
  have ha : 0 < a := by dsimp [a]; linarith
  induction k with
  | zero =>
    simp only [cauchyKernelRankWeight, Finset.prod_range_zero, pow_zero, div_one,
      Nat.cast_zero, Nat.zero_add, mul_zero, add_zero,
      ascPochhammer_zero, eval_one, one_pow, mul_one,
      ascPochhammer_one, eval_X]
    rw [← pow_two, div_self (pow_ne_zero _ ha.ne')]
  | succ k ih =>
    calc
      _ = (cauchyKernelRankWeight a k / (4 : ℝ)^k) *
          (1 / (4 * ((a + 2 * (k : ℝ)) * (a + 2 * (k : ℝ) + 2)))) := by
        simp only [cauchyKernelRankWeight, Finset.prod_range_succ, pow_succ,
          div_eq_mul_inv, mul_inv, one_mul]
        ring
      _ = _ := by
        rw [ih, ascPochhammer_succ_eval k,
          show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          ascPochhammer_succ_eval ((2 * k + 1) + 1) a, ascPochhammer_succ_eval (2 * k + 1) a]
        have h₁ : a + ((2 * k + 1 : ℕ) : ℝ) = 2 * (s + (k : ℝ)) := by
          push_cast
          dsimp [a]
          ring
        have h₂ : a + ((2 * k + 1 + 1 : ℕ) : ℝ) = a + 2 * (k : ℝ) + 2 := by
          push_cast
          ring
        have h₃ : a + 2 * ((k + 1 : ℕ) : ℝ) = a + 2 * (k : ℝ) + 2 := by
          push_cast
          ring
        rw [h₁, h₂, h₃]
        have h_a₀ : a + 2 * (k : ℝ) ≠ 0 := by positivity
        have h_a₂ : a + 2 * (k : ℝ) + 2 ≠ 0 := by positivity
        have h_sk : s + (k : ℝ) ≠ 0 := by
          have hs₀ : 0 < s := by linarith
          positivity
        have h_asc := (ascPochhammer_pos (2 * k + 1) a ha).ne'
        field_simp [h_a₀, h_a₂, h_sk, h_asc]
        ring

private theorem risingRatio_mul_falling_div_rising (a s : ℝ) {n k : ℕ} (hk : k ≤ n) :
    ((ascPochhammer ℝ n).eval s / (ascPochhammer ℝ n).eval a) *
      (∏ j ∈ range k, ((n : ℝ) - (j : ℝ)) / (a + (n : ℝ) + (j : ℝ))) /
        (a + (n : ℝ) + (k : ℝ)) =
      ((ascPochhammer ℝ k).eval s / (ascPochhammer ℝ (2 * k + 1)).eval a) *
        (n.descFactorial k : ℝ) *
        ((ascPochhammer ℝ (n - k)).eval (s + (k : ℝ)) /
          (ascPochhammer ℝ (n - k)).eval (a + 2 * (k : ℝ) + 1)) := by
  have h_num : (ascPochhammer ℝ n).eval s =
      (ascPochhammer ℝ k).eval s * (ascPochhammer ℝ (n - k)).eval (s + (k : ℝ)) := by
    rw [asc_eval_add, Nat.add_sub_of_le hk]
  rw [prod_falling_div_rising]
  calc
    _ = (ascPochhammer ℝ n).eval s * (n.descFactorial k : ℝ) /
        ((ascPochhammer ℝ n).eval a *
          ((ascPochhammer ℝ k).eval (a + (n : ℝ)) * (a + (n : ℝ) + (k : ℝ)))) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [h_num, asc_eval_combine a hk]
      simp only [div_eq_mul_inv, mul_inv]
      ring

/-- The shifted covariance coefficient as a finite sum with a rank weight and
one rising-factorial ratio for each monomial. -/
theorem cauchyKernel_shifted_eq_sum {s : ℝ} (hs : (1 / 2 : ℝ) < s) (n m : ℕ) :
    let a := 2 * s - 1
    (a / (a + (n : ℝ) + (m : ℝ))) *
        ((ascPochhammer ℝ n).eval s / (ascPochhammer ℝ n).eval a) *
        ((ascPochhammer ℝ m).eval s / (ascPochhammer ℝ m).eval a) =
      ∑ k ∈ range (min n m + 1),
        (cauchyKernelRankWeight a k / (4 : ℝ)^k) *
          (n.descFactorial k : ℝ) * (m.descFactorial k : ℝ) *
          ((ascPochhammer ℝ (n - k)).eval (s + (k : ℝ)) /
            (ascPochhammer ℝ (n - k)).eval (2 * s + 2 * (k : ℝ))) *
          ((ascPochhammer ℝ (m - k)).eval (s + (k : ℝ)) /
            (ascPochhammer ℝ (m - k)).eval (2 * s + 2 * (k : ℝ))) := by
  intro a
  have ha : 0 < a := by dsimp [a]; linarith
  rw [cauchyKernel_eq_sum_telescoping ha, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkn := hkm.trans (min_le_left n m)
  have hkm := hkm.trans (min_le_right n m)
  rw [Finset.prod_mul_distrib]
  calc
    _ = (a * (a + 2 * (k : ℝ))) *
          (((ascPochhammer ℝ n).eval s / (ascPochhammer ℝ n).eval a) *
            (∏ j ∈ range k, ((n : ℝ) - (j : ℝ)) / (a + (n : ℝ) + (j : ℝ))) /
              (a + (n : ℝ) + (k : ℝ))) *
          (((ascPochhammer ℝ m).eval s / (ascPochhammer ℝ m).eval a) *
            (∏ j ∈ range k, ((m : ℝ) - (j : ℝ)) / (a + (m : ℝ) + (j : ℝ))) /
              (a + (m : ℝ) + (k : ℝ))) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [risingRatio_mul_falling_div_rising a s hkn,
        risingRatio_mul_falling_div_rising a s hkm,
        show a + 2 * (k : ℝ) + 1 = 2 * s + 2 * (k : ℝ) by dsimp [a]; ring,
        cauchyKernel_rankWeight_div_pow_eq hs]
      simp only [pow_two, div_eq_mul_inv, mul_inv]
      ring

end ExchangeableArrays
