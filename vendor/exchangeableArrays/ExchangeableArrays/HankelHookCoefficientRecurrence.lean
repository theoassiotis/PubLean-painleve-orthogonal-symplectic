module

public import ExchangeableArrays.FormalTimeInverse
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Factorial-normalized coefficient identities for the hook recursion (54). -/

@[expose] public section

noncomputable section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays

variable {J : Type*} [Fintype J]

/-- The formal coefficient multiplied by one factorial per coordinate. -/
def factorialNormalizedCoeff (α : J →₀ ℕ) : MvPowerSeries J ℂ →ₗ[ℂ] ℂ :=
  (∏ j : J, ((α j).factorial : ℂ)) • coeff α

private abbrev multiFactorial (α : J →₀ ℕ) : ℂ :=
  ∏ j : J, ((α j).factorial : ℂ)

theorem factorialNormalizedCoeff_apply (α : J →₀ ℕ) (F : MvPowerSeries J ℂ) :
    factorialNormalizedCoeff α F = (∏ j : J, ((α j).factorial : ℂ)) * coeff α F := rfl

@[simp] theorem factorialNormalizedCoeff_C_mul (α : J →₀ ℕ) (c : ℂ)
    (F : MvPowerSeries J ℂ) :
    factorialNormalizedCoeff α (C c * F) = c * factorialNormalizedCoeff α F := by
  simp only [factorialNormalizedCoeff_apply, coeff_C_mul]
  ring

variable [DecidableEq J]

private theorem multiFactorial_sub_single (α : J →₀ ℕ) (x : J) (e : ℕ) (he : e ≤ α x) :
    multiFactorial α = ((α x).descFactorial e : ℂ) * multiFactorial (α - Finsupp.single x e) := by
  let p (j : J) : ℂ := ((α j).factorial : ℂ)
  let q (j : J) : ℂ := (((α - Finsupp.single x e : J →₀ ℕ) j).factorial : ℂ)
  change (∏ j, p j) = ((α x).descFactorial e : ℂ) * ∏ j, q j
  rw [← Finset.mul_prod_erase _ p (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ q (Finset.mem_univ x)]
  have hrest : (∏ j ∈ Finset.univ.erase x, q j) = ∏ j ∈ Finset.univ.erase x, p j := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [p, q, (Finset.ne_of_mem_erase hj).symm]
  rw [hrest, ← mul_assoc]
  congr 1
  simp only [p, q, Finsupp.tsub_apply, Finsupp.single_eq_same]
  rw [mul_comm ((α x).descFactorial e : ℂ)]
  exact_mod_cast (Nat.factorial_mul_descFactorial he).symm

/-- A coordinate monomial lowers its coefficient index by its degree and contributes a
falling factorial. When the exponent is too small, the falling factorial vanishes. -/
theorem factorialNormalizedCoeff_X_pow_mul (α : J →₀ ℕ) (x : J) (e : ℕ)
    (F : MvPowerSeries J ℂ) :
    factorialNormalizedCoeff α ((X x)^e * F) =
      ((α x).descFactorial e : ℂ) * factorialNormalizedCoeff (α - Finsupp.single x e) F := by
  change multiFactorial α * coeff α ((X x)^e * F) =
    ((α x).descFactorial e : ℂ) * (multiFactorial (α - Finsupp.single x e) *
      coeff (α - Finsupp.single x e) F)
  rw [X_pow_eq, coeff_monomial_mul]
  by_cases he : e ≤ α x
  · rw [ite_eq_left (Finsupp.single_le_iff.mpr he), one_mul, multiFactorial_sub_single α x e he]
    ring
  · rw [ite_eq_right (fun h => he (Finsupp.single_le_iff.mp h)),
      Nat.descFactorial_of_lt (Nat.lt_of_not_ge he)]
    simp

/-- Multiplying by one higher time lowers the index by one, including at exponent zero. -/
theorem factorialNormalizedCoeff_X_mul (α : J →₀ ℕ) (x : J) (F : MvPowerSeries J ℂ) :
    factorialNormalizedCoeff α (X x * F) =
      (α x : ℂ) * factorialNormalizedCoeff (α - Finsupp.single x 1) F := by
  simpa only [pow_one, Nat.descFactorial_one] using factorialNormalizedCoeff_X_pow_mul α x 1 F

/-- A higher-time derivative raises the normalized coefficient index by one. -/
theorem factorialNormalizedCoeff_pderiv (α : J →₀ ℕ) (x : J) (F : MvPowerSeries J ℂ) :
    factorialNormalizedCoeff α (pderiv x F) =
      factorialNormalizedCoeff (α + Finsupp.single x 1) F := by
  have h := multiFactorial_sub_single (α + Finsupp.single x 1) x 1 (by simp)
  rw [add_tsub_cancel_right, Nat.descFactorial_one, Finsupp.add_apply,
    Finsupp.single_eq_same, Nat.cast_add, Nat.cast_one] at h
  change multiFactorial α * coeff α (pderiv x F) =
    multiFactorial (α + Finsupp.single x 1) * coeff (α + Finsupp.single x 1) F
  rw [coeff_pderiv, h]
  ring

/-- The jet rule for a product of a higher time and a possibly different coordinate derivative. -/
theorem factorialNormalizedCoeff_X_mul_pderiv (α : J →₀ ℕ) (a b : J) (F : MvPowerSeries J ℂ) :
    factorialNormalizedCoeff α (X a * pderiv b F) =
      (α a : ℂ) * factorialNormalizedCoeff (α - Finsupp.single a 1 + Finsupp.single b 1) F := by
  rw [factorialNormalizedCoeff_X_mul, factorialNormalizedCoeff_pderiv]

/-- When the multiplied and differentiated time are the same, the index is preserved. -/
@[simp] theorem factorialNormalizedCoeff_X_mul_pderiv_same (α : J →₀ ℕ) (a : J)
    (F : MvPowerSeries J ℂ) :
    factorialNormalizedCoeff α (X a * pderiv a F) =
      (α a : ℂ) * factorialNormalizedCoeff α F := by
  rw [factorialNormalizedCoeff_X_mul_pderiv]
  by_cases ha : α a = 0
  · simp [ha]
  · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr ha))]

omit [Fintype J] in
private theorem tsub_single_eq_erase_add_single (α : J →₀ ℕ) (x : J) (n : ℕ)
    (hn : n ≤ α x) :
    α - Finsupp.single x (α x - n) = α.erase x + Finsupp.single x n := by
  ext j
  by_cases hj : j = x
  · subst j
    simpa using Nat.sub_sub_self hn
  · simp [hj]

/-- The factorial-normalized coefficient of the forcing divided by `2(t + X x)`.
The summation index records the surviving exponent in coordinate `x`. -/
theorem factorialNormalizedCoeff_halfInverse_mul (x : J) (t : ℂ)
    (α : J →₀ ℕ) (V : MvPowerSeries J ℂ) :
    factorialNormalizedCoeff α
      (C ((2 : ℂ)⁻¹) * (formalTimeInversePower x t 1 * V)) =
      ∑ n₂ ∈ range (α x + 1),
        (-1 : ℂ) ^ (α x - n₂) * ((α x).choose (α x - n₂) : ℂ) *
          ((α x - n₂).factorial : ℂ) / (2 * t ^ (α x - n₂ + 1)) *
          factorialNormalizedCoeff (α.erase x + Finsupp.single x n₂) V := by
  let term (e : ℕ) : ℂ := (-1 : ℂ) ^ e * ((α x).choose e : ℂ) *
    (e.factorial : ℂ) / (2 * t ^ (e + 1)) *
    factorialNormalizedCoeff (α - Finsupp.single x e) V
  calc
    _ = ∑ e ∈ range (α x + 1), term e := by
      rw [factorialNormalizedCoeff_C_mul]
      change (2 : ℂ)⁻¹ * (multiFactorial α *
        coeff α (formalTimeInversePower x t (0 + 1) * V)) = _
      rw [coeff_formalTimeInversePower_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      dsimp only [term]
      rw [multiFactorial_sub_single α x e (Nat.le_of_lt_succ (mem_range.mp he)),
        Nat.descFactorial_eq_factorial_mul_choose]
      simp only [Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.cast_mul,
        factorialNormalizedCoeff_apply, div_eq_mul_inv, mul_inv_rev, Nat.add_comm 1 e]
      ring
    _ = ∑ n₂ ∈ range (α x + 1), term (α x - n₂) := by
      simpa only [Nat.add_sub_cancel] using (Finset.sum_range_reflect term (α x + 1)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n₂ hn₂
      simp only [term, tsub_single_eq_erase_add_single α x n₂
        (Nat.le_of_lt_succ (mem_range.mp hn₂))]

/-- Coefficientwise form of (54). A recurrence cleared by `2(t+X x)` contributes
the literal one-coordinate Leibniz kernel after factorial normalization. -/
theorem factorialNormalizedCoeff_hookRecurrence (x : J) (t : ℂ) (ht : t ≠ 0)
    (α : J →₀ ℕ) (H A V : MvPowerSeries J ℂ) (h : (C (2*t) + 2*X x) * (H-A) = V) :
    factorialNormalizedCoeff α H =
      factorialNormalizedCoeff α A +
        ∑ n₂ ∈ range (α x + 1),
          (-1 : ℂ) ^ (α x - n₂) * ((α x).choose (α x - n₂) : ℂ) *
            ((α x - n₂).factorial : ℂ) / (2 * t ^ (α x - n₂ + 1)) *
            factorialNormalizedCoeff (α.erase x + Finsupp.single x n₂) V := by
  let I : MvPowerSeries J ℂ := formalTimeInversePower x t 1
  have hI : ((C t + X x) : MvPowerSeries J ℂ) * I = 1 := by
    simpa only [pow_one, I] using formalTimeInversePower_mul x t ht 1
  have hP : (C (2*t) + 2*X x : MvPowerSeries J ℂ) = C 2 * (C t + X x) := by
    rw [mul_add, ← map_mul, map_ofNat]
  have hCI : (C ((2 : ℂ)⁻¹) : MvPowerSeries J ℂ) * C 2 = 1 := by
    rw [← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one]
  have hInv : (C ((2 : ℂ)⁻¹) * I) * (C (2*t) + 2*X x) = 1 := by
    rw [hP, mul_mul_mul_comm, mul_comm I, hCI, hI, mul_one]
  have hEq := congrArg (fun F => (C ((2 : ℂ)⁻¹) * I) * F) h
  change _ * ((C (2*t) + 2*X x) * (H-A)) = _ at hEq
  rw [← mul_assoc, hInv, one_mul] at hEq
  calc
    _ = factorialNormalizedCoeff α (A + (H - A)) := by rw [add_sub_cancel]
    _ = _ := by
      rw [hEq, mul_assoc, map_add]
      exact congrArg (factorialNormalizedCoeff α A + ·)
        (factorialNormalizedCoeff_halfInverse_mul x t α V)

end ExchangeableArrays
