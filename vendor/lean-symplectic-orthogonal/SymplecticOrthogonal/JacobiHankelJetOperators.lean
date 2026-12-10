module

public import SymplecticOrthogonal.JacobiHankelDeformation

/-! Coefficient operators for the higher-time Jacobi jets in §4.3. -/

open Finset MvPowerSeries

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- Factorial-normalized coefficient evaluation is real-linear. -/
def jacobiHankelFactorialCoeffLinearMap {k : ℕ} (n : Fin k → ℕ) :
    MvPowerSeries (Fin k) ℝ →ₗ[ℝ] ℝ :=
  (∏ q, ((n q).factorial : ℝ)) • coeff (jacobiHankelMultiIndex n)

@[simp] theorem jacobiHankelFactorialCoeffLinearMap_apply {k : ℕ} (n : Fin k → ℕ)
    (p : MvPowerSeries (Fin k) ℝ) :
    jacobiHankelFactorialCoeffLinearMap n p = jacobiHankelFactorialCoeff n p := rfl

/-- Multiplying by the time variable lowers that exponent in factorial-normalized
coefficient extraction, with factor `n q`. This includes exponent zero. -/
theorem jacobiHankelFactorialCoeff_X_mul {k : ℕ} (n : Fin k → ℕ) (q : Fin k)
    (p : MvPowerSeries (Fin k) ℝ) :
    jacobiHankelFactorialCoeff n (X q * p) =
      (n q : ℝ) * jacobiHankelFactorialCoeff (Function.update n q (n q - 1)) p := by
  classical
  let m := Function.update n q (n q - 1)
  have hm : jacobiHankelMultiIndex n - Finsupp.single q 1 = jacobiHankelMultiIndex m := by
    ext i
    by_cases hi : q = i
    · subst i
      simp [m, Finsupp.tsub_apply]
    · simp [m, Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Ne.symm hi), Ne.symm hi]
  rw [jacobiHankelFactorialCoeff, X_def, coeff_monomial_mul]
  by_cases hq : n q = 0
  · have hle : ¬Finsupp.single q 1 ≤ jacobiHankelMultiIndex n := by
      simp [Finsupp.single_le_iff, hq]
    simp [hq, hle]
  · have hn : 1 ≤ n q := by omega
    have hle : Finsupp.single q 1 ≤ jacobiHankelMultiIndex n := by
      simpa only [Finsupp.single_le_iff, jacobiHankelMultiIndex_apply] using hn
    rw [ite_eq_left hle, one_mul, hm, jacobiHankelFactorialCoeff]
    have hF : (∏ i, ((n i).factorial : ℝ)) = (n q : ℝ) * ∏ i, ((m i).factorial : ℝ) := by
      rw [← Finset.mul_prod_erase _ (fun i => ((n i).factorial : ℝ)) (mem_univ q),
        ← Finset.mul_prod_erase _ (fun i => ((m i).factorial : ℝ)) (mem_univ q)]
      have hP : (∏ i ∈ univ.erase q, ((n i).factorial : ℝ)) =
          ∏ i ∈ univ.erase q, ((m i).factorial : ℝ) := by
        apply prod_congr rfl
        intro i hi
        simp [m, Function.update_of_ne (ne_of_mem_erase hi)]
      rw [hP]
      have he : n q = (n q - 1) + 1 := by omega
      have hh : (n q).factorial = n q * (n q - 1).factorial := by
        conv_lhs => rw [he]
        rw [Nat.factorial_succ, ← he]
      simp only [m, Function.update_self, hh, Nat.cast_mul, mul_assoc]
    rw [hF, mul_assoc]

@[simp] theorem jacobiHankelFactorialCoeff_C_mul {k : ℕ} (n : Fin k → ℕ) (c : ℝ)
    (p : MvPowerSeries (Fin k) ℝ) :
    jacobiHankelFactorialCoeff n (C c * p) = c * jacobiHankelFactorialCoeff n p := by
  rw [jacobiHankelFactorialCoeff, coeff_C_mul, jacobiHankelFactorialCoeff, mul_left_comm]

private theorem solve_first_order_coefficient_recurrence (t c : ℝ) (ht : t ≠ 0)
    (F G : ℕ → ℝ) (h : ∀ m, t * F m + c * (m : ℝ) * F (m-1) = G m) (m : ℕ) :
    F m = ∑ i ∈ range (m + 1), ((-c)^i * (m.descFactorial i : ℝ) / t^(i+1)) * G (m-i) := by
  have hs (j : ℕ) : F j = G j / t + ((-c) * (j : ℝ) / t) * F (j-1) := by
    field_simp
    linear_combination h j
  induction m with
  | zero =>
    have hzero : F 0 = G 0 / t := by simpa using hs 0
    simpa [Nat.descFactorial_zero, div_mul_eq_mul_div] using hzero
  | succ m ih =>
    rw [sum_range_succ', hs (m+1), Nat.add_sub_cancel, ih, mul_sum]
    simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · apply sum_congr rfl
      intro i _
      rw [Nat.succ_descFactorial_succ, Nat.succ_sub_succ]
      push_cast
      field_simp
      ring
    · ring

/-- Geometric inversion of a cleared linear time denominator, using the
factorial-normalized coefficients. If `c=2`, this is the multiplier in (66). -/
theorem jacobiHankelFactorialCoeff_linearDenominator {k : ℕ} (n : Fin k → ℕ) (q : Fin k)
    (t c : ℝ) (ht : t ≠ 0) (p s : MvPowerSeries (Fin k) ℝ)
    (h : (C t + C c * X q) * p = s) :
    jacobiHankelFactorialCoeff n p = ∑ i ∈ range (n q + 1),
      (((-c)^i * ((n q).descFactorial i : ℝ) / t^(i+1))) *
        jacobiHankelFactorialCoeff (Function.update n q (n q-i)) s := by
  classical
  let F (m : ℕ) := jacobiHankelFactorialCoeff (Function.update n q m) p
  let G (m : ℕ) := jacobiHankelFactorialCoeff (Function.update n q m) s
  have hrec (m : ℕ) : t * F m + c * (m : ℝ) * F (m-1) = G m := by
    have he := congrArg (jacobiHankelFactorialCoeffLinearMap (Function.update n q m)) h
    simp only [add_mul, map_add, jacobiHankelFactorialCoeffLinearMap_apply,
      mul_assoc, jacobiHankelFactorialCoeff_C_mul, jacobiHankelFactorialCoeff_X_mul,
      Function.update_self, Function.update_idem] at he
    simpa only [F, G, mul_assoc] using he
  have hc := solve_first_order_coefficient_recurrence t c ht F G hrec (n q)
  simpa only [F, G, Function.update_eq_self] using hc


end SymplecticOrthogonal
