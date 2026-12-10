import InverseWishart.LaguerreMehlerHeine
import Mathlib.Algebra.Polynomial.Taylor

/-! Classical integer-parameter Laguerre polynomials in the normalization
used in (61). The Pascal identity implements the determinant differences.
The Taylor coefficient is the derivative divided by its factorial. -/

open Finset Polynomial
open scoped BigOperators

namespace DistinguishedPainleve

noncomputable section

private def classicalLaguerreCoeff (m n k : ℕ) : ℝ :=
  if k ≤ n then (-1 : ℝ) ^ k / (k.factorial : ℝ) * ((n + m).choose (n - k) : ℝ) else 0

/-- The classical Laguerre polynomial of degree `n` and integer parameter `m`. -/
def classicalLaguerre (m n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k (classicalLaguerreCoeff m n k)

private theorem coeff_classicalLaguerre (m n k : ℕ) :
    (classicalLaguerre m n).coeff k = classicalLaguerreCoeff m n k := by
  rw [classicalLaguerre, Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      exact Polynomial.coeff_monomial_of_ne _ hj.symm
    · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [classicalLaguerreCoeff, ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj
    exact Polynomial.coeff_monomial_of_ne _ (by
      have := Finset.mem_range.mp hj
      omega)

private theorem cast_factorial_ne (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by positivity

private theorem classicalLaguerreCoeff_factorial {m n k : ℕ} (hk : k ≤ n) :
    classicalLaguerreCoeff m n k =
      (-1 : ℝ) ^ k * ((n + m).factorial : ℝ) /
        ((k.factorial : ℝ) * ((n - k).factorial : ℝ) * ((m + k).factorial : ℝ)) := by
  have hkey : ((n + m).choose (n - k) : ℝ) * ((n - k).factorial : ℝ) *
        ((m + k).factorial : ℝ) = ((n + m).factorial : ℝ) := by
    have he : n + m - (n - k) = m + k := by omega
    exact_mod_cast (show (n + m).choose (n - k) * (n - k).factorial * (m + k).factorial =
      (n + m).factorial by
      rw [← he, Nat.choose_mul_factorial_mul_factorial (by omega)])
  rw [classicalLaguerreCoeff, ite_eq_left hk, ← hkey]
  field_simp [cast_factorial_ne]

private theorem gamma_nat_add (m n : ℕ) :
    Real.Gamma ((m : ℝ) + (n : ℝ) + 1) = ((m + n).factorial : ℝ) := by
  simpa only [Nat.cast_add] using Real.Gamma_nat_eq_factorial (m + n)

/-- The matching of the classical polynomial with the pinned monic Laguerre polynomial. -/
theorem eval_monicLaguerrePolynomial_eq_classical (m n : ℕ) (x : ℝ) :
    (InverseWishart.monicLaguerrePolynomial m n).eval x =
      ((-1 : ℝ) ^ n * (n.factorial : ℝ)) * (classicalLaguerre m n).eval x := by
  have hm : -(1 : ℝ) < (m : ℝ) := (by norm_num : -(1 : ℝ) < 0).trans_le (Nat.cast_nonneg m)
  rw [InverseWishart.eval_monicLaguerrePolynomial _ hm, InverseWishart.monicLaguerre_eq_choose_sum _ hm,
    classicalLaguerre, Polynomial.eval_finsetSum, mul_sum, mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hkey : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  rw [Polynomial.eval_monomial, classicalLaguerreCoeff_factorial hk', gamma_nat_add, gamma_nat_add,
    add_comm k m, ← hkey]
  field_simp [cast_factorial_ne]

/-- Lowering the parameter by one is a backward difference in degree. -/
theorem classicalLaguerre_succ (m n : ℕ) :
    classicalLaguerre (m + 1) (n + 1) =
      classicalLaguerre m (n + 1) + classicalLaguerre (m + 1) n := by
  ext k
  simp only [Polynomial.coeff_add, coeff_classicalLaguerre, classicalLaguerreCoeff]
  obtain hk | hk | hk := lt_trichotomy k (n + 1)
  · have hN : k ≤ n := by omega
    have hleft : n + 1 + (m + 1) = n + 1 + m + 1 := by omega
    have hright : n + (m + 1) = n + 1 + m := by omega
    have hd : n + 1 - k = (n - k) + 1 := by omega
    rw [ite_eq_left hk.le, ite_eq_left hN, hleft, hd, Nat.choose_succ_succ', hright,
      Nat.cast_add, mul_add, add_comm]
    rw [ite_eq_left hk.le]
  · subst k
    simp
  · simp [Nat.not_le_of_lt hk, show ¬ k ≤ n by omega]

/-- Taylor coefficients of a classical Laguerre polynomial. -/
theorem taylor_classicalLaguerre {m n i : ℕ} (hi : i ≤ n) (x : ℝ) :
    (Polynomial.taylor x (classicalLaguerre m n)).coeff i =
      ((-1 : ℝ) ^ i / (i.factorial : ℝ)) * (classicalLaguerre (m + i) (n - i)).eval x := by
  rw [Polynomial.taylor_coeff]
  suffices he : Polynomial.hasseDeriv i (classicalLaguerre m n) =
      (((-1 : ℝ) ^ i / (i.factorial : ℝ)) • classicalLaguerre (m + i) (n - i)) by
    rw [he, Polynomial.eval_smul, smul_eq_mul]
  ext k
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.coeff_smul, smul_eq_mul, coeff_classicalLaguerre]
  by_cases hk : k + i ≤ n
  · have hk' : k ≤ n - i := by omega
    have he₁ : n - i + (m + i) = n + m := by omega
    have he₂ : n - i - k = n - (k + i) := by omega
    have he₃ : m + i + k = m + (k + i) := by omega
    have hkey : ((k + i).choose i : ℝ) * (i.factorial : ℝ) * (k.factorial : ℝ) =
        ((k + i).factorial : ℝ) := by
      exact_mod_cast (show (k + i).choose i * i.factorial * k.factorial = (k + i).factorial by
        simpa only [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left i k))
    rw [classicalLaguerreCoeff_factorial hk, classicalLaguerreCoeff_factorial hk', he₁, he₂, he₃,
      pow_add, ← hkey]
    field_simp [cast_factorial_ne, show ((k + i).choose i : ℝ) ≠ 0 by
      exact_mod_cast (Nat.choose_pos (Nat.le_add_left i k)).ne']
  · simp [classicalLaguerreCoeff, hk, show ¬ k ≤ n - i by omega]

end

end DistinguishedPainleve
