module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Basic.Real.Basic
public import ExchangeableArrays.IntegerMoments

/-! The leading coefficient in the minor-moment argument of Section 3. -/

open MeasureTheory
open scoped BigOperators ENNReal Polynomial

public section

namespace SymplecticOrthogonal

/-- A polynomial of degree at most `Q` has its `Q`th unit forward difference
equal to `Q!` times its coefficient of degree `Q`. -/
theorem alternating_choose_eval_eq_factorial_mul_coeff {Q : ℕ} {P : ℝ[X]}
    (hP : P.natDegree ≤ Q) :
    (∑ j ∈ Finset.range (Q + 1), (-1 : ℝ) ^ (Q - j) *
      (Q.choose j : ℝ) * P.eval (j : ℝ)) = (Q.factorial : ℝ) * P.coeff Q := by
  rcases eq_or_lt_of_le hP with hdeg | hdeg
  · have h := congrFun P.fwdDiff_iter_degree_eq_factorial (0 : ℝ)
    rw [hdeg, fwdDiff_iter_eq_sum_shift] at h
    simpa [Polynomial.leadingCoeff, hdeg, zsmul_eq_mul, nsmul_eq_mul, mul_comm] using h
  · have h := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) (0 : ℝ)
    rw [fwdDiff_iter_eq_sum_shift] at h
    simpa [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zsmul_eq_mul, mul_comm] using h

/-- The exchangeable minor formula with the elementary statistics normalized by
`N^k`. The factorials from the imported normalization cancel the corresponding
factors in the forward difference. -/
theorem exchangeable_minor_moment_formula
    (μ : Measure ExchangeableArrays.InfiniteHermitian) [IsProbabilityMeasure μ]
    (hμ : ExchangeableArrays.IsPermutationInvariant μ) (l : ℕ) (d r : Fin l → ℕ)
    (hl : 0 < l) (hd : StrictAnti d) (hr : ∀ j, 0 < d j ∧ 0 < r j)
    (hLp : ∀ j, MemLp (fun H => (ExchangeableArrays.corner (d j) H).det.re)
      (∑ j, (r j : ℝ≥0∞)) μ) :
    let Q := ∑ j, r j * d j
    (∫ H, ∏ j, (ExchangeableArrays.symmetricLimit μ (d j) H / ((d j).factorial : ℝ)) ^ r j ∂μ) =
      (1 / (Q.factorial : ℝ)) *
        ∑ N ∈ Finset.range (Q + 1), (-1 : ℝ) ^ (N + Q) * (Q.choose N : ℝ) *
          (∫ H, ∏ j, ExchangeableArrays.elementaryOfCorner N (d j) H ^ r j ∂μ) := by
  intro Q
  have h := (ExchangeableArrays.proposition2_12 μ hμ l d r hl hd hr hLp).2.2
  simp only [div_pow, Finset.prod_div_distrib, integral_div, h]
  have hp : (∏ j, ((d j).factorial : ℝ) ^ r j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ =>
      pow_ne_zero _ (by exact_mod_cast (d j).factorial_ne_zero)
  field_simp
  ring

end SymplecticOrthogonal
