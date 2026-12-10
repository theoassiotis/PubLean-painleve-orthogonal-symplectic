module

public import SymplecticOrthogonal.JacobiProjectionLaw
import Mathlib.Data.Nat.Factorial.BigOperators

/-! Gamma evaluations of the monic squared norms in the ordered Jacobi normalizer. -/

open Finset

public noncomputable section

namespace SymplecticOrthogonal

-- The same one-variable Gamma recurrence is used in the pinned
-- inverse-Wishart `GammaRatios` module.
private theorem gamma_add_nat_eq_prod (u : ℝ) (hu : 0 < u) (n : ℕ) :
    Real.Gamma (u + (n : ℝ)) = Real.Gamma u * ∏ j ∈ range n, (u + (j : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : u + (n : ℝ) ≠ 0),
      ih, Finset.prod_range_succ]
    ring

private theorem jacobiEndpointLeadingCoeff_eq_gamma {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {n : ℕ} (hn : 0 < n) :
    (jacobiEndpointPolynomial a b n).leadingCoeff =
      (-1 : ℝ) ^ n * (Real.Gamma (2 * (n : ℝ) + a + b + 1) /
        (Real.Gamma (n + a + b + 1) * Real.Gamma (n + a + 1))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv : 0 < (n : ℝ) + a + b + 1 := by linarith
  have hs : 0 < (n : ℝ) + a + 1 := by linarith
  have hfall : (∏ j ∈ range n, ((n : ℝ) - j)) = (n.factorial : ℝ) := by
    rw [← Nat.descFactorial_self n, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun j hj => (Nat.cast_sub (mem_range.mp hj).le).symm
  have hgam := gamma_add_nat_eq_prod _ hv n
  have hg : (∏ j ∈ range n, ((n : ℝ) + a + b + 1 + j)) =
      Real.Gamma (2 * (n : ℝ) + a + b + 1) / Real.Gamma (n + a + b + 1) := by
    rw [show 2 * (n : ℝ) + a + b + 1 = ((n : ℝ) + a + b + 1) + n by ring, hgam]
    field_simp [(Real.Gamma_pos_of_pos hv).ne']
  rw [Polynomial.leadingCoeff, natDegree_jacobiEndpointPolynomial a b ha hb,
    coeff_jacobiEndpointPolynomial, jacobiEndpointCoefficient, Finset.prod_mul_distrib, hfall, hg]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp [(Real.Gamma_pos_of_pos hv).ne', (Real.Gamma_pos_of_pos hs).ne', hfac]

/-- The monic squared norm in degree zero, valid also at the orthogonal baseline. -/
theorem jacobiMonicSqNorm_zero {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    jacobiEndpointSqNorm a b 0 / (jacobiEndpointPolynomial a b 0).leadingCoeff ^ 2 =
      Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2) := by
  rw [jacobiEndpointSqNorm_zero ha hb, Polynomial.leadingCoeff,
    natDegree_jacobiEndpointPolynomial a b ha hb, coeff_jacobiEndpointPolynomial,
    jacobiEndpointCoefficient]
  simp only [pow_zero, one_mul, range_zero, prod_empty, Nat.cast_zero, zero_add,
    Nat.factorial_zero, Nat.cast_one]
  have hA := (Real.Gamma_pos_of_pos (by linarith : 0 < a + 1)).ne'
  have hB := (Real.Gamma_pos_of_pos (by linarith : 0 < a + b + 2)).ne'
  field_simp [hA, hB]

/-- The monic squared norm in positive degree as a product of Gamma factors. -/
theorem jacobiMonicSqNorm_eq_gamma {a b : ℝ} (ha : -1 < a) (hb : -1 < b) {n : ℕ} (hn : 0 < n) :
    jacobiEndpointSqNorm a b n / (jacobiEndpointPolynomial a b n).leadingCoeff ^ 2 =
      Real.Gamma (n + 1) * Real.Gamma (n + a + 1) * Real.Gamma (n + b + 1) *
          Real.Gamma (n + a + b + 1) /
        (Real.Gamma (2 * (n : ℝ) + a + b + 1) * Real.Gamma (2 * (n : ℝ) + a + b + 2)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU : 0 < 2 * (n : ℝ) + a + b + 1 := by linarith
  have hA : 0 < (n : ℝ) + a + 1 := by linarith
  have hV : 0 < (n : ℝ) + a + b + 1 := by linarith
  rw [jacobiEndpointSqNorm_eq_gamma n ha hb hn, jacobiEndpointLeadingCoeff_eq_gamma ha hb hn,
    Real.Gamma_nat_eq_factorial,
    show 2 * (n : ℝ) + a + b + 2 = (2 * (n : ℝ) + a + b + 1) + 1 by ring,
    Real.Gamma_add_one hU.ne', mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
  norm_num
  field_simp [hU.ne', (Real.Gamma_pos_of_pos hU).ne',
    (Real.Gamma_pos_of_pos hA).ne', (Real.Gamma_pos_of_pos hV).ne']

/-- The exact Gamma factor for each degree of the ordered Jacobi normalization. -/
@[expose] def jacobiMonicGammaNorm (a b : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then Real.Gamma (a + 1) * Real.Gamma (b + 1) / Real.Gamma (a + b + 2)
  else
    Real.Gamma (n + 1) * Real.Gamma (n + a + 1) * Real.Gamma (n + b + 1) *
        Real.Gamma (n + a + b + 1) /
      (Real.Gamma (2 * (n : ℝ) + a + b + 1) * Real.Gamma (2 * (n : ℝ) + a + b + 2))

theorem jacobiNormalization_eq_gammaProduct (N : ℕ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b) :
    jacobiNormalization N a b = ∏ i : Fin N, jacobiMonicGammaNorm a b i.val := by
  unfold jacobiNormalization
  apply Finset.prod_congr rfl
  intro i _
  cases h : i.val with
  | zero => simpa only [h, jacobiMonicGammaNorm, ite_true] using jacobiMonicSqNorm_zero ha hb
  | succ n =>
    simpa only [h, jacobiMonicGammaNorm, ite_eq_right (Nat.succ_ne_zero n)] using
      jacobiMonicSqNorm_eq_gamma ha hb (Nat.succ_pos n)

end SymplecticOrthogonal
