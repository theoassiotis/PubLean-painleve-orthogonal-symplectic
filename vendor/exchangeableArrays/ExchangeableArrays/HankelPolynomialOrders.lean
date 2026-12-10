import ExchangeableArrays.HankelPolynomialDeterminant
import ExchangeableArrays.HankelPolynomialShifts

/-! The list of orders in the Hankel induction and the labeled copies in the
higher-time jet give the same polynomial. -/

open scoped BigOperators

noncomputable section
namespace ExchangeableArrays

/-- The product over orders listed with their multiplicities. -/
theorem partitionOrders_prod_list {l : ℕ} {M : Type*} [CommMonoid M]
    (n : Fin l → ℕ) (f : ℕ → M) :
    (((List.finRange l).flatMap fun j => List.replicate (n j) (Proposal.order j)).map f).prod =
      ∏ j, f (Proposal.order j) ^ n j := by
  rw [List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map,
    Fin.prod_univ_def]
  simp only [Function.comp_def, List.map_replicate, List.prod_replicate]

/-- The marked polynomial for the induction's order list agrees with the
product over higher-time differentiation labels. -/
theorem hankelMarkedPolynomial_partitionOrders_list {l : ℕ} (n : Fin l → ℕ) (N : ℕ) :
    hankelMarkedPolynomial N
      ((List.finRange l).flatMap fun j => List.replicate (n j) (Proposal.order j)) =
      ∏ r : HankelJetLabels n, normalizedMvPowerSum N (r.1.val + 2) := by
  rw [hankelMarkedPolynomial, partitionOrders_prod_list, Fintype.prod_sigma]
  simp [Proposal.order]

/-- The zero-time Vandermonde functional is a nonzero multiple of the
Cauchy normalizer. -/
theorem hankelPolynomialFunctional_vandermonde_sq_zero_ne_zero (N S : ℕ) (hN : 0 < N) :
    hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N+S-1) m 0)
      (hankelVandermonde N ^ 2) ≠ 0 := by
  have hS : -(1/2 : ℝ) < (S : ℂ).re := by
    rw [Complex.natCast_re]
    exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg S)
  have hZ := complexCauchyNormalizer_ne_zero N (S : ℂ) hS
  rw [complexCauchyNormalizer_eq_integerLaguerreHankel N S hN] at hZ
  rw [hankelPolynomialFunctional_vandermonde_sq]
  exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero N) (right_ne_zero_of_mul hZ)

end ExchangeableArrays
