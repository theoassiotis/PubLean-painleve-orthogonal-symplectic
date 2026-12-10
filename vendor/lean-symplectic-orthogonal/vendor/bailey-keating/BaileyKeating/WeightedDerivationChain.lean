import BaileyKeating.DerivationPolynomialChain

/-! # Chain rule for finite weighted second-order derivation operators -/

noncomputable section
namespace BaileyKeating
open Finset MvPolynomial

variable {κ ι A : Type*} [Fintype κ] [Fintype ι] [CommRing A] [Algebra ℂ A]

theorem weighted_derivation_aeval_twice (D : κ → Derivation ℂ A A) (a b : κ → A)
    (v : ι → A) (p : MvPolynomial ι ℂ) :
    (∑ c, (a c * D c (D c (MvPolynomial.aeval v p)) + b c * D c (MvPolynomial.aeval v p))) =
      (∑ i, (∑ c, (a c * D c (D c (v i)) + b c * D c (v i))) *
        MvPolynomial.aeval v (MvPolynomial.pderiv i p)) +
      ∑ i, ∑ j, (∑ c, a c * D c (v i) * D c (v j)) *
        MvPolynomial.aeval v (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
  have ht (c : κ) :
      a c * D c (D c (MvPolynomial.aeval v p)) + b c * D c (MvPolynomial.aeval v p) =
      (∑ i, (a c * D c (D c (v i)) + b c * D c (v i)) *
        MvPolynomial.aeval v (MvPolynomial.pderiv i p)) +
      ∑ i, ∑ j, (a c * D c (v i) * D c (v j)) *
        MvPolynomial.aeval v (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
    rw [derivation_aeval_twice, derivation_aeval, polynomialDirectionalEval]
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc]
    ring
  simp only [ht, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.sum_mul, add_mul, Finset.sum_add_distrib]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]

end BaileyKeating
