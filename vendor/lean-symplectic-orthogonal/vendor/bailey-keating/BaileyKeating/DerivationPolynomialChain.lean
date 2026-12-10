import BaileyKeating.PolynomialCurveDerivative
import Mathlib.Algebra.MvPolynomial.Derivation

/-! # Algebraic first and second chain rules for finite polynomial substitutions -/

noncomputable section
namespace BaileyKeating
open Matrix Finset MvPolynomial

variable {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]

theorem derivation_aeval (D : Derivation ℂ A A) (v : ι → A) (p : MvPolynomial ι ℂ) :
    D (MvPolynomial.aeval v p) = polynomialDirectionalEval v (fun i => D (v i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C, D.map_algebraMap, polynomialDirectionalEval_C]
  | add p q hp hq => simp only [map_add, polynomialDirectionalEval_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul,
      polynomialDirectionalEval_mul, polynomialDirectionalEval_X, hp]
    ring

theorem derivation_aeval_twice (D : Derivation ℂ A A) (v : ι → A) (p : MvPolynomial ι ℂ) :
    D (D (MvPolynomial.aeval v p)) =
      (∑ i, D (D (v i)) * MvPolynomial.aeval v (MvPolynomial.pderiv i p)) +
      ∑ i, ∑ j, (D (v i) * D (v j)) *
        MvPolynomial.aeval v (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
  rw [derivation_aeval, polynomialDirectionalEval, map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, derivation_aeval, polynomialDirectionalEval,
    Finset.mul_sum, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem sum_derivation_aeval_twice {κ : Type*} [Fintype κ]
    (D : κ → Derivation ℂ A A) (v : ι → A) (p : MvPolynomial ι ℂ) :
    (∑ c, D c (D c (MvPolynomial.aeval v p))) =
      (∑ i, (∑ c, D c (D c (v i))) * MvPolynomial.aeval v (MvPolynomial.pderiv i p)) +
      ∑ i, ∑ j, (∑ c, D c (v i) * D c (v j)) *
        MvPolynomial.aeval v (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
  simp only [derivation_aeval_twice, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]

end BaileyKeating
