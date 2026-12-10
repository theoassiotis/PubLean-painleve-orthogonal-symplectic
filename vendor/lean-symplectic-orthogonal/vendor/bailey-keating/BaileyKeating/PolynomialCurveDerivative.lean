import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Differentiating a finite multivariate polynomial along a Banach-algebra curve -/

noncomputable section
namespace BaileyKeating
open Finset MvPolynomial

section Algebraic
variable {ι A : Type*} [Fintype ι] [CommRing A] [Algebra ℂ A]

def polynomialDirectionalEval (v d : ι → A) (p : MvPolynomial ι ℂ) : A :=
  ∑ i, d i * MvPolynomial.aeval v (MvPolynomial.pderiv i p)

@[simp] theorem polynomialDirectionalEval_C (v d : ι → A) (c : ℂ) :
    polynomialDirectionalEval v d (MvPolynomial.C c) = 0 := by
  simp [polynomialDirectionalEval]

@[simp] theorem polynomialDirectionalEval_X (v d : ι → A) (i : ι) :
    polynomialDirectionalEval v d (MvPolynomial.X i) = d i := by
  classical
  simp [polynomialDirectionalEval, MvPolynomial.pderiv_X, Pi.single_apply]

theorem polynomialDirectionalEval_add (v d : ι → A) (p q : MvPolynomial ι ℂ) :
    polynomialDirectionalEval v d (p + q) =
      polynomialDirectionalEval v d p + polynomialDirectionalEval v d q := by
  simp only [polynomialDirectionalEval, map_add, mul_add, Finset.sum_add_distrib]

theorem polynomialDirectionalEval_mul (v d : ι → A) (p q : MvPolynomial ι ℂ) :
    polynomialDirectionalEval v d (p * q) =
      polynomialDirectionalEval v d p * MvPolynomial.aeval v q +
        MvPolynomial.aeval v p * polynomialDirectionalEval v d q := by
  simp only [polynomialDirectionalEval, MvPolynomial.pderiv_mul, map_add, map_mul, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

end Algebraic

section Analytic
variable {ι A : Type*} [Fintype ι]
  [NormedCommRing A] [NormedAlgebra ℝ A] [Algebra ℂ A]

/-- The usual polynomial chain rule, in the norm of the ambient Banach algebra. -/
theorem hasDerivAt_mvPolynomial_aeval (p : MvPolynomial ι ℂ)
    (f : ℝ → ι → A) (d : ι → A) (t : ℝ)
    (hf : ∀ i, HasDerivAt (fun s => f s i) (d i) t) :
    HasDerivAt (fun s => MvPolynomial.aeval (f s) p)
      (polynomialDirectionalEval (f t) d p) t := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C, polynomialDirectionalEval_C]
      using hasDerivAt_const t (algebraMap ℂ A c)
  | add p q hp hq =>
    simpa only [map_add, polynomialDirectionalEval_add] using HasDerivAt.fun_add hp hq
  | mul_X p i hp =>
    simpa only [map_mul, MvPolynomial.aeval_X, polynomialDirectionalEval_mul,
      polynomialDirectionalEval_X] using hp.fun_mul (hf i)

end Analytic
end BaileyKeating
