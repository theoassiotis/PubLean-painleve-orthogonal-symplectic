import BaileyKeating.OrthogonalPolynomialHaarDerivative

/-! # The actual SO polynomial left derivative as a bundled derivation -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

theorem soDerivation_sum_apply {N : ℕ} {κ : Type*} [Fintype κ]
    (D : κ → Derivation ℂ (MvPolynomial (SOIndex N × SOIndex N) ℂ)
      (MvPolynomial (SOIndex N × SOIndex N) ℂ))
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    (∑ i, D i) p = ∑ i, D i p := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom
    (R := ℂ) (A := MvPolynomial (SOIndex N × SOIndex N) ℂ)
    (M := MvPolynomial (SOIndex N × SOIndex N) ℂ)) D Finset.univ) p
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using h

def soPolynomialDerivation {N : ℕ} (X : SOComplexMatrix N) :
    Derivation ℂ (MvPolynomial (SOIndex N × SOIndex N) ℂ)
      (MvPolynomial (SOIndex N × SOIndex N) ℂ) :=
  ∑ ij : SOIndex N × SOIndex N,
    (∑ k, MvPolynomial.C (X ij.1 k) * MvPolynomial.X (k, ij.2)) • MvPolynomial.pderiv ij

@[simp] theorem soPolynomialDerivation_apply {N : ℕ} (X : SOComplexMatrix N)
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    soPolynomialDerivation X p = soPolynomialLieDerivative X p := by
  simp only [soPolynomialDerivation, soDerivation_sum_apply, Derivation.smul_apply, smul_eq_mul]
  rfl

@[simp] theorem soPolynomialDerivation_X {N : ℕ} (X : SOComplexMatrix N)
    (ij : SOIndex N × SOIndex N) :
    soPolynomialDerivation X (MvPolynomial.X ij) =
      ∑ k, MvPolynomial.C (X ij.1 k) * MvPolynomial.X (k, ij.2) := by
  classical
  simp [soPolynomialDerivation_apply, soPolynomialLieDerivative, MvPolynomial.pderiv_X, Pi.single_apply]

end BaileyKeating.Analytic
