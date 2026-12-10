import BaileyKeating.GTOrdinaryTracePolynomial

/-! # The actual polynomial left derivative as a bundled derivation -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

theorem spDerivation_sum_apply {N : ℕ} {κ : Type*} [Fintype κ]
    (D : κ → Derivation ℂ (MvPolynomial (SpIndex N × SpIndex N) ℂ)
      (MvPolynomial (SpIndex N × SpIndex N) ℂ))
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    (∑ i, D i) p = ∑ i, D i p := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom
    (R := ℂ) (A := MvPolynomial (SpIndex N × SpIndex N) ℂ)
    (M := MvPolynomial (SpIndex N × SpIndex N) ℂ)) D Finset.univ) p
  simpa only [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using h

def spPolynomialDerivation {N : ℕ} (X : SpMatrix N) :
    Derivation ℂ (MvPolynomial (SpIndex N × SpIndex N) ℂ)
      (MvPolynomial (SpIndex N × SpIndex N) ℂ) :=
  ∑ ij : SpIndex N × SpIndex N,
    (∑ k, MvPolynomial.C (X ij.1 k) * MvPolynomial.X (k, ij.2)) • MvPolynomial.pderiv ij

@[simp] theorem spPolynomialDerivation_apply {N : ℕ} (X : SpMatrix N)
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spPolynomialDerivation X p = spPolynomialLieDerivative X p := by
  simp only [spPolynomialDerivation, spDerivation_sum_apply, Derivation.smul_apply, smul_eq_mul]
  rfl

@[simp] theorem spPolynomialDerivation_X {N : ℕ} (X : SpMatrix N)
    (ij : SpIndex N × SpIndex N) :
    spPolynomialDerivation X (MvPolynomial.X ij) =
      ∑ k, MvPolynomial.C (X ij.1 k) * MvPolynomial.X (k, ij.2) := by
  classical
  simp [spPolynomialDerivation_apply, spPolynomialLieDerivative, MvPolynomial.pderiv_X, Pi.single_apply]

end BaileyKeating.Analytic
