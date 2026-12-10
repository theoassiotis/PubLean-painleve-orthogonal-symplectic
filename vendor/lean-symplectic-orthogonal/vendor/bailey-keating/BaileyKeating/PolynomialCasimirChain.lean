import BaileyKeating.DerivationPolynomialChain
import BaileyKeating.CasimirMixedTraceAction

/-! # Exact second-order chain rule for the actual symplectic polynomial Casimir -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

/-- An index for each of the real and imaginary projected ordered units. -/
def spIndexedPolynomialDerivation (N : ℕ) (c : Bool × SpIndex N × SpIndex N) :
    Derivation ℂ (MvPolynomial (SpIndex N × SpIndex N) ℂ)
      (MvPolynomial (SpIndex N × SpIndex N) ℂ) :=
  spPolynomialDerivation (if c.1 then
    spImagLieDirection (Matrix.single c.2.1 c.2.2 1) else
    spRealLieDirection (Matrix.single c.2.1 c.2.2 1))

theorem spPolynomialCasimir_eq_indexed {N : ℕ}
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spPolynomialCasimir p = (8 : ℂ)⁻¹ •
      ∑ c : Bool × SpIndex N × SpIndex N,
        spIndexedPolynomialDerivation N c (spIndexedPolynomialDerivation N c p) := by
  simp only [spIndexedPolynomialDerivation, Fintype.sum_prod_type, Fintype.sum_bool,
    Bool.false_eq_true, ite_false, ite_true, spPolynomialDerivation_apply,
    spPolynomialCasimir, Finset.sum_add_distrib]
  exact congrArg (fun z : MvPolynomial (SpIndex N × SpIndex N) ℂ => (8 : ℂ)⁻¹ • z)
    (add_comm _ _)

theorem spPolynomialGamma_eq_indexed {N : ℕ}
    (p q : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spPolynomialGamma p q = (8 : ℂ)⁻¹ •
      ∑ c : Bool × SpIndex N × SpIndex N,
        spIndexedPolynomialDerivation N c p * spIndexedPolynomialDerivation N c q := by
  simp only [spIndexedPolynomialDerivation, Fintype.sum_prod_type, Fintype.sum_bool,
    Bool.false_eq_true, ite_false, ite_true, spPolynomialDerivation_apply,
    spPolynomialGamma, Finset.sum_add_distrib]
  exact congrArg (fun z : MvPolynomial (SpIndex N × SpIndex N) ℂ => (8 : ℂ)⁻¹ • z)
    (add_comm _ _)

/-- This is an equality of coordinate polynomials, before any group evaluation. -/
theorem spPolynomialCasimir_aeval {N : ℕ} {ι : Type*} [Fintype ι]
    (v : ι → MvPolynomial (SpIndex N × SpIndex N) ℂ) (p : MvPolynomial ι ℂ) :
    spPolynomialCasimir (MvPolynomial.aeval v p) =
      (∑ i, spPolynomialCasimir (v i) * MvPolynomial.aeval v (MvPolynomial.pderiv i p)) +
      ∑ i, ∑ j, spPolynomialGamma (v i) (v j) *
        MvPolynomial.aeval v (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
  rw [spPolynomialCasimir_eq_indexed, sum_derivation_aeval_twice, smul_add]
  congr 1
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← smul_mul_assoc, ← spPolynomialCasimir_eq_indexed]
  · rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_mul_assoc, ← spPolynomialGamma_eq_indexed]

end BaileyKeating.Analytic
