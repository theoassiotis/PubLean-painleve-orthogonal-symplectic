import BaileyKeating.CasimirTraceAction

/-! # The second-order product rule of the actual polynomial Casimir -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

/-- The mixed term uses the same normalized compact Lie directions as the Casimir. -/
def spPolynomialGamma {N : ℕ} (p q : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    MvPolynomial (SpIndex N × SpIndex N) ℂ :=
  (8 : ℂ)⁻¹ • ∑ a : SpIndex N, ∑ b : SpIndex N,
    (spPolynomialLieDerivative (spRealLieDirection (Matrix.single a b 1)) p *
       spPolynomialLieDerivative (spRealLieDirection (Matrix.single a b 1)) q +
     spPolynomialLieDerivative (spImagLieDirection (Matrix.single a b 1)) p *
       spPolynomialLieDerivative (spImagLieDirection (Matrix.single a b 1)) q)

theorem spPolynomialLieDerivative_mul {N : ℕ} (X : SpMatrix N)
    (p q : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spPolynomialLieDerivative X (p*q) =
      spPolynomialLieDerivative X p * q + p * spPolynomialLieDerivative X q := by
  simp only [← spPolynomialDerivation_apply, Derivation.leibniz, smul_eq_mul]
  ring

theorem spPolynomialLieDerivative_twice_mul {N : ℕ} (X : SpMatrix N)
    (p q : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spPolynomialLieDerivative X (spPolynomialLieDerivative X (p*q)) =
      spPolynomialLieDerivative X (spPolynomialLieDerivative X p) * q +
      2 * (spPolynomialLieDerivative X p * spPolynomialLieDerivative X q) +
      p * spPolynomialLieDerivative X (spPolynomialLieDerivative X q) := by
  simp only [← spPolynomialDerivation_apply, Derivation.leibniz, smul_eq_mul,
    map_add]
  ring

theorem spPolynomialCasimir_mul {N : ℕ}
    (p q : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spPolynomialCasimir (p*q) = spPolynomialCasimir p * q +
      2 * spPolynomialGamma p q + p * spPolynomialCasimir q := by
  have ht (X Y : SpMatrix N) :
      spPolynomialLieDerivative X (spPolynomialLieDerivative X (p*q)) +
        spPolynomialLieDerivative Y (spPolynomialLieDerivative Y (p*q)) =
      (spPolynomialLieDerivative X (spPolynomialLieDerivative X p) +
        spPolynomialLieDerivative Y (spPolynomialLieDerivative Y p)) * q +
      2 * (spPolynomialLieDerivative X p * spPolynomialLieDerivative X q +
        spPolynomialLieDerivative Y p * spPolynomialLieDerivative Y q) +
      p * (spPolynomialLieDerivative X (spPolynomialLieDerivative X q) +
        spPolynomialLieDerivative Y (spPolynomialLieDerivative Y q)) := by
    rw [spPolynomialLieDerivative_twice_mul, spPolynomialLieDerivative_twice_mul]
    ring
  simp only [spPolynomialCasimir, ht, spPolynomialGamma, Algebra.smul_def,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

end BaileyKeating.Analytic
