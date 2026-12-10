import BaileyKeating.SymplecticLieContractions
import BaileyKeating.GTHaarExpansion

/-! # The actual compact symplectic polynomial Casimir and its zero Haar average -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory

/-- Actual Haar integration restricted to matrix-entry polynomials. -/
def spPolynomialHaarMean (N : ℕ) : MvPolynomial (SpIndex N × SpIndex N) ℂ →ₗ[ℂ] ℂ :=
  (spHaarIntegralCLM N).toLinearMap.comp (MvPolynomial.aeval (spCoordinate N)).toLinearMap

@[simp] theorem spPolynomialHaarMean_apply (N : ℕ)
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spPolynomialHaarMean N p = ∫ g : Sp N,
      MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2) p ∂spHaar N := by
  change (∫ g : Sp N, spPolynomialFunction p g ∂spHaar N) = _
  simp only [spPolynomialFunction_apply]

theorem spLieDirections_square_sum (N : ℕ) :
    (8 : ℂ)⁻¹ • (∑ a : SpIndex N, ∑ b : SpIndex N,
      ((spRealLieDirection (Matrix.single a b 1)) ^ 2 +
       (spImagLieDirection (Matrix.single a b 1)) ^ 2)) =
      -((2 * N + 1 : ℕ) : ℂ) • (1 : SpMatrix N) := by
  have h := spLieDirections_contraction N (1 : SpMatrix N)
  simp only [mul_one, Matrix.transpose_one, Matrix.J_squared, Matrix.trace_one,
    card_spIndex] at h
  rw [show -((2 * N + 1 : ℕ) : ℂ) • (1 : SpMatrix N) =
      -((2 * N : ℕ) : ℂ) • (1 : SpMatrix N) + -(1 : SpMatrix N) by
    simp only [Nat.cast_add, Nat.cast_one, neg_smul, add_smul, one_smul, neg_add]]
  simpa only [pow_two] using h

/-- Uniform projected ordered matrix units fix the normalization without square roots. -/
def spPolynomialCasimir {N : ℕ} (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    MvPolynomial (SpIndex N × SpIndex N) ℂ :=
  (8 : ℂ)⁻¹ • ∑ a : SpIndex N, ∑ b : SpIndex N,
    (spPolynomialLieDerivative (spRealLieDirection (Matrix.single a b 1))
      (spPolynomialLieDerivative (spRealLieDirection (Matrix.single a b 1)) p) +
     spPolynomialLieDerivative (spImagLieDirection (Matrix.single a b 1))
      (spPolynomialLieDerivative (spImagLieDirection (Matrix.single a b 1)) p))

theorem spPolynomialHaarMean_casimir {N : ℕ}
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    spPolynomialHaarMean N (spPolynomialCasimir p) = 0 := by
  have hR (a b : SpIndex N) : spPolynomialHaarMean N
      (spPolynomialLieDerivative (spRealLieDirection (Matrix.single a b 1))
        (spPolynomialLieDerivative (spRealLieDirection (Matrix.single a b 1)) p)) = 0 := by
    rw [spPolynomialHaarMean_apply]
    exact integral_spPolynomialLieDerivative_eq_zero_of_lie _
      (spRealLieDirection_star _) (spRealLieDirection_symplectic _) _
  have hI (a b : SpIndex N) : spPolynomialHaarMean N
      (spPolynomialLieDerivative (spImagLieDirection (Matrix.single a b 1))
        (spPolynomialLieDerivative (spImagLieDirection (Matrix.single a b 1)) p)) = 0 := by
    rw [spPolynomialHaarMean_apply]
    exact integral_spPolynomialLieDerivative_eq_zero_of_lie _
      (spImagLieDirection_star _) (spImagLieDirection_symplectic _) _
  simp only [spPolynomialCasimir, map_smul, map_sum, map_add, hR, hI, add_zero,
    Finset.sum_const_zero, smul_zero]

/-- The actual probability Haar integral of the polynomial Casimir is zero. -/
theorem integral_spPolynomialCasimir_eq_zero {N : ℕ}
    (p : MvPolynomial (SpIndex N × SpIndex N) ℂ) :
    (∫ g : Sp N, MvPolynomial.aeval
      (fun ij : SpIndex N × SpIndex N => spMatrix g ij.1 ij.2)
      (spPolynomialCasimir p) ∂spHaar N) = 0 := by
  rw [← spPolynomialHaarMean_apply]
  exact spPolynomialHaarMean_casimir p


/-- The source GT Haar coefficient is the actual polynomial Haar mean. -/
theorem spGTHaarAverage_eq_polynomialHaarMean {m N : ℕ}
    (lam : BaileyKeating.TypeC.RectanglePartition m N) :
    spGTHaarAverage lam = spPolynomialHaarMean m (spGTMatrixPolynomial lam) := by
  rw [spPolynomialHaarMean_apply]
  unfold spGTHaarAverage
  exact integral_congr_ae (Filter.Eventually.of_forall (spGTClassFunction_eq_matrixPolynomial lam))

end BaileyKeating.Analytic
