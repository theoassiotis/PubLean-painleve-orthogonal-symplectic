import BaileyKeating.OrthogonalExponential
import BaileyKeating.MatrixUnitContractions

/-! # The actual SO polynomial Casimir and its Haar mean

Ordered skew matrix units have coefficient `1/2`, since each unordered pair
occurs twice. The resulting sandwich contraction is `Aᵀ - tr(A) I` and the
square sum is `-(2N-1) I`. The operator acts on ordinary matrix-entry
polynomials and has zero integral against the actual probability SO Haar.
-/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset MeasureTheory

def soLieUnit (N : ℕ) (a b : SOIndex N) : SOMatrix N :=
  Matrix.single a b 1 - Matrix.single b a 1

def soComplexLieUnit (N : ℕ) (a b : SOIndex N) : SOComplexMatrix N :=
  Matrix.single a b 1 - Matrix.single b a 1

theorem soLieUnit_transpose (N : ℕ) (a b : SOIndex N) :
    (soLieUnit N a b).transpose = -soLieUnit N a b := by
  simp only [soLieUnit, Matrix.transpose_sub, Matrix.transpose_single]
  abel

theorem soLieUnit_map (N : ℕ) (a b : SOIndex N) :
    (soLieUnit N a b).map (algebraMap ℝ ℂ) = soComplexLieUnit N a b := by
  ext i j
  simp only [soLieUnit, soComplexLieUnit, Matrix.map_apply, Matrix.sub_apply, Matrix.single,
    of_apply, map_sub]
  split_ifs <;> norm_num

theorem soLieUnits_contraction (N : ℕ) (A : SOComplexMatrix N) :
    (2 : ℂ)⁻¹ • (∑ a, ∑ b, soComplexLieUnit N a b * A * soComplexLieUnit N a b) =
      A.transpose - A.trace • 1 := by
  simp only [soComplexLieUnit, Matrix.sub_mul, Matrix.mul_sub, Finset.sum_sub_distrib]
  rw [sum_matrix_unit_transpose, sum_matrix_unit_conjugate,
    sum_matrix_unit_conjugate_reverse, sum_matrix_unit_transpose_reverse]
  module

theorem soLieUnits_square_sum (N : ℕ) :
    (2 : ℂ)⁻¹ • (∑ a, ∑ b, (soComplexLieUnit N a b)^2) =
      -(((2*N : ℕ) : ℂ)-1) • (1 : SOComplexMatrix N) := by
  have h := soLieUnits_contraction N (1 : SOComplexMatrix N)
  simp only [mul_one, Matrix.transpose_one, Matrix.trace_one, card_soIndex] at h
  simpa only [pow_two, sub_smul, neg_smul, one_smul, neg_sub] using h

def soPolynomialHaarMean (N : ℕ) : MvPolynomial (SOIndex N × SOIndex N) ℂ →ₗ[ℂ] ℂ :=
  (soHaarIntegralCLM N).toLinearMap.comp (MvPolynomial.aeval (soCoordinate N)).toLinearMap

@[simp] theorem soPolynomialHaarMean_apply (N : ℕ)
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    soPolynomialHaarMean N p = ∫ g : SO N,
      MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2) p ∂soHaar N := by
  change (∫ g : SO N, soPolynomialFunction p g ∂soHaar N) = _
  simp only [soPolynomialFunction_apply]

theorem soPolynomialHaarMean_lieDerivative (N : ℕ) (a b : SOIndex N)
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    soPolynomialHaarMean N (soPolynomialLieDerivative (soComplexLieUnit N a b) p) = 0 := by
  rw [soPolynomialHaarMean_apply, ← soLieUnit_map]
  exact integral_soPolynomialLieDerivative_eq_zero_of_skew _ (soLieUnit_transpose N a b) p

def soPolynomialCasimir {N : ℕ} (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    MvPolynomial (SOIndex N × SOIndex N) ℂ :=
  (2 : ℂ)⁻¹ • ∑ a, ∑ b,
    soPolynomialLieDerivative (soComplexLieUnit N a b)
      (soPolynomialLieDerivative (soComplexLieUnit N a b) p)

theorem soPolynomialHaarMean_casimir {N : ℕ}
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    soPolynomialHaarMean N (soPolynomialCasimir p) = 0 := by
  simp only [soPolynomialCasimir, map_smul, map_sum, soPolynomialHaarMean_lieDerivative,
    Finset.sum_const_zero, smul_zero]

theorem integral_soPolynomialCasimir_eq_zero {N : ℕ}
    (p : MvPolynomial (SOIndex N × SOIndex N) ℂ) :
    (∫ g : SO N, MvPolynomial.aeval
      (fun ij : SOIndex N × SOIndex N => soComplexMatrix g ij.1 ij.2)
      (soPolynomialCasimir p) ∂soHaar N) = 0 := by
  rw [← soPolynomialHaarMean_apply]
  exact soPolynomialHaarMean_casimir p

end BaileyKeating.Analytic
