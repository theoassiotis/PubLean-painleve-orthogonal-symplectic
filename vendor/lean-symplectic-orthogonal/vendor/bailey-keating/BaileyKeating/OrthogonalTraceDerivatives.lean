import BaileyKeating.TraceDerivation
import BaileyKeating.OrthogonalPolynomialDerivation

/-! # Actual SO polynomial first and second derivatives of every ordinary power trace -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

def soConstantPolynomialMatrix {N : ℕ} (X : SOComplexMatrix N) :
    Matrix (SOIndex N) (SOIndex N) (MvPolynomial (SOIndex N × SOIndex N) ℂ) :=
  X.map MvPolynomial.C

theorem soPolynomialDerivation_matrixVariable {N : ℕ} (X : SOComplexMatrix N) :
    (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ).map (soPolynomialDerivation X) =
      soConstantPolynomialMatrix X * Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mvPolynomialX_apply, soPolynomialDerivation_X,
    soConstantPolynomialMatrix, Matrix.mul_apply]

theorem soPolynomialDerivation_constantMatrix {N : ℕ} (X : SOComplexMatrix N) :
    (soConstantPolynomialMatrix X).map (soPolynomialDerivation X) = 0 := by
  ext i j
  simp only [soConstantPolynomialMatrix, Matrix.map_apply, MvPolynomial.derivation_C, Matrix.zero_apply]

def soMatrixTracePolynomial (N k : ℕ) : MvPolynomial (SOIndex N × SOIndex N) ℂ :=
  ((Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) ^ k).trace

theorem soPolynomialLieDerivative_tracePower {N : ℕ} (X : SOComplexMatrix N) (k : ℕ) :
    soPolynomialLieDerivative X (soMatrixTracePolynomial N k) =
      k • (soConstantPolynomialMatrix X *
        (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) ^ k).trace := by
  simpa only [soPolynomialDerivation_apply, soMatrixTracePolynomial] using derivation_trace_pow (soPolynomialDerivation X) _ _
    (soPolynomialDerivation_matrixVariable X) k

theorem soPolynomialLieDerivative_tracePower_twice {N : ℕ} (X : SOComplexMatrix N) (k : ℕ) :
    soPolynomialLieDerivative X (soPolynomialLieDerivative X (soMatrixTracePolynomial N k)) =
      k • ∑ r ∈ Finset.range k,
        (soConstantPolynomialMatrix X * (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) ^ r *
          soConstantPolynomialMatrix X * (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) ^ (k-r)).trace := by
  simpa only [soPolynomialDerivation_apply, soMatrixTracePolynomial] using derivation_trace_pow_twice (soPolynomialDerivation X) _ _
    (soPolynomialDerivation_matrixVariable X) (soPolynomialDerivation_constantMatrix X) k

theorem eval_soConstantPolynomialMatrix {N : ℕ} (X G : SOComplexMatrix N) :
    (MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => G ij.1 ij.2)).mapMatrix
      (soConstantPolynomialMatrix X) = X := by
  ext i j
  simp only [soConstantPolynomialMatrix, AlgHom.mapMatrix_apply, Matrix.map_apply,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem eval_soPolynomialLieDerivative_tracePower {N : ℕ} (X G : SOComplexMatrix N) (k : ℕ) :
    MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => G ij.1 ij.2)
      (soPolynomialLieDerivative X (soMatrixTracePolynomial N k)) =
      (k : ℂ) * (X * G ^ k).trace := by
  let f : MvPolynomial (SOIndex N × SOIndex N) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => G ij.1 ij.2)
  have hC : f.mapMatrix (soConstantPolynomialMatrix X) = X := eval_soConstantPolynomialMatrix X G
  have hV : f.mapMatrix (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) = G :=
    Matrix.mvPolynomialX_mapMatrix_aeval ℂ G
  change f _ = _
  rw [soPolynomialLieDerivative_tracePower, map_nsmul, AddMonoidHom.map_trace]
  change k • (f.mapMatrix (soConstantPolynomialMatrix X *
    (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) ^ k)).trace = _
  rw [map_mul, map_pow, hC, hV, nsmul_eq_mul]

theorem eval_soPolynomialLieDerivative_tracePower_twice {N : ℕ} (X G : SOComplexMatrix N) (k : ℕ) :
    MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => G ij.1 ij.2)
      (soPolynomialLieDerivative X (soPolynomialLieDerivative X (soMatrixTracePolynomial N k))) =
      (k : ℂ) * ∑ r ∈ Finset.range k, (X * G ^ r * X * G ^ (k-r)).trace := by
  let f : MvPolynomial (SOIndex N × SOIndex N) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (fun ij : SOIndex N × SOIndex N => G ij.1 ij.2)
  have hC : f.mapMatrix (soConstantPolynomialMatrix X) = X := eval_soConstantPolynomialMatrix X G
  have hV : f.mapMatrix (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) = G :=
    Matrix.mvPolynomialX_mapMatrix_aeval ℂ G
  have ht (r : ℕ) : f ((soConstantPolynomialMatrix X *
      (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) ^ r * soConstantPolynomialMatrix X *
      (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) ^ (k-r)).trace) =
      (X * G ^ r * X * G ^ (k-r)).trace := by
    rw [AddMonoidHom.map_trace]
    change (f.mapMatrix (soConstantPolynomialMatrix X *
      (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) ^ r * soConstantPolynomialMatrix X *
      (Matrix.mvPolynomialX (SOIndex N) (SOIndex N) ℂ) ^ (k-r))).trace = _
    simp only [map_mul, map_pow, hC, hV]
  change f _ = _
  rw [soPolynomialLieDerivative_tracePower_twice, map_nsmul, map_sum]
  simp only [ht, nsmul_eq_mul]

end BaileyKeating.Analytic
