import BaileyKeating.TraceDerivation

/-! # Actual polynomial first and second derivatives of every ordinary power trace -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

def spConstantPolynomialMatrix {N : ℕ} (X : SpMatrix N) :
    Matrix (SpIndex N) (SpIndex N) (MvPolynomial (SpIndex N × SpIndex N) ℂ) :=
  X.map MvPolynomial.C

theorem spPolynomialDerivation_matrixVariable {N : ℕ} (X : SpMatrix N) :
    (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ).map (spPolynomialDerivation X) =
      spConstantPolynomialMatrix X * Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mvPolynomialX_apply, spPolynomialDerivation_X,
    spConstantPolynomialMatrix, Matrix.mul_apply]

theorem spPolynomialDerivation_constantMatrix {N : ℕ} (X : SpMatrix N) :
    (spConstantPolynomialMatrix X).map (spPolynomialDerivation X) = 0 := by
  ext i j
  simp only [spConstantPolynomialMatrix, Matrix.map_apply, MvPolynomial.derivation_C, Matrix.zero_apply]

def spMatrixTracePolynomial (N k : ℕ) : MvPolynomial (SpIndex N × SpIndex N) ℂ :=
  ((Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) ^ k).trace

theorem spPolynomialLieDerivative_tracePower {N : ℕ} (X : SpMatrix N) (k : ℕ) :
    spPolynomialLieDerivative X (spMatrixTracePolynomial N k) =
      k • (spConstantPolynomialMatrix X *
        (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) ^ k).trace := by
  simpa only [spPolynomialDerivation_apply, spMatrixTracePolynomial] using derivation_trace_pow (spPolynomialDerivation X) _ _
    (spPolynomialDerivation_matrixVariable X) k

theorem spPolynomialLieDerivative_tracePower_twice {N : ℕ} (X : SpMatrix N) (k : ℕ) :
    spPolynomialLieDerivative X (spPolynomialLieDerivative X (spMatrixTracePolynomial N k)) =
      k • ∑ r ∈ Finset.range k,
        (spConstantPolynomialMatrix X * (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) ^ r *
          spConstantPolynomialMatrix X * (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) ^ (k-r)).trace := by
  simpa only [spPolynomialDerivation_apply, spMatrixTracePolynomial] using derivation_trace_pow_twice (spPolynomialDerivation X) _ _
    (spPolynomialDerivation_matrixVariable X) (spPolynomialDerivation_constantMatrix X) k

theorem eval_spConstantPolynomialMatrix {N : ℕ} (X G : SpMatrix N) :
    (MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => G ij.1 ij.2)).mapMatrix
      (spConstantPolynomialMatrix X) = X := by
  ext i j
  simp only [spConstantPolynomialMatrix, AlgHom.mapMatrix_apply, Matrix.map_apply,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem eval_spPolynomialLieDerivative_tracePower {N : ℕ} (X G : SpMatrix N) (k : ℕ) :
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => G ij.1 ij.2)
      (spPolynomialLieDerivative X (spMatrixTracePolynomial N k)) =
      (k : ℂ) * (X * G ^ k).trace := by
  let f : MvPolynomial (SpIndex N × SpIndex N) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => G ij.1 ij.2)
  have hC : f.mapMatrix (spConstantPolynomialMatrix X) = X := eval_spConstantPolynomialMatrix X G
  have hV : f.mapMatrix (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) = G :=
    Matrix.mvPolynomialX_mapMatrix_aeval ℂ G
  change f _ = _
  rw [spPolynomialLieDerivative_tracePower, map_nsmul, AddMonoidHom.map_trace]
  change k • (f.mapMatrix (spConstantPolynomialMatrix X *
    (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) ^ k)).trace = _
  rw [map_mul, map_pow, hC, hV, nsmul_eq_mul]

theorem eval_spPolynomialLieDerivative_tracePower_twice {N : ℕ} (X G : SpMatrix N) (k : ℕ) :
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => G ij.1 ij.2)
      (spPolynomialLieDerivative X (spPolynomialLieDerivative X (spMatrixTracePolynomial N k))) =
      (k : ℂ) * ∑ r ∈ Finset.range k, (X * G ^ r * X * G ^ (k-r)).trace := by
  let f : MvPolynomial (SpIndex N × SpIndex N) ℂ →ₐ[ℂ] ℂ :=
    MvPolynomial.aeval (fun ij : SpIndex N × SpIndex N => G ij.1 ij.2)
  have hC : f.mapMatrix (spConstantPolynomialMatrix X) = X := eval_spConstantPolynomialMatrix X G
  have hV : f.mapMatrix (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) = G :=
    Matrix.mvPolynomialX_mapMatrix_aeval ℂ G
  have ht (r : ℕ) : f ((spConstantPolynomialMatrix X *
      (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) ^ r * spConstantPolynomialMatrix X *
      (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) ^ (k-r)).trace) =
      (X * G ^ r * X * G ^ (k-r)).trace := by
    rw [AddMonoidHom.map_trace]
    change (f.mapMatrix (spConstantPolynomialMatrix X *
      (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) ^ r * spConstantPolynomialMatrix X *
      (Matrix.mvPolynomialX (SpIndex N) (SpIndex N) ℂ) ^ (k-r))).trace = _
    simp only [map_mul, map_pow, hC, hV]
  change f _ = _
  rw [spPolynomialLieDerivative_tracePower_twice, map_nsmul, map_sum]
  simp only [ht, nsmul_eq_mul]

end BaileyKeating.Analytic
