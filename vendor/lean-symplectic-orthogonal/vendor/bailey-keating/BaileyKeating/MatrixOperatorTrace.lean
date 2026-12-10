import BaileyKeating.TensorSquareCoordinates

/-! # Traces of tensor-square operators and the tensor flip -/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix Finset

def matrixFlatten (N : ℕ) : SpMatrix N ≃ₗ[ℂ] ((SpIndex N × SpIndex N) → ℂ) where
  toFun B p := B p.1 p.2
  invFun v i j := v (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem matrixFlatten_symm_single (N : ℕ) (p : SpIndex N × SpIndex N) :
    (matrixFlatten N).symm (Pi.single p (1 : ℂ)) = Matrix.single p.1 p.2 1 := by
  ext i j
  change (Pi.single p (1 : ℂ) : (SpIndex N × SpIndex N) → ℂ) (i, j) = Matrix.single p.1 p.2 (1 : ℂ) i j
  simp [Pi.single_apply, Matrix.single, Prod.ext_iff, eq_comm]

theorem trace_matrixOperator (N : ℕ) (F : Module.End ℂ (SpMatrix N)) :
    LinearMap.trace ℂ (SpMatrix N) F =
      ∑ p : SpIndex N × SpIndex N, F (Matrix.single p.1 p.2 1) p.1 p.2 := by
  rw [← LinearMap.trace_conj' F (matrixFlatten N),
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (SpIndex N × SpIndex N))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    Pi.basisFun_apply, Pi.basisFun_repr, LinearEquiv.conj_apply,
    LinearMap.comp_apply]
  apply sum_congr rfl
  intro p _
  change F ((matrixFlatten N).symm (Pi.single p 1)) p.1 p.2 = _
  rw [matrixFlatten_symm_single]

theorem trace_tensorSquare_flip (N : ℕ) (g : Sp N) :
    LinearMap.trace ℂ (SpMatrix N)
      ((Matrix.transposeLinearEquiv (SpIndex N) (SpIndex N) ℂ ℂ).toLinearMap ∘ₗ
        tensorSquareAction N g) = (spMatrix g * spMatrix g).trace := by
  rw [trace_matrixOperator]
  have he (a b i j : SpIndex N) :
      tensorSquareAction N g (Matrix.single a b (1 : ℂ)) i j =
        spMatrix g i a * spMatrix g j b := by
    change ((spMatrix g * Matrix.single a b (1 : ℂ) * (spMatrix g).transpose) : SpMatrix N) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp only [Matrix.mul_single_apply_same, mul_one, Matrix.transpose_apply]
    · intro k _ hk
      rw [Matrix.mul_single_apply_of_ne 1 a b i k hk (spMatrix g), zero_mul]
    · simp
  simp only [LinearMap.comp_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change tensorSquareAction N g (Matrix.single i j 1) j i = _
  rw [he]
  ring

end BaileyKeating.Analytic
