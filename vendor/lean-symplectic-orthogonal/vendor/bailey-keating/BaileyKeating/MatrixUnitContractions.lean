import BaileyKeating.SymplecticLieGenerators

/-! # Finite matrix-unit contraction identities -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_matrix_unit_conjugate (A : Matrix ι ι ℂ) :
    (∑ a, ∑ b, Matrix.single a b (1 : ℂ) * A * Matrix.single b a 1) = A.trace • 1 := by
  simp only [Matrix.single_mul_mul_single, one_mul, mul_one]
  ext i j
  simp [Matrix.sum_apply, Matrix.single, Matrix.one_apply,
    Matrix.trace, Matrix.diag, ite_and]

theorem sum_matrix_unit_transpose (A : Matrix ι ι ℂ) :
    (∑ a, ∑ b, Matrix.single a b (1 : ℂ) * A * Matrix.single a b 1) = A.transpose := by
  simp only [Matrix.single_mul_mul_single, one_mul, mul_one]
  ext i j
  simp [Matrix.sum_apply, Matrix.single, ite_and]

theorem sum_matrix_unit_conjugate_reverse (A : Matrix ι ι ℂ) :
    (∑ a, ∑ b, Matrix.single b a (1 : ℂ) * A * Matrix.single a b 1) = A.trace • 1 := by
  rw [Finset.sum_comm]
  exact sum_matrix_unit_conjugate A

theorem sum_matrix_unit_transpose_reverse (A : Matrix ι ι ℂ) :
    (∑ a, ∑ b, Matrix.single b a (1 : ℂ) * A * Matrix.single b a 1) = A.transpose := by
  rw [Finset.sum_comm]
  exact sum_matrix_unit_transpose A

omit [DecidableEq ι] in
theorem sum_matrix_sandwich {α β : Type*} [Fintype α] [Fintype β]
    (C D : Matrix ι ι ℂ) (f : α → β → Matrix ι ι ℂ) :
    (∑ a, ∑ b, C * f a b * D) = C * (∑ a, ∑ b, f a b) * D := by
  simp only [Finset.mul_sum, Finset.sum_mul]

end BaileyKeating.Analytic
