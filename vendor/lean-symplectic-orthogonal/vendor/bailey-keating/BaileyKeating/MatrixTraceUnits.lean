import BaileyKeating.MatrixUnitContractions

/-! # Trace duality for ordered matrix units -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem trace_single_mul (A : Matrix ι ι ℂ) (a b : ι) :
    (Matrix.single a b 1 * A).trace = A b a := by
  simp only [Matrix.trace_single_mul, one_smul]

theorem sum_trace_single_mul_single (A : Matrix ι ι ℂ) :
    (∑ a, ∑ b, (Matrix.single a b 1 * A).trace • Matrix.single b a 1) = A := by
  simp only [BaileyKeating.Analytic.trace_single_mul]
  ext i j
  simp [Matrix.sum_apply, Matrix.single, ite_and]

theorem sum_trace_single_mul_single_transpose (A : Matrix ι ι ℂ) :
    (∑ a, ∑ b, (Matrix.single a b 1 * A).trace • Matrix.single a b 1) = A.transpose := by
  simp only [BaileyKeating.Analytic.trace_single_mul]
  ext i j
  simp [Matrix.sum_apply, Matrix.single, ite_and]

end BaileyKeating.Analytic
