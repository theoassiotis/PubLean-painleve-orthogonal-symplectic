import BaileyKeating.QuadraticSubspaces

/-! # Projections onto the symmetric and primitive alternating tensor spaces -/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix
open scoped Matrix.Norms.Elementwise

def tensorFlip (N : ℕ) : Module.End ℂ (SpMatrix N) :=
  (Matrix.transposeLinearEquiv (SpIndex N) (SpIndex N) ℂ ℂ).toLinearMap

def symmetricProjection (N : ℕ) : Module.End ℂ (SpMatrix N) :=
  (1 / 2 : ℂ) • (LinearMap.id + tensorFlip N)

def alternatingProjection (N : ℕ) : Module.End ℂ (SpMatrix N) :=
  (1 / 2 : ℂ) • (LinearMap.id - tensorFlip N)

def formProjection (N : ℕ) : Module.End ℂ (SpMatrix N) :=
  (-(2 * N : ℂ)⁻¹) • (formContraction N).smulRight (Matrix.J (Fin N) ℂ)

def primitiveAlternatingProjection (N : ℕ) : Module.End ℂ (SpMatrix N) :=
  alternatingProjection N - formProjection N

theorem symmetricProjection_mem (N : ℕ) (B : SpMatrix N) :
    symmetricProjection N B ∈ symmetricMatrices N := by
  change ((1 / 2 : ℂ) • (B + B.transpose)).transpose = (1 / 2 : ℂ) • (B + B.transpose)
  rw [transpose_smul, transpose_add, transpose_transpose, add_comm]

theorem symmetricProjection_fixed (N : ℕ) (B : symmetricMatrices N) :
    symmetricProjection N B = B := by
  change (1 / 2 : ℂ) • ((B : SpMatrix N) + (B : SpMatrix N).transpose) = B
  rw [B.property, ← two_smul ℂ (B : SpMatrix N), smul_smul]
  norm_num

theorem alternatingProjection_mem (N : ℕ) (B : SpMatrix N) :
    alternatingProjection N B ∈ alternatingMatrices N := by
  change ((1 / 2 : ℂ) • (B - B.transpose)).transpose = -((1 / 2 : ℂ) • (B - B.transpose))
  rw [transpose_smul, transpose_sub, transpose_transpose, ← smul_neg, neg_sub]

theorem alternatingProjection_fixed (N : ℕ) (B : alternatingMatrices N) :
    alternatingProjection N B = B := by
  change (1 / 2 : ℂ) • ((B : SpMatrix N) - (B : SpMatrix N).transpose) = B
  rw [B.property, sub_neg_eq_add, ← two_smul ℂ (B : SpMatrix N), smul_smul]
  norm_num

theorem formContraction_transpose (N : ℕ) (B : SpMatrix N) :
    formContraction N B.transpose = -formContraction N B := by
  change (B.transpose * Matrix.J (Fin N) ℂ).trace = -(B * Matrix.J (Fin N) ℂ).trace
  rw [← Matrix.trace_transpose (B.transpose * Matrix.J (Fin N) ℂ)]
  rw [transpose_mul, transpose_transpose, Matrix.J_transpose, neg_mul,
    trace_neg, trace_mul_comm]

theorem formContraction_alternatingProjection (N : ℕ) (B : SpMatrix N) :
    formContraction N (alternatingProjection N B) = formContraction N B := by
  change formContraction N ((1 / 2 : ℂ) • (B - B.transpose)) = _
  rw [map_smul, map_sub, formContraction_transpose]
  simp only [smul_eq_mul]
  ring

theorem formContraction_formProjection (N : ℕ) [NeZero N] (B : SpMatrix N) :
    formContraction N (formProjection N B) = formContraction N B := by
  change formContraction N ((-(2 * N : ℂ)⁻¹) • (formContraction N B • Matrix.J (Fin N) ℂ)) = _
  rw [smul_smul, formContraction_smul_form]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp [hn]

theorem formProjection_mem (N : ℕ) (B : SpMatrix N) :
    formProjection N B ∈ alternatingMatrices N := by
  change ((-(2 * N : ℂ)⁻¹) • (formContraction N B • Matrix.J (Fin N) ℂ)).transpose = _
  rw [transpose_smul, transpose_smul, Matrix.J_transpose, smul_neg, smul_neg]
  rfl

theorem primitiveAlternatingProjection_mem (N : ℕ) [NeZero N] (B : SpMatrix N) :
    primitiveAlternatingProjection N B ∈ primitiveAlternatingMatrices N := by
  refine ⟨(alternatingMatrices N).sub_mem (alternatingProjection_mem N B) (formProjection_mem N B), ?_⟩
  change formContraction N (alternatingProjection N B - formProjection N B) = 0
  rw [map_sub, formContraction_alternatingProjection, formContraction_formProjection, sub_self]

theorem primitiveAlternatingProjection_fixed (N : ℕ) (B : primitiveAlternatingMatrices N) :
    primitiveAlternatingProjection N B = B := by
  have hA := alternatingProjection_fixed N (⟨B, B.property.1⟩ : alternatingMatrices N)
  change alternatingProjection N B - formProjection N B = B
  rw [hA]
  change (B : SpMatrix N) - (-(2 * N : ℂ)⁻¹) • (formContraction N B • Matrix.J (Fin N) ℂ) = B
  rw [B.property.2, zero_smul, smul_zero, sub_zero]

end BaileyKeating.Analytic
