import BaileyKeating.QuadraticProjections
import BaileyKeating.MatrixOperatorTrace

/-! # Actual trace formulas for the two degree-two symplectic representations -/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix
open scoped Matrix.Norms.Elementwise

theorem trace_formProjection (N : ℕ) [NeZero N] :
    LinearMap.trace ℂ (SpMatrix N) (formProjection N) = 1 := by
  rw [formProjection, map_smul, LinearMap.trace_smulRight]
  have hv : formContraction N (Matrix.J (Fin N) ℂ) = -(2 * N : ℂ) := by
    simpa only [one_smul, one_mul] using formContraction_smul_form N 1
  rw [hv]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp only [smul_eq_mul]
  field_simp [hn]

theorem formProjection_comp_action (N : ℕ) (g : Sp N) :
    formProjection N ∘ₗ tensorSquareAction N g = formProjection N := by
  apply LinearMap.ext
  intro B
  change (-(2 * N : ℂ)⁻¹) •
    (formContraction N (tensorSquareAction N g B) • Matrix.J (Fin N) ℂ) = _
  rw [formContraction_action]
  rfl

theorem symmetricSquare_character_formula (N : ℕ) (g : Sp N) :
    (symmetricSquareRepresentation N).character g =
      ((spMatrix g).trace ^ 2 + (spMatrix g * spMatrix g).trace) / 2 := by
  refine (CompactRepresentation.restrict_character_eq (tensorSquareRepresentation N)
    (symmetricMatrices N) (symmetricMatrices_invariant N) (symmetricProjection N)
    (symmetricProjection_mem N) (symmetricProjection_fixed N) g).trans ?_
  change LinearMap.trace ℂ (SpMatrix N) (symmetricProjection N ∘ₗ tensorSquareAction N g) = _
  rw [symmetricProjection, LinearMap.smul_comp, LinearMap.add_comp, LinearMap.id_comp,
    map_smul, map_add]
  rw [show LinearMap.trace ℂ (SpMatrix N) (tensorSquareAction N g) = (spMatrix g).trace ^ 2 from
    tensorSquare_character N g]
  rw [show LinearMap.trace ℂ (SpMatrix N) (tensorFlip N ∘ₗ tensorSquareAction N g) =
    (spMatrix g * spMatrix g).trace from trace_tensorSquare_flip N g]
  simp only [smul_eq_mul]
  ring

theorem primitiveExteriorSquare_character_formula (N : ℕ) [NeZero N] (g : Sp N) :
    (primitiveExteriorSquareRepresentation N).character g =
      ((spMatrix g).trace ^ 2 - (spMatrix g * spMatrix g).trace) / 2 - 1 := by
  refine (CompactRepresentation.restrict_character_eq (tensorSquareRepresentation N)
    (primitiveAlternatingMatrices N) (primitiveAlternatingMatrices_invariant N)
    (primitiveAlternatingProjection N) (primitiveAlternatingProjection_mem N)
    (primitiveAlternatingProjection_fixed N) g).trans ?_
  change LinearMap.trace ℂ (SpMatrix N)
    (primitiveAlternatingProjection N ∘ₗ tensorSquareAction N g) = _
  rw [primitiveAlternatingProjection, LinearMap.sub_comp, map_sub,
    formProjection_comp_action, trace_formProjection, alternatingProjection,
    LinearMap.smul_comp, LinearMap.sub_comp, LinearMap.id_comp, map_smul, map_sub]
  rw [show LinearMap.trace ℂ (SpMatrix N) (tensorSquareAction N g) = (spMatrix g).trace ^ 2 from
    tensorSquare_character N g]
  rw [show LinearMap.trace ℂ (SpMatrix N) (tensorFlip N ∘ₗ tensorSquareAction N g) =
    (spMatrix g * spMatrix g).trace from trace_tensorSquare_flip N g]
  simp only [smul_eq_mul]
  ring

end BaileyKeating.Analytic
