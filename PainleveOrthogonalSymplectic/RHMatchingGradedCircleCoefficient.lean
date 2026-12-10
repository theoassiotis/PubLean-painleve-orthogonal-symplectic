module

public import PainleveOrthogonalSymplectic.RHMatchingGradedTruncation
public import PainleveOrthogonalSymplectic.RHMatchingNeumannExpansion
import Mathlib.Tactic

/-! Real-scalar graded expansion of the actual clockwise finite Neumann
coefficient on the matching circle. -/

open Finset Set
open scoped Matrix Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

/-- The bounded bilinear map for right multiplication by the jump defect
followed by the clockwise Cauchy-minus operator. -/
def matrixCircleGradedIterateCLM : MatrixCircleLInf (Fin 2) T →L[ℝ]
    MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T :=
  (matrixCircleSmallNormOperatorCLM (T := T)).bilinearRestrictScalars ℝ

@[simp]
theorem matrixCircleGradedIterateCLM_apply (Δ : MatrixCircleLInf (Fin 2) T) :
    matrixCircleGradedIterateCLM Δ = matrixCircleRealSmallNormOperator Δ := by
  rw [matrixCircleGradedIterateCLM, ContinuousLinearMap.bilinearRestrictScalars_eq_restrictScalarsL_comp_restrictScalars]
  change (matrixCircleSmallNormOperatorCLM Δ).restrictScalars ℝ = matrixCircleRealSmallNormOperator Δ
  rw [matrixCircleSmallNormOperatorCLM_apply, matrixCircleRealSmallNormOperator]

/-- The actual right jump multiplier as a bounded real bilinear map. -/
def matrixCircleGradedJumpCLM : MatrixCircleLInf (Fin 2) T →L[ℝ]
    MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T :=
  (matrixCircleRightJumpCLM (T := T)).bilinearRestrictScalars ℝ

@[simp]
theorem matrixCircleGradedJumpCLM_apply (Δ : MatrixCircleLInf (Fin 2) T)
    (f : MatrixCircleL2 (Fin 2) T) :
    matrixCircleGradedJumpCLM Δ f = matrixCircleRightJump Δ f := rfl

/-- Evaluating the bilinear Neumann sum by the literal circle coefficient
map yields (54) with the clockwise orientation. -/
theorem matrixCircleTruncatedTimeCoefficient_eq_graded_sum (R : ℝ) (Δ : MatrixCircleLInf (Fin 2) T)
    (M : ℕ) : matrixCircleTruncatedTimeCoefficient R Δ M =
      matrixCircleCoefficientOpCLM R (∑ k ∈ range (M+1), matrixCircleGradedJumpCLM Δ
        (matchingNeumannPower matrixCircleGradedIterateCLM Δ (matrixCircleIdentity (Fin 2) T) k)) := by
  simp only [matchingNeumannPower_eq_pow, matrixCircleGradedIterateCLM_apply,
    matrixCircleGradedJumpCLM_apply, matrixCircleTruncatedTimeCoefficient, map_sum]

/-- A graded expansion of the actual matrix jump gives common coefficients
for the entire sequence of finite clockwise Neumann coefficients. -/
theorem exists_matrixCircleTruncatedTimeCoefficient_graded (R : ℝ) {δ : ℝ} {q : ℝ → ℝ}
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {c : ℕ → ℕ → MatrixCircleLInf (Fin 2) T}
    (hΔ : HasMatchingGradedExpansion (Ioc 0 δ) id q Δ c) (hc : c 0 0 = 0)
    (hρ : ∀ x ∈ Ioc 0 δ, max |x| |q x| ≤ 1) :
    ∃ b : ℕ → ℕ → RHMatrix, b 0 0 = 0 ∧ ∀ M : ℕ, ∃ C ≥ (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      ‖matrixCircleTruncatedTimeCoefficient R (Δ x) M - matchingGradedPolynomial b (M+1) x (q x)‖ ≤
        C * (max |x| |q x|)^(M+2) := by
  obtain ⟨b,hb,hB⟩ := exists_norm_finiteNeumann_sub_graded_le hΔ hc hρ
    matrixCircleGradedIterateCLM matrixCircleGradedJumpCLM (matrixCircleIdentity (Fin 2) T)
  let L := (matrixCircleCoefficientOpCLM (T := T) R).restrictScalars ℝ
  refine ⟨fun d l => L (b d l), by simp only [hb,map_zero],fun M => ?_⟩
  obtain ⟨C,hC,hBound⟩ := hB M
  refine ⟨2 * |R| * C, by positivity,fun x hx => ?_⟩
  rw [matrixCircleTruncatedTimeCoefficient_eq_graded_sum]
  have hPoly : matchingGradedPolynomial (fun d l => L (b d l)) (M+1) x (q x) =
      L (matchingGradedPolynomial b (M+1) x (q x)) := by
    simp only [matchingGradedPolynomial,map_sum,map_smul]
  rw [hPoly]
  change ‖L _ - L _‖ ≤ _
  rw [← map_sub,mul_assoc]
  refine (L.le_opNorm _).trans ?_
  have hNorm : ‖L‖ ≤ 2 * |R| := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact norm_matrixCircleCoefficientOpCLM_le R
  exact mul_le_mul hNorm (hBound x hx) (norm_nonneg _) (by positivity)

end PainleveOrthogonalSymplectic
