module

public import PainleveOrthogonalSymplectic.RHModelGlobal
import Mathlib.Tactic

/-! The finite Neumann expansion (54) for the actual model coefficient. -/

open Complex Filter MeasureTheory Set
open scoped Matrix Matrix.Norms.Operator Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

/-- The literal contour coefficient after keeping the terms of orders zero
through `m` in the Neumann expansion of the inside trace. -/
def matrixCircleTruncatedTimeCoefficient (R : ℝ) (Δ : MatrixCircleLInf (Fin 2) T) (m : ℕ) : RHMatrix :=
  matrixCircleCoefficientOpCLM R (matrixCircleRightJump Δ
    (∑ k ∈ Finset.range (m + 1), (matrixCircleRealSmallNormOperator Δ ^ k) (matrixCircleIdentity (Fin 2) T)))

set_option backward.isDefEq.respectTransparency false in
theorem norm_matrixCircleTimeCoefficient_sub_truncation_le (R : ℝ) (Δ : MatrixCircleLInf (Fin 2) T)
    (m : ℕ) (hΔ : 2 * ‖Δ‖ ≤ 1 / 2) :
    ‖matrixCircleTimeCoefficient R Δ - matrixCircleTruncatedTimeCoefficient R Δ m‖ ≤
      4 * |R| * ‖matrixCircleIdentity (Fin 2) T‖ * (2 * ‖Δ‖) ^ (m + 2) := by
  let K := matrixCircleRealSmallNormOperator Δ
  let e := matrixCircleIdentity (Fin 2) T
  let J := matrixCircleRightJump Δ
  let C := matrixCircleCoefficientOpCLM (T := T) R
  let P := ∑ k ∈ Finset.range (m + 1), (K ^ k) e
  have hKn : ‖K‖ ≤ 2 * ‖Δ‖ := norm_matrixCircleRealSmallNormOperator_le Δ
  have hHalf := hKn.trans hΔ
  have hK : ‖K‖ < 1 := hHalf.trans_lt (by norm_num)
  have hSol : e + matrixCircleTimeError Δ = smallNormSolution K e := by
    change e + smallNormSolution K (K e) = _
    rw [← smallNormSolution_sub_eq K hK e]
    abel
  have hTrace : ‖smallNormSolution K e - P‖ ≤ (2 * ‖Δ‖) ^ (m + 1) * (2 * ‖e‖) := by
    refine (norm_smallNormSolution_neumann_remainder_le K hK e (m + 1)).trans ?_
    have hd : 0 < 1 - ‖K‖ := by linarith
    have ht : ‖e‖ / (1 - ‖K‖) ≤ 2 * ‖e‖ := (div_le_iff₀ hd).mpr (by nlinarith [norm_nonneg e])
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hKn _) ht (by positivity) (by positivity)
  change ‖C (J (e + matrixCircleTimeError Δ)) - C (J P)‖ ≤ _
  rw [hSol, ← map_sub, ← map_sub]
  calc
    _ ≤ ‖C‖ * ‖J (smallNormSolution K e - P)‖ := C.le_opNorm _
    _ ≤ (2 * |R|) * (2 * ‖Δ‖ * ((2 * ‖Δ‖) ^ (m + 1) * (2 * ‖e‖))) := by
      apply mul_le_mul (norm_matrixCircleCoefficientOpCLM_le R) _ (norm_nonneg _) (by positivity)
      refine (J.le_opNorm _).trans ?_
      have hJ : ‖J‖ ≤ 2 * ‖Δ‖ := by simpa [J] using norm_matrixCircleRightJump_le Δ
      exact mul_le_mul hJ hTrace (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ (2 * ‖Δ‖) (m + 1)]; ring

/-- In the actual model family the zero-time coefficient plus the finite
Neumann sum approximates the model coefficient with error of order
`matchingRate a x` to the power `m+2`. The interval comes from (41). -/
theorem eventually_modelRH_neumann_coefficient_bound {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (Metric.ball 0 1)) (hAdet : ∀ z ∈ Metric.ball 0 1, (A z).det = 1)
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (Metric.ball 0 1 ∩ slitPlane))
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > 0, ModelRH a x (Ψ x) (C x)) (m : ℕ) :
    ∃ K > 0, ∀ᶠ x in 𝓝[>] (0 : ℝ),
      ‖C x - besselZeroFirstCoefficient a - matrixCircleTruncatedTimeCoefficient R (Δ x) m‖ ≤
        K * matchingRate a x ^ (m + 2) := by
  obtain ⟨B, hB, hNear⟩ := exists_norm_localThetaCircleError (T := T) ha hR hR₁ hA hAdet
  let L := 4 * |R| * ‖matrixCircleIdentity (Fin 2) T‖
  refine ⟨L * (2 * B) ^ (m + 2) + 1, by dsimp [L]; positivity, ?_⟩
  have hRate := (tendsto_matchingRate_zero ha).const_mul (2 * B)
  have hLt := hRate.eventually (Iio_mem_nhds (show (2 * B) * 0 < (1 / 2 : ℝ) by norm_num))
  filter_upwards [self_mem_nhdsWithin, hNear, hLt] with x hx hN hL
  have hx' : 0 < x := hx
  obtain ⟨D, hD, hNorm, _, _⟩ := hN
  have hEq : Δ x = D := by
    funext i j
    apply Lp.ext
    exact (hRep x hx' i j).trans (((hD i j).trans
      (relativeCircleJump_ae_eq_rhMatchingExtension_entry ha hx'.le hR hR₁ hA i j)).symm)
  have hBound : 2 * ‖Δ x‖ ≤ (2 * B) * matchingRate a x := by
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hNorm (by norm_num)).trans_eq (by ring)
  have hSmall : 2 * ‖Δ x‖ ≤ 1 / 2 := hBound.trans (le_of_lt hL)
  obtain ⟨Φ, hΦ⟩ := exists_modelRH_of_matching_defect ha hR hR₁ hA hAdet hAMatch Δ hRep x hx'
  rw [(hModel x hx').coefficient_unique hΦ, add_sub_cancel_right]
  refine (norm_matrixCircleTimeCoefficient_sub_truncation_le R (Δ x) m hSmall).trans ?_
  have hPos : 0 ≤ matchingRate a x := nonneg_of_mul_nonneg_right
    ((mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (norm_nonneg (Δ x))).trans hBound) (by positivity)
  have hPow := pow_le_pow_left₀ (by positivity) hBound (m + 2)
  calc
    _ ≤ L * ((2 * B) * matchingRate a x) ^ (m + 2) := mul_le_mul_of_nonneg_left hPow (by dsimp [L]; positivity)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hPos _)

end PainleveOrthogonalSymplectic
