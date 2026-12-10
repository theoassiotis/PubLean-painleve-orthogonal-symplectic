module

public import PainleveOrthogonalSymplectic.RHOriginMatchingExpansion
import all PainleveOrthogonalSymplectic.CircleCauchyInfinity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! The normalized circle residue of the fractional and logarithmic
matching approximation. The clockwise transform contributes the positive
normalized circle integral to its exterior coefficient. -/

open Complex Metric Set
open scoped Matrix Matrix.Norms.Operator

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The analytic numerator of the leading defect before conjugation. -/
def rhOriginMatchingNumeratorCore (x d : ℝ) (z : ℂ) : RHMatrix :=
  (x : ℂ) • rhSigma3 +
    (-(Complex.exp (-z) / (2 * (Real.pi : ℂ) * Complex.I)) * (d : ℂ)) •
      (Matrix.single 0 1 1 : RHMatrix)

theorem rhOriginMatchingCoreApprox_sub_one_eq {x d : ℝ} {z : ℂ} :
    rhOriginMatchingCoreApprox x d z - 1 = z⁻¹ • rhOriginMatchingNumeratorCore x d z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhOriginMatchingCoreApprox, rhOriginMatchingNumeratorCore, rhOriginMatchingMassScale,
      rhSigma3, rhDiagonal, Matrix.smul_apply, Matrix.sub_apply, div_eq_mul_inv]
  all_goals ring

/-- The normalized clockwise first coefficient of the conjugated matching
approximation. The result applies to any scalar term `d`, in particular the
fractional and logarithmic origin-mass contributions. -/
theorem clockwiseCircleCoefficient_rhOriginMatchingApprox {R : ℝ} {A : ℂ → RHMatrix}
    (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (ball 0 1))
    (hAdet : ∀ z ∈ sphere 0 R, (A z).det = 1) (x d : ℝ) (i j : Fin 2) :
    clockwiseCircleCoefficient R (fun z =>
      (A z * rhOriginMatchingCoreApprox x d z * (A z).adjugate - 1) i j) =
    (A 0 * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) *
      (A 0).adjugate) i j := by
  let F (z : ℂ) := (A z * rhOriginMatchingNumeratorCore x d z * (A z).adjugate) i j
  have hNum (z : ℂ) : AnalyticAt ℂ (rhOriginMatchingNumeratorCore x d) z := by
    unfold rhOriginMatchingNumeratorCore
    exact analyticAt_const.add
      (((analyticAt_id.neg.cexp.div_const).neg.mul analyticAt_const).smul analyticAt_const)
  have hF (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ F z := by
    have h := analyticAt_rhQuotient ((hA z hz).mul (hNum z)) (hA z hz)
    exact ((rhEntryCLM i j).analyticAt _).comp h
  have hClosed : closedBall (0 : ℂ) R ⊆ ball 0 1 := by
    intro z hz
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hR₁)
  have hDiff : DifferentiableOn ℂ F (closedBall (0 : ℂ) R) :=
    fun z hz => (hF z (hClosed hz)).differentiableAt.differentiableWithinAt
  have hDisc : DiffContOnCl ℂ F (ball (0 : ℂ) R) :=
    (hDiff.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  have hInt := hDisc.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (Metric.mem_ball_self hR)
  simp only [sub_zero, smul_eq_mul] at hInt
  calc
    _ = F 0 := by
      change (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (∮ z in C(0, R),
        (A z * rhOriginMatchingCoreApprox x d z * (A z).adjugate - 1) i j) = F 0
      rw [← hInt]
      apply congrArg (fun u : ℂ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * u)
      apply circleIntegral.integral_congr hR.le
      intro z hz
      have hI : A z * (1 : RHMatrix) * (A z).adjugate = 1 := by
        rw [Matrix.mul_one, Matrix.mul_adjugate, hAdet z hz, one_smul]
      have he : A z * rhOriginMatchingCoreApprox x d z * (A z).adjugate - 1 =
          z⁻¹ • (A z * rhOriginMatchingNumeratorCore x d z * (A z).adjugate) := by
        nth_rw 1 [← hI]
        rw [← sub_mul, ← mul_sub, rhOriginMatchingCoreApprox_sub_one_eq, Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg (fun M : RHMatrix => M i j) he
    _ = _ := by
      dsimp only [F, rhOriginMatchingNumeratorCore]
      rw [neg_zero, Complex.exp_zero]
      have he : (-(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (d : ℂ)) =
          -((d : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) := by ring
      rw [he, neg_smul, sub_eq_add_neg]

end PainleveOrthogonalSymplectic
