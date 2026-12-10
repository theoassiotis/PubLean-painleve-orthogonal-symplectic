module

public import PainleveOrthogonalSymplectic.RHOriginMatchingResidue
public import PainleveOrthogonalSymplectic.RHSmallTimeModel
import all PainleveOrthogonalSymplectic.RHOriginCircle
import all PainleveOrthogonalSymplectic.RHMatchingCircle
import all PainleveOrthogonalSymplectic.RHMatchingTimeCoefficient
import all PainleveOrthogonalSymplectic.CircleCauchyInfinity
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Transfer of an angular matching estimate to its normalized contour coefficient. -/

open Complex Filter Metric Set
open scoped Matrix Matrix.Norms.Operator Topology

open private norm_atCut_trace_difference_le from PainleveOrthogonalSymplectic.RHOriginCircle
open private norm_rhMatrix_le_two_entryBound from PainleveOrthogonalSymplectic.RHMatchingTimeCoefficient
open private norm_rhEntry_le from PainleveOrthogonalSymplectic.RHMatchingCircle

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The normalized linear matching coefficient differs from the explicit
residue by at most twice the radius times the uniform matching error. -/
theorem norm_rhOriginMatchingCoefficient_sub_residue_le {a x R B d : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1) (hB : 0 ≤ B)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) (hDet : ∀ z ∈ ball 0 1, (A z).det = 1)
    (hErr : ∀ z ∈ sphere (0 : ℂ) R, z ∈ slitPlane →
      ‖rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z) -
        A z * rhOriginMatchingCoreApprox x d z * (A z).adjugate‖ ≤ B) :
    let L : RHMatrix := fun i j => clockwiseCircleCoefficient R (fun z => (rhMatchingExtension A a x z - 1) i j)
    ‖L - A 0 * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * (A 0).adjugate‖ ≤
      2 * (R * B) := by
  let F (z : ℂ) := rhMatchingExtension A a x z - 1
  let G (z : ℂ) := A z * rhOriginMatchingCoreApprox x d z * (A z).adjugate - 1
  have hBall (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : z ∈ ball (0 : ℂ) 1 :=
    Metric.mem_ball.mpr ((Metric.mem_sphere.mp hz).trans_lt hR₁)
  have hNz (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : z ≠ 0 :=
    norm_pos_iff.mp (by rwa [mem_sphere_zero_iff_norm.mp hz])
  have hF (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ContinuousAt F z :=
    ((analyticOnNhd_rhMatchingExtension ha hx hA z ⟨hBall z hz, hNz z hz⟩).sub analyticAt_const).continuousAt
  have hG (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ContinuousAt G z := by
    have h := hA z (hBall z hz)
    have hN : AnalyticAt ℂ (rhOriginMatchingNumeratorCore x d) z := by
      unfold rhOriginMatchingNumeratorCore
      exact analyticAt_const.add (((analyticAt_id.neg.cexp.div_const).neg.mul analyticAt_const).smul analyticAt_const)
    have hcore : (fun w => rhOriginMatchingCoreApprox x d w) =
        fun w => 1 + w⁻¹ • rhOriginMatchingNumeratorCore x d w := by
      funext w
      rw [← rhOriginMatchingCoreApprox_sub_one_eq]
      abel
    unfold G
    simp_rw [hcore]
    exact ((analyticAt_rhQuotient (h.mul (analyticAt_const.add
      ((analyticAt_id.inv (hNz z hz)).smul hN))) h).sub analyticAt_const).continuousAt
  have hEntry (i j : Fin 2) (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) : ‖F z i j - G z i j‖ ≤ B := by
    have hOff (w : ℂ) (hw : w ∈ sphere (0 : ℂ) R) (hs : w ∈ slitPlane) : ‖F w i j - G w i j‖ ≤ B := by
      have he : F w i j - G w i j = (F w - G w) i j := rfl
      rw [he]
      apply (norm_rhEntry_le (F w - G w) i j).trans
      dsimp only [F, G]
      rw [rhMatchingExtension_eq_slit ha hx hA ⟨hBall w hw, hs⟩]
      simpa only [rhMatchingRelative, sub_sub_sub_cancel_right] using hErr w hw hs
    by_cases hs : z ∈ slitPlane
    · exact hOff z hz hs
    · have hz0 : z = -(R : ℂ) := by
        have hz' := not_or.mp (fun h : 0 < z.re ∨ z.im ≠ 0 => hs (mem_slitPlane_iff.mpr h))
        have hre : z.re ≤ 0 := le_of_not_gt hz'.1
        have him : z.im = 0 := not_ne_iff.mp hz'.2
        have hn := mem_sphere_zero_iff_norm.mp hz
        rw [← Complex.re_add_im z, him, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonpos hre] at hn
        apply Complex.ext
        · simp only [neg_re, ofReal_re]; linarith
        · simp [him]
      subst z
      exact norm_atCut_trace_difference_le hR true
        (((rhEntryCLM i j).continuous.continuousAt.comp (hF _ hz)).tendsto.mono_left nhdsWithin_le_nhds)
        (((rhEntryCLM i j).continuous.continuousAt.comp (hG _ hz)).tendsto.mono_left nhdsWithin_le_nhds)
        hOff
  let L : RHMatrix := fun i j => clockwiseCircleCoefficient R (fun z => F z i j)
  let Q := A 0 * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * (A 0).adjugate
  change ‖L - Q‖ ≤ _
  apply norm_rhMatrix_le_two_entryBound (mul_nonneg hR.le hB)
  intro i j
  have hQ : clockwiseCircleCoefficient R (fun z => G z i j) = Q i j :=
    clockwiseCircleCoefficient_rhOriginMatchingApprox hR hR₁ hA (fun z hz => hDet z (hBall z hz)) x d i j
  change ‖clockwiseCircleCoefficient R (fun z => F z i j) - Q i j‖ ≤ _
  rw [← hQ]
  have hFC : ContinuousOn (fun z => F z i j) (sphere 0 R) := fun z hz =>
    ((rhEntryCLM i j).continuous.continuousAt.comp (hF z hz)).continuousWithinAt
  have hGC : ContinuousOn (fun z => G z i j) (sphere 0 R) := fun z hz =>
    ((rhEntryCLM i j).continuous.continuousAt.comp (hG z hz)).continuousWithinAt
  unfold clockwiseCircleCoefficient
  rw [← mul_sub, ← circleIntegral.integral_sub (hFC.circleIntegrable hR.le) (hGC.circleIntegrable hR.le)]
  exact circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le (hEntry i j)

/-- The actual first model coefficient differs from the explicit matching
residue by the square of the matching rate and the scalar matching error. -/
theorem exists_rhOriginModelCoefficient_sub_residue_le {a R : ℝ} {C₀ : RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) (hΘ : ModelRH a 0 (besselZeroModel a) C₀) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (ball 0 1) ∧ (∀ z ∈ ball 0 1, (A z).det = 1) ∧
      EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane) ∧
      ∃ K > (0 : ℝ), ∃ B > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∀ Ψ C,
        ModelRH a x Ψ C → ∀ d : ℝ,
        ‖C - C₀ - A 0 * ((x : ℂ) • rhSigma3 -
          ((d : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) *
          (A 0).adjugate‖ ≤ K * matchingRate a x ^ 2 +
            B * (x ^ 2 + x * |rhOriginMassDifference a x| + |rhOriginMassDifference a x - d|) := by
  obtain ⟨A, hA, hDet, hMatch, K, hK, hExist⟩ := exists_modelRH_small_time_coefficient_of_zero ha hR hR₁ hΘ
  have hSub : sphere (0 : ℂ) R ⊆ ball 0 1 := fun z hz =>
    Metric.mem_ball.mpr ((Metric.mem_sphere.mp hz).trans_lt hR₁)
  obtain ⟨B, hB, hErr⟩ := exists_norm_rhLocalTheta_sub_originMassApprox_le_on_circle ha hR
    (hA.continuousOn.mono hSub)
  refine ⟨A, hA, hDet, hMatch, K, hK, 2 * R * B, by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (half_pos hR), hExist] with x hx hExist Ψ C hC d
  have hxR : 2 * x ≤ R := by linarith [hx.2]
  obtain ⟨Φ, C₁, hΦ, hLinear⟩ := hExist
  let L : RHMatrix := fun i j => clockwiseCircleCoefficient R (fun z => (rhMatchingExtension A a x z - 1) i j)
  let Q := A 0 * ((x : ℂ) • rhSigma3 -
      ((d : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) • (Matrix.single 0 1 1 : RHMatrix)) * (A 0).adjugate
  let E := x ^ 2 + x * |rhOriginMassDifference a x| + |rhOriginMassDifference a x - d|
  have hE : 0 ≤ E := add_nonneg
    (add_nonneg (sq_nonneg _) (mul_nonneg hx.1.le (abs_nonneg _))) (abs_nonneg _)
  have hRemainder : ‖L - Q‖ ≤ 2 * (R * (B * E)) :=
    norm_rhOriginMatchingCoefficient_sub_residue_le ha hx.1.le hR hR₁ (mul_nonneg hB.le hE)
      hA hDet (fun z hz hs => hErr x hx.1 hxR z hz hs d)
  rw [hC.coefficient_unique hΦ]
  change ‖C₁ - C₀ - Q‖ ≤ _
  calc
    _ ≤ ‖C₁ - C₀ - L‖ + ‖L - Q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K * matchingRate a x ^ 2 + 2 * (R * (B * E)) := add_le_add hLinear hRemainder
    _ = _ := by change _ = K * matchingRate a x ^ 2 + (2 * R * B) * E; ring

end PainleveOrthogonalSymplectic
