module

public import PainleveOrthogonalSymplectic.RHMatchingTimeCoefficient
public import PainleveOrthogonalSymplectic.RHSmallTimeModel
public import PainleveOrthogonalSymplectic.BesselKIntegerIntegral

/-! The differentiated literal circle coefficient is the first coefficient
of the reconstructed small-time model at every admissible shape. -/

open Complex Filter Set MeasureTheory Metric
open scoped Topology Matrix Matrix.Norms.Operator ContDiff

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

private theorem coefficient_scale_canonical (R : ℝ) (Δ : MatrixCircleLInf (Fin 2) T) :
    matrixCircleTimeCoefficient R Δ = (R : ℂ) •
      matrixCircleCauchyCoefficientCLM (Fin 2) T 1 (matrixCircleTimeDensity Δ) := by
  rw [matrixCircleTimeCoefficient_eq]
  ext i j
  simp only [Pi.smul_apply, smul_eq_mul, matrixCircleCauchyCoefficientCLM_apply,
    circleCauchyCoefficientCLM_apply, ← integral_const_mul]
  congr 1
  funext t
  simp only [circleRadialPoint, Complex.ofReal_one, one_mul]
  ring

/-- Uniqueness of the shared L² fixed point identifies the ordinary circle
solution's coefficient with the differentiated canonical contour coefficient. -/
theorem exists_ordinaryCircleError_canonical_coefficient {a x R : ℝ} {A : ℂ → RHMatrix}
    {Δ : MatrixCircleLInf (Fin 2) T} (ha : -1 < a) (hx : 0 < x)
    (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (ball 0 1))
    (hsmall : 2 * ‖Δ‖ < 1)
    (hRep : ∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => relativeCircleJump A a x R t i j) :
    ∃ inside outside : ℂ → RHMatrix,
      RHCircleErrorData R (rhMatchingExtension A a x) inside outside
        (matrixCircleTimeCoefficient R Δ) := by
  let D : ℂ → RHMatrix := fun z => rhMatchingExtension A a x ((R : ℂ) * z) - 1
  have hNorm (z : ℂ) (hz : ‖z‖ = 1) : ‖(R : ℂ) * z‖ = R := by simp [hz, abs_of_pos hR]
  have hCircle (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) :
      (R : ℂ) * z ∈ ball (0 : ℂ) 1 ∩ {z | z ≠ 0} := by
    have hn := hNorm z (mem_sphere_zero_iff_norm.mp hz)
    exact ⟨by rw [mem_ball, dist_zero_right, hn]; exact hR₁,
      norm_pos_iff.mp (by rw [hn]; exact hR)⟩
  have hD : ContinuousOn D (sphere 0 1) :=
    (((analyticOnNhd_rhMatchingExtension ha hx.le hA).continuousOn).comp
      (continuous_const.mul continuous_id).continuousOn hCircle).sub continuousOn_const
  have hRad (t : AddCircle T) : circleRadialPoint R t = (R : ℂ) * circleRadialPoint 1 t := by
    simp [circleRadialPoint]
  have hRepD (i j : Fin 2) : (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => D (circleRadialPoint 1 t) i j := by
    apply (hRep i j).trans
    simpa only [D, ← hRad] using relativeCircleJump_ae_eq_rhMatchingExtension_entry
      (T := T) ha hx.le hR hR₁ hA i j
  obtain ⟨L, hL, hLip⟩ := exists_rhMatchingDefect_angularShift_le (T := T) ha hx.le hR hR₁ hA
  have hLipD : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : Fin 2, ∀ s : AddCircle T,
      ‖D (circleRadialPoint 1 (s + circleAngularShift T t)) i j - D (circleRadialPoint 1 s) i j‖ ≤ L * t := by
    simpa only [D, ← hRad] using hLip
  obtain ⟨u, hu, inside, outside, hOrd⟩ :=
    exists_unitCircleErrorData_of_lipschitz Δ hsmall D hD hRepD hL hLipD
  have huEq : u = matrixCircleTimeError Δ := by
    obtain ⟨v, hv, huniq⟩ := existsUnique_matrixCircleSmallNormSolution Δ (by simpa using hsmall)
    exact (huniq u hu).trans (huniq _ (matrixCircleTimeError_equation Δ hsmall)).symm
  rw [huEq] at hOrd
  have hJ : (fun z : ℂ => 1 + D (z / (R : ℂ))) = rhMatchingExtension A a x := by
    funext z
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    change 1 + (rhMatchingExtension A a x ((R : ℂ) * (z / (R : ℂ))) - 1) = _
    rw [mul_div_cancel₀ _ hR']
    abel
  have h := hOrd.rescale hR
  rw [hJ] at h
  have hc : matrixCircleTimeCoefficient R Δ = (R : ℂ) •
      matrixCircleCauchyCoefficientCLM (Fin 2) T 1
        (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError Δ)) := by
    simpa only [matrixCircleTimeDensity] using coefficient_scale_canonical R Δ
  refine ⟨fun z => inside (z / (R : ℂ)), fun z => outside (z / (R : ℂ)), ?_⟩
  rw [hc]
  exact h

/-- Conditional only on the explicit uniform Bessel expansion, the actual
first coefficient of the small-time model is differentiable and its first
time derivative satisfies C·rho(a,1,x). The radius is fixed at one half. -/
theorem exists_smallTimeModel_coefficient_derivative_of_expansion34 {a : ℝ}
    (ha : -1 < a) (h34 : BesselZeroUniformExpansion a) :
    ∃ (C : ℝ → RHMatrix) (K : ℝ), 0 < K ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ : ℂ → RHMatrix,
        ModelRH a x Ψ (C x) ∧ HasDerivAt C (deriv C x) x ∧ ‖deriv C x‖ ≤ K * rho a 1 x := by
  letI : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  let R : ℝ := 1 / 2
  have hR : 0 < R := by norm_num [R]
  have hR₁ : R < 1 := by norm_num [R]
  let C₀ := besselZeroFirstCoefficient a
  have hΘ : ModelRH a 0 (besselZeroModel a) C₀ := besselZeroModel_modelRH_of_expansion ha C₀ h34
  obtain ⟨A, hA, hAdet, hMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  obtain ⟨Δ, B₀, B₁, hB₀, hB₁, hRep, hNorm, hD⟩ :=
    exists_matchingCircleTimeFamily (T := 2 * Real.pi) ha hR hR₁ hA hAdet
  let C : ℝ → RHMatrix := fun x => matrixCircleTimeCoefficient R (Δ x) + C₀
  let K := 16 * R * (1 + ‖matrixCircleIdentity (Fin 2) (2 * Real.pi)‖) * B₁
  refine ⟨C, K, by dsimp [K]; positivity, ?_⟩
  have hT : Tendsto (fun x => B₀ * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul B₀
  have hcap : 0 < min R (Real.exp (-1)) := lt_min hR (Real.exp_pos _)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hcap),
    hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx hxc hsmall
  have hx' : x ∈ Ioo (0 : ℝ) (min R (Real.exp (-1))) := ⟨hx, hxc⟩
  have hxR : x ∈ Ioc (0 : ℝ) R := ⟨hx, hxc.le.trans (min_le_left _ _)⟩
  have hs : 2 * ‖Δ x‖ ≤ 1 / 2 := by linarith [hNorm x hxR]
  have hs' : 2 * ‖Δ x‖ < 1 := by linarith
  obtain ⟨inside, outside, hE⟩ := exists_ordinaryCircleError_canonical_coefficient
    ha hx hR hR₁ hA hs' (hRep x hxR)
  have hInBall {z : ℂ} (hz : ‖z‖ = R) : z ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, dist_zero_right, hz] using hR₁
  have hDet (z : ℂ) (hz : ‖z‖ = R) : (rhMatchingExtension A a x z).det = 1 :=
    det_rhMatchingExtension ha hx.le hA hAdet (hInBall hz)
      (norm_pos_iff.mp (by simpa [hz] using hR))
  have hEq (z : ℂ) (hz : z ∈ rhDomain) (hzR : ‖z‖ = R) :
      rhMatchingExtension A a x z = rhQuotient (A z * rhOriginFactor a x z) (besselZeroModel a z) := by
    rw [besselZeroModel, ite_eq_left hz]
    exact rhMatchingExtension_eq_besselQuotient ha hx.le hA hMatch ⟨hInBall hzR, slit_of_mem_rhDomain hz⟩
  have hModel := modelRH_of_matching_circle ha hx.le hR hR₁ hΘ hA hAdet hE hDet hEq
  have hd := (hD x hx').1
  have hCoeff := hasDerivAt_matrixCircleTimeCoefficient (R := R) hd hs'
  refine ⟨_, hModel, ?_, ?_⟩
  · exact (hCoeff.add_const C₀).differentiableAt.hasDerivAt
  · change ‖deriv (fun y => matrixCircleTimeCoefficient R (Δ y) + C₀) x‖ ≤ _
    rw [deriv_add_const]
    calc
      _ ≤ 16 * |R| * ‖matrixCircleIdentity (Fin 2) (2 * Real.pi)‖ * ‖deriv Δ x‖ :=
        norm_deriv_matrixCircleTimeCoefficient_le hd hs
      _ ≤ 16 * R * (1 + ‖matrixCircleIdentity (Fin 2) (2 * Real.pi)‖) * (B₁ * rho a 1 x) := by
        rw [abs_of_pos hR]
        gcongr
        · exact le_add_of_nonneg_left zero_le_one
        · exact (hD x hx').2
      _ = K * rho a 1 x := by dsimp [K]; ring

/-- The actual small-time model and its first coefficient derivative are
available for the entire shape range of the paper. -/
theorem exists_smallTimeModel_coefficient_derivative {a : ℝ} (ha : -1 < a) :
    ∃ (C : ℝ → RHMatrix) (K : ℝ), 0 < K ∧
      ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ : ℂ → RHMatrix,
        ModelRH a x Ψ (C x) ∧ HasDerivAt C (deriv C x) x ∧ ‖deriv C x‖ ≤ K * rho a 1 x :=
  exists_smallTimeModel_coefficient_derivative_of_expansion34 ha (besselZeroUniformExpansion_all ha)

end PainleveOrthogonalSymplectic
end
