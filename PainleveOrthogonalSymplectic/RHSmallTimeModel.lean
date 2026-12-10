module

public import PainleveOrthogonalSymplectic.RHMatchingAngular
public import PainleveOrthogonalSymplectic.RHUnitCircleError
public import PainleveOrthogonalSymplectic.BesselZeroModelRH
import Mathlib.Tactic

/-! Ordinary small-time matching for the model RHP, including the
circle-to-rays reconstruction. -/

open Complex Filter Set MeasureTheory Metric
open scoped Topology Matrix Matrix.Norms.Operator

@[expose] public section

namespace PainleveOrthogonalSymplectic
noncomputable section

private theorem circleRadialPoint_eq_mul_unit {T R : ℝ} (t : AddCircle T) :
    circleRadialPoint R t = (R : ℂ) * circleRadialPoint 1 t := by
  simp [circleRadialPoint]

private theorem matrixCircleCoefficient_scale {T R : ℝ} [Fact (0 < T)]
    (e : MatrixCircleL2 (Fin 2) T) :
    matrixCircleCauchyCoefficientCLM (Fin 2) T R e =
      (R : ℂ) • matrixCircleCauchyCoefficientCLM (Fin 2) T 1 e := by
  ext i j
  simp only [Pi.smul_apply, smul_eq_mul, matrixCircleCauchyCoefficientCLM_apply,
    circleCauchyCoefficientCLM_apply, ← integral_const_mul]
  congr 1
  funext t
  rw [circleRadialPoint_eq_mul_unit (R := R)]
  ring

set_option maxHeartbeats 600000 in
/-- The actual small-time error has ordinary boundary values and the first
contour coefficient differs from its linear term by the square of the matching rate. -/
theorem exists_localTheta_ordinaryCircleError_coefficient {T : ℝ} [Fact (0 < T)]
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) (hAdet : ∀ z ∈ ball 0 1, (A z).det = 1) :
    ∃ K > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ (inside outside : ℂ → RHMatrix) (C₁ : RHMatrix),
      let linear : RHMatrix := fun i j => clockwiseCircleCoefficient R (fun z => (rhMatchingExtension A a x z - 1) i j)
      RHCircleErrorData R (rhMatchingExtension A a x) inside outside C₁ ∧
      ‖C₁ - linear‖ ≤ K * matchingRate a x ^ 2 := by
  obtain ⟨B, hB, hExist⟩ := exists_norm_localThetaCircleError (T := T) ha hR hR₁ hA hAdet
  let Id := matrixCircleIdentity (Fin 2) T
  refine ⟨16 * R * (1 + ‖Id‖) * B ^ 2, by positivity, ?_⟩
  have hT : Tendsto (fun x => B * matchingRate a x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_matchingRate_zero ha).const_mul B
  filter_upwards [self_mem_nhdsWithin, hExist,
    hT.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with x hx hExist hT
  have hx' : 0 < x := hx
  obtain ⟨Δ, hΔ, hRate, hSmall, _⟩ := hExist
  let D : ℂ → RHMatrix := fun z => rhMatchingExtension A a x ((R : ℂ) * z) - 1
  have hNorm (z : ℂ) (hz : ‖z‖ = 1) : ‖(R : ℂ) * z‖ = R := by simp [hz, abs_of_pos hR]
  have hCircle (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1) : (R : ℂ) * z ∈ ball (0 : ℂ) 1 ∩ {z | z ≠ 0} := by
    have hN := hNorm z (mem_sphere_zero_iff_norm.mp hz)
    exact ⟨by rw [mem_ball, dist_zero_right, hN]; exact hR₁,
      norm_pos_iff.mp (by rw [hN]; exact hR)⟩
  have hD : ContinuousOn D (sphere 0 1) :=
    (((analyticOnNhd_rhMatchingExtension ha hx'.le hA).continuousOn).comp
      (continuous_const.mul continuous_id).continuousOn hCircle).sub continuousOn_const
  have hRep (i j : Fin 2) : (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => D (circleRadialPoint 1 t) i j := by
    apply (hΔ i j).trans
    simpa only [D, ← circleRadialPoint_eq_mul_unit (R := R)] using
      (relativeCircleJump_ae_eq_rhMatchingExtension_entry (T := T) ha hx'.le hR hR₁ hA i j)
  obtain ⟨L, hL, hLip⟩ := exists_rhMatchingDefect_angularShift_le (T := T) ha hx'.le hR hR₁ hA
  have hLip' : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ (i j : Fin 2) (s : AddCircle T),
      ‖D (circleRadialPoint 1 (s + circleAngularShift T t)) i j - D (circleRadialPoint 1 s) i j‖ ≤ L * t := by
    simpa only [D, ← circleRadialPoint_eq_mul_unit (R := R)] using hLip
  obtain ⟨u, hu, inside, outside, hOrd⟩ := exists_unitCircleErrorData_of_lipschitz Δ hSmall D hD hRep hL hLip'
  have hJ : (fun z : ℂ => 1 + D (z / (R : ℂ))) = rhMatchingExtension A a x := by
    funext z
    have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    change 1 + (rhMatchingExtension A a x ((R : ℂ) * (z / (R : ℂ))) - 1) = _
    rw [mul_div_cancel₀ _ hR']
    abel
  have h := hOrd.rescale hR
  rw [hJ] at h
  let M := matrixCircleRightJump Δ
  let C := matrixCircleCauchyCoefficientCLM (Fin 2) T R
  have hRad : rhCircleError R Δ u := ⟨hu, matrixCircleSmallNorm_boundaryJump Δ hu,
    matrixCircleSmallNorm_boundaryLimits hR Δ hu⟩
  have hHalf : 2 * ‖Δ‖ ≤ (1 / 2 : ℝ) := by linarith [show B * matchingRate a x < 1 / 4 from hT]
  have hMain := norm_matrixCircleCoefficient_sub_linear_le hR hHalf hRad
  have he (i j : Fin 2) : (M Id i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j := by
    filter_upwards [coeFn_matrixCircleRightJump Δ Id i j,
      ae_all_iff.mpr (fun k : Fin 2 => coeFn_matrixCircleIdentity (T := T) i k),
      hΔ i j, relativeCircleJump_ae_eq_rhMatchingExtension_entry (T := T) ha hx'.le hR hR₁ hA i j]
      with t hm hid hDelta ht
    rw [← ht, ← hDelta, hm, Fin.sum_univ_two, hid 0, hid 1]
    fin_cases i <;> simp
  have hLinear : C (M Id) =
      (fun i j => clockwiseCircleCoefficient R (fun z => (rhMatchingExtension A a x z - 1) i j)) := by
    ext i j
    rw [show C (M Id) i j = circleCauchyCoefficientCLM T R (M Id i j) from
      matrixCircleCauchyCoefficientCLM_apply R (M Id) i j]
    exact circleCauchyCoefficientCLM_eq_contour hR _ _ (he i j)
  refine ⟨fun z => inside (z / (R : ℂ)), fun z => outside (z / (R : ℂ)), C (M (Id + u)), ?_, ?_⟩
  · rw [show C (M (Id + u)) = _ from matrixCircleCoefficient_scale _]
    exact h
  · change @norm RHMatrix _ (C (M (Id + u)) - (fun i j =>
      clockwiseCircleCoefficient R (fun z => (rhMatchingExtension A a x z - 1) i j))) ≤ _
    rw [← hLinear]
    exact hMain.trans (by
      have hp : ‖Δ‖ ^ 2 ≤ (B * matchingRate a x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hRate 2
      calc
        _ ≤ 16 * R * ‖Id‖ * (B * matchingRate a x) ^ 2 := mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ 16 * R * (1 + ‖Id‖) * (B * matchingRate a x) ^ 2 := by gcongr; linarith
        _ = _ := by ring)

theorem eventually_exists_localTheta_ordinaryCircleError {T : ℝ} [Fact (0 < T)]
    {a R : ℝ} {A : ℂ → RHMatrix} (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) (hAdet : ∀ z ∈ ball 0 1, (A z).det = 1) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ (inside outside : ℂ → RHMatrix) (C₁ : RHMatrix),
      RHCircleErrorData R (rhMatchingExtension A a x) inside outside C₁ := by
  obtain ⟨_, _, h⟩ := exists_localTheta_ordinaryCircleError_coefficient (T := T) ha hR hR₁ hA hAdet
  filter_upwards [h] with x hx
  obtain ⟨inside, outside, C₁, h, _⟩ := hx
  exact ⟨inside, outside, C₁, h⟩

/-- The actual first coefficient is the zero-time coefficient plus the
linear contour term, up to the square of the matching rate. -/
theorem exists_modelRH_small_time_coefficient_of_zero {a R : ℝ} {C₀ : RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) (hΘ : ModelRH a 0 (besselZeroModel a) C₀) :
    ∃ A : ℂ → RHMatrix, AnalyticOnNhd ℂ A (ball 0 1) ∧ (∀ z ∈ ball 0 1, (A z).det = 1) ∧
      EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane) ∧
      ∃ K > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ C₁,
        let linear : RHMatrix := fun i j => clockwiseCircleCoefficient R (fun z => (rhMatchingExtension A a x z - 1) i j)
        ModelRH a x Ψ C₁ ∧ ‖C₁ - C₀ - linear‖ ≤ K * matchingRate a x ^ 2 := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  obtain ⟨A, hA, hAdet, hAMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  obtain ⟨K, hK, hExist⟩ := exists_localTheta_ordinaryCircleError_coefficient (T := 2 * Real.pi) ha hR hR₁ hA hAdet
  refine ⟨A, hA, hAdet, hAMatch, K, hK, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hExist] with x hx hExist
  obtain ⟨inside, outside, C, hE, hBound⟩ := hExist
  have hx' : 0 < x := hx
  have hInBall {z : ℂ} (hz : ‖z‖ = R) : z ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball, dist_zero_right, hz] using hR₁
  have hDet (z : ℂ) (hz : ‖z‖ = R) : (rhMatchingExtension A a x z).det = 1 :=
    det_rhMatchingExtension ha hx'.le hA hAdet (hInBall hz)
      (norm_pos_iff.mp (by simpa [hz] using hR))
  have hEq (z : ℂ) (hz : z ∈ rhDomain) (hzR : ‖z‖ = R) :
      rhMatchingExtension A a x z = rhQuotient (A z * rhOriginFactor a x z) (besselZeroModel a z) := by
    rw [besselZeroModel, ite_eq_left hz]
    exact rhMatchingExtension_eq_besselQuotient ha hx'.le hA hAMatch ⟨hInBall hzR, slit_of_mem_rhDomain hz⟩
  refine ⟨_, _, modelRH_of_matching_circle ha hx'.le hR hR₁ hΘ hA hAdet hE hDet hEq, ?_⟩
  simpa only [add_sub_cancel_right] using hBound



 
theorem eventually_exists_modelRH_small_time_of_zero {a : ℝ} {C₀ : RHMatrix}
    (ha : -1 < a) (hΘ : ModelRH a 0 (besselZeroModel a) C₀) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ C₁, ModelRH a x Ψ C₁ := by
  obtain ⟨_, _, _, _, _, _, h⟩ := exists_modelRH_small_time_coefficient_of_zero
    (R := 1 / 2) ha (by norm_num) (by norm_num) hΘ
  filter_upwards [h] with x hx
  obtain ⟨Ψ, C₁, hRH, _⟩ := hx
  exact ⟨Ψ, C₁, hRH⟩

/-- The uniform exterior Bessel expansion (34) is the only remaining
external premise for small positive-time existence by circle matching. -/
theorem eventually_exists_modelRH_small_time_of_bessel_expansion {a : ℝ}
    (ha : -1 < a) (C₀ : RHMatrix)
    (hInfinity : ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z ∈ rhDomain, R ≤ ‖z‖ →
      ‖besselThetaModel a z * rhInfinityNormalizer z - 1 - z⁻¹ • C₀‖ ≤ C / ‖z‖ ^ 2) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ C₁, ModelRH a x Ψ C₁ :=
  eventually_exists_modelRH_small_time_of_zero ha (besselZeroModel_modelRH_of_expansion ha C₀ hInfinity)

theorem eventually_exists_modelRH_small_time_of_expansion34 {a : ℝ}
    (ha : -1 < a) (h34 : BesselZeroUniformExpansion a) :
    ∀ᶠ x in 𝓝[>] (0 : ℝ), ∃ Ψ C₁, ModelRH a x Ψ C₁ :=
  eventually_exists_modelRH_small_time_of_bessel_expansion ha (besselZeroFirstCoefficient a) h34

end
end PainleveOrthogonalSymplectic
