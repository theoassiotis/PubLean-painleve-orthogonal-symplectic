module

public import PainleveOrthogonalSymplectic.RHCircleFredholm
public import PainleveOrthogonalSymplectic.RHCircleFredholmRegularity
public import PainleveOrthogonalSymplectic.RHCircleFredholmReconstruction
public import PainleveOrthogonalSymplectic.RHCircleSpectralEvaluation
public import PainleveOrthogonalSymplectic.RHMatchingGlobalTime
public import PainleveOrthogonalSymplectic.RHMatchingHigherCoefficient
public import PainleveOrthogonalSymplectic.RHModelAtInfinityZero
import all PainleveOrthogonalSymplectic.CircleCauchy
import all PainleveOrthogonalSymplectic.RHModelFromCircle
import all PainleveOrthogonalSymplectic.RHSmallTimeModel
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Tactic

/-! Global solvability of RHP 2.1 through the clockwise matching circle.
The Fredholm index continues from the small-time Neumann inverse, and a
homogeneous solution reconstructs to the original three-ray vanishing problem. -/

open Complex ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

open private circleRadialPoint_eq_mul_unit matrixCircleCoefficient_scale
  from PainleveOrthogonalSymplectic.RHSmallTimeModel

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

private def matchingCircleContinuousDefect {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) : C(AddCircle T, RHMatrix) :=
  ⟨fun t => rhMatchingExtension A a x (circleRadialPoint R t) - 1,
    (continuous_rhMatchingExtension_circle ha hx hR hR₁ hA).sub continuous_const⟩

private theorem matchingCircleSymbol_eq_of_ae {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) {Δ : MatrixCircleLInf (Fin 2) T}
    (hRep : ∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    matrixCircleSymbol (Fin 2) T (rhCircleSymbol (matchingCircleContinuousDefect ha hx hR hR₁ hA)) = Δ := by
  funext i j
  apply Lp.ext
  exact (coeFn_matrixCircleSymbol (Fin 2) T _ i j).trans (hRep i j).symm

private theorem matchingCircleDefect_angular_ae {a x R : ℝ} {A : ℂ → RHMatrix}
    {Δ : MatrixCircleLInf (Fin 2) T}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1))
    (hRep : ∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    ∃ L ≥ 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, ∀ᵐ s ∂(@AddCircle.haarAddCircle T _),
      ‖Δ i j (s + circleAngularShift T t) - Δ i j s‖ ≤ L * t := by
  obtain ⟨L, hL, hLip⟩ := exists_rhMatchingDefect_angularShift_le (T := T) ha hx hR hR₁ hA
  exact ⟨L, hL, matrixCircle_ae_angular_lipschitz_of_representative Δ _ hRep hLip⟩

private theorem matchingCircleDefect_continuousOn_unit {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) :
    ContinuousOn (fun z => rhMatchingExtension A a x ((R : ℂ) * z) - 1) (sphere 0 1) := by
  refine (((analyticOnNhd_rhMatchingExtension ha hx hA).continuousOn).comp
    (continuous_const.mul continuous_id).continuousOn ?_).sub continuousOn_const
  intro z hz
  have hn : ‖(R : ℂ) * z‖ = R := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, mem_sphere_zero_iff_norm.mp hz, mul_one]
  change (R : ℂ) * z ∈ ball 0 1 ∩ {z | z ≠ 0}
  exact ⟨by rwa [mem_ball, dist_zero_right, hn], norm_pos_iff.mp (by rwa [hn])⟩

private theorem matchingCircle_jump_on_domain {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1))
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane))
    {z : ℂ} (hz : z ∈ rhDomain) (hzR : ‖z‖ = R) :
    rhMatchingExtension A a x z = rhQuotient (A z * rhOriginFactor a x z) (besselZeroModel a z) := by
  rw [besselZeroModel, ite_eq_left hz]
  exact rhMatchingExtension_eq_besselQuotient ha hx hA hAMatch
    ⟨by rwa [mem_ball, dist_zero_right, hzR], slit_of_mem_rhDomain hz⟩

private theorem matchingCircleError_homogeneous_eq_zero {a x R : ℝ} {A : ℂ → RHMatrix} {C₀ : RHMatrix}
    (ha : -1 < a) (hx : 0 < x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) (hAdet : ∀ z ∈ ball 0 1, (A z).det = 1)
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane))
    (hΘ : ModelRH a 0 (besselZeroModel a) C₀) (Δ : MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j)
    (u : MatrixCircleL2 (Fin 2) T)
    (hu : u = matrixCircleCauchyMinus (Fin 2) T (matrixCircleRightJump Δ u))
    (hDeriv : ∀ i j, Summable (fun n : ℤ => ((n.natAbs : ℝ) *
      ‖fourierCoeff (matrixCircleRightJump Δ u i j) n‖) ^ 2)) : u = 0 := by
  let D : ℂ → RHMatrix := fun z => rhMatchingExtension A a x ((R : ℂ) * z) - 1
  let e := matrixCircleRightJump Δ u
  let inside : ℂ → RHMatrix := fun z i j => unitLaurentInterior (fourierCoeff (e i j)) z
  let outside : ℂ → RHMatrix := fun z i j => unitLaurentExterior (fourierCoeff (e i j)) z
  have hRep' (i j : Fin 2) : (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => D (circleRadialPoint 1 t) i j := by
    simpa only [D, ← circleRadialPoint_eq_mul_unit (R := R)] using hRep i j
  have hOrd : RHCircleHomogeneousErrorData 1 (fun z => 1 + D z) inside outside :=
    unitCircleHomogeneousErrorData_of_weighted_solution Δ u hu D
      (matchingCircleDefect_continuousOn_unit ha hx.le hR hR₁ hA) hRep' hDeriv
  have hSym (z : ℂ) : 1 + D z = rhMatchingExtension A a x ((R : ℂ) * z) := by
    dsimp only [D]
    abel
  simp only [hSym] at hOrd
  have hZero := (hOrd.rescale_physical hR).eq_zero_of_matching_circle ha hx hR hR₁ hΘ hA hAdet
    (fun _ hz hzR => matchingCircle_jump_on_domain ha hx.le hR₁ hA hAMatch hz hzR)
  have hInside (w : ℂ) (hw : ‖w‖ = 1) : inside w = 0 := by
    have hn : ‖(R : ℂ) * w‖ = R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le, hw, mul_one]
    have h := hZero.1 (show (R : ℂ) * w ∈ {z : ℂ | ‖z‖ ≤ R} from hn.le)
    simpa only [mul_div_cancel_left₀ w (Complex.ofReal_ne_zero.mpr hR.ne'), Pi.zero_apply] using h
  funext i j
  apply Lp.ext
  have he : u i j = circleCauchyMinus T (e i j) := by
    simpa only [e, matrixCircleCauchyMinus_apply] using congrFun (congrFun hu i) j
  rw [he]
  have hRepU := ae_circleCauchyMinus_eq_unitLaurentInterior (e i j)
    (summable_norm_fourierCoeff_of_weighted_derivative (e i j) (hDeriv i j))
  filter_upwards [hRepU, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := @AddCircle.haarAddCircle T _)] with t ht h0
  have hn : ‖circleRadialPoint 1 t‖ = 1 := by simpa only [abs_one] using norm_circleRadialPoint 1 t
  change circleCauchyMinus T (e i j) t = (0 : CircleL2 T) t
  exact ht.trans ((congrFun (congrFun (hInside _ hn) i) j).trans h0.symm)

private theorem matchingCircleError_parametrix {a x R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hx : 0 ≤ x) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) (hAdet : ∀ z ∈ ball 0 1, (A z).det = 1)
    (Δ : MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ i j, (Δ i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    let E := matrixCircleEquationOperator Δ
    ∃ B : MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T,
      IsCompactOperator (1 - B.comp E : MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) ∧
      IsCompactOperator (1 - E.comp B : MatrixCircleL2 (Fin 2) T →L[ℂ] MatrixCircleL2 (Fin 2) T) ∧
      E.IsFredholm := by
  let D := matchingCircleContinuousDefect (T := T) ha hx hR hR₁ hA
  have hDet (t : AddCircle T) : (1 + D t).det = 1 := by
    have hD : 1 + D t = rhMatchingExtension A a x (circleRadialPoint R t) := by
      change 1 + (rhMatchingExtension A a x (circleRadialPoint R t) - 1) = _
      abel
    rw [hD]
    exact det_rhMatchingExtension_circle ha hx hR hR₁ hA hAdet t
  have h := matrixCircleSmallNormOperator_parametrix_of_det_one D hDet
  rw [show matrixCircleSymbol (Fin 2) T (rhCircleSymbol D) = Δ from
    matchingCircleSymbol_eq_of_ae ha hx hR hR₁ hA hRep] at h
  exact h

private theorem matchingCircleError_rightHandSide_iff (Δ : MatrixCircleLInf (Fin 2) T)
    (u : MatrixCircleL2 (Fin 2) T) :
    matrixCircleEquationOperator Δ u = matrixCircleSmallNormOperator Δ (matrixCircleIdentity (Fin 2) T) ↔
      u = matrixCircleCauchyMinus (Fin 2) T (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + u)) := by
  change u - matrixCircleSmallNormOperator Δ u = _ ↔ _
  rw [sub_eq_iff_eq_add, ← map_add]
  simp only [matrixCircleSmallNormOperator, ContinuousLinearMap.comp_apply]

/-- Invertibility on the matching circle holds at every positive time. The
continuous symbols supply actual compact parametrices over the entire
positive axis, with winding-free continuation from the small-time inverse. -/
theorem matchingCircleEquationOperator_bijective {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) (hAdet : ∀ z ∈ ball 0 1, (A z).det = 1)
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane))
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    ∀ x > 0, Function.Bijective (matrixCircleEquationOperator (Δ x)) := by
  let E := fun x => matrixCircleEquationOperator (Δ x)
  have hcontΔ := continuousOn_matrixCircleLInf_actualMatchingDefect ha hR hR₁ hA hRep
  have hCont : ContinuousOn E (Ioi 0) := by
    simpa only [E, matrixCircleEquationOperator, matrixCircleSmallNormOperatorCLM_apply, Pi.sub_def] using
      (continuousOn_const.sub ((matrixCircleSmallNormOperatorCLM (T := T)).continuous.comp_continuousOn hcontΔ) :
        ContinuousOn (fun x => 1 - matrixCircleSmallNormOperatorCLM (Δ x)) (Ioi 0))
  have hFred (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : (E x).IsFredholm :=
    (matchingCircleError_parametrix ha hx.le hR hR₁ hA hAdet (Δ x) (hRep x hx)).choose_spec.2.2
  obtain ⟨_, _, hSmall⟩ := exists_norm_localThetaCircleError (T := T) ha hR hR₁ hA hAdet
  have hRef : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x ∧ ‖matrixCircleSmallNormOperator (Δ x)‖ < 1 := by
    filter_upwards [self_mem_nhdsWithin, hSmall] with x hx hs
    obtain ⟨Δ₀, hΔ₀, _, hSmall, _⟩ := hs
    have hEq : Δ x = Δ₀ := by
      funext i j
      apply Lp.ext
      exact (hRep x hx i j).trans (((hΔ₀ i j).trans
        (relativeCircleJump_ae_eq_rhMatchingExtension_entry ha hx.le hR hR₁ hA i j)).symm)
    refine ⟨hx, (norm_matrixCircleSmallNormOperator_le (Δ x)).trans_lt ?_⟩
    simpa [hEq] using hSmall
  obtain ⟨x₀, hx₀, hSmall⟩ := hRef.exists
  have hBij₀ : Function.Bijective (E x₀) :=
    ContinuousLinearMap.isUnit_iff_bijective.mp (Units.oneSub _ hSmall).isUnit
  intro x hx
  refine bijective_of_isFredholm_index_zero (hFred x hx) ?_ ?_
  · exact (index_eq_on_preconnected_fredholm_family (isPreconnected_Ioi (a := (0 : ℝ)))
      hCont hFred hx hx₀).trans (LinearMap.index_of_bijective hBij₀)
  · apply (LinearMap.ker_eq_bot (f := (E x).toLinearMap)).mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    change matrixCircleEquationOperator (Δ x) u = 0 at hu
    have hu' : u = matrixCircleCauchyMinus (Fin 2) T (matrixCircleRightJump (Δ x) u) := by
      change u - matrixCircleSmallNormOperator (Δ x) u = 0 at hu
      simpa only [matrixCircleSmallNormOperator, ContinuousLinearMap.comp_apply] using sub_eq_zero.mp hu
    obtain ⟨B, hLeft, _, _⟩ := matchingCircleError_parametrix ha hx.le hR hR₁ hA hAdet (Δ x) (hRep x hx)
    obtain ⟨L, hL, hLip⟩ := matchingCircleDefect_angular_ae ha hx.le hR hR₁ hA (hRep x hx)
    have hDeriv := summable_weighted_derivative_matrixCircle_homogeneous_density_of_compact_left_parametrix
      (Δ x) u hu B hLeft hL hLip
    exact matchingCircleError_homogeneous_eq_zero ha hx hR hR₁ hA hAdet hAMatch
      (besselZeroModel_modelRH ha) (Δ x) (hRep x hx) u hu' hDeriv

theorem matrixCircleTimeError_equation_of_bijective (Δ : MatrixCircleLInf (Fin 2) T)
    (hBij : Function.Bijective (matrixCircleEquationOperator Δ)) :
    matrixCircleTimeError Δ = matrixCircleCauchyMinus (Fin 2) T
      (matrixCircleRightJump Δ (matrixCircleIdentity (Fin 2) T + matrixCircleTimeError Δ)) := by
  apply (matchingCircleError_rightHandSide_iff Δ _).mp
  let P := matrixCircleRealSmallNormOperator Δ
  have hP : IsUnit (1 - P) := ContinuousLinearMap.isUnit_iff_bijective.mpr hBij
  have hInv := Ring.mul_inverse_cancel (1 - P) hP
  have h := DFunLike.congr_fun hInv (P (matrixCircleIdentity (Fin 2) T))
  exact h

/-- At every invertible time the same canonical resolvent varies smoothly
with the actual matching defect. -/
theorem contDiffAt_matrixCircleTimeError_of_bijective
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {x : ℝ} {n : ℕ∞ω}
    (hΔ : ContDiffAt ℝ n Δ x) (hBij : Function.Bijective (matrixCircleEquationOperator (Δ x))) :
    ContDiffAt ℝ n (fun y => matrixCircleTimeError (Δ y)) x := by
  let P := fun y => matrixCircleRealSmallNormOperator (Δ y)
  have hP : ContDiffAt ℝ n P x := by
    simpa only [P, Function.comp_def, matrixCircleRealSmallNormOperatorJetCLM_apply] using
      matrixCircleRealSmallNormOperatorJetCLM.contDiff.contDiffAt.comp x hΔ
  obtain ⟨u, hu⟩ : IsUnit (1 - P x) := ContinuousLinearMap.isUnit_iff_bijective.mpr hBij
  have hInv : ContDiffAt ℝ n (Ring.inverse : (MatrixCircleL2 (Fin 2) T →L[ℝ]
      MatrixCircleL2 (Fin 2) T) → _) (1 - P x) := hu ▸ contDiffAt_ringInverse ℝ u
  have hR := hInv.comp x (contDiffAt_const.sub hP)
  have hB := hP.clm_apply (contDiffAt_const (c := matrixCircleIdentity (Fin 2) T))
  exact hR.clm_apply hB

theorem contDiffAt_matrixCircleTimeDensity_of_bijective
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {x : ℝ} {n : ℕ∞ω}
    (hΔ : ContDiffAt ℝ n Δ x) (hBij : Function.Bijective (matrixCircleEquationOperator (Δ x))) :
    ContDiffAt ℝ n (fun y => matrixCircleTimeDensity (Δ y)) x := by
  let L : MatrixCircleLInf (Fin 2) T →L[ℝ]
      (MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T) :=
    (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp
      (matrixCircleRightJumpCLM.restrictScalars ℝ)
  exact (L.contDiff.contDiffAt.comp x hΔ).clm_apply
    (contDiffAt_const.add (contDiffAt_matrixCircleTimeError_of_bijective hΔ hBij))

/-- Reconstruction with the physical Cauchy evaluation on both sides of the
matching circle. The constant exterior factor is exactly the zero-time model. -/
theorem exists_modelRH_of_matching_defect_with_evaluation {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) (hAdet : ∀ z ∈ ball 0 1, (A z).det = 1)
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane))
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    ∀ x > 0, ∃ Ψ : ℂ → RHMatrix,
      let E := fun z => 1 + rhCircleCauchyEvaluationCLM T R z (matrixCircleTimeDensity (Δ x))
      ModelRH a x Ψ (matrixCircleTimeCoefficient R (Δ x) + besselZeroFirstCoefficient a) ∧
      (∀ z ∈ rhDomain, ‖z‖ < R → Ψ z = E z * (A z * rhOriginFactor a x z)) ∧
      (∀ z ∈ rhDomain, R < ‖z‖ → Ψ z = E z * besselZeroModel a z) := by
  have hBij := matchingCircleEquationOperator_bijective ha hR hR₁ hA hAdet hAMatch Δ hRep
  intro x hx
  let u := matrixCircleTimeError (Δ x)
  let e := matrixCircleRightJump (Δ x) (matrixCircleIdentity (Fin 2) T + u)
  let D : ℂ → RHMatrix := fun z => rhMatchingExtension A a x ((R : ℂ) * z) - 1
  have hu := matrixCircleTimeError_equation_of_bijective (Δ x) (hBij x hx)
  obtain ⟨B, hLeft, _, _⟩ := matchingCircleError_parametrix ha hx.le hR hR₁ hA hAdet (Δ x) (hRep x hx)
  obtain ⟨L, hL, hLip⟩ := matchingCircleDefect_angular_ae ha hx.le hR hR₁ hA (hRep x hx)
  have hDeriv := summable_weighted_derivative_matrixCircleError_density_of_compact_left_parametrix
    (Δ x) u hu B hLeft hL hLip
  have hRep' (i j : Fin 2) : (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => D (circleRadialPoint 1 t) i j := by
    simpa only [D, ← circleRadialPoint_eq_mul_unit (R := R)] using hRep x hx i j
  have hUnit := unitCircleErrorData_of_weighted_solution (Δ x) u hu D
    (matchingCircleDefect_continuousOn_unit ha hx.le hR hR₁ hA) hRep' hDeriv
  have h := hUnit.rescale hR
  have hSym (z : ℂ) : 1 + D (z / (R : ℂ)) = rhMatchingExtension A a x z := by
    dsimp only [D]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]
    abel
  have hSym' : (fun z => 1 + D (z / (R : ℂ))) = rhMatchingExtension A a x := funext hSym
  let inside : ℂ → RHMatrix := fun z i j => (1 : RHMatrix) i j +
    unitLaurentInterior (fourierCoeff (e i j)) (z / (R : ℂ))
  let outside : ℂ → RHMatrix := fun z i j => (1 : RHMatrix) i j +
    unitLaurentExterior (fourierCoeff (e i j)) (z / (R : ℂ))
  change RHCircleErrorData R _ inside outside
    ((R : ℂ) • (matrixCircleCauchyCoefficientCLM (Fin 2) T 1 e : RHMatrix)) at h
  rw [hSym', ← matrixCircleCoefficient_scale (R := R) e] at h
  have hDet (z : ℂ) (hz : ‖z‖ = R) : (rhMatchingExtension A a x z).det = 1 :=
    det_rhMatchingExtension ha hx.le hA hAdet (by rwa [mem_ball, dist_zero_right, hz])
      (norm_pos_iff.mp (by rwa [hz]))
  have hRealModel := modelRH_of_matching_circle ha hx.le hR hR₁ (besselZeroModel_modelRH ha) hA hAdet h hDet
    (fun _ hz hzR => matchingCircle_jump_on_domain ha hx.le hR₁ hA hAMatch hz hzR)
  have hCoeff : matrixCircleTimeCoefficient R (Δ x) = matrixCircleCauchyCoefficientCLM (Fin 2) T R e :=
    matrixCircleTimeCoefficient_eq R (Δ x)
  rw [← hCoeff] at hRealModel
  refine ⟨rhModelCircleGlue R inside outside (fun z => A z * rhOriginFactor a x z) (besselZeroModel a),
    hRealModel, ?_, ?_⟩
  · intro z hz hzR
    dsimp only
    rw [rhModelCircleGlue, ite_eq_left hz, ite_eq_left hzR]
    change _ = (1 + rhCircleCauchyEvaluationCLM T R z e) * (A z * rhOriginFactor a x z)
    rw [rhCircleCauchyEvaluationCLM_eq_rescaled_unitLaurentInterior hR e hDeriv hzR]
    apply congrArg (· * (A z * rhOriginFactor a x z))
    ext i j
    rfl
  · intro z hz hzR
    dsimp only
    rw [rhModelCircleGlue, ite_eq_left hz, ite_eq_right hzR.not_gt]
    change _ = (1 + rhCircleCauchyEvaluationCLM T R z e) * besselZeroModel a z
    rw [rhCircleCauchyEvaluationCLM_eq_rescaled_unitLaurentExterior hR e hDeriv hzR]
    apply congrArg (· * besselZeroModel a z)
    ext i j
    rfl

/-- Reconstruction of the actual global model using its canonical
normalized density. Its coefficient uses the same circle integral as (43). -/
theorem exists_modelRH_of_matching_defect {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) (hAdet : ∀ z ∈ ball 0 1, (A z).det = 1)
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane))
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j) :
    ∀ x > 0, ∃ Ψ : ℂ → RHMatrix,
      ModelRH a x Ψ (matrixCircleTimeCoefficient R (Δ x) + besselZeroFirstCoefficient a) := by
  intro x hx
  obtain ⟨Ψ, hΨ, _, _⟩ := exists_modelRH_of_matching_defect_with_evaluation ha hR hR₁ hA hAdet hAMatch Δ hRep x hx
  exact ⟨Ψ, hΨ⟩

theorem exists_matrixCircleMatchingDefectFamily {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1) (hA : AnalyticOnNhd ℂ A (ball 0 1)) :
    ∃ Δ : ℝ → MatrixCircleLInf (Fin 2) T, ∀ y > 0, ∀ i j,
      (Δ y i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
        fun t => (rhMatchingExtension A a y (circleRadialPoint R t) - 1) i j := by
  let Δ (y : ℝ) : MatrixCircleLInf (Fin 2) T :=
    if hy : 0 ≤ y then matrixCircleSymbol (Fin 2) T
      (rhCircleSymbol (matchingCircleContinuousDefect ha hy hR hR₁ hA)) else 0
  refine ⟨Δ, fun y hy i j => ?_⟩
  rw [show Δ y = _ from dite_eq_left hy.le]
  exact coeFn_matrixCircleSymbol (Fin 2) T _ i j

/-- The actual first coefficient of RHP 2.1 varies smoothly on the whole
positive axis. At small time its derivatives are the ones controlled by (42). -/
theorem exists_modelRH_coefficient_smooth {a : ℝ} (ha : -1 < a) :
    ∃ C : ℝ → RHMatrix, ContDiffOn ℝ ∞ C (Ioi 0) ∧
      ∀ x > 0, ∃ Ψ : ℂ → RHMatrix, ModelRH a x Ψ (C x) := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  obtain ⟨A, hA, hAdet, hAMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  let R : ℝ := 1 / 2
  have hR : 0 < R := by norm_num [R]
  have hR₁ : R < 1 := by norm_num [R]
  obtain ⟨Δ, hRep⟩ := exists_matrixCircleMatchingDefectFamily (T := 2 * Real.pi) ha hR hR₁ hA
  have hD := contDiffOn_matrixCircleLInf_actualMatchingDefect ha hR hR₁ hA hRep
  have hBij := matchingCircleEquationOperator_bijective ha hR hR₁ hA hAdet hAMatch Δ hRep
  refine ⟨fun x => matrixCircleTimeCoefficient R (Δ x) + besselZeroFirstCoefficient a, ?_, ?_⟩
  · intro x hx
    have hΔ := hD.contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hE := contDiffAt_matrixCircleTimeDensity_of_bijective hΔ (hBij x hx)
    exact (((matrixCircleCoefficientOpCLM R).restrictScalars ℝ).contDiff.contDiffAt.comp x hE).add
      contDiffAt_const |>.contDiffWithinAt
  · exact exists_modelRH_of_matching_defect ha hR hR₁ hA hAdet hAMatch Δ hRep

 
theorem modelRH_wellPosed : ModelRHWellPosed := by
  apply modelRHWellPosed_iff_exists.mpr
  intro a ha x hx
  obtain ⟨C, _, hC⟩ := exists_modelRH_coefficient_smooth ha
  obtain ⟨Ψ, hΨ⟩ := hC x hx
  exact ⟨(Ψ, _), hΨ⟩

end PainleveOrthogonalSymplectic
