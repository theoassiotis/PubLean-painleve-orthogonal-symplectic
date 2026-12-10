module

public import PainleveOrthogonalSymplectic.RHMatchingGlobalAnalytic
public import PainleveOrthogonalSymplectic.RHModelGlobal
public import PainleveOrthogonalSymplectic.RHModelRealSymmetry
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Operator.Banach

/-! Real analyticity on the positive axis of the actual first model coefficient
and the scalar obtained from it by formula (10). -/

open ContinuousLinearMap Filter Metric Set
open scoped Matrix Matrix.Norms.Operator Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private theorem analyticAt_apply_realCLM {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : ℝ → E →L[ℝ] F} {v : ℝ → E} {x : ℝ}
    (hP : AnalyticAt ℝ P x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun y => P y (v y)) x :=
  (((ContinuousLinearMap.apply ℝ F).flip).analyticAt_bilinear (P x, v x)).comp₂ hP hv

variable {T : ℝ} [Fact (0 < T)]

/-- The canonical error on the circle is analytic at every invertible time. -/
theorem analyticAt_matrixCircleTimeError_of_bijective
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : AnalyticAt ℝ Δ x) (hBij : Function.Bijective (matrixCircleEquationOperator (Δ x))) :
    AnalyticAt ℝ (fun y => matrixCircleTimeError (Δ y)) x := by
  let P := fun y => matrixCircleRealSmallNormOperator (Δ y)
  have hP : AnalyticAt ℝ P x := by
    simpa only [P, Function.comp_def, matrixCircleRealSmallNormOperatorJetCLM_apply] using
      (matrixCircleRealSmallNormOperatorJetCLM.analyticAt (Δ x)).comp hΔ
  obtain ⟨u, hu⟩ : IsUnit (1 - P x) := ContinuousLinearMap.isUnit_iff_bijective.mpr hBij
  have hInv : AnalyticAt ℝ (Ring.inverse : (MatrixCircleL2 (Fin 2) T →L[ℝ]
      MatrixCircleL2 (Fin 2) T) → _) (1 - P x) := hu ▸ analyticAt_inverse (𝕜 := ℝ) u
  have hDiff : AnalyticAt ℝ (fun y => 1 - P y) x := analyticAt_const.sub hP
  have hR : AnalyticAt ℝ (fun y => Ring.inverse (1 - P y)) x :=
    hInv.comp (f := fun y : ℝ => 1 - P y) (x := x) hDiff
  have hB := analyticAt_apply_realCLM hP (analyticAt_const (v := matrixCircleIdentity (Fin 2) T))
  exact analyticAt_apply_realCLM hR hB

/-- The actual circle density is analytic at each time where its equation is invertible. -/
theorem analyticAt_matrixCircleTimeDensity_of_bijective
    {Δ : ℝ → MatrixCircleLInf (Fin 2) T} {x : ℝ}
    (hΔ : AnalyticAt ℝ Δ x) (hBij : Function.Bijective (matrixCircleEquationOperator (Δ x))) :
    AnalyticAt ℝ (fun y => matrixCircleTimeDensity (Δ y)) x := by
  let L : MatrixCircleLInf (Fin 2) T →L[ℝ]
      (MatrixCircleL2 (Fin 2) T →L[ℝ] MatrixCircleL2 (Fin 2) T) :=
    (ContinuousLinearMap.restrictScalarsL ℂ _ _ ℝ ℝ).comp
      (matrixCircleRightJumpCLM.restrictScalars ℝ)
  exact analyticAt_apply_realCLM ((L.analyticAt (Δ x)).comp hΔ)
    (analyticAt_const.add (analyticAt_matrixCircleTimeError_of_bijective hΔ hBij))

/-- The actual first coefficient of RHP 2.1 is real analytic on the positive axis. -/
theorem exists_modelRH_coefficient_analytic {a : ℝ} (ha : -1 < a) :
    ∃ C : ℝ → RHMatrix, AnalyticOnNhd ℝ C (Ioi 0) ∧
      ∀ x > 0, ∃ Ψ : ℂ → RHMatrix, ModelRH a x Ψ (C x) := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  obtain ⟨A, hA, hAdet, hAMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  let R : ℝ := 1 / 2
  have hR : 0 < R := by norm_num [R]
  have hR₁ : R < 1 := by norm_num [R]
  obtain ⟨Δ, hRep⟩ := exists_matrixCircleMatchingDefectFamily (T := 2 * Real.pi) ha hR hR₁ hA
  have hD := analyticOnNhd_matrixCircleLInf_actualMatchingDefect ha hR hR₁ hA hRep
  have hBij := matchingCircleEquationOperator_bijective ha hR hR₁ hA hAdet hAMatch Δ hRep
  refine ⟨fun x => matrixCircleTimeCoefficient R (Δ x) + besselZeroFirstCoefficient a, ?_, ?_⟩
  · intro x hx
    have hE := analyticAt_matrixCircleTimeDensity_of_bijective (hD x hx) (hBij x hx)
    let L := (matrixCircleCoefficientOpCLM (T := 2 * Real.pi) R).restrictScalars ℝ
    have hL : AnalyticAt ℝ (fun y => L (matrixCircleTimeDensity (Δ y))) x :=
      (L.analyticAt (matrixCircleTimeDensity (Δ x))).comp
        (f := fun y : ℝ => matrixCircleTimeDensity (Δ y)) (x := x) hE
    exact hL.add analyticAt_const
  · exact exists_modelRH_of_matching_defect ha hR hR₁ hA hAdet hAMatch Δ hRep

/-- The real scalar prescribed by the actual model coefficients in (10)
exists and is real analytic on all positive times. -/
theorem exists_analyticModelSigma {a : ℝ} (ha : -1 < a) :
    ∃ σ : ℝ → ℝ, IsModelSigma a σ ∧ AnalyticOnNhd ℝ σ (Ioi 0) := by
  obtain ⟨C, hC, hModel⟩ := exists_modelRH_coefficient_analytic ha
  refine ⟨fun x => rhModelSigmaValue a x (C x), isModelSigma_of_modelCoefficients hModel, ?_⟩
  intro x hx
  let L : RHMatrix →L[ℝ] ℝ := Complex.reCLM.comp
    ((Complex.I • rhEntryCLM 0 1).restrictScalars ℝ)
  have hV : AnalyticAt ℝ (fun y => (rhModelV (C y)).re) x :=
    (L.analyticAt (C x)).comp (hC x hx)
  exact ((hV.neg.div_const.add (analyticAt_const (v := (1 - 4 * a ^ 2) / 16))).sub analyticAt_id)

/-- Formula (10) determines the scalar uniquely throughout positive time. -/
theorem IsModelSigma.eqOn {a : ℝ} {σ τ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (hτ : IsModelSigma a τ) : EqOn σ τ (Ioi 0) := by
  intro x hx
  obtain ⟨Ψ, C, hΨ, hC⟩ := hσ x hx
  obtain ⟨Φ, D, hΦ, hD⟩ := hτ x hx
  rw [← hΨ.coefficient_unique hΦ] at hD
  exact Complex.ofReal_injective (hC.trans hD.symm)

/-- Every scalar satisfying the exact model formula is real analytic on the
positive axis. -/
theorem IsModelSigma.analyticOnNhd {a : ℝ} {σ : ℝ → ℝ} (hσ : IsModelSigma a σ)
    (ha : -1 < a) : AnalyticOnNhd ℝ σ (Ioi 0) := by
  obtain ⟨τ, hτ, hAnalytic⟩ := exists_analyticModelSigma ha
  intro x hx
  apply (hAnalytic x hx).congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact hτ.eqOn hσ hy

end PainleveOrthogonalSymplectic
