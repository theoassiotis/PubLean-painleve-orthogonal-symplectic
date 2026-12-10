module

public import PainleveOrthogonalSymplectic.RHModelGlobal
public import PainleveOrthogonalSymplectic.RHLaxOriginTime
import all PainleveOrthogonalSymplectic.RHLaxOriginTime
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The time part of the model Lax equation from the physical circle
solutions. Two nested matching radii give overlapping holomorphic formulas
for the scaled logarithmic derivative, including through the rays. -/

open Complex Filter Metric Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

open private hasDerivAt_mul_rhOriginFactor_time from PainleveOrthogonalSymplectic.RHLaxOriginTime

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

variable {T : ℝ} [Fact (0 < T)]

private def timeCircleEvaluation (R : ℝ) (e : ℝ → MatrixCircleL2 (Fin 2) T) (x : ℝ) (z : ℂ) : RHMatrix :=
  1 + rhCircleCauchyEvaluationCLM T R z (e x)

private theorem hasDerivAt_timeCircleEvaluation {R x : ℝ} {e : ℝ → MatrixCircleL2 (Fin 2) T}
    {e' : MatrixCircleL2 (Fin 2) T} (he : HasDerivAt e e' x) (z : ℂ) :
    HasDerivAt (fun y => timeCircleEvaluation R e y z) (rhCircleCauchyEvaluationCLM T R z e') x :=
  ((rhCircleCauchyEvaluationCLM T R z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x he |>.const_add 1

private theorem analyticOnNhd_timeCircleEvaluation {R : ℝ} (hR : 0 < R)
    (e : ℝ → MatrixCircleL2 (Fin 2) T) (x : ℝ) :
    AnalyticOnNhd ℂ (timeCircleEvaluation R e x) (sphere (0 : ℂ) R)ᶜ :=
  analyticOnNhd_const.add (analyticOnNhd_rhCircleCauchyEvaluationCLM hR (e x))

private theorem modelRH_timeCircle_factorizations {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hR₁ : R < 1)
    (hA : AnalyticOnNhd ℂ A (ball 0 1)) (hAdet : ∀ z ∈ ball 0 1, (A z).det = 1)
    (hAMatch : EqOn (besselThetaModel a) (rhLocalTheta A a 0) (ball 0 1 ∩ slitPlane))
    (Δ : ℝ → MatrixCircleLInf (Fin 2) T)
    (hRep : ∀ x > 0, ∀ i j, (Δ x i j : AddCircle T → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun t => (rhMatchingExtension A a x (circleRadialPoint R t) - 1) i j)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hΨ : ∀ x > 0, ModelRH a x (Ψ x) (C x)) :
    let e := fun y => matrixCircleTimeDensity (Δ y)
    ContDiffOn ℝ ∞ e (Ioi 0) ∧
      (∀ x > 0, C x = rhCircleCauchyCoefficientCLM T R (e x) + besselZeroFirstCoefficient a) ∧
      (∀ x > 0, ∀ z ∈ rhDomain, ‖z‖ < R → Ψ x z = (timeCircleEvaluation R e x z * A z) * rhOriginFactor a x z) ∧
      (∀ x > 0, ∀ z ∈ rhDomain, R < ‖z‖ → Ψ x z = timeCircleEvaluation R e x z * besselZeroModel a z) := by
  have hD := contDiffOn_matrixCircleLInf_actualMatchingDefect ha hR hR₁ hA hRep
  have hBij := matchingCircleEquationOperator_bijective ha hR hR₁ hA hAdet hAMatch Δ hRep
  have hSmooth : ContDiffOn ℝ ∞ (fun y => matrixCircleTimeDensity (Δ y)) (Ioi 0) := by
    intro x hx
    exact (contDiffAt_matrixCircleTimeDensity_of_bijective (hD.contDiffAt (isOpen_Ioi.mem_nhds hx))
      (hBij x hx)).contDiffWithinAt
  have hFact := exists_modelRH_of_matching_defect_with_evaluation ha hR hR₁ hA hAdet hAMatch Δ hRep
  refine ⟨hSmooth, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨Φ, hΦ, _, _⟩ := hFact x hx
    rw [(hΨ x hx).coefficient_unique hΦ]
    exact congrArg (fun M : RHMatrix => M + besselZeroFirstCoefficient a)
      ((matrixCircleTimeCoefficient_eq R (Δ x)).trans (rhCircleCauchyCoefficientCLM_eq R _).symm)
  · intro x hx z hz hzR
    obtain ⟨Φ, hΦ, hi, _⟩ := hFact x hx
    rw [(hΨ x hx).function_unique hΦ, hi z hz hzR, ← mul_assoc]
    rfl
  · intro x hx z hz hzR
    obtain ⟨Φ, hΦ, _, ho⟩ := hFact x hx
    rw [(hΨ x hx).function_unique hΦ, ho z hz hzR]
    rfl

private theorem analytic_glue_on_nested_radii {L U : ℂ → RHMatrix} {r R : ℝ} (h : r < R)
    (hL : AnalyticOnNhd ℂ L {z | ‖z‖ < R}) (hU : AnalyticOnNhd ℂ U {z | r < ‖z‖})
    (hMatch : ∀ z ∈ rhDomain, r < ‖z‖ → ‖z‖ < R → L z = U z) :
    ∃ H : ℂ → RHMatrix, Differentiable ℂ H ∧ EqOn H L {z | ‖z‖ < R} ∧ EqOn H U {z | r < ‖z‖} := by
  let s := (r + R) / 2
  have hs : r < s := by dsimp [s]; linarith
  have hs' : s < R := by dsimp [s]; linarith
  let V : Set ℂ := {z | ‖z‖ < R}
  let W : Set ℂ := {z | r < ‖z‖}
  have hV : IsOpen V := isOpen_lt continuous_norm continuous_const
  have hW : IsOpen W := isOpen_lt continuous_const continuous_norm
  have hEq : EqOn L U (V ∩ W) := by
    have hD : EqOn L U ((V ∩ W) ∩ rhDomain) := fun z hz => hMatch z hz.2 hz.1.2 hz.1.1
    exact hD.of_subset_closure (hL.continuousOn.mono inter_subset_left) (hU.continuousOn.mono inter_subset_right)
      inter_subset_left (by simpa only [inter_comm rhDomain] using dense_rhDomain.open_subset_closure_inter (hV.inter hW))
  let H (z : ℂ) := if ‖z‖ < s then L z else U z
  have hHV : EqOn H L V := by
    intro z hz
    by_cases hz' : ‖z‖ < s
    · simp [H, hz']
    · exact (ite_eq_right hz').trans (hEq ⟨hz, hs.trans_le (not_lt.mp hz')⟩).symm
  have hHW : EqOn H U W := by
    intro z hz
    by_cases hz' : ‖z‖ < s
    · exact (ite_eq_left hz').trans (hEq ⟨hz'.trans hs', hz⟩)
    · exact ite_eq_right hz'
  refine ⟨H, fun z => ?_, hHV, hHW⟩
  by_cases hz : z ∈ V
  · refine ((hL z hz).congr ?_).differentiableAt
    filter_upwards [hV.mem_nhds hz] with w hw
    exact (hHV hw).symm
  · have hw : z ∈ W := h.trans_le (not_lt.mp (show ¬ ‖z‖ < R from hz))
    refine ((hU z hw).congr ?_).differentiableAt
    filter_upwards [hW.mem_nhds hw] with w hw
    exact (hHW hw).symm

set_option maxHeartbeats 400000 in
/-- At every positive time the derivative of the actual normalized coefficient
is the conjugated origin residue, and the model satisfies the time Lax equation
on its entire three-ray domain. -/
theorem ModelRH.time_lax_of_family {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix} (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) :
    ∃ Q : RHMatrix, Q.det = 1 ∧ HasDerivAt C (rhSigma3Conjugate Q) x ∧
      ∀ z ∈ rhDomain, HasDerivAt (fun y => Ψ y z) (z⁻¹ • (rhSigma3Conjugate Q * Ψ x z)) x := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  let r : ℝ := 1 / 4
  let R : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hR : 0 < R := by norm_num [R]
  have hrR : r < R := by norm_num [r, R]
  have hR₁ : R < 1 := by norm_num [R]
  have hr₁ := hrR.trans hR₁
  obtain ⟨A, hA, hAdet, hAMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  obtain ⟨Δr, hRepr⟩ := exists_matrixCircleMatchingDefectFamily (T := 2 * Real.pi) ha hr hr₁ hA
  obtain ⟨ΔR, hRepR⟩ := exists_matrixCircleMatchingDefectFamily (T := 2 * Real.pi) ha hR hR₁ hA
  obtain ⟨hSmoothr, hCoeffr, _, hOuter⟩ :=
    modelRH_timeCircle_factorizations ha hr hr₁ hA hAdet hAMatch Δr hRepr hΨ
  obtain ⟨hSmoothR, _, hInner, _⟩ :=
    modelRH_timeCircle_factorizations ha hR hR₁ hA hAdet hAMatch ΔR hRepR hΨ
  let er (y : ℝ) := matrixCircleTimeDensity (Δr y)
  let eR (y : ℝ) := matrixCircleTimeDensity (ΔR y)
  have her : HasDerivAt er (deriv er x) x :=
    ((hSmoothr.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have heR : HasDerivAt eR (deriv eR x) x :=
    ((hSmoothR.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  let Dr := fun z => rhCircleCauchyEvaluationCLM (2 * Real.pi) r z (deriv er x)
  let Br := fun y z => timeCircleEvaluation r er y z
  let B := fun y z => timeCircleEvaluation R eR y z * A z
  let Bx := fun z => rhCircleCauchyEvaluationCLM (2 * Real.pi) R z (deriv eR x) * A z
  let Di := rhOriginScaledTimeExtension a x (B x) Bx
  let Do := fun z => z • rhQuotient (Dr z) (Br x z)
  let Ψx := fun z => deriv (fun y => Ψ y z) x
  have hfacInner (z : ℂ) (hz : z ∈ rhDomain) (hzR : ‖z‖ < R) :
      (fun y => Ψ y z) =ᶠ[𝓝 x] fun y => B y z * rhOriginFactor a y z := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hInner y hy z hz hzR
  have hfacOuter (z : ℂ) (hz : z ∈ rhDomain) (hzr : r < ‖z‖) :
      (fun y => Ψ y z) =ᶠ[𝓝 x] fun y => Br y z * besselZeroModel a z := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hOuter y hy z hz hzr
  have hB (z : ℂ) : HasDerivAt (fun y => B y z) (Bx z) x :=
    (hasDerivAt_timeCircleEvaluation heR z).mul_const (A z)
  have hBr (z : ℂ) : HasDerivAt (fun y => Br y z) (Dr z) x := hasDerivAt_timeCircleEvaluation her z
  have hOuterDeriv (z : ℂ) (hz : z ∈ rhDomain) (hzr : r < ‖z‖) :
      HasDerivAt (fun y => Ψ y z) (Dr z * besselZeroModel a z) x :=
    ((hBr z).mul_const _).congr_of_eventuallyEq (hfacOuter z hz hzr)
  have hDeriv (z : ℂ) (hz : z ∈ rhDomain) : HasDerivAt (fun y => Ψ y z) (Ψx z) x := by
    apply DifferentiableAt.hasDerivAt
    by_cases hzR : ‖z‖ < R
    · exact ((hasDerivAt_mul_rhOriginFactor_time hx (slit_of_mem_rhDomain hz) (hB z)).congr_of_eventuallyEq
        (hfacInner z hz hzR)).differentiableAt
    · exact (hOuterDeriv z hz (hrR.trans_le (not_lt.mp hzR))).differentiableAt
  have hIEq (z : ℂ) (hz : z ∈ rhDomain) (hzR : ‖z‖ < R) :
      z • rhQuotient (Ψx z) (Ψ x z) = Di z :=
    scaled_rhQuotient_eq_rhOriginScaledTimeExtension (a := a) (x := x) (ξ := z) (Ψ := Ψ)
      (B := B) (Ψx := Ψx) (Bx := Bx) hx hz (hfacInner z hz hzR) (hB z) (hDeriv z hz)
  have hOEq (z : ℂ) (hz : z ∈ rhDomain) (hzr : r < ‖z‖) :
      z • rhQuotient (Ψx z) (Ψ x z) = Do z :=
    scaled_rhQuotient_eq_of_static_right_factor (x := x) (ξ := z) (F := besselZeroModel a z)
      (Ψ := fun y => Ψ y z) (B := fun y => Br y z) (Ψx := Ψx z) (Bx := Dr z)
      ((besselZeroModel_modelRH ha).det_eq_one hz)
      (hfacOuter z hz hzr) (hBr z) (hDeriv z hz)
  have hLess (z : ℂ) (hz : ‖z‖ < R) : z ∈ (sphere (0 : ℂ) R)ᶜ :=
    fun h => hz.ne (mem_sphere_zero_iff_norm.mp h)
  have hMore (z : ℂ) (hz : r < ‖z‖) : z ∈ (sphere (0 : ℂ) r)ᶜ :=
    fun h => hz.ne' (mem_sphere_zero_iff_norm.mp h)
  have hAnalyticB : AnalyticOnNhd ℂ (B x) {z | ‖z‖ < R} := by
    intro z hz
    exact (analyticOnNhd_timeCircleEvaluation hR eR x z (hLess z hz)).mul
      (hA z (by simpa only [mem_ball, dist_zero_right] using (show ‖z‖ < R from hz).trans hR₁))
  have hAnalyticBx : AnalyticOnNhd ℂ Bx {z | ‖z‖ < R} := by
    intro z hz
    exact (analyticOnNhd_rhCircleCauchyEvaluationCLM hR (deriv eR x) z (hLess z hz)).mul
      (hA z (by simpa only [mem_ball, dist_zero_right] using (show ‖z‖ < R from hz).trans hR₁))
  have hAnalyticO : AnalyticOnNhd ℂ Do {z | r < ‖z‖} := by
    intro z hz
    exact analyticAt_id.smul (analyticAt_rhQuotient
      (analyticOnNhd_rhCircleCauchyEvaluationCLM hr (deriv er x) z (hMore z hz))
      (analyticOnNhd_timeCircleEvaluation hr er x z (hMore z hz)))
  obtain ⟨H, hH, hHI, hHO⟩ := analytic_glue_on_nested_radii hrR
    (analyticOnNhd_rhOriginScaledTimeExtension a x hAnalyticB hAnalyticBx) hAnalyticO
    (fun z hz hzr hzR => (hIEq z hz hzR).symm.trans (hOEq z hz hzr))
  have hHEq (z : ℂ) (hz : z ∈ rhDomain) : H z = z • rhQuotient (Ψx z) (Ψ x z) := by
    by_cases hzR : ‖z‖ < R
    · exact (hHI hzR).trans (hIEq z hz hzR).symm
    · have hzr := hrR.trans_le (not_lt.mp hzR)
      exact (hHO hzr).trans (hOEq z hz hzr).symm
  let Q := B x 0 * rhUpper (rhOriginCauchy a x 0)
  have hB₀ : AnalyticAt ℂ (B x) (0 : ℂ) := hAnalyticB 0 (by simpa using hR)
  have hBx₀ : AnalyticAt ℂ Bx (0 : ℂ) := hAnalyticBx 0 (by simpa using hR)
  have hZero := tendsto_scaled_rhQuotient_at_origin hx hR
    (B := B) (Bx := Bx) (Ψx := Ψx)
    (fun z hz => hfacInner z hz.1 (by simpa only [mem_ball, dist_zero_right] using hz.2))
    (fun z _ => hB z) (fun z hz => hDeriv z hz.1) hB₀ hBx₀
  let Cx := rhCircleCauchyCoefficientCLM (2 * Real.pi) r (deriv er x)
  have hC : HasDerivAt C Cx x :=
    ((((rhCircleCauchyCoefficientCLM (2 * Real.pi) r).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x her).add_const
      (besselZeroFirstCoefficient a)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact hCoeffr y hy)
  have hNorm : Tendsto (fun z => z • (Ψx z * rhInfinityNormalizer z))
      (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 Cx) := by
    have hDr := tendsto_rhCircleCauchyEvaluationCLM_firstCoefficient hr (deriv er x)
    rw [Metric.cobounded_eq_cocompact] at hDr
    have hLimit := (hDr.mono_left (inf_le_left : cocompact ℂ ⊓ 𝓟 rhDomain ≤ _)).mul
      (besselZeroModel_modelRH ha).normalized_tendsto
    apply (show Tendsto _ _ (𝓝 Cx) from by simpa only [mul_one] using hLimit).congr'
    have hD : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 rhDomain, z ∈ rhDomain :=
      (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
    have hR' : ∀ᶠ z in cocompact ℂ ⊓ 𝓟 rhDomain, r + 1 ≤ ‖z‖ := by
      apply Filter.Eventually.filter_mono (f₂ := cocompact ℂ) inf_le_left
      rw [← Metric.cobounded_eq_cocompact]
      exact eventually_cobounded_le_norm (r + 1)
    filter_upwards [hD, hR'] with z hz hzR
    have hX := (hDeriv z hz).unique (hOuterDeriv z hz (lt_of_lt_of_le (by linarith) hzR))
    rw [hX, mul_assoc, smul_mul_assoc]
  have hQ : Q.det = 1 := by
    have : (𝓝[rhDomain] (0 : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense_rhDomain 0)
    have hEv : ∀ᶠ z in 𝓝[rhDomain] (0 : ℂ), z ∈ rhDomain := self_mem_nhdsWithin
    have hAt : Tendsto (B x) (𝓝[rhDomain] (0 : ℂ)) (𝓝 (B x 0)) :=
      hB₀.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hDetB := det_origin_prefactor_eq_one (Q := B x 0)
      (hEv.mono fun z hz => (hΨ x hx).det_eq_one hz) (hEv.mono fun z hz => det_rhOriginFactor a x hz.1)
      (by
        filter_upwards [hEv, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hR)] with z hz hzR
        exact hInner x hx z hz (by simpa only [mem_ball, dist_zero_right] using hzR)) hAt
    simp only [Q, Matrix.det_mul, hDetB, det_rhUpper, mul_one]
  exact ⟨Q, hQ, (hΨ x hx).hasDerivAt_time_lax_of_scaled_extension hC hDeriv hH hHEq hZero hNorm⟩

end PainleveOrthogonalSymplectic
