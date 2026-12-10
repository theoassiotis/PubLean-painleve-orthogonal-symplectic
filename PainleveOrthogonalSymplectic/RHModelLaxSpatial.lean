module

public import PainleveOrthogonalSymplectic.RHModelLaxTime
public import PainleveOrthogonalSymplectic.RHZeroBesselSpatial
import all PainleveOrthogonalSymplectic.RHModelLaxTime
import all PainleveOrthogonalSymplectic.CircleCauchyInfinity
import all PainleveOrthogonalSymplectic.RHUnitCircleError
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-! The spatial part of the model Lax equation, obtained from the two
physical circle factorizations and the meromorphic Bessel exterior. -/

open Complex Filter MeasureTheory Metric Set
open scoped Matrix Matrix.Norms.Operator Topology

open private timeCircleEvaluation hasDerivAt_timeCircleEvaluation
  analyticOnNhd_timeCircleEvaluation modelRH_timeCircle_factorizations
  analytic_glue_on_nested_radii from PainleveOrthogonalSymplectic.RHModelLaxTime
open private norm_normalized_circleIntegral_le from PainleveOrthogonalSymplectic.CircleCauchyInfinity
open private norm_rhMatrix_le_twice from PainleveOrthogonalSymplectic.RHUnitCircleError

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- Uniform derivative of the literal exterior Cauchy transform. -/
theorem norm_deriv_clockwiseCircleTransform_le {R : ℝ} (hR : 0 < R)
    {g : ℂ → ℂ} (hg : CircleIntegrable g 0 R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    ‖deriv (clockwiseCircleTransform R g) z‖ ≤
      (4 * R / ‖z‖^2) * circleDensityL1 R g := by
  have hzR : R < ‖z‖ := (by linarith : R < 2 * R).trans_le hz
  have hz' : z ∉ sphere 0 |R| := by
    simpa only [mem_sphere_zero_iff_norm, abs_of_pos hR] using hzR.ne'
  let K (w : ℂ) := (w - z)^(-2 : ℤ) * g w
  have hK : CircleIntegrable K 0 R := by
    simpa only [K, smul_eq_mul] using hg.sub_zpow_smul (-2) hz'
  rw [(hasDerivAt_clockwiseCircleTransform hg hz').deriv, neg_mul, norm_neg]
  refine (norm_normalized_circleIntegral_le hR K).trans ?_
  have hsize : circleDensityL1 R K ≤ (4 / ‖z‖^2) * circleDensityL1 R g := by
    rw [circleDensityL1, circleDensityL1, mul_left_comm, ← intervalIntegral.integral_const_mul
      (4 / ‖z‖^2) (fun θ => ‖g (circleMap 0 R θ)‖)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.two_pi_pos.le)
    apply intervalIntegral.integral_mono_on Real.two_pi_pos.le hK.norm (hg.norm.const_mul _)
    intro θ _
    let w := circleMap 0 R θ
    have hw : ‖w‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR]
    have hd : ‖z‖ / 2 ≤ ‖w - z‖ := by
      have h := norm_sub_norm_le z w
      rw [hw, norm_sub_rev] at h
      linarith
    have hp : 0 < ‖z‖ / 2 := half_pos (hR.trans hzR)
    change ‖(w - z)^(-2 : ℤ) * g w‖ ≤ 4 / ‖z‖^2 * ‖g w‖
    rw [norm_mul, norm_zpow, zpow_neg, zpow_ofNat]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ ((‖z‖ / 2)^2)⁻¹ :=
        inv_le_inv₀ ((sq_pos_of_pos hp).trans_le (pow_le_pow_left₀ hp.le hd 2))
          (sq_pos_of_pos hp) |>.mpr (pow_le_pow_left₀ hp.le hd 2)
      _ = _ := by field_simp; norm_num
  calc
    _ ≤ R * ((4 / ‖z‖^2) * circleDensityL1 R g) := mul_le_mul_of_nonneg_left hsize hR.le
    _ = _ := by ring

section Circle

variable {T : ℝ} [Fact (0 < T)]

/-- The exterior derivative bound for the actual matrix (L^2) evaluation. -/
theorem norm_deriv_rhCircleCauchyEvaluationCLM_le {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 (Fin 2) T) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    ‖deriv (fun w => rhCircleCauchyEvaluationCLM T R w f) z‖ ≤
      (8 * R / ‖z‖^2) * ‖f‖ := by
  obtain ⟨g, hg, hInt, _, _, _, _⟩ := exists_matrixCircleCauchy_analyticInfinity hR f
  have hzR : R < ‖z‖ := (by linarith : R < 2 * R).trans_le hz
  have hz' : z ∈ (sphere (0 : ℂ) R)ᶜ := by
    simpa only [mem_compl_iff, mem_sphere_zero_iff_norm] using hzR.ne'
  have hA := (analyticOnNhd_rhCircleCauchyEvaluationCLM hR f z hz').differentiableAt.hasDerivAt
  refine (norm_rhMatrix_le_twice (B := (4 * R / ‖z‖^2) * ‖f‖) (by positivity) ?_).trans_eq (by ring)
  intro i j
  have hentry := (rhEntryCLM i j).hasFDerivAt.comp_hasDerivAt z hA
  change HasDerivAt (fun w => rhCircleCauchyEvaluationCLM T R w f i j)
    ((deriv (fun w => rhCircleCauchyEvaluationCLM T R w f) z) i j) z at hentry
  have hE : (fun w => rhCircleCauchyEvaluationCLM T R w f i j) =ᶠ[𝓝 z]
      clockwiseCircleTransform R (g i j) := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hzR] with w hw
    have hwR : R < ‖w‖ := hw
    rw [rhCircleCauchyEvaluationCLM_apply]
    exact circleCauchyEvaluationCLM_eq_contour hR hwR.ne' (f i j) (g i j)
      (ae_of_all _ fun x => (hg i j x).symm)
  rw [← hentry.deriv, hE.deriv_eq]
  refine (norm_deriv_clockwiseCircleTransform_le hR (hInt i j) hz).trans ?_
  rw [circleDensityL1_eq_integral_norm hR (f i j) (g i j) (ae_of_all _ fun x => (hg i j x).symm)]
  have hf : ‖f i j‖ ≤ ‖f‖ := (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)
  exact mul_le_mul_of_nonneg_left ((integral_norm_le_circleL2 (f i j)).trans hf) (by positivity)

theorem tendsto_smul_deriv_rhCircleCauchyEvaluationCLM_zero {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 (Fin 2) T) :
    Tendsto (fun z => z • deriv (fun w => rhCircleCauchyEvaluationCLM T R w f) z)
      (Bornology.cobounded ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun z : ℂ => (8 * R * ‖f‖) / ‖z‖) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul (8 * R * ‖f‖)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (2 * R)] with z hz
  rw [norm_smul]
  calc
    _ ≤ ‖z‖ * ((8 * R / ‖z‖^2) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (norm_deriv_rhCircleCauchyEvaluationCLM_le hR f hz) (norm_nonneg _)
    _ = _ := by
      have hn : ‖z‖ ≠ 0 := (lt_of_lt_of_le (by positivity : 0 < 2 * R) hz).ne'
      field_simp

end Circle

private theorem spatialPolynomial_of_linear_growth
    {H : ℂ → RHMatrix} {B D : RHMatrix} (hH : Differentiable ℂ H)
    (hlim : Tendsto (fun z => z⁻¹ • (H z - z^2 • B))
      (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 D)) :
    ∀ z, H z = z^2 • B + z • D + H 0 := by
  let G (z : ℂ) := H z - z^2 • B
  let S := dslope G 0
  have hG : Differentiable ℂ G := hH.sub
    (show Differentiable ℂ (fun z : ℂ => z^2 • B) by fun_prop)
  have hG0 : G 0 = H 0 := by simp [G]
  have hS_eq {z : ℂ} (hz : z ≠ 0) : S z = z⁻¹ • (G z - G 0) := by
    change dslope G 0 z = _
    rw [dslope_of_ne _ hz, slope_def_module, sub_zero]
  have hS : Differentiable ℂ S := by
    intro z
    by_cases hz : z = 0
    · subst z
      have ⟨p, hp⟩ := hG.analyticAt (0 : ℂ)
      exact (show AnalyticAt ℂ S 0 from ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩).differentiableAt
    · have hd : DifferentiableAt ℂ (fun w => w⁻¹ • (G w - G 0)) z :=
        (differentiableAt_id.inv hz).smul ((hG z).sub_const _)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds (show z ∈ {(0 : ℂ)}ᶜ from hz)] with w hw
      exact hS_eq hw
  have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [norm_inv, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))
  have hS_lim : Tendsto S (cocompact ℂ ⊓ 𝓟 rhDomain) (𝓝 D) := by
    have hscaled := (hinv.mono_left (inf_le_left : cocompact ℂ ⊓ 𝓟 rhDomain ≤ _)).smul
      (tendsto_const_nhds (x := G 0))
    have ht := hlim.sub hscaled
    simp only [zero_smul, sub_zero] at ht
    apply ht.congr'
    filter_upwards [(eventually_principal.mpr (fun _ h => h) :
      ∀ᶠ z in 𝓟 rhDomain, z ∈ rhDomain).filter_mono inf_le_right] with z hz
    rw [hS_eq hz.1]
    exact (smul_sub z⁻¹ (G z) (G 0)).symm
  have hconst := hS.eq_const_of_tendsto_cocompact
    (tendsto_cocompact_of_dense_restriction dense_rhDomain hS.continuous hS_lim)
  intro z
  by_cases hz : z = 0
  · simp [hz]
  · have h := congrFun hconst z
    rw [hS_eq hz] at h
    have hval := congrArg (fun M : RHMatrix => z • M) h
    rw [smul_smul, mul_inv_cancel₀ hz, one_smul, hG0] at hval
    change H z - z^2 • B - H 0 = z • D at hval
    calc
      H z = (H z - z^2 • B - H 0) + z^2 • B + H 0 := by abel
      _ = _ := by rw [hval]; abel

set_option maxHeartbeats 600000 in
/-- The spatial Lax equation of the actual positive-time model, after multiplying
on the right by its inverse. The first-order coefficient comes from the normalized
expansion at infinity, and the double-pole coefficient is the time residue. -/
theorem ModelRH.spatial_lax_quotient_of_family {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix} (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) :
    ∀ z ∈ rhDomain, rhQuotient (deriv (Ψ x) z) (Ψ x z) =
      besselZeroSpatialB0 + z⁻¹ • (rhInfinitySpatialB1 +
        (C x * besselZeroSpatialB0 - besselZeroSpatialB0 * C x)) -
          ((x : ℂ) / z^2) • deriv C x := by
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
  obtain ⟨_, hCoeffr, _, hOuter⟩ :=
    modelRH_timeCircle_factorizations ha hr hr₁ hA hAdet hAMatch Δr hRepr hΨ
  obtain ⟨hSmoothR, _, hInner, _⟩ :=
    modelRH_timeCircle_factorizations ha hR hR₁ hA hAdet hAMatch ΔR hRepR hΨ
  let er (y : ℝ) := matrixCircleTimeDensity (Δr y)
  let eR (y : ℝ) := matrixCircleTimeDensity (ΔR y)
  let B := fun y z => timeCircleEvaluation R eR y z * A z
  let U := timeCircleEvaluation r er x
  let Inner := rhOriginScaledSpatialExtension a x (B x)
  let Outer := fun z => z^2 • besselZeroSpatialExteriorCoefficient a U z
  have hBall : IsOpen {z : ℂ | ‖z‖ < R} := isOpen_lt continuous_norm continuous_const
  have hExt : IsOpen {z : ℂ | r < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hB_analytic : AnalyticOnNhd ℂ (B x) {z | ‖z‖ < R} := by
    intro z hz
    have hzr : z ∈ (sphere (0 : ℂ) R)ᶜ := fun h => hz.ne (mem_sphere_zero_iff_norm.mp h)
    exact (analyticOnNhd_timeCircleEvaluation hR eR x z hzr).mul
      (hA z (by simpa only [mem_ball, dist_zero_right] using (show ‖z‖ < R from hz).trans hR₁))
  have hU_analytic : AnalyticOnNhd ℂ U {z | r < ‖z‖} := by
    intro z hz
    exact analyticOnNhd_timeCircleEvaluation hr er x z (fun h => hz.ne' (mem_sphere_zero_iff_norm.mp h))
  have hI_eq (z : ℂ) (hz : z ∈ rhDomain) (hzR : ‖z‖ < R) :
      z^2 • rhQuotient (deriv (Ψ x) z) (Ψ x z) = Inner z := by
    have he : Ψ x =ᶠ[𝓝 z] fun w => B x w * rhOriginFactor a x w := by
      filter_upwards [isOpen_rhDomain.mem_nhds hz, hBall.mem_nhds hzR] with w hw hwR
      exact hInner x hx w hw hwR
    rw [he.deriv_eq, hInner x hx z hz hzR]
    exact scaled_rhQuotient_mul_rhOriginFactor_spatial hx hz (hB_analytic z hzR).differentiableAt
  have hO_eq (z : ℂ) (hz : z ∈ rhDomain) (hzr : r < ‖z‖) :
      z^2 • rhQuotient (deriv (Ψ x) z) (Ψ x z) = Outer z := by
    have he : Ψ x =ᶠ[𝓝 z] fun w => U w * besselZeroModel a w := by
      filter_upwards [isOpen_rhDomain.mem_nhds hz, hExt.mem_nhds hzr] with w hw hwr
      exact hOuter x hx w hw hwr
    rw [he.deriv_eq, hOuter x hx z hz hzr,
      rhQuotient_left_mul_besselZeroModel_spatial ha hz (hU_analytic z hzr).differentiableAt]
  have hOuter_analytic : AnalyticOnNhd ℂ Outer {z | r < ‖z‖} := by
    intro z hz
    exact (analyticAt_id.pow 2).smul (analyticAt_besselZeroSpatialExteriorCoefficient a
      (norm_pos_iff.mp (hr.trans (show r < ‖z‖ from hz))) (hU_analytic z hz))
  obtain ⟨H, hH, hHI, hHO⟩ := analytic_glue_on_nested_radii hrR
    (analyticOnNhd_rhOriginScaledSpatialExtension a x hB_analytic) hOuter_analytic
    (fun z hz hzr hzR => (hI_eq z hz hzR).symm.trans (hO_eq z hz hzr))
  have hHEq (z : ℂ) (hz : z ∈ rhDomain) :
      H z = z^2 • rhQuotient (deriv (Ψ x) z) (Ψ x z) := by
    by_cases hzR : ‖z‖ < R
    · exact (hHI hzR).trans (hI_eq z hz hzR).symm
    · have hzr := hrR.trans_le (not_lt.mp hzR)
      exact (hHO hzr).trans (hO_eq z hz hzr).symm
  let eRx := deriv eR x
  let Bx := fun z => rhCircleCauchyEvaluationCLM (2 * Real.pi) R z eRx * A z
  have heR : HasDerivAt eR eRx x :=
    ((hSmoothR.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hBtime (z : ℂ) : HasDerivAt (fun y => B y z) (Bx z) x :=
    (hasDerivAt_timeCircleEvaluation heR z).mul_const (A z)
  have hBx_analytic : AnalyticOnNhd ℂ Bx {z | ‖z‖ < R} := by
    intro z hz
    have hzr : z ∈ (sphere (0 : ℂ) R)ᶜ := fun h => hz.ne (mem_sphere_zero_iff_norm.mp h)
    exact (analyticOnNhd_rhCircleCauchyEvaluationCLM hR eRx z hzr).mul
      (hA z (by simpa only [mem_ball, dist_zero_right] using (show ‖z‖ < R from hz).trans hR₁))
  obtain ⟨Q, _, hCtime, hT⟩ := ModelRH.time_lax_of_family ha hx hΨ
  let InnerTime := rhOriginScaledTimeExtension a x (B x) Bx
  have hInnerTime_eq (z : ℂ) (hz : z ∈ rhDomain) (hzR : ‖z‖ < R) :
      InnerTime z = deriv C x := by
    have he : (fun y => Ψ y z) =ᶠ[𝓝 x] fun y => B y z * rhOriginFactor a y z := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hInner y hy z hz hzR
    have hlocal := scaled_rhQuotient_eq_rhOriginScaledTimeExtension (a := a) (x := x)
      (ξ := z) (Ψ := Ψ) (B := B) (Ψx := fun z => z⁻¹ • (rhSigma3Conjugate Q * Ψ x z))
      (Bx := Bx) hx hz he (hBtime z) (hT z hz)
    change rhOriginScaledTimeExtension a x (B x) Bx z = _
    rw [← hlocal, rhQuotient, ← smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ hz.1, one_smul, Matrix.mul_assoc, Matrix.mul_adjugate,
      (hΨ x hx).det_eq_one hz, one_smul, Matrix.mul_one, hCtime.deriv]
  have hInnerTime_zero : InnerTime 0 = deriv C x := by
    have hc := (analyticOnNhd_rhOriginScaledTimeExtension a x hB_analytic hBx_analytic).continuousOn
    have hEq : EqOn InnerTime (fun _ => deriv C x) ({z | ‖z‖ < R} ∩ rhDomain) :=
      fun z hz => hInnerTime_eq z hz.2 hz.1
    have hall : EqOn InnerTime (fun _ => deriv C x) {z | ‖z‖ < R} :=
      hEq.of_subset_closure hc continuousOn_const inter_subset_left
        (by simpa only [inter_comm rhDomain] using dense_rhDomain.open_subset_closure_inter hBall)
    exact hall (by simpa using hR)
  have hH0 : H 0 = -(x : ℂ) • deriv C x :=
    (hHI (by simpa using hR)).trans
      ((rhOriginScaledSpatialExtension_zero_eq_time a hx (B x) Bx).trans
        (congrArg (fun M : RHMatrix => -(x : ℂ) • M) hInnerTime_zero))
  let L := cocompact ℂ ⊓ 𝓟 rhDomain
  let K := rhCircleCauchyCoefficientCLM (2 * Real.pi) r (er x)
  let D := rhInfinitySpatialB1 + (C x * besselZeroSpatialB0 - besselZeroSpatialB0 * C x)
  have hLdom : ∀ᶠ z in L, z ∈ rhDomain :=
    (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
  have hLfar : ∀ᶠ z in L, r < ‖z‖ := by
    have hE := eventually_cobounded_le_norm (E := ℂ) (r + 1)
    rw [Metric.cobounded_eq_cocompact] at hE
    exact ((hE.filter_mono (inf_le_left : L ≤ cocompact ℂ)).mono fun _ h => (by linarith : r < r + 1).trans_le h)
  have hUdet : ∀ᶠ z in L, (U z).det = 1 := by
    filter_upwards [hLdom, hLfar] with z hz hzr
    have hprod := congrArg Matrix.det (hOuter x hx z hz hzr)
    rw [Matrix.det_mul, (hΨ x hx).det_eq_one hz, (besselZeroModel_modelRH ha).det_eq_one hz, mul_one] at hprod
    exact hprod.symm
  have hU0 : Tendsto U L (𝓝 1) := by
    have hT := tendsto_rhCircleCauchyEvaluationCLM_zero hr (er x)
    rw [Metric.cobounded_eq_cocompact] at hT
    change Tendsto (fun z => (1 : RHMatrix) + rhCircleCauchyEvaluationCLM (2 * Real.pi) r z (er x)) L (𝓝 1)
    simpa only [add_zero] using
      (hT.mono_left (inf_le_left : L ≤ cocompact ℂ)).const_add (1 : RHMatrix)
  have hUK : Tendsto (fun z => z • (U z - 1)) L (𝓝 K) := by
    have hT := tendsto_rhCircleCauchyEvaluationCLM_firstCoefficient hr (er x)
    rw [Metric.cobounded_eq_cocompact] at hT
    simpa only [U, timeCircleEvaluation, add_sub_cancel_left] using
      hT.mono_left (inf_le_left : L ≤ cocompact ℂ)
  have hUz : Tendsto (fun z => z • deriv U z) L (𝓝 0) := by
    have hT := tendsto_smul_deriv_rhCircleCauchyEvaluationCLM_zero hr (er x)
    rw [Metric.cobounded_eq_cocompact] at hT
    change Tendsto (fun z => z • deriv
      (fun w => (1 : RHMatrix) + rhCircleCauchyEvaluationCLM (2 * Real.pi) r w (er x)) z) L (𝓝 0)
    simp_rw [deriv_const_add]
    exact hT.mono_left (inf_le_left : L ≤ cocompact ℂ)
  have hK_eq : besselZeroSpatialB1 a + (K * besselZeroSpatialB0 - besselZeroSpatialB0 * K) = D := by
    rw [besselZeroSpatialB1_eq_normalized_coefficient]
    dsimp only [D]
    rw [show C x = K + besselZeroFirstCoefficient a from hCoeffr x hx]
    noncomm_ring
  have hinfty := tendsto_smul_besselZeroSpatialExteriorCoefficient_sub a hU0 hUK hUz hUdet
    (hLdom.mono fun _ hz => hz.1)
  rw [hK_eq] at hinfty
  have hHlim : Tendsto (fun z => z⁻¹ • (H z - z^2 • besselZeroSpatialB0)) L (𝓝 D) := by
    apply hinfty.congr'
    filter_upwards [hLdom, hLfar] with z hz hzr
    rw [hHO hzr, show Outer z = z^2 • besselZeroSpatialExteriorCoefficient a U z from rfl,
      ← smul_sub, smul_smul, show z⁻¹ * z^2 = z by field_simp [hz.1]]
  have hPoly := spatialPolynomial_of_linear_growth hH hHlim
  intro z hz
  have h := congrArg (fun M : RHMatrix => (z^2)⁻¹ • M) ((hHEq z hz).symm.trans (hPoly z))
  rw [hH0, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hz.1), one_smul,
    smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ hz.1), one_smul,
    show (z^2)⁻¹ * z = z⁻¹ by field_simp [hz.1],
    show (z^2)⁻¹ * -(x : ℂ) = -((x : ℂ) / z^2) by ring,
    neg_smul, ← sub_eq_add_neg] at h
  exact h

/-- The actual spectral derivative of the model on every sector. -/
theorem ModelRH.spatial_lax_of_family {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix} (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y))
    {z : ℂ} (hz : z ∈ rhDomain) :
    HasDerivAt (Ψ x)
      ((besselZeroSpatialB0 + z⁻¹ • (rhInfinitySpatialB1 +
        (C x * besselZeroSpatialB0 - besselZeroSpatialB0 * C x)) -
          ((x : ℂ) / z^2) • deriv C x) * Ψ x z) z := by
  refine ((hΨ x hx).analytic z hz).differentiableAt.hasDerivAt.congr_deriv ?_
  rw [← ModelRH.spatial_lax_quotient_of_family ha hx hΨ z hz,
    rhQuotient_reconstruct _ _ ((hΨ x hx).det_eq_one hz)]

end PainleveOrthogonalSymplectic
