module

public import PainleveOrthogonalSymplectic.RHModelLaxSpatial
import all PainleveOrthogonalSymplectic.RHModelLaxTime
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! Compatibility of the two actual Lax equations, using the physical exterior
circle factorization at one fixed spectral point. -/

open Complex Filter Metric Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

open private timeCircleEvaluation hasDerivAt_timeCircleEvaluation
  analyticOnNhd_timeCircleEvaluation modelRH_timeCircle_factorizations
  from PainleveOrthogonalSymplectic.RHModelLaxTime

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

section Exterior

variable {T : ℝ} [Fact (0 < T)]

private def rhCircleSpatialDerivativeLinear {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    MatrixCircleL2 (Fin 2) T →ₗ[ℂ] RHMatrix where
  toFun f := deriv (fun w => rhCircleCauchyEvaluationCLM T R w f) z
  map_add' f g := by
    have hzR : z ∈ (sphere (0 : ℂ) R)ᶜ :=
      fun hs => (by linarith : R < ‖z‖).ne' (mem_sphere_zero_iff_norm.mp hs)
    simpa only [(rhCircleCauchyEvaluationCLM T R _).map_add] using
      deriv_fun_add (analyticOnNhd_rhCircleCauchyEvaluationCLM hR f z hzR).differentiableAt
        (analyticOnNhd_rhCircleCauchyEvaluationCLM hR g z hzR).differentiableAt
  map_smul' c f := by
    have hzR : z ∈ (sphere (0 : ℂ) R)ᶜ :=
      fun hs => (by linarith : R < ‖z‖).ne' (mem_sphere_zero_iff_norm.mp hs)
    simpa only [map_smul, RingHom.id_apply] using
      deriv_fun_const_smul c (analyticOnNhd_rhCircleCauchyEvaluationCLM hR f z hzR).differentiableAt

/-- Spatial differentiation at a fixed exterior point is a bounded linear
functional of the actual angular (L^2) density. -/
@[no_expose] def rhCircleSpatialDerivativeCLM {R : ℝ} (hR : 0 < R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    MatrixCircleL2 (Fin 2) T →L[ℂ] RHMatrix :=
  (rhCircleSpatialDerivativeLinear hR hz).mkContinuous (8 * R / ‖z‖^2)
    (fun f => norm_deriv_rhCircleCauchyEvaluationCLM_le hR f hz)

@[simp] theorem rhCircleSpatialDerivativeCLM_apply {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : 2 * R ≤ ‖z‖) (f : MatrixCircleL2 (Fin 2) T) :
    rhCircleSpatialDerivativeCLM hR hz f =
      deriv (fun w => rhCircleCauchyEvaluationCLM T R w f) z := by
  unfold rhCircleSpatialDerivativeCLM
  rfl

/-- The mixed derivatives of an exterior product agree, for a differentiable
angular (L^2) density and fixed holomorphic right factor. -/
theorem hasDerivAt_spatialDeriv_of_circleExterior {R x : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : 2 * R ≤ ‖z‖) {e : ℝ → MatrixCircleL2 (Fin 2) T}
    {ex : MatrixCircleL2 (Fin 2) T} (he : HasDerivAt e ex x)
    {Θ : ℂ → RHMatrix} (hΘ : DifferentiableAt ℂ Θ z) :
    let P := fun y w => (1 + rhCircleCauchyEvaluationCLM T R w (e y)) * Θ w
    HasDerivAt (fun y => deriv (P y) z)
      (deriv (fun w => deriv (fun y => P y w) x) z) x := by
  let P := fun y w => (1 + rhCircleCauchyEvaluationCLM T R w (e y)) * Θ w
  let Lz := rhCircleSpatialDerivativeCLM (T := T) hR hz
  let L := rhCircleCauchyEvaluationCLM T R z
  let K := fun y => Lz (e y) * Θ z + (1 + L (e y)) * deriv Θ z
  have hzR : z ∈ (sphere (0 : ℂ) R)ᶜ :=
    fun hs => (by linarith : R < ‖z‖).ne' (mem_sphere_zero_iff_norm.mp hs)
  have hPz (y : ℝ) : deriv (P y) z = K y := by
    have hL := (analyticOnNhd_rhCircleCauchyEvaluationCLM hR (e y) z hzR).differentiableAt.hasDerivAt
    have hB := hL.const_add (1 : RHMatrix)
    change deriv (P y) z = rhCircleSpatialDerivativeCLM hR hz (e y) * Θ z +
      (1 + L (e y)) * deriv Θ z
    rw [rhCircleSpatialDerivativeCLM_apply]
    exact (hB.fun_mul hΘ.hasDerivAt).deriv
  have hK : HasDerivAt K (Lz ex * Θ z + L ex * deriv Θ z) x := by
    have h1 := (Lz.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x he
    have h2 := ((L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x he).const_add (1 : RHMatrix)
    exact (h1.mul_const (Θ z)).fun_add (h2.mul_const (deriv Θ z))
  have hPx (w : ℂ) : deriv (fun y => P y w) x =
      rhCircleCauchyEvaluationCLM T R w ex * Θ w :=
    ((hasDerivAt_timeCircleEvaluation (R := R) he w).mul_const (Θ w)).deriv
  have hPzx : deriv (fun w => deriv (fun y => P y w) x) z =
      Lz ex * Θ z + L ex * deriv Θ z := by
    rw [show (fun w => deriv (fun y => P y w) x) =
      (fun w => rhCircleCauchyEvaluationCLM T R w ex * Θ w) from funext hPx]
    change _ = rhCircleSpatialDerivativeCLM hR hz ex * Θ z + L ex * deriv Θ z
    rw [rhCircleSpatialDerivativeCLM_apply]
    exact ((analyticOnNhd_rhCircleCauchyEvaluationCLM hR ex z hzR).differentiableAt.hasDerivAt.fun_mul
      hΘ.hasDerivAt).deriv
  change HasDerivAt (fun y => deriv (P y) z) (deriv (fun w => deriv (fun y => P y w) x) z) x
  rw [hPzx]
  exact hK.congr_of_eventuallyEq (Eventually.of_forall hPz)

end Exterior

/-- Smoothness of the actual coefficient family, independent of its construction. -/
theorem ModelRH.contDiffOn_coefficient_of_family {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) : ContDiffOn ℝ ∞ C (Ioi 0) := by
  obtain ⟨D, hD, hExists⟩ := exists_modelRH_coefficient_smooth ha
  refine hD.congr fun y hy => ?_
  obtain ⟨Φ, hΦ⟩ := hExists y hy
  exact (hΨ y hy).coefficient_unique hΦ

/-- The mixed derivatives of the actual model commute at the positive spectral
point (1), outside the physical matching circle of radius (1/4). -/
theorem ModelRH.hasDerivAt_spatialDeriv_at_one_of_family {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) :
    HasDerivAt (fun y => deriv (Ψ y) (1 : ℂ))
      (deriv (fun w => deriv (fun y => Ψ y w) x) (1 : ℂ)) x := by
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  let R : ℝ := 1 / 4
  have hR : 0 < R := by norm_num [R]
  have hR₁ : R < 1 := by norm_num [R]
  have hR₂ : 2 * R ≤ ‖(1 : ℂ)‖ := by norm_num [R]
  have hOne : (1 : ℂ) ∈ rhDomain := by
    simpa only [Complex.ofReal_one] using rhDomain_pos_real (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨A, hA, hAdet, hAMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  obtain ⟨Δ, hRep⟩ := exists_matrixCircleMatchingDefectFamily (T := 2 * Real.pi) ha hR hR₁ hA
  obtain ⟨hSmooth, _, _, hOuter⟩ :=
    modelRH_timeCircle_factorizations ha hR hR₁ hA hAdet hAMatch Δ hRep hΨ
  let e (y : ℝ) := matrixCircleTimeDensity (Δ y)
  let Θ := besselZeroModel a
  let P := fun y w => timeCircleEvaluation R e y w * Θ w
  have hΘ : DifferentiableAt ℂ Θ 1 := (analyticOnNhd_besselZeroModel ha 1 hOne).differentiableAt
  have he : HasDerivAt e (deriv e x) x :=
    ((hSmooth.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  have hN : ∀ᶠ w : ℂ in 𝓝 1, w ∈ rhDomain ∧ R < ‖w‖ := by
    have hFar : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hFar₁ : (1 : ℂ) ∈ {w : ℂ | R < ‖w‖} := by simpa using hR₁
    filter_upwards [isOpen_rhDomain.mem_nhds hOne, hFar.mem_nhds hFar₁] with w hw hwr
    exact ⟨hw, hwr⟩
  have hz_eq : (fun y => deriv (Ψ y) (1 : ℂ)) =ᶠ[𝓝 x] fun y => deriv (P y) (1 : ℂ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have heq : Ψ y =ᶠ[𝓝 (1 : ℂ)] P y := by
      filter_upwards [hN] with w hw
      exact hOuter y hy w hw.1 hw.2
    exact heq.deriv_eq
  have hx_eq : (fun w => deriv (fun y => Ψ y w) x) =ᶠ[𝓝 (1 : ℂ)]
      fun w => deriv (fun y => P y w) x := by
    filter_upwards [hN] with w hw
    have heq : (fun y => Ψ y w) =ᶠ[𝓝 x] fun y => P y w := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hOuter y hy w hw.1 hw.2
    exact heq.deriv_eq
  rw [hx_eq.deriv_eq]
  exact (hasDerivAt_spatialDeriv_of_circleExterior hR hR₂ he hΘ).congr_of_eventuallyEq hz_eq

/-- The coefficient of the simple pole in the spatial Lax matrix. -/
def rhModelSpatialResidue (C : RHMatrix) : RHMatrix :=
  rhInfinitySpatialB1 + (C * besselZeroSpatialB0 - besselZeroSpatialB0 * C)

private theorem hasDerivAt_model_time_coefficient {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) {z : ℂ} (hz : z ∈ rhDomain) :
    HasDerivAt (fun y => Ψ y z) (z⁻¹ • (deriv C x * Ψ x z)) x := by
  obtain ⟨Q, _, hC, hT⟩ := ModelRH.time_lax_of_family ha hx hΨ
  rw [hC.deriv]
  exact hT z hz

private theorem spatialCompatibility_cancel_right (P D DD B W : RHMatrix) (t : ℂ)
    (hP : P.det = 1)
    (h : ((D * B - B * D) - (D + t • DD)) * P + (B + W - t • D) * (D * P) =
        -(D * P) + D * ((B + W - t • D) * P)) :
    t • DD = W * D - D * W := by
  have hExpand :
      (((D * B - B * D) - (D + t • DD)) * P + (B + W - t • D) * (D * P)) -
          (-(D * P) + D * ((B + W - t • D) * P)) =
        ((W * D - D * W) - t • DD) * P := by
    simp only [add_mul, Matrix.mul_add, sub_mul, Matrix.mul_sub, smul_mul_assoc,
      Matrix.mul_smul, Matrix.mul_assoc]
    abel
  rw [h, sub_self] at hExpand
  have hEq := congrArg (fun M : RHMatrix => M * P.adjugate) hExpand.symm
  rw [Matrix.mul_assoc, Matrix.mul_adjugate, hP, one_smul, Matrix.mul_one, Matrix.zero_mul] at hEq
  exact (sub_eq_zero.mp hEq).symm

set_option maxHeartbeats 500000 in
/-- Compatibility of the actual model at positive time. The identity requires
no nonvanishing hypothesis for any coefficient or scalar Painlevé derivative. -/
theorem ModelRH.coefficient_secondDeriv_of_lax {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) :
    (x : ℂ) • deriv (deriv C) x =
      rhModelSpatialResidue (C x) * deriv C x - deriv C x * rhModelSpatialResidue (C x) := by
  let z : ℂ := 1
  let P := Ψ x z
  let D := deriv C x
  let DD := deriv (deriv C) x
  let B := besselZeroSpatialB0
  let W := rhModelSpatialResidue (C x)
  let V := B + W - (x : ℂ) • D
  have hz : z ∈ rhDomain := by
    simpa only [z, Complex.ofReal_one] using rhDomain_pos_real (show (0 : ℝ) < 1 by norm_num)
  have hCS := (ModelRH.contDiffOn_coefficient_of_family ha hΨ).contDiffAt (Ioi_mem_nhds hx)
  have hC : HasDerivAt C D x := (hCS.differentiableAt (by simp)).hasDerivAt
  have hD : HasDerivAt (deriv C) DD x :=
    ((hCS.derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hX : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
  have hxΨ : HasDerivAt (fun y => Ψ y z) (D * P) x := by
    simpa only [z, D, P, inv_one, one_smul] using hasDerivAt_model_time_coefficient ha hx hΨ hz
  have hzΨ : HasDerivAt (Ψ x) (V * P) z := by
    simpa only [z, V, B, W, D, P, rhModelSpatialResidue, inv_one, one_smul, one_pow, div_one] using
      ModelRH.spatial_lax_of_family ha hx hΨ hz
  have hW : HasDerivAt (fun y => rhModelSpatialResidue (C y)) (D * B - B * D) x :=
    ((hC.mul_const B).fun_sub (hC.const_mul B)).const_add rhInfinitySpatialB1
  have hV : HasDerivAt (fun y => B + rhModelSpatialResidue (C y) - (y : ℂ) • deriv C y)
      ((D * B - B * D) - (D + (x : ℂ) • DD)) x := by
    refine ((hW.const_add B).fun_sub (hX.fun_smul hD)).congr_deriv ?_
    change D * B - B * D - ((x : ℂ) • DD + (1 : ℂ) • D) = _
    rw [one_smul, add_comm ((x : ℂ) • DD)]
  have hFromSpatial : HasDerivAt (fun y => deriv (Ψ y) z)
      (((D * B - B * D) - (D + (x : ℂ) • DD)) * P + V * (D * P)) x := by
    refine (hV.fun_mul hxΨ).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simpa only [z, B, rhModelSpatialResidue, inv_one, one_smul, one_pow, div_one] using
      (ModelRH.spatial_lax_of_family ha hy hΨ hz).deriv
  have hInv : HasDerivAt (fun w : ℂ => w⁻¹) (-1) z := by
    simpa only [z, one_pow, inv_one] using (hasDerivAt_inv (by norm_num : (1 : ℂ) ≠ 0))
  have hFromTime : HasDerivAt (fun w => deriv (fun y => Ψ y w) x)
      (-(D * P) + D * (V * P)) z := by
    have h := hInv.fun_smul (hzΨ.const_mul D)
    have hNorm : HasDerivAt (fun w : ℂ => w⁻¹ • (D * Ψ x w))
        (-(D * P) + D * (V * P)) z := by
      simpa only [z, P, neg_one_smul, inv_one, one_smul, add_comm (D * (V * Ψ x 1))] using h
    refine hNorm.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_rhDomain.mem_nhds hz] with w hw
    exact (hasDerivAt_model_time_coefficient ha hx hΨ hw).deriv
  have hMixed := ModelRH.hasDerivAt_spatialDeriv_at_one_of_family ha hx hΨ
  change HasDerivAt (fun y => deriv (Ψ y) z)
    (deriv (fun w => deriv (fun y => Ψ y w) x) z) x at hMixed
  rw [hFromTime.deriv] at hMixed
  exact spatialCompatibility_cancel_right P D DD B W (x : ℂ)
    ((hΨ x hx).det_eq_one hz) (hFromSpatial.unique hMixed)

end PainleveOrthogonalSymplectic
