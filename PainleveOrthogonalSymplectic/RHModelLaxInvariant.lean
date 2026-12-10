module

public import PainleveOrthogonalSymplectic.RHModelLaxCompatibility
public import PainleveOrthogonalSymplectic.RHModelEntryJets
public import PainleveOrthogonalSymplectic.RHModelSigmaAnalytic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! The trace invariant and scalar identities for the deformed model. -/

open Complex Filter Metric Set
open scoped ContDiff Matrix Matrix.Norms.Operator Topology

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

private def rhTraceLinear : RHMatrix →L[ℂ] ℂ :=
  rhEntryCLM 0 0 + rhEntryCLM 1 1

private theorem rhTraceLinear_apply (M : RHMatrix) : rhTraceLinear M = M.trace := by
  simp [rhTraceLinear, Matrix.trace, Fin.sum_univ_two]
  rfl

private theorem hasDerivAt_trace_square {F : ℂ → RHMatrix} {D : RHMatrix} {z : ℂ}
    (hF : HasDerivAt F D z) :
    HasDerivAt (fun w => Matrix.trace (F w * F w))
      (Matrix.trace (D * F z + F z * D)) z := by
  simpa only [Function.comp_def, rhTraceLinear_apply] using
    rhTraceLinear.hasFDerivAt.comp_hasDerivAt z (hF.fun_mul hF)

private theorem trace_adjugate_conjugate_square (B K : RHMatrix) (hB : B.det = 1) :
    Matrix.trace ((B * K * B.adjugate) * (B * K * B.adjugate)) = Matrix.trace (K * K) := by
  have hI : B.adjugate * B = 1 := by rw [Matrix.adjugate_mul, hB, one_smul]
  have hMul : (B * K * B.adjugate) * (B * K * B.adjugate) =
      B * K * (B.adjugate * B) * K * B.adjugate := by noncomm_ring
  rw [hMul, hI, Matrix.mul_one, Matrix.trace_mul_comm _ B.adjugate,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hI, Matrix.one_mul]

private theorem trace_rhOriginScaledSpatialCore_square (a x : ℝ) (z : ℂ) :
    Matrix.trace (rhOriginScaledSpatialCore a x z * rhOriginScaledSpatialCore a x z) =
      2 * (rhOriginSpatialDiagonal a x z)^2 := by
  simp [rhOriginScaledSpatialCore, rhSigma3, rhDiagonal, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two]
  ring

/-- Differentiating the trace of the squared scaled spatial logarithmic derivative
at the origin reads off the shape (a). The analytic prefactor contributes
only in order two or higher. -/
theorem hasDerivAt_trace_originSpatialExtension_square (a x : ℝ)
    {B : ℂ → RHMatrix} (hB : AnalyticAt ℂ B 0)
    (hDet : ∀ᶠ z in 𝓝 (0 : ℂ), (B z).det = 1) :
    HasDerivAt (fun z => Matrix.trace
      (rhOriginScaledSpatialExtension a x B z * rhOriginScaledSpatialExtension a x B z))
      (-2 * (x : ℂ) * (a : ℂ)) 0 := by
  let K := rhOriginScaledSpatialCore a x
  let H := rhOriginScaledSpatialExtension a x B
  let G := fun z => rhQuotient (B z * K z) (B z)
  let E := fun z : ℂ => z^2 • rhQuotient (deriv B z) (B z)
  have hE : HasDerivAt E 0 0 := by
    have hF := (analyticAt_rhQuotient hB.deriv hB).differentiableAt.hasDerivAt
    have hZ := (hasDerivAt_id (0 : ℂ)).fun_pow 2
    simpa only [E, id_eq, zero_pow (by decide : 2 ≠ 0), show 2 - 1 = 1 by decide,
      pow_one, mul_zero, zero_mul, zero_smul, add_zero] using hZ.fun_smul hF
  have hE₀ : E 0 = 0 := by simp [E]
  have hGₐ : AnalyticAt ℂ G 0 :=
    analyticAt_rhQuotient (hB.mul (analyticAt_rhOriginScaledSpatialCore a x 0)) hB
  have hEq (z : ℂ) : H z = E z + G z := by
    simp only [H, E, G, K, rhOriginScaledSpatialExtension, rhQuotient, add_mul, smul_mul_assoc]
  have hH : HasDerivAt H (deriv G 0) 0 := by
    simpa only [zero_add] using (hE.fun_add hGₐ.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall hEq)
  have hH₀ : H 0 = G 0 := by rw [hEq, hE₀, zero_add]
  have hGTrace : HasDerivAt (fun z => Matrix.trace (G z * G z)) (-2 * (x : ℂ) * (a : ℂ)) 0 := by
    have hd : HasDerivAt (rhOriginSpatialDiagonal a x) ((a : ℂ) / 2) 0 := by
      change HasDerivAt (fun w : ℂ => (a : ℂ) * w / 2 - (x : ℂ)) _ 0
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id (0 : ℂ)).const_mul (a : ℂ)).div_const 2).sub_const (x : ℂ)
    have hKTrace : HasDerivAt (fun z => Matrix.trace (K z * K z)) (-2 * (x : ℂ) * (a : ℂ)) 0 := by
      simp_rw [K, trace_rhOriginScaledSpatialCore_square]
      refine ((hd.fun_pow 2).const_mul 2).congr_deriv ?_
      simp only [rhOriginSpatialDiagonal, Nat.cast_ofNat, mul_zero, zero_div, zero_sub]
      ring
    refine hKTrace.congr_of_eventuallyEq ?_
    filter_upwards [hDet] with z hz
    exact trace_adjugate_conjugate_square _ _ hz
  have hGTrace' := hasDerivAt_trace_square hGₐ.differentiableAt.hasDerivAt
  have hD := hGTrace'.unique hGTrace
  have hTot := hasDerivAt_trace_square hH
  rw [hH₀, hD] at hTot
  exact hTot

private def rhSpatialLaxPolynomial (x : ℝ) (D W : RHMatrix) (z : ℂ) : RHMatrix :=
  z^2 • besselZeroSpatialB0 + z • W - (x : ℂ) • D

private theorem hasDerivAt_rhSpatialLaxPolynomial_zero (x : ℝ) (D W : RHMatrix) :
    HasDerivAt (rhSpatialLaxPolynomial x D W) W 0 := by
  have hZ := (((hasDerivAt_id (0 : ℂ)).fun_pow 2).smul_const besselZeroSpatialB0).fun_add
    ((hasDerivAt_id (0 : ℂ)).smul_const W)
  change HasDerivAt (fun z : ℂ => z^2 • besselZeroSpatialB0 + z • W - (x : ℂ) • D) W 0
  simpa only [id_eq, Nat.cast_ofNat, show 2 - 1 = 1 by decide, pow_one, mul_zero, zero_mul,
    zero_smul, one_smul, zero_add] using hZ.sub_const ((x : ℂ) • D)

/-- The coefficient form of the trace invariant follows directly from the
actual origin condition and the spatial Lax equation. -/
theorem ModelRH.trace_spatialResidue_mul_coefficient_deriv {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) :
    Matrix.trace (rhModelSpatialResidue (C x) * deriv C x) = (a : ℂ) := by
  let D := deriv C x
  let W := rhModelSpatialResidue (C x)
  let Z := rhSpatialLaxPolynomial x D W
  obtain ⟨δ, B, hδ, hB, hDet, hFactor⟩ := (hΨ x hx).origin
  let H := rhOriginScaledSpatialExtension a x B
  have hH := analyticOnNhd_rhOriginScaledSpatialExtension a x hB
  have hEq : EqOn H Z (ball (0 : ℂ) δ ∩ rhDomain) := by
    intro z hz
    have hF : Ψ x =ᶠ[𝓝 z] fun w => B w * rhOriginFactor a x w := by
      filter_upwards [isOpen_ball.mem_nhds hz.1, isOpen_rhDomain.mem_nhds hz.2] with w hb hd
      exact hFactor w ⟨hd, hb⟩
    have hLocal := scaled_rhQuotient_mul_rhOriginFactor_spatial (a := a) hx hz.2 (hB z hz.1).differentiableAt
    rw [← hF.deriv_eq, ← hFactor z ⟨hz.2, hz.1⟩] at hLocal
    have hGlobal := ModelRH.spatial_lax_quotient_of_family ha hx hΨ z hz.2
    change rhQuotient (deriv (Ψ x) z) (Ψ x z) =
      besselZeroSpatialB0 + z⁻¹ • W - ((x : ℂ) / z^2) • D at hGlobal
    rw [hGlobal] at hLocal
    change rhOriginScaledSpatialExtension a x B z = z^2 • besselZeroSpatialB0 + z • W - (x : ℂ) • D
    rw [← hLocal, smul_sub, smul_add, smul_smul, smul_smul,
      show z^2 * z⁻¹ = z by field_simp [hz.2.1],
      show z^2 * ((x : ℂ) / z^2) = (x : ℂ) by field_simp [hz.2.1]]
  have hZ : Continuous Z := by
    unfold Z rhSpatialLaxPolynomial
    fun_prop
  have hEqBall : EqOn H Z (ball (0 : ℂ) δ) :=
    hEq.of_subset_closure hH.continuousOn hZ.continuousOn inter_subset_left
      (by simpa only [inter_comm rhDomain] using dense_rhDomain.open_subset_closure_inter isOpen_ball)
  have hF : H =ᶠ[𝓝 (0 : ℂ)] Z := hEqBall.eventuallyEq_of_mem (ball_mem_nhds _ hδ)
  have hB₀ := hB 0 (mem_ball_self hδ)
  have hDet₀ : ∀ᶠ z in 𝓝 (0 : ℂ), (B z).det = 1 := by
    filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with z hz
    exact hDet z hz
  have hTraceLocal := hasDerivAt_trace_originSpatialExtension_square a x hB₀ hDet₀
  have hTraceZ := hasDerivAt_trace_square (hasDerivAt_rhSpatialLaxPolynomial_zero x D W)
  have hTrace : HasDerivAt (fun z => Matrix.trace (Z z * Z z)) (-2 * (x : ℂ) * (a : ℂ)) 0 := by
    refine hTraceLocal.congr_of_eventuallyEq ?_
    filter_upwards [hF] with z hz
    change Matrix.trace (Z z * Z z) = Matrix.trace (H z * H z)
    rw [hz]
  have h := hTraceZ.unique hTrace
  have hZero : rhSpatialLaxPolynomial x D W 0 = -(x : ℂ) • D := by
    simp [rhSpatialLaxPolynomial, neg_smul]
  rw [hZero, Matrix.mul_smul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_mul_comm D W, smul_eq_mul] at h
  have hEq₂ : (-2 * (x : ℂ)) * (Matrix.trace (W * D) - (a : ℂ)) = 0 := by
    linear_combination h
  have hx₀ : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp hEq₂).resolve_left (mul_ne_zero (by norm_num) hx₀))

private theorem rhModelMatrix_entries (C : RHMatrix) (hC : C 0 0 + C 1 1 = 0) :
    C = !![rhModelQ C, -Complex.I * rhModelV C;
      Complex.I * rhModelT C, -rhModelQ C] := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · simp [rhModelV, ← mul_assoc]
  · simp [rhModelT, ← mul_assoc]
  · change C 1 1 = -(C 0 0)
    linear_combination hC

theorem rhModelSpatialResidue_entries (C : RHMatrix) (hC : C 0 0 + C 1 1 = 0) :
    rhModelSpatialResidue C =
      !![rhModelV C / 2 - 1 / 4, -Complex.I / 2;
        -Complex.I * rhModelQ C, -(rhModelV C / 2 - 1 / 4)] := by
  have hdiag : C 1 1 = -(C 0 0) := by linear_combination hC
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhModelSpatialResidue, rhInfinitySpatialB1, besselZeroSpatialB0, rhModelV, rhModelQ,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hdiag]
  all_goals ring

private theorem hasDerivAt_rhModelQ_apply {C : ℝ → RHMatrix} {D : RHMatrix} {x : ℝ}
    (hC : HasDerivAt C D x) :
    HasDerivAt (fun y => rhModelQ (C y)) (rhModelQ D) x :=
  (rhModelQCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC

private theorem hasDerivAt_rhModelV_apply {C : ℝ → RHMatrix} {D : RHMatrix} {x : ℝ}
    (hC : HasDerivAt C D x) :
    HasDerivAt (fun y => rhModelV (C y)) (rhModelV D) x :=
  (rhModelVCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC

private theorem hasDerivAt_rhModelT_apply {C : ℝ → RHMatrix} {D : RHMatrix} {x : ℝ}
    (hC : HasDerivAt C D x) :
    HasDerivAt (fun y => rhModelT (C y)) (rhModelT D) x :=
  (rhModelTCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC

set_option maxHeartbeats 500000 in
/-- The scalar differential identity and the two first integrals of the actual
deformed model, with no division by (v'). -/
theorem ModelRH.scalar_lax_of_family {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) :
    let q := fun y => rhModelQ (C y)
    let v := fun y => rhModelV (C y)
    let u := fun y => rhModelT (C y)
    deriv q x = (v x - 1 / 2) * deriv v x - (x : ℂ) * deriv (deriv v) x ∧
      (v x - 1 / 2) * deriv q x + deriv u x / 2 - q x * deriv v x = (a : ℂ) ∧
      (deriv q x)^2 + deriv v x * deriv u x = 1 := by
  let q := fun y => rhModelQ (C y)
  let v := fun y => rhModelV (C y)
  let u := fun y => rhModelT (C y)
  let D := deriv C x
  let DD := deriv (deriv C) x
  let W := rhModelSpatialResidue (C x)
  obtain ⟨Q, hQ, hC, _⟩ := ModelRH.time_lax_of_family ha hx hΨ
  have hres : D = rhSigma3Conjugate Q := hC.deriv
  have hCD : D 0 0 + D 1 1 = 0 := by
    rw [hres, rhSigma3Conjugate_entries]
    simp
  have hCdiag := (hΨ x hx).coefficient_diagonal_sum_zero
  have hq : deriv q x = rhModelQ D := (hasDerivAt_rhModelQ_apply hC.differentiableAt.hasDerivAt).deriv
  have hv : deriv v x = rhModelV D := (hasDerivAt_rhModelV_apply hC.differentiableAt.hasDerivAt).deriv
  have hu : deriv u x = rhModelT D := (hasDerivAt_rhModelT_apply hC.differentiableAt.hasDerivAt).deriv
  have hSmooth := ModelRH.contDiffOn_coefficient_of_family ha hΨ
  have hv₂ : deriv (deriv v) x = rhModelV DD := by
    have heq : deriv v =ᶠ[𝓝 x] fun y => rhModelV (deriv C y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hasDerivAt_rhModelV_apply
        ((hSmooth.contDiffAt (Ioi_mem_nhds hy)).differentiableAt (by simp)).hasDerivAt).deriv
    have hD : HasDerivAt (deriv C) DD x :=
      (((hSmooth.contDiffAt (Ioi_mem_nhds hx)).derivWithin (m := 1) (by simp)).differentiableAt
        (by simp)).hasDerivAt
    exact heq.deriv_eq.trans (hasDerivAt_rhModelV_apply hD).deriv
  have hD' : D = !![rhModelQ D, -Complex.I * rhModelV D;
    Complex.I * rhModelT D, -rhModelQ D] := rhModelMatrix_entries D hCD
  have hW' : W = !![v x / 2 - 1 / 4, -Complex.I / 2;
    -Complex.I * q x, -(v x / 2 - 1 / 4)] := rhModelSpatialResidue_entries (C x) hCdiag
  have h12 : (x : ℂ) * DD 0 1 = (W * D - D * W) 0 1 := by
    exact congrArg (fun M : RHMatrix => M 0 1) (ModelRH.coefficient_secondDeriv_of_lax ha hx hΨ)
  have h12' : (x : ℂ) * DD 0 1 =
      -Complex.I * ((v x - 1 / 2) * rhModelV D - rhModelQ D) := by
    rw [h12]
    conv_lhs => rw [hW', hD']
    simp
    ring
  have hQeq : rhModelQ D = (v x - 1 / 2) * rhModelV D - (x : ℂ) * rhModelV DD := by
    have h := congrArg (fun z : ℂ => Complex.I * z) h12'
    change Complex.I * ((x : ℂ) * DD 0 1) =
      Complex.I * (-Complex.I * ((v x - 1 / 2) * rhModelV D - rhModelQ D)) at h
    rw [← mul_assoc Complex.I (-Complex.I), mul_neg, Complex.I_mul_I, neg_neg, one_mul] at h
    unfold rhModelV
    unfold rhModelV at h
    linear_combination h
  have hTrace : Matrix.trace (W * D) =
      (v x - 1 / 2) * rhModelQ D + rhModelT D / 2 - q x * rhModelV D := by
    conv_lhs => rw [hW', hD']
    simp [Matrix.trace, Fin.sum_univ_two]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hTr := ModelRH.trace_spatialResidue_mul_coefficient_deriv ha hx hΨ
  change Matrix.trace (W * D) = (a : ℂ) at hTr
  rw [hTrace] at hTr
  change deriv q x = (v x - 1 / 2) * deriv v x - (x : ℂ) * deriv (deriv v) x ∧ _
  refine ⟨by rw [hq, hv, hv₂]; exact hQeq, ?_, ?_⟩
  · change (v x - 1 / 2) * deriv q x + deriv u x / 2 - q x * deriv v x = _
    rwa [hq, hv, hu]
  · have hd := rhModelEntry_derivative_product (C := C) hC hQ rfl
    change deriv v x * deriv u x = 1 - (deriv q x)^2 at hd
    change (deriv q x)^2 + deriv v x * deriv u x = 1
    linear_combination hd

private theorem tendsto_mul_rho_one_at_zero {a : ℝ} (ha : -1 < a) :
    Tendsto (fun y : ℝ => y * rho a 1 y) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  classical
  have ha₁ : 0 < a + 1 := by linarith
  let g (y : ℝ) := y ^ (a + 1) * if isNonnegativeInteger a then |Real.log y| else 1
  have hg : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    by_cases hi : isNonnegativeInteger a
    · have h := (tendsto_log_mul_rpow_nhdsGT_zero ha₁).abs
      rw [abs_zero] at h
      refine h.congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (le_of_lt hy) _)]
      simp [g, hi, mul_comm]
    · have ht := (Real.continuousAt_rpow_const 0 (a + 1) (Or.inr ha₁.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa only [g, ite_eq_right hi, mul_one, Real.zero_rpow ha₁.ne'] using ht
  have hId : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := hId.add hg
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
  have hp : y * y ^ a = y ^ (a + 1) := by
    rw [Real.rpow_add hy, Real.rpow_one, mul_comm]
  have hp' : y * y.rpow a = y ^ (a + 1) := hp
  simp only [g, rho, Nat.cast_one, add_sub_cancel_right, mul_add, mul_one, ← mul_assoc, hp']

/-- For any actual model family, the derivative term in the primitive relation
vanishes at the hard endpoint throughout (a>-1). -/
theorem ModelRH.tendsto_mul_deriv_v_zero_of_family {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) :
    Tendsto (fun y : ℝ => (y : ℂ) * deriv (fun t => rhModelV (C t)) y)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨E, ε, K, hε, hK, hBound, _, _⟩ := exists_smallTimeModel_v_integral ha
  let v := fun y => rhModelV (C y)
  let w := fun y => rhModelV (E y)
  have hlim : Tendsto (fun y : ℝ => K * (y * rho a 1 y)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_mul_rho_one_at_zero ha).const_mul K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hN : Ioo (0 : ℝ) ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε
  filter_upwards [hN] with y hy
  have heq : v =ᶠ[𝓝 y] w := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
    obtain ⟨⟨Φ, hΦ⟩, _⟩ := hBound s ⟨hs.1, hs.2.le⟩
    exact congrArg rhModelV ((hΨ s hs.1).coefficient_unique hΦ)
  have hB := (hBound y ⟨hy.1, hy.2.le⟩).2
  change ‖(y : ℂ) * deriv v y‖ ≤ _
  rw [heq.deriv_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1.le]
  exact (mul_le_mul_of_nonneg_left hB hy.1.le).trans_eq (by ring)

/-- The integrated upper-right Lax identity. The initial Bessel coefficients
fix the additive constant to zero for the actual deformed model. -/
theorem ModelRH.q_eq_v_of_family {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix} (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) :
    let v := fun y => rhModelV (C y)
    rhModelQ (C x) = (v x)^2 / 2 + v x / 2 - (x : ℂ) * deriv v x := by
  let q := fun y => rhModelQ (C y)
  let v := fun y => rhModelV (C y)
  let F := fun y : ℝ => q y - (v y)^2 / 2 - v y / 2 + (y : ℂ) * deriv v y
  have hSmooth := ModelRH.contDiffOn_coefficient_of_family ha hΨ
  have hF (y : ℝ) (hy : 0 < y) : HasDerivAt F 0 y := by
    have hCS := hSmooth.contDiffAt (Ioi_mem_nhds hy)
    have hCD := (hCS.differentiableAt (by simp)).hasDerivAt
    have hq := hasDerivAt_rhModelQ_apply hCD
    have hv := hasDerivAt_rhModelV_apply hCD
    have hVS : ContDiffAt ℝ ∞ v y :=
      ((rhModelVCLM.restrictScalars ℝ).contDiff.contDiffAt.comp y hCS)
    have hv' := ((hVS.derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
    have hReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
      simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id y).ofReal_comp
    have hScalar := (ModelRH.scalar_lax_of_family ha hy hΨ).1
    change deriv q y = (v y - 1 / 2) * deriv v y - (y : ℂ) * deriv (deriv v) y at hScalar
    refine (((hq.fun_sub ((hv.fun_pow 2).div_const 2)).fun_sub (hv.div_const 2)).fun_add
      (hReal.fun_mul hv')).congr_deriv ?_
    change rhModelQ (deriv C y) - (2 * v y ^ (2 - 1) * rhModelV (deriv C y)) / 2 -
      rhModelV (deriv C y) / 2 + (1 * deriv v y + (y : ℂ) * deriv (deriv v) y) = _
    rw [← hq.deriv, ← hv.deriv]
    norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, one_mul]
    linear_combination hScalar
  let q₀ : ℂ := (((4 * a^2 - 1) * (4 * a^2 - 9) / 128 : ℝ) : ℂ)
  let v₀ : ℂ := (((1 - 4 * a^2) / 8 : ℝ) : ℂ)
  have hC : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∃ Φ, ModelRH a y Φ (C y) := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    exact ⟨Ψ y, hΨ y hy⟩
  have hq₀ : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 q₀) := by
    have ht := rhModelQCLM.continuous.continuousAt.tendsto.comp (tendsto_modelRH_coefficient_besselZero ha hC)
    simpa only [Function.comp_def, rhModelQCLM_apply, rhModelQ_besselZeroFirstCoefficient] using ht
  have hv₀ : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 v₀) := tendsto_modelRH_v_at_zero ha hC
  have hEnd : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (((hq₀.sub ((hv₀.pow 2).div_const 2)).sub (hv₀.div_const 2))).add
      (ModelRH.tendsto_mul_deriv_v_zero_of_family ha hΨ)
    have he : q₀ - v₀^2 / 2 - v₀ / 2 + 0 = 0 := by
      dsimp only [q₀, v₀]
      push_cast
      ring
    rwa [he] at h
  have hFd : DifferentiableOn ℝ F (Ioi 0) := fun y hy => (hF y hy).differentiableAt.differentiableWithinAt
  have hEq : EqOn (deriv F) 0 (Ioi 0) := fun y hy => (hF y hy).deriv
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected hFd hEq
  have hcLim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    exact (hc y hy).symm
  have hc₀ := tendsto_nhds_unique hcLim hEnd
  have h := (hc x hx).trans hc₀
  change q x - (v x)^2 / 2 - v x / 2 + (x : ℂ) * deriv v x = 0 at h
  change q x = (v x)^2 / 2 + v x / 2 - (x : ℂ) * deriv v x
  linear_combination h

/-- Elimination of the auxiliary entries in the two first integrals. This
identity uses the canonical upper-right coefficient and no divided equation. -/
theorem ModelRH.v_firstIntegral_of_family {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix} (hΨ : ∀ y > 0, ModelRH a y (Ψ y) (C y)) :
    let v := fun y => rhModelV (C y)
    (x : ℂ)^2 * (deriv (deriv v) x)^2 +
      (2 * (v x - (x : ℂ) * deriv v x) - 1 / 4) * (deriv v x)^2 +
        2 * (a : ℂ) * deriv v x - 1 = 0 := by
  let v := fun y => rhModelV (C y)
  obtain ⟨hq, ht, hd⟩ := ModelRH.scalar_lax_of_family ha hx hΨ
  change deriv (fun y => rhModelQ (C y)) x =
      (v x - 1 / 2) * deriv v x - (x : ℂ) * deriv (deriv v) x at hq
  change (v x - 1 / 2) * deriv (fun y => rhModelQ (C y)) x +
    deriv (fun y => rhModelT (C y)) x / 2 - rhModelQ (C x) * deriv v x = (a : ℂ) at ht
  change (deriv (fun y => rhModelQ (C y)) x)^2 +
    deriv v x * deriv (fun y => rhModelT (C y)) x = 1 at hd
  have hQ := ModelRH.q_eq_v_of_family ha hx hΨ
  change rhModelQ (C x) = (v x)^2 / 2 + v x / 2 - (x : ℂ) * deriv v x at hQ
  rw [hq] at ht hd
  change (x : ℂ)^2 * (deriv (deriv v) x)^2 +
    (2 * (v x - (x : ℂ) * deriv v x) - 1 / 4) * (deriv v x)^2 +
      2 * (a : ℂ) * deriv v x - 1 = 0
  linear_combination hd - 2 * deriv v x * ht - 2 * (deriv v x)^2 * hQ

set_option maxHeartbeats 500000 in
/-- The real scalar from the actual deformed RHP satisfies equation (9)
throughout the full admissible shape and positive-time range. -/
theorem IsModelSigma.sigmaIIIEquation {a : ℝ} (ha : -1 < a) {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) : SigmaIIIEquation a σ := by
  obtain ⟨C, hC, hExists⟩ := exists_modelRH_coefficient_smooth ha
  let Ψ (y : ℝ) : ℂ → RHMatrix := if hy : 0 < y then Classical.choose (hExists y hy) else 0
  have hΨ (y : ℝ) (hy : 0 < y) : ModelRH a y (Ψ y) (C y) := by
    rw [show Ψ y = Classical.choose (hExists y hy) from dite_eq_left hy]
    exact Classical.choose_spec (hExists y hy)
  let v := fun y => rhModelV (C y)
  let v₀ : ℂ := (1 - 4 * (a : ℂ)^2) / 8
  have hVal (y : ℝ) (hy : 0 < y) : (σ y : ℂ) = (v₀ - v y) / 2 - (y : ℂ) := by
    obtain ⟨Φ, D, hΦ, he⟩ := hσ y hy
    rw [← (hΨ y hy).coefficient_unique hΦ] at he
    dsimp only [v, v₀, rhModelV]
    linear_combination he
  have hσA := hσ.analyticOnNhd ha
  have hVS (y : ℝ) (hy : 0 < y) : ContDiffAt ℝ ∞ v y :=
    ((rhModelVCLM.restrictScalars ℝ).contDiff.contDiffAt.comp y (hC.contDiffAt (Ioi_mem_nhds hy)))
  have hCast₁ (y : ℝ) (hy : 0 < y) :
      ((deriv σ y : ℝ) : ℂ) = -(deriv v y) / 2 - 1 := by
    have hS := (hσA y hy).differentiableAt.hasDerivAt.ofReal_comp
    have hv := ((hVS y hy).differentiableAt (by simp)).hasDerivAt
    have hReal : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := by
      simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id y).ofReal_comp
    have ht : HasDerivAt (fun t => (v₀ - v t) / 2 - (t : ℂ)) (-(deriv v y) / 2 - 1) y := by
      simpa only [zero_sub] using (((hasDerivAt_const y v₀).fun_sub hv).div_const 2).fun_sub hReal
    exact hS.unique (ht.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      exact hVal t ht))
  intro x hx
  have hCast₂ : ((deriv (deriv σ) x : ℝ) : ℂ) = -(deriv (deriv v) x) / 2 := by
    have hS := (((hσA x hx).contDiffAt (n := ∞)).derivWithin (m := 1) (by simp)).differentiableAt
      (by simp)
    have hV := (((hVS x hx).derivWithin (m := 1) (by simp)).differentiableAt (by simp)).hasDerivAt
    have h₁ := hS.hasDerivAt.ofReal_comp
    have h₂ := (hV.fun_neg.div_const 2).sub_const (1 : ℂ)
    exact h₁.unique (h₂.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hCast₁ y hy))
  rw [show iteratedDeriv 2 σ x = deriv (deriv σ) x by
    simp only [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_zero]]
  apply Complex.ofReal_injective
  push_cast
  rw [hVal x hx, hCast₁ x hx, hCast₂]
  have hODE := ModelRH.v_firstIntegral_of_family ha hx hΨ
  change (x : ℂ)^2 * (deriv (deriv v) x)^2 +
    (2 * (v x - (x : ℂ) * deriv v x) - 1 / 4) * (deriv v x)^2 +
      2 * (a : ℂ) * deriv v x - 1 = 0 at hODE
  dsimp only [v₀]
  linear_combination hODE / 4

end PainleveOrthogonalSymplectic
