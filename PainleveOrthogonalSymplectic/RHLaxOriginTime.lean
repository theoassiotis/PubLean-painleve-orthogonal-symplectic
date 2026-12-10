module

public import PainleveOrthogonalSymplectic.RHOriginFlat
public import PainleveOrthogonalSymplectic.RHOriginJump
public import PainleveOrthogonalSymplectic.RHLaxAlgebra
public import PainleveOrthogonalSymplectic.RHModelFromCircle
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

/-!
The explicit origin contribution to the time Lax equation. A resolvent
identity removes the slit from the scaled logarithmic derivative.
-/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- One time derivative shifts the Cauchy exponent down by one. -/
theorem rhOriginCauchyTimeJet_one_eq_shift (a x : ℝ) (ξ : ℂ) :
    rhOriginCauchyTimeJet a 1 x ξ = (-2 : ℂ) * rhOriginCauchy (a - 1) x ξ := by
  rw [rhOriginCauchyTimeJet, rhOriginCauchy_eq_positiveIntegral]
  simp only [Nat.cast_one, pow_one]
  ring

theorem hasDerivAt_rhOriginCauchy_shift (a : ℝ) {x : ℝ} (hx : 0 < x) {ξ : ℂ}
    (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (fun y : ℝ => rhOriginCauchy a y ξ) ((-2 : ℂ) * rhOriginCauchy (a - 1) x ξ) x := by
  simpa only [rhOriginCauchyTimeJet_zero, zero_add, rhOriginCauchyTimeJet_one_eq_shift] using
    hasDerivAt_rhOriginCauchyTimeJet a 0 hx hξ

/-- The fixed positive-time Cauchy derivative has its endpoint value with
a uniform linear remainder on the full slit plane. -/
theorem exists_norm_deriv_rhOriginCauchy_sub_endpoint_le (a : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Complex.slitPlane, ‖ξ‖ ≤ 1 / 2 →
      ‖deriv (fun y => rhOriginCauchy a y ξ) x - (-2 : ℂ) * rhOriginCauchy (a - 1) x 0‖ ≤
        C * ‖ξ‖ := by
  obtain ⟨B, hB, hbound⟩ := exists_norm_rhOriginCauchy_sub_zero_le_mul_norm (a - 1) hx
  refine ⟨2 * B, by positivity, fun ξ hξ hξn => ?_⟩
  rw [(hasDerivAt_rhOriginCauchy_shift a hx hξ).deriv, ← mul_sub, norm_mul]
  have htwo : ‖(-2 : ℂ)‖ = 2 := by norm_num
  rw [htwo, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbound ξ hξ hξn) (by norm_num)

/-- Clearing the scalar resolvent cancels the slit contribution in the
combination that occurs in the time logarithmic derivative. -/
theorem rhOriginCauchy_add_mul_shift (a : ℝ) {x : ℝ} (hx : 0 < x) {ξ : ℂ}
    (hξ : ξ ∈ Complex.slitPlane) :
    rhOriginCauchy a x ξ + ξ * rhOriginCauchy (a - 1) x ξ =
      Complex.exp (-ξ) * rhOriginCauchy a x 0 := by
  rw [rhOriginCauchy_eq_positiveIntegral a x ξ, rhOriginCauchy_eq_positiveIntegral (a - 1) x ξ,
    rhOriginCauchy_eq_positiveIntegral a x 0, rhOriginPositiveIntegral_eq_at_zero_sub a hx hξ,
    neg_zero, Complex.exp_zero]
  ring

/-- The origin factors to the right of the unipotent Cauchy factor. -/
def rhOriginSpectralFactor (a x : ℝ) (ξ : ℂ) : RHMatrix :=
  rhDiagonal (Complex.exp ((x : ℂ) / ξ)) (Complex.exp (-(x : ℂ) / ξ)) *
    (rhDiagonal (ξ ^ ((a : ℂ) / 2)) (ξ ^ (-(a : ℂ) / 2)) * rhSectorFactor a ξ)

theorem rhOriginFactor_eq_upper_mul_spectral (a x : ℝ) (ξ : ℂ) :
    rhOriginFactor a x ξ = rhUpper (rhOriginCauchy a x ξ) * rhOriginSpectralFactor a x ξ := by
  simp only [rhOriginFactor, rhOriginSpectralFactor, Matrix.mul_assoc]

theorem det_rhOriginSpectralFactor (a x : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (rhOriginSpectralFactor a x ξ).det = 1 := by
  have h := det_rhOriginFactor a x hξ
  rwa [rhOriginFactor_eq_upper_mul_spectral, Matrix.det_mul, det_rhUpper, one_mul] at h

private def originE12 : RHMatrix := Matrix.single 0 1 1

private theorem hasDerivAt_rhUpper_time {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => rhUpper (f y)) (f' • originE12) x := by
  have he (w : ℂ) : rhUpper w = (1 : RHMatrix) + w • originE12 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhUpper, originE12]
  simp_rw [he]
  simpa only [zero_add] using (hasDerivAt_const x (1 : RHMatrix)).fun_add (hf.smul_const originE12)

private theorem hasDerivAt_originDiagonal {x : ℝ} (ξ : ℂ) :
    let D : ℝ → RHMatrix := fun y =>
      rhDiagonal (Complex.exp ((y : ℂ) / ξ)) (Complex.exp (-(y : ℂ) / ξ))
    HasDerivAt D (ξ⁻¹ • (rhSigma3 * D x)) x := by
  dsimp only
  have hcoe : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
  have hp := (hcoe.mul_const ξ⁻¹).cexp
  have hm := (hcoe.mul_const ξ⁻¹).neg.cexp
  have he (p q : ℂ) : rhDiagonal p q =
      p • Matrix.single 0 0 (1 : ℂ) + q • (Matrix.single 1 1 (1 : ℂ) : RHMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
  have hfun : (fun y : ℝ => rhDiagonal (Complex.exp ((y : ℂ) / ξ)) (Complex.exp (-(y : ℂ) / ξ))) =
      fun y : ℝ => Complex.exp ((y : ℂ) * ξ⁻¹) • Matrix.single 0 0 (1 : ℂ) +
        Complex.exp (-((y : ℂ) * ξ⁻¹)) • (Matrix.single 1 1 (1 : ℂ) : RHMatrix) := by
    funext y
    simp only [he, div_eq_mul_inv, neg_mul]
  rw [hfun]
  have h := (hp.smul_const (Matrix.single 0 0 (1 : ℂ) : RHMatrix)).fun_add
    (hm.smul_const (Matrix.single 1 1 (1 : ℂ) : RHMatrix))
  refine h.congr_deriv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhSigma3, rhDiagonal, div_eq_mul_inv, mul_comm]

theorem hasDerivAt_rhOriginSpectralFactor (a : ℝ) {x : ℝ} (ξ : ℂ) :
    HasDerivAt (fun y => rhOriginSpectralFactor a y ξ)
      (ξ⁻¹ • (rhSigma3 * rhOriginSpectralFactor a x ξ)) x := by
  let M := rhDiagonal (ξ ^ ((a : ℂ) / 2)) (ξ ^ (-(a : ℂ) / 2)) * rhSectorFactor a ξ
  have h := (hasDerivAt_originDiagonal (x := x) ξ).mul_const M
  simpa only [rhOriginSpectralFactor, M, smul_mul_assoc, Matrix.mul_assoc] using h

/-- The analytic core obtained after multiplying the logarithmic time
derivative of the origin factor by the spectral coordinate. -/
def rhOriginScaledTimeCore (a x : ℝ) (ξ : ℂ) : RHMatrix :=
  rhSigma3 - (2 * Complex.exp (-ξ) * rhOriginCauchy a x 0) •
    (Matrix.single 0 1 (1 : ℂ) : RHMatrix)

private theorem originE12_mul_adjugate_upper (c : ℂ) :
    originE12 * (rhUpper c).adjugate = originE12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [originE12, rhUpper, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

private theorem rhSigma3Conjugate_upper (c : ℂ) :
    rhSigma3Conjugate (rhUpper c) = rhSigma3 - (2 * c) • originE12 := by
  rw [rhSigma3Conjugate_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhUpper, rhSigma3, rhDiagonal, originE12]

private theorem scaled_rhOriginFactor_jet_eq_core (a : ℝ) {x : ℝ} (hx : 0 < x) {ξ : ℂ}
    (hξ : ξ ∈ Complex.slitPlane) :
    let U := rhUpper (rhOriginCauchy a x ξ)
    let Ux := ((-2 : ℂ) * rhOriginCauchy (a - 1) x ξ) • originE12
    let E := rhOriginSpectralFactor a x ξ
    ξ • rhQuotient ((Ux + ξ⁻¹ • (U * rhSigma3)) * E) (rhOriginFactor a x ξ) =
      rhOriginScaledTimeCore a x ξ := by
  dsimp only
  rw [rhOriginFactor_eq_upper_mul_spectral,
    scaled_rhTimeQuotient_factorization _ _ _ (Complex.slitPlane_ne_zero hξ)
      (det_rhOriginSpectralFactor a x (Complex.slitPlane_ne_zero hξ)),
    rhSigma3Conjugate_upper, smul_smul, smul_mul_assoc, originE12_mul_adjugate_upper]
  have he : ξ * ((-2 : ℂ) * rhOriginCauchy (a - 1) x ξ) - 2 * rhOriginCauchy a x ξ =
      -(2 * Complex.exp (-ξ) * rhOriginCauchy a x 0) := by
    linear_combination -2 * rhOriginCauchy_add_mul_shift a hx hξ
  rw [show (ξ * ((-2 : ℂ) * rhOriginCauchy (a - 1) x ξ)) • originE12 +
      (rhSigma3 - (2 * rhOriginCauchy a x ξ) • originE12) =
      rhSigma3 + (ξ * ((-2 : ℂ) * rhOriginCauchy (a - 1) x ξ) -
        2 * rhOriginCauchy a x ξ) • originE12 by rw [sub_smul]; abel, he]
  simp only [rhOriginScaledTimeCore, neg_smul, sub_eq_add_neg, originE12]

/-- The actual time derivative of RHP 2.1(d), with its singular coefficient
written as a function analytic through the full local contour. -/
theorem hasDerivAt_rhOriginFactor_time (a : ℝ) {x : ℝ} (hx : 0 < x) {ξ : ℂ}
    (hξ : ξ ∈ Complex.slitPlane) :
    HasDerivAt (fun y => rhOriginFactor a y ξ)
      (ξ⁻¹ • (rhOriginScaledTimeCore a x ξ * rhOriginFactor a x ξ)) x := by
  let U := rhUpper (rhOriginCauchy a x ξ)
  let Ux := ((-2 : ℂ) * rhOriginCauchy (a - 1) x ξ) • originE12
  let E := rhOriginSpectralFactor a x ξ
  let V := (Ux + ξ⁻¹ • (U * rhSigma3)) * E
  have hu := hasDerivAt_rhUpper_time (hasDerivAt_rhOriginCauchy_shift a hx hξ)
  have he := hasDerivAt_rhOriginSpectralFactor a (x := x) ξ
  have hV : HasDerivAt (fun y => rhOriginFactor a y ξ) V x := by
    have h := hu.fun_mul he
    simp only [rhOriginFactor_eq_upper_mul_spectral]
    refine h.congr_deriv ?_
    simp only [V, U, Ux, E, add_mul, Matrix.mul_smul, smul_mul_assoc, Matrix.mul_assoc]
  have hz := Complex.slitPlane_ne_zero hξ
  have hdet := det_rhOriginFactor a x hz
  have hcore := scaled_rhOriginFactor_jet_eq_core a hx hξ
  change ξ • rhQuotient V (rhOriginFactor a x ξ) = rhOriginScaledTimeCore a x ξ at hcore
  refine hV.congr_deriv ?_
  rw [← hcore, smul_mul_assoc, rhQuotient_reconstruct _ _ hdet, smul_smul,
    inv_mul_cancel₀ hz, one_smul]

/-- The scaled origin core extends holomorphically through every point, including
the origin and the negative real cut. -/
theorem analyticAt_rhOriginScaledTimeCore (a x : ℝ) (ξ : ℂ) :
    AnalyticAt ℂ (rhOriginScaledTimeCore a x) ξ := by
  unfold rhOriginScaledTimeCore
  exact analyticAt_const.sub
    (((analyticAt_const.mul analyticAt_id.neg.cexp).mul analyticAt_const).smul analyticAt_const)

theorem rhOriginScaledTimeCore_zero (a x : ℝ) :
    rhOriginScaledTimeCore a x 0 = rhSigma3Conjugate (rhUpper (rhOriginCauchy a x 0)) := by
  simp [rhOriginScaledTimeCore, rhSigma3Conjugate_upper, originE12]

/-- The explicit local extension of the model's scaled time logarithmic derivative
after left multiplication of the origin factor by a time-dependent prefactor. -/
def rhOriginScaledTimeExtension (a x : ℝ) (B Bx : ℂ → RHMatrix) (ξ : ℂ) : RHMatrix :=
  rhQuotient (ξ • Bx ξ + B ξ * rhOriginScaledTimeCore a x ξ) (B ξ)

theorem analyticAt_rhOriginScaledTimeExtension (a x : ℝ) {B Bx : ℂ → RHMatrix} {ξ : ℂ}
    (hB : AnalyticAt ℂ B ξ) (hBx : AnalyticAt ℂ Bx ξ) :
    AnalyticAt ℂ (rhOriginScaledTimeExtension a x B Bx) ξ :=
  analyticAt_rhQuotient ((analyticAt_id.smul hBx).add
    (hB.mul (analyticAt_rhOriginScaledTimeCore a x ξ))) hB

theorem analyticOnNhd_rhOriginScaledTimeExtension (a x : ℝ) {B Bx : ℂ → RHMatrix} {S : Set ℂ}
    (hB : AnalyticOnNhd ℂ B S) (hBx : AnalyticOnNhd ℂ Bx S) :
    AnalyticOnNhd ℂ (rhOriginScaledTimeExtension a x B Bx) S :=
  fun ξ hξ => analyticAt_rhOriginScaledTimeExtension a x (hB ξ hξ) (hBx ξ hξ)

theorem rhOriginScaledTimeExtension_zero (a x : ℝ) (B Bx : ℂ → RHMatrix) :
    rhOriginScaledTimeExtension a x B Bx 0 =
      rhSigma3Conjugate (B 0 * rhUpper (rhOriginCauchy a x 0)) := by
  rw [rhOriginScaledTimeExtension, zero_smul, zero_add, rhOriginScaledTimeCore_zero,
    rhSigma3Conjugate_mul]
  rfl

private theorem hasDerivAt_mul_rhOriginFactor_time {a x : ℝ} (hx : 0 < x) {ξ : ℂ}
    (hξ : ξ ∈ Complex.slitPlane) {B : ℝ → RHMatrix} {Bx : RHMatrix}
    (hB : HasDerivAt B Bx x) :
    HasDerivAt (fun y => B y * rhOriginFactor a y ξ)
      ((Bx + ξ⁻¹ • (B x * rhOriginScaledTimeCore a x ξ)) * rhOriginFactor a x ξ) x := by
  refine (hB.fun_mul (hasDerivAt_rhOriginFactor_time a hx hξ)).congr_deriv ?_
  simp only [add_mul, Matrix.mul_smul, smul_mul_assoc, Matrix.mul_assoc]

/-- Local time differentiation of the actual model construction in the disk.
An eventual equality in time suffices for the gluing formula. -/
theorem scaled_rhQuotient_eq_rhOriginScaledTimeExtension {a x : ℝ} (hx : 0 < x)
    {ξ : ℂ} (hξ : ξ ∈ rhDomain) {Ψ B : ℝ → ℂ → RHMatrix} {Ψx Bx : ℂ → RHMatrix}
    (hfac : (fun y => Ψ y ξ) =ᶠ[𝓝 x] fun y => B y ξ * rhOriginFactor a y ξ)
    (hB : HasDerivAt (fun y => B y ξ) (Bx ξ) x)
    (hΨ : HasDerivAt (fun y => Ψ y ξ) (Ψx ξ) x) :
    ξ • rhQuotient (Ψx ξ) (Ψ x ξ) = rhOriginScaledTimeExtension a x (B x) Bx ξ := by
  let F := rhOriginFactor a x ξ
  let G := Bx ξ + ξ⁻¹ • (B x ξ * rhOriginScaledTimeCore a x ξ)
  have hValue : Ψ x ξ = B x ξ * F := hfac.eq_of_nhds
  have hProduct := hasDerivAt_mul_rhOriginFactor_time (a := a) hx (slit_of_mem_rhDomain hξ) hB
  have hJet : Ψx ξ = G * F := hΨ.unique (hProduct.congr_of_eventuallyEq hfac)
  have hdet : F.det = 1 := det_rhOriginFactor a x hξ.1
  rw [hValue, hJet, rhQuotient_mul_right _ _ F hdet, rhOriginScaledTimeExtension]
  have hG : ξ • G = ξ • Bx ξ + B x ξ * rhOriginScaledTimeCore a x ξ := by
    simp only [G, smul_add, smul_smul, mul_inv_cancel₀ hξ.1, one_smul]
  simp only [rhQuotient, ← smul_mul_assoc, hG]

/-- A fixed determinant-one right factor drops out of the scaled time quotient.
This applies to the exterior zero-time Bessel factor. -/
theorem scaled_rhQuotient_eq_of_static_right_factor {x : ℝ} {ξ : ℂ}
    {F : RHMatrix} (hF : F.det = 1) {Ψ B : ℝ → RHMatrix} {Ψx Bx : RHMatrix}
    (hfac : Ψ =ᶠ[𝓝 x] fun y => B y * F) (hB : HasDerivAt B Bx x)
    (hΨ : HasDerivAt Ψ Ψx x) :
    ξ • rhQuotient Ψx (Ψ x) = ξ • rhQuotient Bx (B x) := by
  have hJet := hΨ.unique ((hB.mul_const F).congr_of_eventuallyEq hfac)
  rw [hJet, hfac.eq_of_nhds, rhQuotient_mul_right _ _ F hF]

/-- The explicit extension for the actual interior branch of the circle-glued model.
Only the ordinary circle solution varies in the analytic left prefactor. -/
theorem scaled_rhQuotient_modelCircleGlue_inside {a x R : ℝ} (hx : 0 < x)
    {ξ : ℂ} (hξ : ξ ∈ rhDomain) (hInside : ‖ξ‖ < R)
    {inside outside : ℝ → ℂ → RHMatrix} {A Θ : ℂ → RHMatrix} {inside_x Ψx : RHMatrix}
    (hTime : HasDerivAt (fun y => inside y ξ) inside_x x)
    (hΨ : HasDerivAt (fun y => rhModelCircleGlue R (inside y) (outside y)
      (fun z => A z * rhOriginFactor a y z) Θ ξ) Ψx x) :
    ξ • rhQuotient Ψx
        (rhModelCircleGlue R (inside x) (outside x) (fun z => A z * rhOriginFactor a x z) Θ ξ) =
      rhOriginScaledTimeExtension a x (fun z => inside x z * A z)
        (fun _ => inside_x * A ξ) ξ := by
  let Φ (y : ℝ) := rhModelCircleGlue R (inside y) (outside y)
    (fun z => A z * rhOriginFactor a y z) Θ
  let B (y : ℝ) (z : ℂ) := inside y z * A z
  let Bx : ℂ → RHMatrix := fun _ => inside_x * A ξ
  have hFac : (fun y => Φ y ξ) =ᶠ[𝓝 x] fun y => B y ξ * rhOriginFactor a y ξ :=
    Eventually.of_forall fun y => by
      simp only [Φ, B, rhModelCircleGlue, ite_eq_left hξ, ite_eq_left hInside, Matrix.mul_assoc]
  have hB : HasDerivAt (fun y => B y ξ) (Bx ξ) x := hTime.mul_const (A ξ)
  change ξ • rhQuotient Ψx (Φ x ξ) = rhOriginScaledTimeExtension a x (B x) Bx ξ
  exact scaled_rhQuotient_eq_rhOriginScaledTimeExtension hx hξ
    (Ψ := Φ) (B := B) (Ψx := fun _ => Ψx) (Bx := Bx) hFac hB hΨ

/-- The zero-time Bessel factor cancels in the exterior branch of the actual
circle-glued model, leaving the scaled quotient of its circle error. -/
theorem scaled_rhQuotient_modelCircleGlue_outside {a x R : ℝ}
    {ξ : ℂ} (hξ : ξ ∈ rhDomain) (hOutside : R ≤ ‖ξ‖)
    {inside outside : ℝ → ℂ → RHMatrix} {A Θ : ℂ → RHMatrix} {outside_x Ψx : RHMatrix}
    (hΘ : (Θ ξ).det = 1) (hTime : HasDerivAt (fun y => outside y ξ) outside_x x)
    (hΨ : HasDerivAt (fun y => rhModelCircleGlue R (inside y) (outside y)
      (fun z => A z * rhOriginFactor a y z) Θ ξ) Ψx x) :
    ξ • rhQuotient Ψx
        (rhModelCircleGlue R (inside x) (outside x) (fun z => A z * rhOriginFactor a x z) Θ ξ) =
      ξ • rhQuotient outside_x (outside x ξ) := by
  let Φ (y : ℝ) := rhModelCircleGlue R (inside y) (outside y)
    (fun z => A z * rhOriginFactor a y z) Θ ξ
  have hFac : Φ =ᶠ[𝓝 x] fun y => outside y ξ * Θ ξ :=
    Eventually.of_forall fun y => by
      simp only [Φ, rhModelCircleGlue, ite_eq_left hξ, ite_eq_right (not_lt_of_ge hOutside)]
  change ξ • rhQuotient Ψx (Φ x) = ξ • rhQuotient outside_x (outside x ξ)
  exact scaled_rhQuotient_eq_of_static_right_factor hΘ (Ψ := Φ) (B := fun y => outside y ξ)
    hFac hTime hΨ

/-- The actual time derivative of the glued model from the two time derivatives
of its ordinary circle solution. The Bessel exterior and the local analytic
prefactor (A) are independent of time. -/
theorem hasDerivAt_rhModelCircleGlue_time {a x R : ℝ} (hx : 0 < x)
    {ξ : ℂ} (hξ : ξ ∈ rhDomain)
    {inside outside : ℝ → ℂ → RHMatrix} {A Θ : ℂ → RHMatrix} {inside_x outside_x : RHMatrix}
    (hInside : HasDerivAt (fun y => inside y ξ) inside_x x)
    (hOutside : HasDerivAt (fun y => outside y ξ) outside_x x) :
    HasDerivAt (fun y => rhModelCircleGlue R (inside y) (outside y)
      (fun z => A z * rhOriginFactor a y z) Θ ξ)
      (if ‖ξ‖ < R then
        (inside_x * A ξ + ξ⁻¹ •
          ((inside x ξ * A ξ) * rhOriginScaledTimeCore a x ξ)) * rhOriginFactor a x ξ
        else outside_x * Θ ξ) x := by
  by_cases hR : ‖ξ‖ < R
  · rw [ite_eq_left hR]
    exact (hasDerivAt_mul_rhOriginFactor_time (a := a) hx (slit_of_mem_rhDomain hξ)
      (hInside.mul_const (A ξ))).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by
        simp only [rhModelCircleGlue, ite_eq_left hξ, ite_eq_left hR, Matrix.mul_assoc])
  · rw [ite_eq_right hR]
    exact (hOutside.mul_const (Θ ξ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by
        simp only [rhModelCircleGlue, ite_eq_left hξ, ite_eq_right hR])

/-- A time-dependent matching identity across the circle gives equality of the
interior and exterior analytic expressions for the scaled time quotient. -/
theorem rhOriginScaledTimeExtension_eq_scaled_exterior_of_matching
    {a x : ℝ} (hx : 0 < x) {ξ : ℂ} (hξ : ξ ∈ rhDomain)
    {B O : ℝ → ℂ → RHMatrix} {Bx Ox Θ : ℂ → RHMatrix} (hΘ : (Θ ξ).det = 1)
    (hMatch : (fun y => O y ξ * Θ ξ) =ᶠ[𝓝 x] fun y => B y ξ * rhOriginFactor a y ξ)
    (hB : HasDerivAt (fun y => B y ξ) (Bx ξ) x)
    (hO : HasDerivAt (fun y => O y ξ) (Ox ξ) x) :
    rhOriginScaledTimeExtension a x (B x) Bx ξ = ξ • rhQuotient (Ox ξ) (O x ξ) := by
  let Ψ (y : ℝ) (z : ℂ) := O y z * Θ z
  let Ψx (z : ℂ) := Ox z * Θ z
  have hΨ : HasDerivAt (fun y => Ψ y ξ) (Ψx ξ) x := hO.mul_const (Θ ξ)
  have h := scaled_rhQuotient_eq_rhOriginScaledTimeExtension hx hξ (Ψ := Ψ)
    (Ψx := Ψx) (B := B) (Bx := Bx) hMatch hB hΨ
  change ξ • rhQuotient (Ox ξ * Θ ξ) (O x ξ * Θ ξ) =
    rhOriginScaledTimeExtension a x (B x) Bx ξ at h
  rw [rhQuotient_mul_right _ _ _ hΘ] at h
  exact h.symm

/-- The origin residue obtained from the exact local extension. The convergence
is through the full punctured model domain, including approach to its rays. -/
theorem tendsto_scaled_rhQuotient_at_origin {a x : ℝ} (hx : 0 < x) {R : ℝ} (hR : 0 < R)
    {Ψ B : ℝ → ℂ → RHMatrix} {Ψx Bx : ℂ → RHMatrix}
    (hfac : ∀ ξ ∈ rhDomain ∩ Metric.ball 0 R,
      (fun y => Ψ y ξ) =ᶠ[𝓝 x] fun y => B y ξ * rhOriginFactor a y ξ)
    (hB : ∀ ξ ∈ rhDomain ∩ Metric.ball 0 R, HasDerivAt (fun y => B y ξ) (Bx ξ) x)
    (hΨ : ∀ ξ ∈ rhDomain ∩ Metric.ball 0 R, HasDerivAt (fun y => Ψ y ξ) (Ψx ξ) x)
    (hB₀ : AnalyticAt ℂ (B x) (0 : ℂ)) (hBx₀ : AnalyticAt ℂ Bx (0 : ℂ)) :
    Tendsto (fun ξ => ξ • rhQuotient (Ψx ξ) (Ψ x ξ)) (𝓝[rhDomain] (0 : ℂ))
      (𝓝 (rhSigma3Conjugate (B x 0 * rhUpper (rhOriginCauchy a x 0)))) := by
  rw [← rhOriginScaledTimeExtension_zero a x (B x) Bx]
  have h := (analyticAt_rhOriginScaledTimeExtension a x hB₀ hBx₀).continuousAt.tendsto
  apply (h.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hR)]
    with ξ hξ hξR
  exact (scaled_rhQuotient_eq_rhOriginScaledTimeExtension hx hξ (hfac ξ ⟨hξ, hξR⟩)
    (hB ξ ⟨hξ, hξR⟩) (hΨ ξ ⟨hξ, hξR⟩)).symm

/-- A holomorphic scaled time quotient has its explicit simple pole plus a
uniform bounded remainder throughout the punctured model domain near zero. -/
theorem exists_eventually_norm_sub_simple_pole_le {G H : ℂ → RHMatrix}
    (hH : AnalyticAt ℂ H (0 : ℂ))
    (hEq : ∀ᶠ ξ in 𝓝[rhDomain] (0 : ℂ), H ξ = ξ • G ξ) :
    ∃ C > (0 : ℝ), ∀ᶠ ξ in 𝓝[rhDomain] (0 : ℂ), ‖G ξ - ξ⁻¹ • H 0‖ ≤ C := by
  let C := ‖deriv H (0 : ℂ)‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have hSlope := hH.differentiableAt.hasDerivAt.tendsto_slope.norm.eventually_le_const
    (lt_add_one (‖deriv H (0 : ℂ)‖))
  have hDomain : 𝓝[rhDomain] (0 : ℂ) ≤ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_mono _ (fun _ hξ => mem_compl_singleton_iff.mpr hξ.1)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hSlope.filter_mono hDomain, hEq, self_mem_nhdsWithin] with ξ hSlope hξ hDom
  rwa [slope_def_module, sub_zero, hξ, smul_sub, smul_smul, inv_mul_cancel₀ hDom.1, one_smul] at hSlope

end PainleveOrthogonalSymplectic
