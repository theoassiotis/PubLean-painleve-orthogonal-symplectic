module

public import PainleveOrthogonalSymplectic.BesselKIntegerIntegral
public import PainleveOrthogonalSymplectic.RHLaxOriginSpatial
import all PainleveOrthogonalSymplectic.BesselMatching
import all PainleveOrthogonalSymplectic.RHMatchingIntegerCircle
import all PainleveOrthogonalSymplectic.BesselKContinuation
import all PainleveOrthogonalSymplectic.RHLaxOriginSpatial
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The spatial equation for the actual zero-time Bessel model (33). -/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

open private principalHalfPower_mem_slit principalHalfPower_sq
  from PainleveOrthogonalSymplectic.BesselMatching
open private sine_ne_zero_of_not_integer from PainleveOrthogonalSymplectic.RHMatchingIntegerCircle
open private besselModelK_eq_noninteger from PainleveOrthogonalSymplectic.BesselKContinuation
open private hasDerivAt_rhSectorFactor_spatial from PainleveOrthogonalSymplectic.RHLaxOriginSpatial

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

private theorem besselModelK_natCast_ode_positive (m : ℕ) {x : ℝ} (hx : 1 < x) :
    (x : ℂ)^2 * deriv (deriv (besselModelK (m : ℝ))) (x : ℂ) +
      (x : ℂ) * deriv (besselModelK (m : ℝ)) (x : ℂ) -
      ((x : ℂ)^2 + (m : ℂ)^2) * besselModelK (m : ℝ) (x : ℂ) = 0 := by
  have hν : -(1 / 2 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hs : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using zero_lt_one.trans hx)
  have he : (fun y : ℝ => ((deriv (kRealBesselKIntegral (m : ℝ)) y : ℝ) : ℂ)) =ᶠ[𝓝 x]
      fun y : ℝ => deriv (besselModelK (m : ℝ)) (y : ℂ) := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact deriv_kRealBesselKIntegral_eq_modelK_natCast m hy
  have h₁ := (kRealBesselKIntegral_argumentJets hν hx).2.ofReal_comp
  have h₂ := (analyticAt_besselModelK (m : ℝ) hs).deriv.differentiableAt.hasDerivAt.comp_ofReal
  have he₂ : ((deriv (deriv (kRealBesselKIntegral (m : ℝ))) x : ℝ) : ℂ) =
      deriv (deriv (besselModelK (m : ℝ))) (x : ℂ) :=
    ((h₁.congr_of_eventuallyEq he.symm).deriv).symm.trans h₂.deriv
  rw [← he₂, ← deriv_kRealBesselKIntegral_eq_modelK_natCast m hx,
    ← kRealBesselKIntegral_eq_modelK_natCast m hx]
  exact_mod_cast kRealBesselKIntegral_ode hν hx

/-- The removable integer-order K satisfies the same equation on the whole
principal slit plane. The positive-axis integral identifies the two spatial jets. -/
theorem besselModelK_natCast_ode (m : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z^2 * deriv (deriv (besselModelK (m : ℝ))) z + z * deriv (besselModelK (m : ℝ)) z -
      (z^2 + (m : ℂ)^2) * besselModelK (m : ℝ) z = 0 := by
  let K := besselModelK (m : ℝ)
  let F (w : ℂ) := w^2 * deriv (deriv K) w + w * deriv K w - (w^2 + (m : ℂ)^2) * K w
  have hF : AnalyticOnNhd ℂ F Complex.slitPlane := by
    intro w hw
    have hK := analyticAt_besselModelK (m : ℝ) hw
    exact (((analyticAt_id.pow 2).mul hK.deriv.deriv).add (analyticAt_id.mul hK.deriv)).sub
      (((analyticAt_id.pow 2).add analyticAt_const).mul hK)
  have hConnected := (Complex.starConvex_one_slitPlane.isPathConnected
    Complex.one_mem_slitPlane).isConnected.isPreconnected
  have hCenter : (2 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hClosure : (2 : ℂ) ∈ closure ({w | F w = 0} \ {(2 : ℂ)}) := by
    have ht : Tendsto (fun n : ℕ => ((2 + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (2 : ℂ)) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 2).ofReal
    apply mem_closure_of_tendsto ht
    apply Eventually.of_forall
    intro n
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    refine ⟨besselModelK_natCast_ode_positive m (by linarith), ?_⟩
    simp only [Set.mem_singleton_iff]
    intro he
    have he' : (2 : ℝ) + 1 / ((n : ℝ) + 1) = 2 := by
      simpa only [Complex.ofReal_re, show (2 : ℂ).re = 2 by norm_num] using congrArg Complex.re he
    linarith
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Complex.slitPlane :=
    fun _ _ => analyticAt_const
  exact hF.eqOn_of_preconnected_of_mem_closure hzero hConnected hCenter hClosure hz

theorem besselModelK_ode {a : ℝ} (ha : -1 < a) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z^2 * deriv (deriv (besselModelK a)) z + z * deriv (besselModelK a) z -
      (z^2 + (a : ℂ)^2) * besselModelK a z = 0 := by
  by_cases hN : isNonnegativeInteger a
  · obtain ⟨m, rfl⟩ := hN
    simpa only [Complex.ofReal_natCast] using besselModelK_natCast_ode m hz
  · rw [besselModelK_eq_noninteger (sine_ne_zero_of_not_integer ha hN)]
    exact besselKNoninteger_ode (a : ℂ) hz

/-- Principal square-root jet in the spectral variable, off its cut. -/
theorem hasDerivAt_rhBesselHalfPower {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun w : ℂ => w ^ (1 / 2 : ℂ)) (2 * z ^ (1 / 2 : ℂ))⁻¹ z := by
  let u := z ^ (1 / 2 : ℂ)
  have hu : u ≠ 0 := Complex.slitPlane_ne_zero (principalHalfPower_mem_slit (Complex.slitPlane_ne_zero hz))
  have h := (Complex.hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hz).hasDerivAt
  rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hz), Complex.cpow_one] at h
  have hsq : u^2 = z := principalHalfPower_sq z
  refine h.congr_deriv ?_
  change (1 / 2 : ℂ) * (u / z) = (2 * u)⁻¹
  rw [← hsq]
  field_simp

private theorem hasDerivAt_rhBesselColumn {f : ℂ → ℂ} (a : ℂ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane)
    (hf : AnalyticAt ℂ f (z ^ (1 / 2 : ℂ)))
    (hODE : let u := z ^ (1 / 2 : ℂ)
      u^2 * deriv (deriv f) u + u * deriv f u - (u^2 + a^2) * f u = 0) :
    let u := z ^ (1 / 2 : ℂ)
    let p := Complex.I * (Real.pi : ℂ)
    HasDerivAt (fun w : ℂ => f (w ^ (1 / 2 : ℂ)))
      ((-Complex.I / (2 * (Real.pi : ℂ) * z)) * (p * u * deriv f u)) z ∧
    HasDerivAt (fun w : ℂ => p * w ^ (1 / 2 : ℂ) * deriv f (w ^ (1 / 2 : ℂ)))
      ((p / 2 * (1 + a^2 / z)) * f u) z := by
  let u := z ^ (1 / 2 : ℂ)
  let p := Complex.I * (Real.pi : ℂ)
  have hu : u ≠ 0 := Complex.slitPlane_ne_zero (principalHalfPower_mem_slit (Complex.slitPlane_ne_zero hz))
  have hsq : u^2 = z := principalHalfPower_sq z
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hroot := hasDerivAt_rhBesselHalfPower hz
  dsimp only at hODE ⊢
  constructor
  · refine (hf.differentiableAt.hasDerivAt.comp z hroot).congr_deriv ?_
    change deriv f u * (2 * u)⁻¹ =
      (-Complex.I / (2 * (Real.pi : ℂ) * z)) * (p * u * deriv f u)
    rw [← hsq]
    unfold p
    field_simp
    linear_combination deriv f u * Complex.I_mul_I
  · have h1 := hroot.const_mul p
    have h2 := hf.deriv.differentiableAt.hasDerivAt.comp z hroot
    refine (h1.fun_mul h2).congr_deriv ?_
    change p * (2*u)⁻¹ * deriv f u + (p*u) * (deriv (deriv f) u * (2*u)⁻¹) =
      p / 2 * (1 + a^2 / z) * f u
    rw [← hsq]
    change u^2 * deriv (deriv f) u + u * deriv f u - (u^2+a^2) * f u = 0 at hODE
    field_simp
    linear_combination p * hODE

private theorem hasDerivAt_rhMatrix_of_entries {F : ℂ → RHMatrix} {D : RHMatrix} {z : ℂ}
    (h : ∀ i j, HasDerivAt (fun w => F w i j) (D i j) z) : HasDerivAt F D z := by
  have hsum (M : RHMatrix) : M =
      M 0 0 • Matrix.single 0 0 (1 : ℂ) + M 0 1 • Matrix.single 0 1 (1 : ℂ) +
        M 1 0 • Matrix.single 1 0 (1 : ℂ) + M 1 1 • Matrix.single 1 1 (1 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [show F = _ from funext (fun w => hsum (F w))]
  refine ((((h 0 0).smul_const (Matrix.single 0 0 (1 : ℂ) : RHMatrix)).fun_add
    ((h 0 1).smul_const (Matrix.single 0 1 (1 : ℂ) : RHMatrix))).fun_add
    ((h 1 0).smul_const (Matrix.single 1 0 (1 : ℂ) : RHMatrix))).fun_add
    ((h 1 1).smul_const (Matrix.single 1 1 (1 : ℂ) : RHMatrix)) |>.congr_deriv (hsum D).symm

/-- The core in spectral coordinates before the diagonal and lower shear in (33). -/
def besselZeroUnscaledSpatialMatrix (a : ℝ) (z : ℂ) : RHMatrix :=
  let u := z ^ (1 / 2 : ℂ)
  !![besselI (a : ℂ) u, Complex.I / (Real.pi : ℂ) * besselModelK a u;
    Complex.I * (Real.pi : ℂ) * u * deriv (besselI (a : ℂ)) u,
    -u * deriv (besselModelK a) u]

def besselZeroUnscaledSpatialCoefficient (a : ℝ) (z : ℂ) : RHMatrix :=
  !![0, -Complex.I / (2 * (Real.pi : ℂ) * z);
    Complex.I * (Real.pi : ℂ) / 2 * (1 + (a : ℂ)^2 / z), 0]

private theorem I_div_pi_mul_I_pi : Complex.I / (Real.pi : ℂ) * (Complex.I * (Real.pi : ℂ)) = -1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  exact Complex.I_sq

/-- Exact spatial derivative before the constant change of basis. -/
theorem hasDerivAt_besselZeroUnscaledSpatialMatrix {a : ℝ} (ha : -1 < a) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (besselZeroUnscaledSpatialMatrix a)
      (besselZeroUnscaledSpatialCoefficient a z * besselZeroUnscaledSpatialMatrix a z) z := by
  let u := z ^ (1 / 2 : ℂ)
  have hu := principalHalfPower_mem_slit (Complex.slitPlane_ne_zero hz)
  have hI := hasDerivAt_rhBesselColumn (a : ℂ) hz (analyticAt_besselI (a : ℂ) hu)
    (besselI_ode (a : ℂ) hu)
  have hK := hasDerivAt_rhBesselColumn (a : ℂ) hz (analyticAt_besselModelK a hu)
    (besselModelK_ode ha hu)
  have he (w : ℂ) : Complex.I / (Real.pi : ℂ) *
      (Complex.I * (Real.pi : ℂ) * w ^ (1 / 2 : ℂ) * deriv (besselModelK a) (w ^ (1 / 2 : ℂ))) =
        -(w ^ (1 / 2 : ℂ)) * deriv (besselModelK a) (w ^ (1 / 2 : ℂ)) := by
    rw [← mul_assoc, ← mul_assoc, I_div_pi_mul_I_pi, neg_one_mul]
  apply hasDerivAt_rhMatrix_of_entries
  intro i j
  fin_cases i <;> fin_cases j <;> simp [-one_div, -neg_mul, besselZeroUnscaledSpatialMatrix,
    besselZeroUnscaledSpatialCoefficient, Matrix.mul_apply, Fin.sum_univ_two]
  · exact hI.1
  · refine (hK.1.const_mul (Complex.I / (Real.pi : ℂ))).congr_deriv ?_
    calc
      _ = (-Complex.I / (2 * (Real.pi : ℂ) * z)) *
          (Complex.I / (Real.pi : ℂ) *
            (Complex.I * (Real.pi : ℂ) * u * deriv (besselModelK a) u)) := by ring
      _ = _ := by rw [he]
  · exact hI.2
  · have hfun := funext he
    rw [← hfun]
    refine (hK.2.const_mul (Complex.I / (Real.pi : ℂ))).congr_deriv ?_
    ring

/-- The constant term of the zero-time exterior spatial logarithmic derivative. -/
def besselZeroSpatialB0 : RHMatrix := !![0, 0; Complex.I / 2, 0]

/-- The residue of the zero-time exterior spatial logarithmic derivative. -/
def besselZeroSpatialB1 (a : ℝ) : RHMatrix :=
  let ell := Complex.I / 8 * (4 * (a : ℂ)^2 + 3)
  !![Complex.I * ell / 2, -Complex.I / 2;
    Complex.I * ((a : ℂ)^2 + ell^2) / 2, -(Complex.I * ell / 2)]

/-- Meromorphic continuation of the zero-time exterior spatial logarithmic derivative. -/
def besselZeroSpatialCoefficient (a : ℝ) (z : ℂ) : RHMatrix :=
  besselZeroSpatialB0 + z⁻¹ • besselZeroSpatialB1 a

private def besselZeroDiagonalSpatialCoefficient (a : ℝ) (z : ℂ) : RHMatrix :=
  !![0, -Complex.I / (2 * z); Complex.I / 2 * (1 + (a : ℂ)^2 / z), 0]

private theorem besselZeroSpatial_diagonal_intertwine (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    let p := (Real.sqrt Real.pi : ℂ)
    rhDiagonal p p⁻¹ * besselZeroUnscaledSpatialCoefficient a z =
      besselZeroDiagonalSpatialCoefficient a z * rhDiagonal p p⁻¹ := by
  let p := (Real.sqrt Real.pi : ℂ)
  have hp : p ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hp₂ : p^2 = (Real.pi : ℂ) := by
    change (((Real.sqrt Real.pi : ℝ) : ℂ))^2 = _
    exact_mod_cast Real.sq_sqrt Real.pi_pos.le
  change rhDiagonal p p⁻¹ * besselZeroUnscaledSpatialCoefficient a z =
    besselZeroDiagonalSpatialCoefficient a z * rhDiagonal p p⁻¹
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal, besselZeroUnscaledSpatialCoefficient,
    besselZeroDiagonalSpatialCoefficient, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals rw [← hp₂]; field_simp

private theorem besselZeroSpatial_shear_intertwine (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    let ell := Complex.I / 8 * (4 * (a : ℂ)^2 + 3)
    rhLower ell * besselZeroDiagonalSpatialCoefficient a z =
      besselZeroSpatialCoefficient a z * rhLower ell := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhLower, besselZeroDiagonalSpatialCoefficient,
    besselZeroSpatialCoefficient, besselZeroSpatialB0, besselZeroSpatialB1,
    Matrix.mul_apply, Fin.sum_univ_two]
  all_goals field_simp
  all_goals ring

theorem besselZeroSpatial_left_intertwine (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    besselThetaLeft a * besselZeroUnscaledSpatialCoefficient a z =
      besselZeroSpatialCoefficient a z * besselThetaLeft a := by
  unfold besselThetaLeft
  rw [Matrix.mul_assoc, besselZeroSpatial_diagonal_intertwine a hz, ← Matrix.mul_assoc,
    besselZeroSpatial_shear_intertwine a hz, Matrix.mul_assoc]

/-- The genuine Bessel model satisfies the same meromorphic differential equation
in each of the three open sectors. -/
theorem hasDerivAt_besselThetaModel_spatial {a : ℝ} (ha : -1 < a) {z : ℂ} (hz : z ∈ rhDomain) :
    HasDerivAt (besselThetaModel a) (besselZeroSpatialCoefficient a z * besselThetaModel a z) z := by
  have hM := hasDerivAt_besselZeroUnscaledSpatialMatrix ha (slit_of_mem_rhDomain hz)
  have hΘ : besselThetaModel a = fun w =>
      besselThetaLeft a * besselZeroUnscaledSpatialMatrix a w * rhSectorFactor a w := by
    funext w
    exact besselThetaModel_eq_scalar a w
  rw [hΘ]
  refine ((hM.const_mul (besselThetaLeft a)).fun_mul (hasDerivAt_rhSectorFactor_spatial a hz)).congr_deriv ?_
  rw [Matrix.mul_zero, add_zero, ← Matrix.mul_assoc (besselThetaLeft a),
    besselZeroSpatial_left_intertwine a hz.1]
  noncomm_ring

theorem hasDerivAt_besselZeroModel_spatial {a : ℝ} (ha : -1 < a) {z : ℂ} (hz : z ∈ rhDomain) :
    HasDerivAt (besselZeroModel a) (besselZeroSpatialCoefficient a z * besselZeroModel a z) z := by
  have hzEq : besselZeroModel a z = besselThetaModel a z := ite_eq_left hz
  rw [hzEq]
  refine (hasDerivAt_besselThetaModel_spatial ha hz).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_rhDomain.mem_nhds hz] with w hw using ite_eq_left hw

theorem besselZeroModel_spatial_logDerivative {a : ℝ} (ha : -1 < a) {z : ℂ} (hz : z ∈ rhDomain) :
    deriv (besselZeroModel a) z * (besselZeroModel a z)⁻¹ =
      besselZeroSpatialB0 + z⁻¹ • besselZeroSpatialB1 a := by
  have hdet : (besselZeroModel a z).det = 1 := by
    rw [besselZeroModel, ite_eq_left hz, det_besselThetaModel ha hz.1]
  rw [(hasDerivAt_besselZeroModel_spatial ha hz).deriv, Matrix.inv_def, hdet,
    Ring.inverse_one, one_smul, Matrix.mul_assoc, Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
  rfl

theorem analyticAt_besselZeroSpatialCoefficient (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    AnalyticAt ℂ (besselZeroSpatialCoefficient a) z :=
  analyticAt_const.add ((analyticAt_id.inv hz).smul analyticAt_const)

theorem smul_besselZeroSpatialCoefficient (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    z • besselZeroSpatialCoefficient a z = z • besselZeroSpatialB0 + besselZeroSpatialB1 a := by
  rw [besselZeroSpatialCoefficient, smul_add, smul_smul, mul_inv_cancel₀ hz, one_smul]

/-- The coefficient from differentiating the explicit infinity factor, before
conjugating by the normalized first matrix coefficient. -/
def rhInfinitySpatialB1 : RHMatrix := !![-1 / 4, -Complex.I / 2; 0, 1 / 4]

/-- The meromorphic residue of the exact Bessel model is consistent with
the first coefficient of its normalized expansion. -/
theorem besselZeroSpatialB1_eq_normalized_coefficient (a : ℝ) :
    besselZeroSpatialB1 a =
      rhInfinitySpatialB1 + (besselZeroFirstCoefficient a * besselZeroSpatialB0 -
        besselZeroSpatialB0 * besselZeroFirstCoefficient a) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [besselZeroSpatialB1, rhInfinitySpatialB1,
    besselZeroFirstCoefficient, besselZeroSpatialB0]
  all_goals ring_nf
  all_goals simp [Complex.I_sq]
  all_goals ring

/-- The exterior logarithmic derivative after multiplying the zero Bessel model
by an analytic prefactor which crosses the rays. -/
def besselZeroSpatialExteriorCoefficient (a : ℝ) (A : ℂ → RHMatrix) (z : ℂ) : RHMatrix :=
  rhQuotient (deriv A z + A z * besselZeroSpatialCoefficient a z) (A z)

theorem analyticAt_besselZeroSpatialExteriorCoefficient (a : ℝ) {A : ℂ → RHMatrix} {z : ℂ}
    (hz : z ≠ 0) (hA : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (besselZeroSpatialExteriorCoefficient a A) z :=
  analyticAt_rhQuotient (hA.deriv.add (hA.mul (analyticAt_besselZeroSpatialCoefficient a hz))) hA

theorem hasDerivAt_left_mul_besselZeroModel_spatial {a : ℝ} (ha : -1 < a) {z : ℂ}
    (hz : z ∈ rhDomain) {A : ℂ → RHMatrix} (hA : DifferentiableAt ℂ A z) :
    HasDerivAt (fun w => A w * besselZeroModel a w)
      ((deriv A z + A z * besselZeroSpatialCoefficient a z) * besselZeroModel a z) z := by
  refine (hA.hasDerivAt.fun_mul (hasDerivAt_besselZeroModel_spatial ha hz)).congr_deriv ?_
  rw [add_mul, Matrix.mul_assoc]

theorem rhQuotient_left_mul_besselZeroModel_spatial {a : ℝ} (ha : -1 < a) {z : ℂ}
    (hz : z ∈ rhDomain) {A : ℂ → RHMatrix} (hA : DifferentiableAt ℂ A z) :
    rhQuotient (deriv (fun w => A w * besselZeroModel a w) z) (A z * besselZeroModel a z) =
      besselZeroSpatialExteriorCoefficient a A z := by
  have hdet : (besselZeroModel a z).det = 1 := by
    rw [besselZeroModel, ite_eq_left hz, det_besselThetaModel ha hz.1]
  rw [(hasDerivAt_left_mul_besselZeroModel_spatial ha hz hA).deriv,
    rhQuotient_mul_right _ _ _ hdet]
  rfl

/-- The exact first exterior coefficient after reassembling the normalized
ratio and the zero-time Bessel model. -/
theorem smul_besselZeroSpatialExteriorCoefficient_sub (a : ℝ) {A : ℂ → RHMatrix} {z : ℂ}
    (hz : z ≠ 0) (hdet : (A z).det = 1) :
    let D := z • (A z - 1)
    z • (besselZeroSpatialExteriorCoefficient a A z - besselZeroSpatialB0) =
      (z • deriv A z + (D * besselZeroSpatialB0 - besselZeroSpatialB0 * D) +
        A z * besselZeroSpatialB1 a) * (A z).adjugate := by
  dsimp only
  let B := besselZeroSpatialB0
  let P := besselZeroSpatialCoefficient a z
  have hsub : besselZeroSpatialExteriorCoefficient a A z - B =
      (deriv A z + A z * P - B * A z) * (A z).adjugate := by
    rw [sub_mul, Matrix.mul_assoc B, Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
    rfl
  rw [show besselZeroSpatialB0 = B from rfl, hsub, ← smul_mul_assoc, smul_sub, smul_add,
    ← Matrix.mul_smul (A z)]
  rw [show P = besselZeroSpatialCoefficient a z from rfl, smul_besselZeroSpatialCoefficient a hz,
    Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul B, ← smul_mul_assoc,
    smul_sub]
  congr 1
  simp only [B, sub_mul, Matrix.mul_sub, smul_mul_assoc, Matrix.one_mul, Matrix.mul_one, smul_sub]
  abel

/-- Spectral asymptotics of the exterior derivative stated in terms of the
actual final ratio's first coefficient and its vanishing scaled spatial derivative. -/
theorem tendsto_smul_besselZeroSpatialExteriorCoefficient_sub (a : ℝ)
    {A : ℂ → RHMatrix} {L : Filter ℂ} {D : RHMatrix}
    (hA : Tendsto A L (𝓝 1))
    (hD : Tendsto (fun z => z • (A z - 1)) L (𝓝 D))
    (hAz : Tendsto (fun z => z • deriv A z) L (𝓝 0))
    (hdet : ∀ᶠ z in L, (A z).det = 1) (hne : ∀ᶠ z in L, z ≠ 0) :
    Tendsto (fun z => z • (besselZeroSpatialExteriorCoefficient a A z - besselZeroSpatialB0)) L
      (𝓝 (besselZeroSpatialB1 a + (D * besselZeroSpatialB0 - besselZeroSpatialB0 * D))) := by
  have hadj := continuous_id.matrix_adjugate.continuousAt.tendsto.comp hA
  have hlim := ((hAz.add ((hD.mul_const besselZeroSpatialB0).sub
    (hD.const_mul besselZeroSpatialB0))).add (hA.mul_const (besselZeroSpatialB1 a))).mul hadj
  simp only [zero_add, Matrix.one_mul, id_eq, Matrix.adjugate_one, Matrix.mul_one,
    Function.comp_def] at hlim
  rw [add_comm] at hlim
  apply hlim.congr'
  filter_upwards [hdet, hne] with z hd hz
  exact (smul_besselZeroSpatialExteriorCoefficient_sub a hz hd).symm

end PainleveOrthogonalSymplectic
