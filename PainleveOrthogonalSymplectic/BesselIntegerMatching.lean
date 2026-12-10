module

public import PainleveOrthogonalSymplectic.BesselOrderJoint
public import PainleveOrthogonalSymplectic.BesselMatching
public import PainleveOrthogonalSymplectic.RHOriginZero
public import PainleveOrthogonalSymplectic.RHUniqueness
import all PainleveOrthogonalSymplectic.BesselMatching
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Integer-order Bessel matching in the normalization of (33)–(35).
The regular entries use the entire spatial order derivatives of the regularized series. -/

open Filter Set Complex
open scoped Topology Matrix.Norms.Operator

open private principalHalfPower_mem_slit log_principalHalfPower principalHalfPower_sq
  besselArgument_cpow z_mul_deriv_besselI_eq_jet besselMatchingWronskian
  besselMatchingWronskian_eq_zero_arg from PainleveOrthogonalSymplectic.BesselMatching

namespace PainleveOrthogonalSymplectic

@[expose] public noncomputable section

def besselIntegerOrderDerivative (b t : ℂ) : ℂ :=
  deriv (fun c => besselIRegular c t) b

theorem analyticAt_besselIntegerOrderDerivative (b t : ℂ) :
    AnalyticAt ℂ (besselIntegerOrderDerivative b) t :=
  analyticAt_besselIRegular_orderDeriv b t

def besselIntegerLogCoeff (m : ℕ) : ℂ := Complex.I / (Real.pi : ℂ) * (-1 : ℂ) ^ (m + 1)

/-- The regular upper-right entry before the spectral change z=√ξ. -/
def besselIntegerRegular12 (m : ℕ) (t : ℂ) : ℂ :=
  -(Complex.I / (2 * (Real.pi : ℂ))) * (-1 : ℂ) ^ m *
    (besselIntegerOrderDerivative (1 - (m : ℂ)) t +
      t ^ m * besselIntegerOrderDerivative ((m : ℂ) + 1) t)

theorem analyticAt_besselIntegerRegular12 (m : ℕ) (t : ℂ) :
    AnalyticAt ℂ (besselIntegerRegular12 m) t :=
  analyticAt_const.fun_mul ((analyticAt_besselIntegerOrderDerivative _ _).fun_add
    ((analyticAt_id.pow m).fun_mul (analyticAt_besselIntegerOrderDerivative _ _)))

/-- The regular core at integer order. The additional lower-right term is forced
by differentiation of the logarithmic shear. -/
def besselIntegerRegular (m : ℕ) (t : ℂ) : RHMatrix :=
  !![besselIRegular ((m : ℂ) + 1) t, besselIntegerRegular12 m t;
    Complex.I * (Real.pi : ℂ) * besselMatchingJet (m : ℂ) t,
    Complex.I * (Real.pi : ℂ) * (2 * t * deriv (besselIntegerRegular12 m) t -
      (m : ℂ) * besselIntegerRegular12 m t) +
      (-1 : ℂ) ^ m * t ^ m * besselIRegular ((m : ℂ) + 1) t]

def besselMatchingCoreInteger (m : ℕ) (z : ℂ) : RHMatrix :=
  !![besselI (m : ℂ) z, Complex.I / (Real.pi : ℂ) * besselKInteger (m : ℤ) z;
    Complex.I * (Real.pi : ℂ) * z * deriv (besselI (m : ℂ)) z,
    -z * deriv (besselKInteger (m : ℤ)) z]

private theorem integer_cpow_neg (m : ℕ) {w : ℂ} (_hw : w ≠ 0) :
    w ^ (-(m : ℂ)) = (w ^ m)⁻¹ := by
  rw [Complex.cpow_neg, Complex.cpow_natCast]

/-- Exact scalar logarithmic decomposition, before the spectral change. -/
theorem besselKInteger_regular12 (m : ℕ) {z : ℂ} (hz : z ≠ 0) :
    Complex.I / (Real.pi : ℂ) * besselKInteger (m : ℤ) z =
      besselI (m : ℂ) z * (besselIntegerLogCoeff m * Complex.log (z / 2)) +
      (z / 2) ^ (-(m : ℂ)) * besselIntegerRegular12 m ((z / 2) ^ 2) := by
  have hw : z / 2 ≠ 0 := div_ne_zero hz (by norm_num)
  have ht : ((z / 2) ^ 2) ^ m = (z / 2) ^ m * (z / 2) ^ m := by
    rw [← pow_mul, show 2 * m = m + m by omega, pow_add]
  have hs : (-1 : ℂ) ^ (m + 1) = -((-1 : ℂ) ^ m) := by rw [pow_succ]; ring
  rw [besselKInteger_eq_signed_log_deriv_regular (m : ℤ) hz]
  simp only [Int.cast_natCast, zpow_natCast]
  unfold besselIntegerRegular12 besselIntegerOrderDerivative besselIntegerLogCoeff
  rw [show -(m : ℂ) + 1 = 1 - (m : ℂ) by ring, integer_cpow_neg m hw, ht, hs]
  simp only [besselI, Complex.cpow_natCast]
  field_simp [pow_ne_zero m hw, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  ring

private theorem hasDerivAt_integer_power (a : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun u : ℂ => (u / 2) ^ a) (a / z * (z / 2) ^ a) z := by
  have hw : z / 2 ∈ Complex.slitPlane := by
    simpa [Complex.slitPlane, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] using hz
  have h := ((hasDerivAt_id z).div_const 2).cpow_const (c := a) hw
  convert h using 1
  · rfl
  · simp only [id_eq]
    rw [Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hw), Complex.cpow_one]
    field_simp

private theorem integer_regular12_derivative_identity (m : ℕ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    Complex.I / (Real.pi : ℂ) * deriv (besselKInteger (m : ℤ)) z =
      deriv (besselI (m : ℂ)) z * (besselIntegerLogCoeff m * Complex.log (z / 2)) +
      besselI (m : ℂ) z * (besselIntegerLogCoeff m / z) +
      (-(m : ℂ) / z * (z / 2) ^ (-(m : ℂ))) * besselIntegerRegular12 m ((z / 2) ^ 2) +
      (z / 2) ^ (-(m : ℂ)) * (deriv (besselIntegerRegular12 m) ((z / 2) ^ 2) * (z / 2)) := by
  have hz₀ := Complex.slitPlane_ne_zero hz
  have hw : z / 2 ∈ Complex.slitPlane := by
    simpa [Complex.slitPlane, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] using hz
  have hlog : HasDerivAt (fun u : ℂ => Complex.log (u / 2)) z⁻¹ z := by
    convert (Complex.hasDerivAt_log hw).comp z ((hasDerivAt_id z).div_const 2) using 1
    · rfl
    · field_simp [hz₀]
  have ht : HasDerivAt (fun u : ℂ => (u / 2) ^ 2) (z / 2) z := by
    convert ((hasDerivAt_id z).div_const 2).fun_pow 2 using 1
    simp only [id_eq]
    norm_num
    ring
  have h := ((analyticAt_besselI (m : ℂ) hz).differentiableAt.hasDerivAt.mul
    (hlog.const_mul (besselIntegerLogCoeff m))).add
      ((hasDerivAt_integer_power (-(m : ℂ)) hz).mul
        ((analyticAt_besselIntegerRegular12 m _).differentiableAt.hasDerivAt.comp z ht))
  have he : (fun u : ℂ => Complex.I / (Real.pi : ℂ) * besselKInteger (m : ℤ) u) =ᶠ[𝓝 z]
      fun u => besselI (m : ℂ) u * (besselIntegerLogCoeff m * Complex.log (u / 2)) +
        (u / 2) ^ (-(m : ℂ)) * besselIntegerRegular12 m ((u / 2) ^ 2) := by
    filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz] with u hu
    exact besselKInteger_regular12 m (Complex.slitPlane_ne_zero hu)
  have hR : HasDerivAt (fun u => besselI (m : ℂ) u * (besselIntegerLogCoeff m * Complex.log (u / 2)) +
        (u / 2) ^ (-(m : ℂ)) * besselIntegerRegular12 m ((u / 2) ^ 2))
      (deriv (besselI (m : ℂ)) z * (besselIntegerLogCoeff m * Complex.log (z / 2)) +
      besselI (m : ℂ) z * (besselIntegerLogCoeff m / z) +
      (-(m : ℂ) / z * (z / 2) ^ (-(m : ℂ))) * besselIntegerRegular12 m ((z / 2) ^ 2) +
      (z / 2) ^ (-(m : ℂ)) * (deriv (besselIntegerRegular12 m) ((z / 2) ^ 2) * (z / 2))) z := by
    convert h using 1
    · rfl
    · simp only [Function.comp_apply]
      ring
  rw [← deriv_const_mul_field, he.deriv_eq, hR.deriv]

/-- Integer-order origin factorization of the Bessel core, including the logarithmic shear. -/
theorem besselMatchingCoreInteger_eq_regular_mul (m : ℕ) {z : ℂ}
    (hz : z ∈ Complex.slitPlane) :
    besselMatchingCoreInteger m z =
      besselIntegerRegular m ((z / 2) ^ 2) *
        rhDiagonal ((z / 2) ^ (m : ℂ)) ((z / 2) ^ (-(m : ℂ))) *
        rhUpper (besselIntegerLogCoeff m * Complex.log (z / 2)) := by
  have hz₀ := Complex.slitPlane_ne_zero hz
  have hw : z / 2 ≠ 0 := div_ne_zero hz₀ (by norm_num)
  have hj := z_mul_deriv_besselI_eq_jet (m : ℂ) hz
  have hd := integer_regular12_derivative_identity m hz
  have hpow : (z / 2) ^ (m : ℂ) * (z / 2) ^ (-(m : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hw, add_neg_cancel, Complex.cpow_zero]
  have ht : ((z / 2) ^ 2) ^ m = ((z / 2) ^ (m : ℂ)) ^ (2 : ℕ) := by
    rw [Complex.cpow_natCast, ← pow_mul, ← pow_mul, Nat.mul_comm]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [besselMatchingCoreInteger, besselIntegerRegular, Matrix.mul_apply, Fin.sum_univ_two,
      rhDiagonal, rhUpper]
  · simp only [besselI]
    simp only [Complex.cpow_natCast, div_pow]
    ring
  · rw [besselKInteger_regular12 m hz₀, besselI]
    simp only [Complex.cpow_natCast, div_pow]
    ring
  · rw [mul_assoc (Complex.I * (Real.pi : ℂ)), hj]
    simp only [Complex.cpow_natCast, div_pow]
    ring
  · have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have he := congrArg (fun w : ℂ => Complex.I * (Real.pi : ℂ) * z * w) hd
    rw [show Complex.I * (Real.pi : ℂ) * z * (Complex.I / (Real.pi : ℂ) * deriv (besselKInteger (m : ℤ)) z) =
      -z * deriv (besselKInteger (m : ℤ)) z by field_simp; simp [Complex.I_sq]] at he
    have hj' : deriv (besselI (m : ℂ)) z =
        (z / 2) ^ (m : ℂ) * besselMatchingJet (m : ℂ) ((z / 2) ^ 2) / z := by
      apply (eq_div_iff hz₀).mpr
      simpa only [mul_comm] using hj
    rw [← neg_mul, he, hj', besselI, ht]
    simp only [integer_cpow_neg m hw, Complex.cpow_natCast]
    unfold besselIntegerLogCoeff
    rw [pow_succ]
    field_simp [hz₀, hπ, pow_ne_zero m hw]
    ring_nf
    simp [Complex.I_sq]

theorem analyticAt_besselIntegerRegular (m : ℕ) (t : ℂ) :
    AnalyticAt ℂ (besselIntegerRegular m) t := by
  have hJ : AnalyticAt ℂ (besselMatchingJet (m : ℂ)) t :=
    (analyticAt_const.fun_mul (analyticAt_besselIRegular _ _)).fun_add
      ((analyticAt_const.fun_mul analyticAt_id).fun_mul (analyticAt_besselIRegular _ _))
  have h12 := analyticAt_besselIntegerRegular12 m t
  have h22 : AnalyticAt ℂ (fun u =>
      Complex.I * (Real.pi : ℂ) * (2 * u * deriv (besselIntegerRegular12 m) u -
        (m : ℂ) * besselIntegerRegular12 m u) +
      (-1 : ℂ) ^ m * u ^ m * besselIRegular ((m : ℂ) + 1) u) t :=
    (analyticAt_const.fun_mul (((analyticAt_const.fun_mul analyticAt_id).fun_mul h12.deriv).fun_sub
      (analyticAt_const.fun_mul h12))).fun_add
      ((analyticAt_const.fun_mul (analyticAt_id.pow m)).fun_mul (analyticAt_besselIRegular _ _))
  have he : besselIntegerRegular m = fun u =>
      besselIRegular ((m : ℂ) + 1) u • (Matrix.single 0 0 (1 : ℂ) : RHMatrix) +
      besselIntegerRegular12 m u • (Matrix.single 0 1 (1 : ℂ) : RHMatrix) +
      (Complex.I * (Real.pi : ℂ) * besselMatchingJet (m : ℂ) u) • (Matrix.single 1 0 (1 : ℂ) : RHMatrix) +
      (Complex.I * (Real.pi : ℂ) * (2 * u * deriv (besselIntegerRegular12 m) u -
        (m : ℂ) * besselIntegerRegular12 m u) +
      (-1 : ℂ) ^ m * u ^ m * besselIRegular ((m : ℂ) + 1) u) • (Matrix.single 1 1 (1 : ℂ) : RHMatrix) := by
    funext u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [besselIntegerRegular]
  rw [he]
  exact ((((analyticAt_besselIRegular _ _).smul analyticAt_const).add
    (h12.smul analyticAt_const)).add ((analyticAt_const.fun_mul hJ).smul analyticAt_const)).add
    (h22.smul analyticAt_const)

def besselIntegerSpectralShear (m : ℕ) (ξ : ℂ) : ℂ :=
  besselIntegerLogCoeff m / 2 * Complex.log ξ

/-- The integer Bessel model of (33), with the removable-order K value. -/
def besselThetaInteger (m : ℕ) (ξ : ℂ) : RHMatrix :=
  besselThetaLeft (m : ℝ) * besselMatchingCoreInteger m (ξ ^ (1 / 2 : ℂ)) *
    rhSectorFactor (m : ℝ) ξ

/-- The entire matrix factor at integer order. The final polynomial shear is
the explicit log(2) correction in (35). -/
def besselThetaIntegerRegular (m : ℕ) (ξ : ℂ) : RHMatrix :=
  besselThetaLeft (m : ℝ) * besselIntegerRegular m (ξ / 4) *
    rhDiagonal ((2 : ℂ) ^ (-(m : ℂ))) ((2 : ℂ) ^ (m : ℂ)) *
    rhUpper (-besselIntegerLogCoeff m * Complex.log 2 * ξ ^ m)

private theorem analyticAt_upper_of_scalar {f : ℂ → ℂ} {ξ : ℂ} (hf : AnalyticAt ℂ f ξ) :
    AnalyticAt ℂ (fun u => rhUpper (f u)) ξ := by
  have he : (fun u => rhUpper (f u)) = fun u =>
      (1 : RHMatrix) + f u • (Matrix.single 0 1 (1 : ℂ) : RHMatrix) := by
    funext u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhUpper]
  rw [he]
  exact analyticAt_const.add (hf.smul analyticAt_const)

theorem analyticAt_besselThetaIntegerRegular (m : ℕ) (ξ : ℂ) :
    AnalyticAt ℂ (besselThetaIntegerRegular m) ξ := by
  have hD : AnalyticAt ℂ (fun u : ℂ => u / 4) ξ := by fun_prop
  exact (((analyticAt_const.mul ((analyticAt_besselIntegerRegular m _).comp hD)).mul
    analyticAt_const).mul (analyticAt_upper_of_scalar (analyticAt_const.fun_mul (analyticAt_id.pow m))))

private theorem log_half_principalHalfPower {ξ : ℂ} (hξ : ξ ≠ 0) :
    Complex.log (ξ ^ (1 / 2 : ℂ) / 2) = Complex.log ξ / 2 - Complex.log 2 := by
  have hs : ξ ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  rw [show ξ ^ (1 / 2 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) * ξ ^ (1 / 2 : ℂ) by push_cast; ring,
    Complex.log_ofReal_mul (by norm_num) hs, log_principalHalfPower hξ,
    show ((Real.log (1 / 2)) : ℂ) = -Complex.log 2 by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, Complex.ofReal_neg,
        Complex.ofNat_log]]
  ring

/-- Exact integer counterpart of (35), with principal spectral powers and its
nonanalytic logarithmic shear retained. -/
theorem besselThetaInteger_eq_regular_mul (m : ℕ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    besselThetaInteger m ξ = besselThetaIntegerRegular m ξ *
      rhDiagonal (ξ ^ ((m : ℂ) / 2)) (ξ ^ (-(m : ℂ) / 2)) *
      rhUpper (besselIntegerSpectralShear m ξ) * rhSectorFactor (m : ℝ) ξ := by
  have harg : ((ξ ^ (1 / 2 : ℂ)) / 2) ^ (2 : ℕ) = ξ / 4 := by
    rw [div_pow, principalHalfPower_sq ξ]
    norm_num
  have hDiag : rhDiagonal (((ξ ^ (1 / 2 : ℂ)) / 2) ^ (m : ℂ))
      (((ξ ^ (1 / 2 : ℂ)) / 2) ^ (-(m : ℂ))) =
      rhDiagonal ((2 : ℂ) ^ (-(m : ℂ))) ((2 : ℂ) ^ (m : ℂ)) *
        rhDiagonal (ξ ^ ((m : ℂ) / 2)) (ξ ^ (-(m : ℂ) / 2)) := by
    rw [besselArgument_cpow hξ, besselArgument_cpow hξ, neg_neg]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  have hPQ : ξ ^ m * ξ ^ (-(m : ℂ) / 2) = ξ ^ ((m : ℂ) / 2) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hξ]
    congr 1
    ring
  have hShear : rhDiagonal (ξ ^ ((m : ℂ) / 2)) (ξ ^ (-(m : ℂ) / 2)) *
      rhUpper (besselIntegerLogCoeff m * Complex.log (ξ ^ (1 / 2 : ℂ) / 2)) =
      rhUpper (-besselIntegerLogCoeff m * Complex.log 2 * ξ ^ m) *
        rhDiagonal (ξ ^ ((m : ℂ) / 2)) (ξ ^ (-(m : ℂ) / 2)) *
        rhUpper (besselIntegerSpectralShear m ξ) := by
    rw [log_half_principalHalfPower hξ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rhDiagonal, rhUpper, Matrix.mul_apply, Fin.sum_univ_two, besselIntegerSpectralShear]
    linear_combination besselIntegerLogCoeff m * Complex.log 2 * hPQ
  rw [besselThetaInteger, besselThetaIntegerRegular,
    besselMatchingCoreInteger_eq_regular_mul m (principalHalfPower_mem_slit hξ), harg, hDiag]
  simpa only [Matrix.mul_assoc] using congrArg
    (fun A => besselThetaLeft (m : ℝ) * besselIntegerRegular m (ξ / 4) *
      rhDiagonal ((2 : ℂ) ^ (-(m : ℂ))) ((2 : ℂ) ^ (m : ℂ)) * A * rhSectorFactor (m : ℝ) ξ) hShear

private theorem integer_diagonal_upper (m : ℕ) {ξ : ℂ} (hξ : ξ ≠ 0) (g : ℂ) :
    rhDiagonal (ξ ^ ((m : ℂ) / 2)) (ξ ^ (-(m : ℂ) / 2)) * rhUpper g =
      rhUpper (ξ ^ m * g) * rhDiagonal (ξ ^ ((m : ℂ) / 2)) (ξ ^ (-(m : ℂ) / 2)) := by
  have hp : ξ ^ m * ξ ^ (-(m : ℂ) / 2) = ξ ^ ((m : ℂ) / 2) := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hξ]
    congr 1
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rhDiagonal, rhUpper, Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination -g * hp

/-- The zero-time origin Cauchy factor has precisely the same logarithmic
singularity as the integer Bessel matrix. Consequently their quotient is analytic
at zero; the local radius is the explicit unit disk from the scalar construction. -/
theorem exists_besselThetaInteger_origin_factor (m : ℕ) :
    ∃ B : ℂ → RHMatrix, AnalyticOnNhd ℂ B (Metric.ball 0 1) ∧
      ∀ ξ ∈ Metric.ball 0 1 ∩ Complex.slitPlane,
        besselThetaInteger m ξ = B ξ * rhOriginFactor (m : ℝ) 0 ξ := by
  obtain ⟨A, hA, hsplit⟩ := exists_rhOriginCauchy_zero_integer m
  let B (ξ : ℂ) := besselThetaIntegerRegular m ξ * rhUpper (-A ξ)
  refine ⟨B, fun ξ hξ => (analyticAt_besselThetaIntegerRegular m ξ).mul
    (analyticAt_upper_of_scalar (hA ξ hξ).neg), fun ξ hξ => ?_⟩
  have hξ₀ := Complex.slitPlane_ne_zero hξ.2
  have hsing : rhOriginCauchy (m : ℝ) 0 ξ = A ξ + ξ ^ m * besselIntegerSpectralShear m ξ := by
    rw [hsplit ξ hξ]
    unfold besselIntegerSpectralShear besselIntegerLogCoeff
    rw [neg_pow, pow_succ]
    ring
  have hUpper : rhUpper (-A ξ) * rhUpper (rhOriginCauchy (m : ℝ) 0 ξ) =
      rhUpper (ξ ^ m * besselIntegerSpectralShear m ξ) := by
    rw [hsing]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhUpper, Matrix.mul_apply, Fin.sum_univ_two]
  have horigin : rhOriginFactor (m : ℝ) 0 ξ =
      rhUpper (rhOriginCauchy (m : ℝ) 0 ξ) *
        rhDiagonal (ξ ^ ((m : ℂ) / 2)) (ξ ^ (-(m : ℂ) / 2)) * rhSectorFactor (m : ℝ) ξ := by
    have hId : rhDiagonal 1 1 = (1 : RHMatrix) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
    simp only [rhOriginFactor, Complex.ofReal_zero, zero_div, neg_zero, Complex.exp_zero,
      hId, Matrix.mul_one, Complex.ofReal_natCast]
  rw [besselThetaInteger_eq_regular_mul m hξ₀]
  have h := congrArg (fun M => besselThetaIntegerRegular m ξ * M * rhSectorFactor (m : ℝ) ξ)
    (integer_diagonal_upper m hξ₀ (besselIntegerSpectralShear m ξ))
  dsimp only [B]
  rw [horigin]
  simpa only [Matrix.mul_assoc, ← hUpper] using h

private theorem orderTerm_deriv_factor (z b : ℂ) (n : ℕ) :
    deriv (besselIOrderTerm z n) b = z ^ n * deriv (besselIOrderTerm 1 n) b := by
  have he : besselIOrderTerm z n = fun c => z ^ n * besselIOrderTerm 1 n c := by
    funext c
    simp only [besselIOrderTerm, one_pow, div_eq_mul_inv]
    ring
  rw [he, deriv_const_mul_field]

private theorem orderTerm_deriv_succ (b z : ℂ) (n : ℕ) :
    deriv (fun t => deriv (besselIOrderTerm t (n + 1)) b) z =
      deriv (besselIOrderTerm z n) (b + 1) := by
  have hc : ∀ c : ℂ, ((n : ℂ) + 1) * besselIOrderTerm 1 (n + 1) c =
      besselIOrderTerm 1 n (c + 1) := by
    intro c
    simp only [besselIOrderTerm, one_pow, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [show c + ((n : ℂ) + 1) = c + 1 + n by ring]
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [div_eq_mul_inv, mul_inv_rev]
    field_simp [hn]
  have hcf : (fun c : ℂ => ((n : ℂ) + 1) * besselIOrderTerm 1 (n + 1) c) =
      fun c => besselIOrderTerm 1 n (c + 1) := funext hc
  have hcd := congrArg (fun f : ℂ → ℂ => deriv f b) hcf
  rw [deriv_const_mul_field] at hcd
  have hcomp := (analyticAt_besselIOrderTerm 1 n (b + 1)).differentiableAt.hasDerivAt.comp b
    ((hasDerivAt_id b).add_const 1)
  have hcd' : ((n : ℂ) + 1) * deriv (besselIOrderTerm 1 (n + 1)) b =
      deriv (besselIOrderTerm 1 n) (b + 1) := by
    rw [hcd]
    simpa only [Function.comp_def, id_eq, mul_one] using hcomp.deriv
  have he : (fun t => deriv (besselIOrderTerm t (n + 1)) b) =
      fun t : ℂ => t ^ (n + 1) * deriv (besselIOrderTerm 1 (n + 1)) b :=
    funext fun t => orderTerm_deriv_factor t b (n + 1)
  rw [he, ((hasDerivAt_pow (n + 1) z).mul_const _).deriv,
    orderTerm_deriv_factor z (b + 1) n]
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel_right]
  rw [show ((n : ℂ) + 1) * z ^ n * deriv (besselIOrderTerm 1 (n + 1)) b =
    z ^ n * (((n : ℂ) + 1) * deriv (besselIOrderTerm 1 (n + 1)) b) by ring, hcd']

/-- Spatial differentiation and order differentiation commute for the regularized
factor. The derivative still shifts the bottom parameter, including at Gamma poles. -/
theorem deriv_besselIntegerOrderDerivative (b : ℂ) :
    deriv (besselIntegerOrderDerivative b) = besselIntegerOrderDerivative (b + 1) := by
  funext z
  obtain ⟨u, hu, hbound⟩ := exists_besselIOrderTerm_joint_majorant b 1 (‖z‖ + 1) zero_le_one (by positivity)
  have hnorm (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball z 1) :
      ‖deriv (besselIOrderTerm w n) b‖ ≤ u n := by
    have hwN : ‖w‖ ≤ ‖z‖ + 1 := by
      have ht := norm_add_le (w - z) z
      rw [sub_add_cancel] at ht
      have hd := Metric.mem_ball.mp hw
      rw [dist_eq_norm] at hd
      linarith
    have hd : Differentiable ℂ (besselIOrderTerm w n) :=
      fun c => (analyticAt_besselIOrderTerm w n c).differentiableAt
    simpa only [div_one] using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hd.diffContOnCl
      (fun c hc => hbound n c (Metric.sphere_subset_closedBall hc) w hwN)
  have hsum := Complex.hasSum_deriv_of_summable_norm hu
    (fun n w _ => (analyticAt_besselIOrderTerm_orderDeriv b w n).differentiableAt.differentiableWithinAt)
    Metric.isOpen_ball hnorm (Metric.mem_ball_self zero_lt_one)
  have he : (fun t : ℂ => ∑' n, deriv (besselIOrderTerm t n) b) = besselIntegerOrderDerivative b := by
    funext t
    exact (besselIRegular_orderDeriv_eq_tsum b t).symm
  rw [he] at hsum
  have htail := (hasSum_nat_add_iff' 1).mpr hsum
  have hzero : deriv (fun t => deriv (besselIOrderTerm t 0) b) z = 0 := by
    have he0 : (fun t => deriv (besselIOrderTerm t 0) b) =
        fun _ : ℂ => deriv (besselIOrderTerm 1 0) b := by
      funext t
      rw [orderTerm_deriv_factor, pow_zero, one_mul]
    rw [he0, deriv_const]
  simp only [Finset.sum_range_one, hzero, sub_zero] at htail
  simp_rw [orderTerm_deriv_succ] at htail
  exact htail.tsum_eq.symm.trans (besselIRegular_orderDeriv_eq_tsum (b + 1) z).symm

private theorem integerMatchingWronskian_value (a t : ℂ) :
    besselMatchingWronskian a t = 2 * Complex.sin ((Real.pi : ℂ) * a) / (Real.pi : ℂ) := by
  rw [besselMatchingWronskian_eq_zero_arg]
  simp only [besselMatchingWronskian, besselIRegular_zero, mul_zero, zero_mul, add_zero]
  by_cases ha : a = 0
  · simp [ha]
  have hΓ : Complex.Gamma (a + 1) * Complex.Gamma (1 - a) =
      a * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * a)) := by
    rw [Complex.Gamma_add_one a ha, mul_assoc, Complex.Gamma_mul_Gamma_one_sub]
  rw [show 2 * a * (Complex.Gamma (a + 1))⁻¹ * (Complex.Gamma (1 - a))⁻¹ =
      2 * a * (Complex.Gamma (a + 1) * Complex.Gamma (1 - a))⁻¹ by rw [mul_inv_rev]; ring, hΓ]
  by_cases hs : Complex.sin ((Real.pi : ℂ) * a) = 0
  · simp [hs]
  · field_simp [ha, hs, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem integerMatchingWronskian_order_deriv (a t : ℂ) :
    deriv (fun c => besselMatchingWronskian c t) a = 2 * Complex.cos ((Real.pi : ℂ) * a) := by
  have he : (fun c => besselMatchingWronskian c t) =
      fun c => 2 * Complex.sin ((Real.pi : ℂ) * c) / (Real.pi : ℂ) :=
    funext fun c => integerMatchingWronskian_value c t
  rw [he]
  have h := (((Complex.hasDerivAt_sin ((Real.pi : ℂ) * a)).comp a
    ((hasDerivAt_id a).const_mul (Real.pi : ℂ))).const_mul 2).div_const (Real.pi : ℂ)
  convert h.deriv using 1
  · simp only [Function.comp_def]
  · field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private theorem integerMatchingWronskian_order_deriv_formula (a t : ℂ) :
    deriv (fun c => besselMatchingWronskian c t) a =
      2 * besselIRegular (a + 1) t * besselIRegular (1 - a) t +
      2 * a * (besselIntegerOrderDerivative (a + 1) t * besselIRegular (1 - a) t -
        besselIRegular (a + 1) t * besselIntegerOrderDerivative (1 - a) t) +
      2 * t * (-besselIntegerOrderDerivative (1 - a) t * besselIRegular (a + 2) t +
        besselIRegular (1 - a) t * besselIntegerOrderDerivative (a + 2) t -
        besselIntegerOrderDerivative (a + 1) t * besselIRegular (2 - a) t +
        besselIRegular (a + 1) t * besselIntegerOrderDerivative (2 - a) t) := by
  have hp (d : ℂ) : HasDerivAt (fun c => besselIRegular (c + d) t)
      (besselIntegerOrderDerivative (a + d) t) a := by
    simpa only [besselIntegerOrderDerivative, mul_one, Function.comp_def, id_eq] using
      (analyticAt_besselIRegular_order t (a + d)).differentiableAt.hasDerivAt.comp a
        ((hasDerivAt_id a).add_const d)
  have hm (d : ℂ) : HasDerivAt (fun c => besselIRegular (d - c) t)
      (-besselIntegerOrderDerivative (d - a) t) a := by
    simpa only [besselIntegerOrderDerivative, mul_neg, mul_one, Function.comp_def, id_eq] using
      (analyticAt_besselIRegular_order t (d - a)).differentiableAt.hasDerivAt.comp a
        ((hasDerivAt_id a).const_sub d)
  have h := (((hasDerivAt_id a).const_mul 2).mul ((hp 1).mul (hm 1))).add
    ((((hm 1).mul (hp 2)).sub ((hp 1).mul (hm 2))).const_mul (2 * t))
  have h' : HasDerivAt (fun c => besselMatchingWronskian c t)
      (2 * besselIRegular (a + 1) t * besselIRegular (1 - a) t +
      2 * a * (besselIntegerOrderDerivative (a + 1) t * besselIRegular (1 - a) t -
        besselIRegular (a + 1) t * besselIntegerOrderDerivative (1 - a) t) +
      2 * t * (-besselIntegerOrderDerivative (1 - a) t * besselIRegular (a + 2) t +
        besselIRegular (1 - a) t * besselIntegerOrderDerivative (a + 2) t -
        besselIntegerOrderDerivative (a + 1) t * besselIRegular (2 - a) t +
        besselIRegular (a + 1) t * besselIntegerOrderDerivative (2 - a) t)) a := by
    convert h using 1
    · funext c
      simp only [besselMatchingWronskian, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id_eq]
      ring
    · simp only [Pi.mul_apply, id_eq]
      ring
  exact h'.deriv

private theorem regular_integer_negative (m : ℕ) (t : ℂ) :
    besselIRegular (1 - (m : ℂ)) t = t ^ m * besselIRegular ((m : ℂ) + 1) t := by
  simpa only [besselIRegular, sub_eq_neg_add] using
    Complex.regularizedHGFun_zero_singleton_neg_nat_add_one m t

private theorem regular_integer_negative_deriv (m : ℕ) (t : ℂ) :
    besselIRegular (2 - (m : ℂ)) t =
      deriv (fun u : ℂ => u ^ m) t * besselIRegular ((m : ℂ) + 1) t +
      t ^ m * besselIRegular ((m : ℂ) + 2) t := by
  have he : besselIRegular (1 - (m : ℂ)) =
      fun u => u ^ m * besselIRegular ((m : ℂ) + 1) u :=
    funext (regular_integer_negative m)
  have h := congrArg (fun f : ℂ → ℂ => deriv f t) he
  rw [deriv_besselIRegular] at h
  rw [deriv_fun_mul (by fun_prop) ((analyticAt_besselIRegular _ _).differentiableAt),
    deriv_besselIRegular] at h
  simpa only [show 1 - (m : ℂ) + 1 = 2 - (m : ℂ) by ring,
    show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring] using h

private theorem integer_power_homogeneous (m : ℕ) (t : ℂ) :
    t * deriv (fun u : ℂ => u ^ m) t = (m : ℂ) * t ^ m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [(hasDerivAt_pow (m + 1) t).deriv]
    simp only [Nat.add_sub_cancel]
    rw [pow_succ]
    ring

private theorem integerRegular12_deriv (m : ℕ) (t : ℂ) :
    deriv (besselIntegerRegular12 m) t =
      -(Complex.I / (2 * (Real.pi : ℂ))) * (-1 : ℂ) ^ m *
        (besselIntegerOrderDerivative (2 - (m : ℂ)) t +
          deriv (fun u : ℂ => u ^ m) t * besselIntegerOrderDerivative ((m : ℂ) + 1) t +
          t ^ m * besselIntegerOrderDerivative ((m : ℂ) + 2) t) := by
  have hm := (analyticAt_besselIntegerOrderDerivative (1 - (m : ℂ)) t).differentiableAt.hasDerivAt
  have hp := (analyticAt_besselIntegerOrderDerivative ((m : ℂ) + 1) t).differentiableAt.hasDerivAt
  have h := (hm.add ((hasDerivAt_pow m t).mul hp)).const_mul
    (-(Complex.I / (2 * (Real.pi : ℂ))) * (-1 : ℂ) ^ m)
  have he : HasDerivAt (besselIntegerRegular12 m)
      (-(Complex.I / (2 * (Real.pi : ℂ))) * (-1 : ℂ) ^ m *
        (besselIntegerOrderDerivative (2 - (m : ℂ)) t +
          deriv (fun u : ℂ => u ^ m) t * besselIntegerOrderDerivative ((m : ℂ) + 1) t +
          t ^ m * besselIntegerOrderDerivative ((m : ℂ) + 2) t)) t := by
    convert h using 1
    · rfl
    · rw [deriv_besselIntegerOrderDerivative, deriv_besselIntegerOrderDerivative,
        (hasDerivAt_pow m t).deriv]
      simp only [show 1 - (m : ℂ) + 1 = 2 - (m : ℂ) by ring,
        show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring]
      ring
  exact he.deriv

/-- The integer regular Bessel core has determinant one, including at the origin. -/
theorem det_besselIntegerRegular (m : ℕ) (t : ℂ) :
    (besselIntegerRegular m t).det = 1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hW := integerMatchingWronskian_order_deriv_formula (m : ℂ) t
  rw [integerMatchingWronskian_order_deriv] at hW
  rw [regular_integer_negative, regular_integer_negative_deriv] at hW
  have hP := integer_power_homogeneous m t
  have he : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  have hc : Complex.cos ((Real.pi : ℂ) * (m : ℂ)) = (-1 : ℂ) ^ m := by
    simpa only [Int.cast_natCast, zpow_natCast] using cos_pi_int_eq_neg_one_zpow (m : ℤ)
  rw [hc] at hW
  have hdet : (besselIntegerRegular m t).det =
      (-1 : ℂ) ^ m / 2 * (2 * (-1 : ℂ) ^ m) := by
    rw [Matrix.det_fin_two]
    simp only [besselIntegerRegular, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, integerRegular12_deriv,
      besselIntegerRegular12, besselMatchingJet]
    field_simp [hπ]
    ring_nf
    simp only [Complex.I_sq, neg_mul, mul_neg,
      show (1 : ℂ) + m = m + 1 by ring, show (2 : ℂ) + m = m + 2 by ring]
    linear_combination -hW + 4 * besselIRegular ((m : ℂ) + 1) t *
      besselIntegerOrderDerivative ((m : ℂ) + 1) t * hP
  rw [hdet]
  convert he using 1; ring

/-- The entire integer prefactor in spectral coordinates has determinant one. -/
theorem det_besselThetaIntegerRegular (m : ℕ) (ξ : ℂ) :
    (besselThetaIntegerRegular m ξ).det = 1 := by
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne'
  have htwo : (2 : ℂ) ^ (m : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  simp only [besselThetaIntegerRegular, besselThetaLeft, Matrix.det_mul,
    det_rhLower, det_rhDiagonal, det_rhUpper, det_besselIntegerRegular,
    mul_inv_cancel₀ hπ, Complex.cpow_neg, inv_mul_cancel₀ htwo, mul_one]

/-- The removable-order Bessel core satisfies the exact Wronskian normalization. -/
theorem det_besselMatchingCoreInteger (m : ℕ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (besselMatchingCoreInteger m z).det = 1 := by
  have hw : z / 2 ≠ 0 := div_ne_zero (Complex.slitPlane_ne_zero hz) (by norm_num)
  have hp : (z / 2) ^ (m : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hw)
  simp only [besselMatchingCoreInteger_eq_regular_mul m hz, Matrix.det_mul,
    det_besselIntegerRegular, det_rhDiagonal, det_rhUpper,
    Complex.cpow_neg, mul_inv_cancel₀ hp, mul_one]

/-- The exact integer Bessel model has determinant one off the origin. -/
theorem det_besselThetaInteger (m : ℕ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    (besselThetaInteger m ξ).det = 1 := by
  have hp : ξ ^ ((m : ℂ) / 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  rw [besselThetaInteger_eq_regular_mul m hξ]
  simp only [Matrix.det_mul, det_besselThetaIntegerRegular, det_rhDiagonal,
    det_rhUpper, det_rhSectorFactor, show -(m : ℂ) / 2 = -((m : ℂ) / 2) by ring,
    Complex.cpow_neg, mul_inv_cancel₀ hp, mul_one]

/-- Exact integer zero-time origin matching with an analytic determinant-one
prefactor on the explicit unit disk. -/
theorem exists_besselThetaInteger_origin_factor_det_one (m : ℕ) :
    ∃ B : ℂ → RHMatrix, AnalyticOnNhd ℂ B (Metric.ball 0 1) ∧
      (∀ ξ : ℂ, (B ξ).det = 1) ∧
      ∀ ξ ∈ Metric.ball 0 1 ∩ Complex.slitPlane,
        besselThetaInteger m ξ = B ξ * rhOriginFactor (m : ℝ) 0 ξ := by
  obtain ⟨A, hA, hsplit⟩ := exists_rhOriginCauchy_zero_integer m
  let B (ξ : ℂ) := besselThetaIntegerRegular m ξ * rhUpper (-A ξ)
  refine ⟨B, fun ξ hξ => (analyticAt_besselThetaIntegerRegular m ξ).mul
    (analyticAt_upper_of_scalar (hA ξ hξ).neg), ?_, fun ξ hξ => ?_⟩
  · intro ξ
    simp only [B, Matrix.det_mul, det_besselThetaIntegerRegular, det_rhUpper, mul_one]
  ·
    have hξ₀ := Complex.slitPlane_ne_zero hξ.2
    have hsing : rhOriginCauchy (m : ℝ) 0 ξ = A ξ + ξ ^ m * besselIntegerSpectralShear m ξ := by
      rw [hsplit ξ hξ]
      unfold besselIntegerSpectralShear besselIntegerLogCoeff
      rw [neg_pow, pow_succ]
      ring
    have hUpper : rhUpper (-A ξ) * rhUpper (rhOriginCauchy (m : ℝ) 0 ξ) =
        rhUpper (ξ ^ m * besselIntegerSpectralShear m ξ) := by
      rw [hsing]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rhUpper, Matrix.mul_apply, Fin.sum_univ_two]
    have horigin : rhOriginFactor (m : ℝ) 0 ξ =
        rhUpper (rhOriginCauchy (m : ℝ) 0 ξ) *
          rhDiagonal (ξ ^ ((m : ℂ) / 2)) (ξ ^ (-(m : ℂ) / 2)) * rhSectorFactor (m : ℝ) ξ := by
      have hId : rhDiagonal 1 1 = (1 : RHMatrix) := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rhDiagonal]
      simp only [rhOriginFactor, Complex.ofReal_zero, zero_div, neg_zero, Complex.exp_zero,
        hId, Matrix.mul_one, Complex.ofReal_natCast]
    rw [besselThetaInteger_eq_regular_mul m hξ₀]
    have h := congrArg (fun M => besselThetaIntegerRegular m ξ * M * rhSectorFactor (m : ℝ) ξ)
      (integer_diagonal_upper m hξ₀ (besselIntegerSpectralShear m ξ))
    dsimp only [B]
    rw [horigin]
    simpa only [Matrix.mul_assoc, ← hUpper] using h

end
end PainleveOrthogonalSymplectic
