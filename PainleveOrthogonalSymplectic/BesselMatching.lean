module

public import PainleveOrthogonalSymplectic.ModifiedBessel
public import PainleveOrthogonalSymplectic.RHUniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The regular factor at the origin of the noninteger Bessel model (33).
The argument of the entire factor is the square of the Bessel argument
divided by four. The constant determinant follows from the normalized
Wronskian and Euler's Gamma reflection formula. -/

open Complex
open scoped Topology Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic

@[expose] public noncomputable section

def besselMatchingSine (a : ℂ) : ℂ := Complex.sin ((Real.pi : ℂ) * a)
def besselMatchingCoeff (a : ℂ) : ℂ := Complex.I / (2 * besselMatchingSine a)
def besselMatchingJet (a t : ℂ) : ℂ :=
  a * besselIRegular (a + 1) t + 2 * t * besselIRegular (a + 2) t

/-- The core Bessel matrix in (33), before the constant left factors. -/
def besselMatchingCore (a z : ℂ) : RHMatrix :=
  !![besselI a z, Complex.I / (Real.pi : ℂ) * besselKNoninteger a z;
    Complex.I * (Real.pi : ℂ) * z * deriv (besselI a) z,
    -z * deriv (besselKNoninteger a) z]

/-- The regular matrix with the principal powers and constant shear separated. -/
def besselMatchingRegular (a t : ℂ) : RHMatrix :=
  !![besselIRegular (a + 1) t, besselMatchingCoeff a * besselIRegular (1 - a) t;
    Complex.I * (Real.pi : ℂ) * besselMatchingJet a t,
    besselMatchingCoeff a * (Complex.I * (Real.pi : ℂ) * besselMatchingJet (-a) t)]

private def besselMatchingWronskian (a t : ℂ) : ℂ :=
  2 * a * besselIRegular (a + 1) t * besselIRegular (1 - a) t +
    2 * t * (besselIRegular (1 - a) t * besselIRegular (a + 2) t -
      besselIRegular (a + 1) t * besselIRegular (2 - a) t)

private theorem hasDerivAt_besselMatchingWronskian (a t : ℂ) :
    HasDerivAt (besselMatchingWronskian a) 0 t := by
  have hF := hasDerivAt_besselIRegular (a + 1) t
  have hF₂ := hasDerivAt_besselIRegular (a + 2) t
  have hG := hasDerivAt_besselIRegular (1 - a) t
  have hG₂ := hasDerivAt_besselIRegular (2 - a) t
  rw [show a + 1 + 1 = a + 2 by ring] at hF
  rw [show 1 - a + 1 = 2 - a by ring] at hG
  rw [show 2 - a + 1 = 3 - a by ring] at hG₂
  have h := ((hF.mul hG).const_mul (2 * a)).add
    (((hasDerivAt_id t).const_mul 2).mul ((hG.mul hF₂).sub (hF.mul hG₂)))
  have hrelF := besselIRegular_contiguous (a + 1) t
  have hrelG := besselIRegular_contiguous (1 - a) t
  rw [show a + 1 + 1 = a + 2 by ring, show a + 1 + 2 = a + 2 + 1 by ring] at hrelF
  rw [show 1 - a + 1 = 2 - a by ring, show 1 - a + 2 = 3 - a by ring] at hrelG
  convert h using 1
  · funext u
    simp only [besselMatchingWronskian, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, id_eq]
    ring
  · simp only [Pi.mul_apply, Pi.sub_apply, id_eq]
    linear_combination
      2 * besselIRegular (1 - a) t * hrelF - 2 * besselIRegular (a + 1) t * hrelG

private theorem besselMatchingWronskian_eq_zero_arg (a t : ℂ) :
    besselMatchingWronskian a t = besselMatchingWronskian a 0 := by
  have hEq := eq_of_fderiv_eq (𝕜 := ℂ)
    (f := besselMatchingWronskian a) (g := Function.const ℂ (besselMatchingWronskian a 0))
    (fun u => (hasDerivAt_besselMatchingWronskian a u).differentiableAt) (differentiable_const _)
    (fun u => by
      rw [(hasDerivAt_besselMatchingWronskian a u).hasFDerivAt.fderiv, fderiv_const]
      ext
      simp)
    (0 : ℂ) rfl
  exact congrFun hEq t

/-- Euler reflection fixes the determinant of the regular factor at one. -/
theorem det_besselMatchingRegular (a t : ℂ)
    (hSin : Complex.sin ((Real.pi : ℂ) * a) ≠ 0) :
    (besselMatchingRegular a t).det = 1 := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have ha : a ≠ 0 := fun he => hSin (by simp [he])
  have hΓ : Complex.Gamma (a + 1) * Complex.Gamma (1 - a) =
      a * ((Real.pi : ℂ) / besselMatchingSine a) := by
    rw [Complex.Gamma_add_one a ha, mul_assoc, Complex.Gamma_mul_Gamma_one_sub]
    rfl
  have hW : besselMatchingWronskian a t =
      2 * besselMatchingSine a / (Real.pi : ℂ) := by
    rw [besselMatchingWronskian_eq_zero_arg]
    simp only [besselMatchingWronskian, besselIRegular_zero, mul_zero, zero_mul, add_zero]
    rw [show 2 * a * (Complex.Gamma (a + 1))⁻¹ * (Complex.Gamma (1 - a))⁻¹
        = 2 * a * (Complex.Gamma (a + 1) * Complex.Gamma (1 - a))⁻¹ by
          rw [mul_inv_rev]; ring, hΓ]
    change 2 * a * (a * (↑Real.pi / Complex.sin (↑Real.pi * a)))⁻¹ = _
    rw [besselMatchingSine]
    field_simp
  have hdet : (besselMatchingRegular a t).det =
      ((Real.pi : ℂ) / (2 * besselMatchingSine a)) * besselMatchingWronskian a t := by
    simp only [besselMatchingRegular, Matrix.det_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.of_apply, besselMatchingCoeff,
      besselMatchingJet, besselMatchingWronskian]
    rw [show -a + 1 = 1 - a by ring, show -a + 2 = 2 - a by ring]
    calc
      _ = -(Complex.I * Complex.I) *
          (((Real.pi : ℂ) / (2 * besselMatchingSine a)) * besselMatchingWronskian a t) := by
        unfold besselMatchingWronskian
        field_simp
        ring
      _ = _ := by
        rw [Complex.I_mul_I, neg_neg, one_mul]
        rfl
  rw [hdet, hW]
  change (↑Real.pi / (2 * Complex.sin (↑Real.pi * a))) * (2 * Complex.sin (↑Real.pi * a) / ↑Real.pi) = 1
  field_simp

private theorem z_mul_deriv_besselI_eq_jet (a : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z * deriv (besselI a) z = (z / 2) ^ a * besselMatchingJet a ((z / 2) ^ 2) := by
  have hz₀ := Complex.slitPlane_ne_zero hz
  have hw := div_ne_zero hz₀ (by norm_num : (2 : ℂ) ≠ 0)
  have hpow : (z / 2) ^ (a + 1) = (z / 2) ^ a * (z / 2) := by
    rw [Complex.cpow_add _ _ hw, Complex.cpow_one]
  rw [(hasDerivAt_besselI a hz).deriv]
  simp only [besselI, besselMatchingJet, hpow, show a + 1 + 1 = a + 2 by ring]
  field_simp

/-- The exact noninteger origin factorization before the constant left factors.
The shear is (g=-i/(2\sin(\pi a))), as in Section 2. -/
theorem besselMatchingCore_eq_regular_mul (a : ℂ) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hSin : Complex.sin ((Real.pi : ℂ) * a) ≠ 0) :
    besselMatchingCore a z =
      besselMatchingRegular a ((z / 2) ^ 2) *
        rhDiagonal ((z / 2) ^ a) ((z / 2) ^ (-a)) * rhUpper (-besselMatchingCoeff a) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hK : deriv (besselKNoninteger a) z =
      ((Real.pi : ℂ) / (2 * besselMatchingSine a)) *
        (deriv (besselI (-a)) z - deriv (besselI a) z) := by
    unfold besselKNoninteger besselMatchingSine
    rw [deriv_const_mul_field,
      deriv_fun_sub (analyticAt_besselI (-a) hz).differentiableAt (analyticAt_besselI a hz).differentiableAt]
  have hj := z_mul_deriv_besselI_eq_jet a hz
  have hj' := z_mul_deriv_besselI_eq_jet (-a) hz
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [besselMatchingCore, besselMatchingRegular, Matrix.mul_apply, Fin.sum_univ_two,
      rhDiagonal, rhUpper]
  · simp only [besselI]
    ring
  · simp only [besselKNoninteger, besselI, show -a + 1 = 1 - a by ring,
      besselMatchingCoeff, besselMatchingSine]
    field_simp
    ring
  · rw [mul_assoc (Complex.I * (Real.pi : ℂ)), hj]
    ring
  · rw [← neg_mul, hK]
    have hd : -z * ((↑Real.pi / (2 * besselMatchingSine a)) *
        (deriv (besselI (-a)) z - deriv (besselI a) z)) =
        -(↑Real.pi / (2 * besselMatchingSine a)) *
          (z * deriv (besselI (-a)) z - z * deriv (besselI a) z) := by ring
    rw [hd, hj', hj]
    simp only [besselMatchingCoeff]
    field_simp
    ring_nf
    simp [Complex.I_sq]

private theorem analyticAt_besselMatchingJet (a t : ℂ) :
    AnalyticAt ℂ (besselMatchingJet a) t :=
  (analyticAt_const.mul (analyticAt_besselIRegular _ _)).add
    ((analyticAt_const.mul analyticAt_id).mul (analyticAt_besselIRegular _ _))

theorem analyticAt_besselMatchingRegular (a t : ℂ) :
    AnalyticAt ℂ (besselMatchingRegular a) t := by
  have he : besselMatchingRegular a = fun u =>
      besselIRegular (a + 1) u • (Matrix.single 0 0 (1 : ℂ) : RHMatrix) +
      (besselMatchingCoeff a * besselIRegular (1 - a) u) •
        (Matrix.single 0 1 (1 : ℂ) : RHMatrix) +
      (Complex.I * (Real.pi : ℂ) * besselMatchingJet a u) •
        (Matrix.single 1 0 (1 : ℂ) : RHMatrix) +
      (besselMatchingCoeff a * (Complex.I * (Real.pi : ℂ) * besselMatchingJet (-a) u)) •
        (Matrix.single 1 1 (1 : ℂ) : RHMatrix) := by
    funext u
    ext i j
    fin_cases i <;> fin_cases j <;> simp [besselMatchingRegular]
  rw [he]
  exact (((analyticAt_besselIRegular _ _).smul analyticAt_const).add
    ((analyticAt_const.mul (analyticAt_besselIRegular _ _)).smul analyticAt_const)).add
    ((analyticAt_const.mul (analyticAt_besselMatchingJet _ _)).smul analyticAt_const) |>.add
    ((analyticAt_const.mul (analyticAt_const.mul (analyticAt_besselMatchingJet _ _))).smul
      analyticAt_const)

private theorem halfLog_im (ξ : ℂ) : (Complex.log ξ * (1 / 2 : ℂ)).im = ξ.arg / 2 := by
  rw [Complex.mul_im, Complex.log_im]
  norm_num [Complex.div_re, Complex.div_im]
  ring

private theorem principalHalfPower_mem_slit {ξ : ℂ} (hξ : ξ ≠ 0) :
    ξ ^ (1 / 2 : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.cpow_def_of_ne_zero hξ, Complex.exp_mem_slitPlane, halfLog_im]
  have hθ : ξ.arg / 2 ∈ Set.Ioc (-Real.pi) (-(Real.pi) + 2 * Real.pi) := by
    constructor <;> linarith [Complex.neg_pi_lt_arg ξ, Complex.arg_le_pi ξ, Real.pi_pos]
  rw [(toIocMod_eq_self Real.two_pi_pos).2 hθ]
  linarith [Complex.arg_le_pi ξ, Real.pi_pos]

private theorem log_principalHalfPower {ξ : ℂ} (hξ : ξ ≠ 0) :
    Complex.log (ξ ^ (1 / 2 : ℂ)) = Complex.log ξ * (1 / 2 : ℂ) := by
  rw [Complex.cpow_def_of_ne_zero hξ, Complex.log_exp] <;>
    rw [halfLog_im] <;> linarith [Complex.neg_pi_lt_arg ξ, Complex.arg_le_pi ξ, Real.pi_pos]

private theorem principalHalfPower_sq (ξ : ℂ) :
    (ξ ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = ξ := by
  rw [← Complex.cpow_nat_mul, show (↑(2 : ℕ) : ℂ) * (1 / 2 : ℂ) = 1 by norm_num,
    Complex.cpow_one]

private theorem besselArgument_cpow {ξ : ℂ} (hξ : ξ ≠ 0) (a : ℂ) :
    ((ξ ^ (1 / 2 : ℂ)) / 2) ^ a = (2 : ℂ) ^ (-a) * ξ ^ (a / 2) := by
  have hs : ξ ^ (1 / 2 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hξ)
  rw [Complex.cpow_def_of_ne_zero (div_ne_zero hs (by norm_num)),
    show ξ ^ (1 / 2 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) * ξ ^ (1 / 2 : ℂ) by
      push_cast; ring,
    Complex.log_ofReal_mul (by norm_num) hs, log_principalHalfPower hξ,
    show ((Real.log (1 / 2)) : ℂ) = -Complex.log 2 by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub, Complex.ofReal_neg,
        Complex.ofNat_log],
    Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_def_of_ne_zero hξ, ← Complex.exp_add]
  congr 1
  ring

def besselThetaLeft (a : ℝ) : RHMatrix :=
  rhLower (Complex.I / 8 * (4 * (a : ℂ) ^ 2 + 3)) *
    rhDiagonal (Real.sqrt Real.pi : ℂ) ((Real.sqrt Real.pi : ℂ)⁻¹)

/-- The entire factor of (33) at noninteger order, in the paper's spectral variable. -/
def besselThetaRegular (a : ℝ) (ξ : ℂ) : RHMatrix :=
  besselThetaLeft a * besselMatchingRegular (a : ℂ) (ξ / 4) *
    rhDiagonal ((2 : ℂ) ^ (-(a : ℂ))) ((2 : ℂ) ^ (a : ℂ))

/-- The Bessel model in (33) at noninteger order. -/
def besselThetaNoninteger (a : ℝ) (ξ : ℂ) : RHMatrix :=
  besselThetaLeft a * besselMatchingCore (a : ℂ) (ξ ^ (1 / 2 : ℂ)) * rhSectorFactor a ξ

theorem analyticAt_besselThetaRegular (a : ℝ) (ξ : ℂ) :
    AnalyticAt ℂ (besselThetaRegular a) ξ := by
  have hd : AnalyticAt ℂ (fun z : ℂ => z / 4) ξ := by fun_prop
  exact (analyticAt_const.mul ((analyticAt_besselMatchingRegular _ _).comp hd)).mul analyticAt_const

theorem det_besselThetaRegular (a : ℝ) (ξ : ℂ)
    (hSin : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) :
    (besselThetaRegular a ξ).det = 1 := by
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne'
  have htwo : (2 : ℂ) ^ (a : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  simp only [besselThetaRegular, besselThetaLeft, Matrix.det_mul, det_rhLower, det_rhDiagonal,
    det_besselMatchingRegular _ _ hSin, mul_inv_cancel₀ hπ, Complex.cpow_neg,
    inv_mul_cancel₀ htwo, mul_one]

/-- Exact noninteger origin decomposition of (33), with principal spectral powers. -/
theorem besselThetaNoninteger_eq_regular_mul (a : ℝ) {ξ : ℂ} (hξ : ξ ≠ 0)
    (hSin : Complex.sin ((Real.pi : ℂ) * (a : ℂ)) ≠ 0) :
    besselThetaNoninteger a ξ =
      besselThetaRegular a ξ * rhDiagonal (ξ ^ ((a : ℂ) / 2)) (ξ ^ (-(a : ℂ) / 2)) *
        rhUpper (-besselMatchingCoeff (a : ℂ)) * rhSectorFactor a ξ := by
  have harg : ((ξ ^ (1 / 2 : ℂ)) / 2) ^ (2 : ℕ) = ξ / 4 := by
    rw [div_pow, principalHalfPower_sq ξ]
    norm_num
  have hDiag : rhDiagonal (((ξ ^ (1 / 2 : ℂ)) / 2) ^ (a : ℂ))
      (((ξ ^ (1 / 2 : ℂ)) / 2) ^ (-(a : ℂ))) =
      rhDiagonal ((2 : ℂ) ^ (-(a : ℂ))) ((2 : ℂ) ^ (a : ℂ)) *
        rhDiagonal (ξ ^ ((a : ℂ) / 2)) (ξ ^ (-(a : ℂ) / 2)) := by
    rw [besselArgument_cpow hξ, besselArgument_cpow hξ, neg_neg]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  rw [besselThetaNoninteger, besselThetaRegular,
    besselMatchingCore_eq_regular_mul (a : ℂ) (principalHalfPower_mem_slit hξ) hSin, harg, hDiag]
  simp only [Matrix.mul_assoc]

end
end PainleveOrthogonalSymplectic
