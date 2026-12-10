module

public import ExchangeableArrays.HaarDerivativeRegularity
public import JointMoments.HaarCayley
public import CauchyMoments.CircularEigenangles
import Mathlib.Tactic.Ring

/-! Evaluation of the derivative moduli on the rotated diagonal Cayley chart. -/

@[expose] public section

noncomputable section
open Finset
open scoped BigOperators

namespace ExchangeableArrays

/-- The constant phase belonging to the chosen row of eigenangles. -/
def anglePhaseOffset {N : ℕ} (θ : Fin N → ℝ) : ℂ :=
  Complex.I * (↑((∑ i, θ i) / 2 - (N : ℝ) * Real.pi / 2 : ℝ) : ℂ)

theorem unitaryCharacteristic_eq_sine_phase_of_diagonal {N : ℕ}
    (U : JointMoments.UnitaryMatrix N) (θ : Fin N → ℝ)
    (hU : (U : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal (fun i => Complex.exp (Complex.I * (θ i : ℂ))))
    (t : ℝ) : unitaryCharacteristic U t =
      Complex.exp ((-Complex.I * (N : ℂ) / 2) * (t : ℂ) + anglePhaseOffset θ) *
        (sineCharacteristic θ t : ℂ) := by
  let a : ℂ := (-Complex.I * (N : ℂ) / 2) * (t : ℂ) + anglePhaseOffset θ
  have hdet : unitaryCharacteristic U t =
      ∏ i, (1 - Complex.exp (-(Complex.I * (t : ℂ))) * Complex.exp (Complex.I * (θ i : ℂ))) := by
    unfold unitaryCharacteristic
    rw [hU, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub, Matrix.det_diagonal]
    simp [Pi.smul_apply, neg_mul, smul_eq_mul]
  have hphase : Complex.I * (↑((N : ℝ) * (t + Real.pi) / 2 - (∑ i, θ i) / 2 : ℝ) : ℂ) = -a := by
    dsimp only [a, anglePhaseOffset]
    push_cast
    ring
  have h : Complex.exp (-a) * unitaryCharacteristic U t = (sineCharacteristic θ t : ℂ) := by
    rw [← hphase, JointMoments.characteristic_phase_product, hdet, ← prod_mul_distrib,
      sineCharacteristic, Complex.ofReal_prod]
    exact prod_congr rfl (fun i _ => JointMoments.complex_phase_mul_exp_sub_eq_sine (θ i) t)
  change unitaryCharacteristic U t = Complex.exp a * (sineCharacteristic θ t : ℂ)
  rw [← h, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

private theorem norm_exp_anglePhaseOffset {N : ℕ} (θ : Fin N → ℝ) :
    ‖Complex.exp (anglePhaseOffset θ)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [anglePhaseOffset, Complex.mul_re]

private theorem abs_iteratedDeriv_sineCharacteristic_of_diagonal {N : ℕ}
    (U : JointMoments.UnitaryMatrix N) (θ : Fin N → ℝ)
    (hU : (U : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal (fun i => Complex.exp (Complex.I * (θ i : ℂ))))
    (n : ℕ) : |iteratedDeriv n (JointMoments.unitaryModifiedCharacteristic U) 0| =
      |iteratedDeriv n (sineCharacteristic θ) 0| := by
  rw [abs_iteratedDeriv_unitaryModifiedCharacteristic_eq_phaseAdjusted]
  have hF : ContDiff ℝ n (sineCharacteristic θ) := by unfold sineCharacteristic; fun_prop
  have hE : (fun t : ℝ => Complex.exp ((Complex.I * (N : ℂ) / 2) * (t : ℂ)) *
        unitaryCharacteristic U t) =
      fun t => Complex.exp (anglePhaseOffset θ) * (sineCharacteristic θ t : ℂ) := by
    funext t
    rw [unitaryCharacteristic_eq_sine_phase_of_diagonal U θ hU t, ← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  have hFC : ContDiff ℝ n (fun t : ℝ => (sineCharacteristic θ t : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hF
  rw [hE, iteratedDeriv_const_mul _ hFC.contDiffAt,
    iteratedDeriv_real_to_complex hF.contDiffAt, norm_mul, norm_exp_anglePhaseOffset, one_mul,
    Complex.norm_real, Real.norm_eq_abs]

/-- The rotated chart has angles `π + 2 atan(x)`. In the paper’s cotangent
coordinate this is `−x`, which is removed by reflection of the real law. -/
theorem real_complex_derivative_diagonal_cayley {N : ℕ} (x : Fin N → ℝ) (n : ℕ) :
    let U := JointMoments.negativeTranslate (CauchyMoments.hermitianCayley (CauchyMoments.hermitianDiagonal x))
    let D := ‖Matrix.det (1 + (CauchyMoments.hermitianCayley (CauchyMoments.hermitianDiagonal x) :
      Matrix (Fin N) (Fin N) ℂ))‖
    |iteratedDeriv n (JointMoments.unitaryModifiedCharacteristic U) 0| =
      (2 : ℝ)⁻¹ ^ n * D * |characteristicXi N n (-x)| ∧
    ‖iteratedDeriv n (unitaryCharacteristic U) 0‖ =
      (2 : ℝ)⁻¹ ^ n * D * ‖twistedCharacteristicXi N n (-x)‖ := by
  intro U D
  let θ (i : Fin N) := Real.pi + 2 * Real.arctan (x i)
  have hU : (U : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal (fun i => Complex.exp (Complex.I * (θ i : ℂ))) := by
    dsimp only [U]
    rw [JointMoments.negativeTranslate_eq_matrix_neg]
    change -CauchyMoments.hermitianCayleyMatrix (CauchyMoments.hermitianDiagonal x) = _
    rw [CauchyMoments.hermitianCayleyMatrix_diagonal, Matrix.diagonal_neg]
    congr 1
    funext i
    rw [CauchyMoments.scalarCayley_eq_exp_arctan]
    dsimp only [θ]
    push_cast
    rw [mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    rw [mul_comm (Complex.I : ℂ)]
    simp
  have hθhalf (i : Fin N) : θ i / 2 = Real.pi / 2 + Real.arctan (x i) := by dsimp [θ]; ring
  have hθ (i : Fin N) : Real.sin (θ i / 2) ≠ 0 := by
    rw [hθhalf, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, add_zero]
    exact (Real.cos_arctan_pos (x i)).ne'
  have hx : (fun i => Real.cos (θ i / 2) / Real.sin (θ i / 2)) = -x := by
    funext i
    rw [hθhalf, Real.sin_add, Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    simp only [zero_mul, one_mul, add_zero, zero_sub, neg_div, Pi.neg_apply]
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have hReal (d : ℕ) := iteratedDeriv_sineCharacteristic_zero_eq_characteristicXi θ hθ d
  simp only [hx] at hReal
  have hModulus : |sineCharacteristic θ 0| = D := by
    have h0 := abs_iteratedDeriv_sineCharacteristic_of_diagonal U θ hU 0
    simp only [iteratedDeriv_zero] at h0
    rw [← h0, JointMoments.unitaryModifiedCharacteristic_abs_eq_det_sub]
    dsimp [U, D]
    rw [JointMoments.negativeTranslate_eq_matrix_neg, sub_neg_eq_add]
  constructor
  · rw [abs_iteratedDeriv_sineCharacteristic_of_diagonal U θ hU n, hReal, abs_mul, abs_mul,
      hModulus, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ n)]
  · have hF : ContDiff ℝ n (sineCharacteristic θ) := by unfold sineCharacteristic; fun_prop
    rw [show unitaryCharacteristic U = _ from funext (unitaryCharacteristic_eq_sine_phase_of_diagonal U θ hU),
      iteratedDeriv_complex_phase_spectral (-x) (anglePhaseOffset θ) hF hReal]
    simp only [norm_mul, norm_pow, norm_inv, norm_exp_anglePhaseOffset, one_mul, Complex.norm_real,
      Real.norm_eq_abs, hModulus]
    norm_num

end ExchangeableArrays
