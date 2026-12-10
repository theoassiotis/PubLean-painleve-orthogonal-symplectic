module

public import PainleveOrthogonalSymplectic.BesselKRotation
import all PainleveOrthogonalSymplectic.BesselKRotation
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Branch-exact reduction of the outer growing column to the decaying K normalization. -/
open scoped Topology
open private log_neg_upper log_neg_lower from PainleveOrthogonalSymplectic.BesselKRotation
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- Principal square roots in the upper outer sector lie in the strict upper half-plane. -/
theorem besselSqrt_im_pos_outer {ξ : ℂ} (hξ : 2*Real.pi/3 < ξ.arg) :
    0 < (ξ^(1/2:ℂ)).im := by
  have hne : ξ ≠ 0 := by intro he; simp [he] at hξ; linarith [Real.pi_pos]
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.cpow_ofReal_im]
  apply mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _)
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [Real.pi_pos]
  · linarith [Complex.arg_le_pi ξ,Real.pi_pos]

/-- Principal square roots in the lower outer sector lie in the strict lower half-plane. -/
theorem besselSqrt_im_neg_outer {ξ : ℂ} (hξ : ξ.arg < -2*Real.pi/3) :
    (ξ^(1/2:ℂ)).im < 0 := by
  have hne : ξ ≠ 0 := by intro he; simp [he] at hξ; linarith [Real.pi_pos]
  rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by norm_num,Complex.cpow_ofReal_im]
  apply mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) _)
  apply Real.sin_neg_of_neg_of_neg_pi_lt
  · linarith [Real.pi_pos]
  · linarith [Complex.neg_pi_lt_arg ξ,Real.pi_pos]

/-- Taking the principal square root twice agrees with the principal quarter power. -/
theorem besselSqrt_sqrt_eq_quarter (ξ : ℂ) :
    (ξ^(1/2:ℂ))^(1/2:ℂ) = ξ^(1/4:ℂ) := by
  have he : (Complex.log ξ*(1/2:ℂ)).im = ξ.arg/2 := by norm_num [Complex.mul_im,Complex.log_im]; ring
  have h1 : -Real.pi < (Complex.log ξ*(1/2:ℂ)).im := by rw [he]; linarith [Complex.neg_pi_lt_arg ξ,Real.pi_pos]
  have h2 : (Complex.log ξ*(1/2:ℂ)).im ≤ Real.pi := by rw [he]; linarith [Complex.arg_le_pi ξ,Real.pi_pos]
  rw [← Complex.cpow_mul (1/2:ℂ) h1 h2]
  congr 1
  ring

private theorem halfPower_neg_upper {w : ℂ} (hw : 0 < w.im) :
    (-w)^(1/2:ℂ) = -Complex.I*w^(1/2:ℂ) := by
  have hne : w ≠ 0 := fun he => by simp [he] at hw
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hne),Complex.cpow_def_of_ne_zero hne,
    log_neg_upper hw,sub_mul,sub_eq_add_neg,Complex.exp_add]
  have he : Complex.exp (-((Real.pi:ℂ)*Complex.I*(1/2:ℂ))) = -Complex.I := by
    convert Complex.exp_neg_pi_div_two_mul_I using 1
    congr 1
    ring
  rw [he]
  ring

private theorem halfPower_neg_lower {w : ℂ} (hw : w.im < 0) :
    (-w)^(1/2:ℂ) = Complex.I*w^(1/2:ℂ) := by
  have hne : w ≠ 0 := fun he => by simp [he] at hw
  rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hne),Complex.cpow_def_of_ne_zero hne,
    log_neg_lower hw,add_mul,Complex.exp_add]
  have he : Complex.exp ((Real.pi:ℂ)*Complex.I*(1/2:ℂ)) = Complex.I := by
    convert Complex.exp_pi_div_two_mul_I using 1
    congr 1
    ring
  rw [he]
  ring

/-- The branch of the rotated square root in the upper outer sector. -/
theorem besselNegSqrt_eq_upper {ξ : ℂ} (hξ : 2*Real.pi/3 < ξ.arg) :
    (-(ξ^(1/2:ℂ)))^(1/2:ℂ) = -Complex.I*ξ^(1/4:ℂ) := by
  rw [halfPower_neg_upper (besselSqrt_im_pos_outer hξ),besselSqrt_sqrt_eq_quarter]

/-- The branch of the rotated square root in the lower outer sector. -/
theorem besselNegSqrt_eq_lower {ξ : ℂ} (hξ : ξ.arg < -2*Real.pi/3) :
    (-(ξ^(1/2:ℂ)))^(1/2:ℂ) = Complex.I*ξ^(1/4:ℂ) := by
  rw [halfPower_neg_lower (besselSqrt_im_neg_outer hξ),besselSqrt_sqrt_eq_quarter]

/-- The usual scalar decaying K normalization in its own argument. -/
def besselNormalizedKArgument (a : ℝ) (w : ℂ) : ℂ :=
  w^(1/2:ℂ)*Complex.exp w/(besselInverseSqrtTwo*(Real.sqrt Real.pi:ℂ))*besselModelK a w

/-- The normalized negative argument derivative of K. -/
def besselNormalizedNegKDerivArgument (a : ℝ) (w : ℂ) : ℂ :=
  w^(1/2:ℂ)*Complex.exp w/(besselInverseSqrtTwo*(Real.sqrt Real.pi:ℂ))*(-deriv (besselModelK a) w)

private theorem outer_upper_algebra (p c u e E k i π : ℂ) (hp : p ≠ 0) (hc : c ≠ 0) (hpπ : p^2=π) :
    (p*u*e/c)*(i+(-E)*(Complex.I/π*k)) =
      (-Complex.I*u)*e/(c*p)*(E*k+π*Complex.I*i) := by
  subst π
  have hi : Complex.I^2 = -1 := by rw [pow_two,Complex.I_mul_I]
  field_simp
  ring_nf
  simp only [hi]
  <;> ring

private theorem outer_lower_algebra (p c u e E k i π : ℂ) (hp : p ≠ 0) (hc : c ≠ 0) (hpπ : p^2=π) :
    (p*u*e/c)*(i+E*(Complex.I/π*k)) =
      (Complex.I*u)*e/(c*p)*(E*k-π*Complex.I*i) := by
  subst π
  have hi : Complex.I^2 = -1 := by rw [pow_two,Complex.I_mul_I]
  field_simp
  ring_nf
  simp only [hi]
  <;> ring

private theorem outer_sqrt_pi_sq : (Real.sqrt Real.pi:ℂ)^2 = (Real.pi:ℂ) := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le]

private theorem outer_sqrt_pi_ne_zero : (Real.sqrt Real.pi:ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'

private theorem outer_c_ne_zero : besselInverseSqrtTwo ≠ 0 := by
  unfold besselInverseSqrtTwo
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private theorem outer_phase (a : ℝ) : rhPhase a = Complex.exp ((Real.pi:ℂ)*Complex.I*(a:ℂ)) := by
  unfold rhPhase
  congr 1
  push_cast
  ring

/-- The actual decaying scalar is the ordinary K normalization at the principal square root. -/
theorem besselNormalizedDecaying_eq_KArgument (a : ℝ) (ξ : ℂ) :
    besselNormalizedDecaying a ξ = besselNormalizedKArgument a (ξ^(1/2:ℂ)) := by
  unfold besselNormalizedDecaying besselNormalizedKArgument
  rw [besselSqrt_sqrt_eq_quarter]

/-- The actual decaying derivative uses the normalized negative derivative of K. -/
theorem besselNormalizedDecayingDeriv_eq_KArgument (a : ℝ) (ξ : ℂ) :
    besselNormalizedDecayingDeriv a ξ = besselNormalizedNegKDerivArgument a (ξ^(1/2:ℂ)) := by
  unfold besselNormalizedDecayingDeriv besselNormalizedNegKDerivArgument
  rw [besselSqrt_sqrt_eq_quarter]

private theorem upper_shear_outer (a : ℝ) {ξ : ℂ} (hξ : 2*Real.pi/3 < ξ.arg) :
    besselSectorShear a ξ = -Complex.exp ((Real.pi:ℂ)*Complex.I*(a:ℂ)) := by
  simp only [besselSectorShear,ite_eq_left hξ,outer_phase]

private theorem lower_shear_outer (a : ℝ) {ξ : ℂ} (hξ : ξ.arg < -2*Real.pi/3) :
    besselSectorShear a ξ = Complex.exp (-((Real.pi:ℂ)*Complex.I*(a:ℂ))) := by
  have hh : ¬ 2*Real.pi/3 < ξ.arg := by linarith [Real.pi_pos]
  simp only [besselSectorShear,ite_eq_right hh,ite_eq_left hξ,outer_phase,Complex.ofReal_neg,mul_neg]

/-- In the upper outer sector the growing scalar is exactly normalized K at the rotated argument. -/
theorem besselNormalizedGrowing_eq_KArgument_upper {a : ℝ} (ha : -1 < a) {ξ : ℂ}
    (hξ : 2*Real.pi/3 < ξ.arg) :
    besselNormalizedGrowing a ξ = besselNormalizedKArgument a (-(ξ^(1/2:ℂ))) := by
  unfold besselNormalizedGrowing besselNormalizedKArgument
  rw [besselNegSqrt_eq_upper hξ,upper_shear_outer a hξ,
    besselModelK_neg_upper ha (besselSqrt_im_pos_outer hξ)]
  exact outer_upper_algebra (Real.sqrt Real.pi:ℂ) besselInverseSqrtTwo
    (ξ^(1/4:ℂ)) (Complex.exp (-(ξ^(1/2:ℂ)))) (Complex.exp ((Real.pi:ℂ)*Complex.I*(a:ℂ)))
    (besselModelK a (ξ^(1/2:ℂ))) (besselI (a:ℂ) (ξ^(1/2:ℂ))) (Real.pi:ℂ)
    outer_sqrt_pi_ne_zero outer_c_ne_zero outer_sqrt_pi_sq

/-- In the lower outer sector the growing scalar is exactly normalized K at the rotated argument. -/
theorem besselNormalizedGrowing_eq_KArgument_lower {a : ℝ} (ha : -1 < a) {ξ : ℂ}
    (hξ : ξ.arg < -2*Real.pi/3) :
    besselNormalizedGrowing a ξ = besselNormalizedKArgument a (-(ξ^(1/2:ℂ))) := by
  unfold besselNormalizedGrowing besselNormalizedKArgument
  rw [besselNegSqrt_eq_lower hξ,lower_shear_outer a hξ,
    besselModelK_neg_lower ha (besselSqrt_im_neg_outer hξ)]
  exact outer_lower_algebra (Real.sqrt Real.pi:ℂ) besselInverseSqrtTwo
    (ξ^(1/4:ℂ)) (Complex.exp (-(ξ^(1/2:ℂ)))) (Complex.exp (-((Real.pi:ℂ)*Complex.I*(a:ℂ))))
    (besselModelK a (ξ^(1/2:ℂ))) (besselI (a:ℂ) (ξ^(1/2:ℂ))) (Real.pi:ℂ)
    outer_sqrt_pi_ne_zero outer_c_ne_zero outer_sqrt_pi_sq

/-- The growing derivative in the upper outer sector is normalized minus K-prime at the rotated argument. -/
theorem besselNormalizedGrowingDeriv_eq_KArgument_upper {a : ℝ} (ha : -1 < a) {ξ : ℂ}
    (hξ : 2*Real.pi/3 < ξ.arg) :
    besselNormalizedGrowingDeriv a ξ = besselNormalizedNegKDerivArgument a (-(ξ^(1/2:ℂ))) := by
  unfold besselNormalizedGrowingDeriv besselNormalizedNegKDerivArgument
  rw [besselNegSqrt_eq_upper hξ,upper_shear_outer a hξ,
    besselModelK_deriv_neg_upper ha (besselSqrt_im_pos_outer hξ)]
  exact outer_upper_algebra (Real.sqrt Real.pi:ℂ) besselInverseSqrtTwo
    (ξ^(1/4:ℂ)) (Complex.exp (-(ξ^(1/2:ℂ)))) (Complex.exp ((Real.pi:ℂ)*Complex.I*(a:ℂ)))
    (deriv (besselModelK a) (ξ^(1/2:ℂ))) (deriv (besselI (a:ℂ)) (ξ^(1/2:ℂ))) (Real.pi:ℂ)
    outer_sqrt_pi_ne_zero outer_c_ne_zero outer_sqrt_pi_sq

/-- The growing derivative in the lower outer sector is normalized minus K-prime at the rotated argument. -/
theorem besselNormalizedGrowingDeriv_eq_KArgument_lower {a : ℝ} (ha : -1 < a) {ξ : ℂ}
    (hξ : ξ.arg < -2*Real.pi/3) :
    besselNormalizedGrowingDeriv a ξ = besselNormalizedNegKDerivArgument a (-(ξ^(1/2:ℂ))) := by
  unfold besselNormalizedGrowingDeriv besselNormalizedNegKDerivArgument
  rw [besselNegSqrt_eq_lower hξ,lower_shear_outer a hξ,
    besselModelK_deriv_neg_lower ha (besselSqrt_im_neg_outer hξ)]
  exact outer_lower_algebra (Real.sqrt Real.pi:ℂ) besselInverseSqrtTwo
    (ξ^(1/4:ℂ)) (Complex.exp (-(ξ^(1/2:ℂ)))) (Complex.exp (-((Real.pi:ℂ)*Complex.I*(a:ℂ))))
    (deriv (besselModelK a) (ξ^(1/2:ℂ))) (deriv (besselI (a:ℂ)) (ξ^(1/2:ℂ))) (Real.pi:ℂ)
    outer_sqrt_pi_ne_zero outer_c_ne_zero outer_sqrt_pi_sq

end PainleveOrthogonalSymplectic
