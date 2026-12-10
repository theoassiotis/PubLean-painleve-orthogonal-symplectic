module

public import SineBetaBKT.PhaseLinearization
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Continuous bounded secants of the finite phase coefficients. The two
trajectories share the deterministic clock, so the forcing cancels. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace SineBetaPhaseFinite

def sinSecant (u v : ℝ) : ℝ :=
  Real.cos ((v + u) / 2) * Real.sinc ((v - u) / 2)

def cosSecant (u v : ℝ) : ℝ :=
  -Real.sin ((v + u) / 2) * Real.sinc ((v - u) / 2)

private theorem sin_sub_eq_secant (u v : ℝ) :
    Real.sin v - Real.sin u = sinSecant u v * (v - u) := by
  by_cases h : v = u
  · subst v
    simp
  · rw [Real.sin_sub_sin, sinSecant, Real.sinc_of_ne_zero (div_ne_zero (sub_ne_zero.mpr h) (by norm_num))]
    field_simp

private theorem cos_sub_eq_secant (u v : ℝ) :
    Real.cos v - Real.cos u = cosSecant u v * (v - u) := by
  by_cases h : v = u
  · subst v
    simp
  · rw [Real.cos_sub_cos, cosSecant, Real.sinc_of_ne_zero (div_ne_zero (sub_ne_zero.mpr h) (by norm_num))]
    field_simp

private theorem norm_sinSecant_le (u v : ℝ) : ‖sinSecant u v‖ ≤ 1 := by
  simpa only [sinSecant, norm_mul, Real.norm_eq_abs, one_mul] using
    mul_le_mul (Real.abs_cos_le_one ((v+u)/2)) (Real.abs_sinc_le_one ((v-u)/2))
      (abs_nonneg _) (by norm_num)

private theorem norm_cosSecant_le (u v : ℝ) : ‖cosSecant u v‖ ≤ 1 := by
  simpa only [cosSecant, norm_mul, norm_neg, Real.norm_eq_abs, one_mul] using
    mul_le_mul (Real.abs_sin_le_one ((v+u)/2)) (Real.abs_sinc_le_one ((v-u)/2))
      (abs_nonneg _) (by norm_num)

/-- The state secant of the drift at fixed tilt. -/
def phaseDriftSecant (a ell u v : ℝ) : ℝ :=
  -a * sinSecant u v + ell * cosSecant u v

/-- The state secant in one Brownian direction. -/
def phaseNoiseSecant (j : Fin 2) (u v : ℝ) : ℝ :=
  if j = 0 then cosSecant u v else sinSecant u v

private theorem sinSecant_continuous :
    Continuous (fun uv : ℝ × ℝ => sinSecant uv.1 uv.2) := by
  exact (Real.continuous_cos.comp (by fun_prop)).mul (Real.continuous_sinc.comp (by fun_prop))

private theorem cosSecant_continuous :
    Continuous (fun uv : ℝ × ℝ => cosSecant uv.1 uv.2) := by
  exact (Real.continuous_sin.comp (by fun_prop)).neg.mul (Real.continuous_sinc.comp (by fun_prop))

theorem phaseDriftSecant_continuous (a ell : ℝ) :
    Continuous (fun uv : ℝ × ℝ => phaseDriftSecant a ell uv.1 uv.2) :=
  (sinSecant_continuous.const_mul (-a)).add (cosSecant_continuous.const_mul ell)

theorem phaseNoiseSecant_continuous (j : Fin 2) :
    Continuous (fun uv : ℝ × ℝ => phaseNoiseSecant j uv.1 uv.2) := by
  by_cases h : j = 0
  · simpa only [phaseNoiseSecant, ite_eq_left h] using cosSecant_continuous
  · simpa only [phaseNoiseSecant, ite_eq_right h] using sinSecant_continuous

theorem phaseDriftSecant_bound (a ell u v : ℝ) : ‖phaseDriftSecant a ell u v‖ ≤ |a| + |ell| := by
  apply (norm_add_le _ _).trans
  simp only [norm_mul, norm_neg, Real.norm_eq_abs a, Real.norm_eq_abs ell]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (norm_sinSecant_le u v))
    (mul_le_of_le_one_right (abs_nonneg _) (norm_cosSecant_le u v))

theorem phaseNoiseSecant_bound (j : Fin 2) (u v : ℝ) : ‖phaseNoiseSecant j u v‖ ≤ 1 := by
  by_cases h : j = 0
  · simpa only [phaseNoiseSecant, ite_eq_left h] using norm_cosSecant_le u v
  · simpa only [phaseNoiseSecant, ite_eq_right h] using norm_sinSecant_le u v

theorem phase_common_clock_drift_difference (a x ell δ clock u v : ℝ) :
    drift a x (ell + δ) ![v, clock] 0 - drift a x ell ![u, clock] 0 =
      phaseDriftSecant a ell u v * (v - u) + δ * (Real.cos v - 1) := by
  simp [phaseDriftSecant, drift]
  linear_combination -a * (sin_sub_eq_secant u v) + ell * (cos_sub_eq_secant u v)

theorem phase_common_clock_noise_difference (j : Fin 2) (clock u v : ℝ) :
    diffusion ![v, clock] 0 j - diffusion ![u, clock] 0 j =
      phaseNoiseSecant j u v * (v - u) := by
  fin_cases j
  · simpa [diffusion, phaseNoiseSecant] using cos_sub_eq_secant u v
  · simpa [diffusion, phaseNoiseSecant] using sin_sub_eq_secant u v

end SineBetaPhaseFinite
