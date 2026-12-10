module

public import SineBetaBKT.Statements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Recovery of the complex oscillatory coefficient in §4, Proposition 4.2,
using two phase sequences and remainders measured against the power envelope. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT

open Filter
open scoped Topology Asymptotics

/-- The zero-phase sequence in the raw coordinate. -/
noncomputable def zeroPhaseSequence (n : ℕ) : ℝ := 2 * Real.pi * n

/-- The quarter-period sequence distinguishes the imaginary part. -/
noncomputable def quarterPhaseSequence (n : ℕ) : ℝ := 2 * Real.pi * n + Real.pi / 2

theorem zeroPhaseSequence_tendsto : Tendsto zeroPhaseSequence atTop atTop := by
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 2 * Real.pi)

theorem quarterPhaseSequence_tendsto : Tendsto quarterPhaseSequence atTop atTop := by
  apply tendsto_atTop_mono (fun n => ?_) zeroPhaseSequence_tendsto
  dsimp [zeroPhaseSequence, quarterPhaseSequence]
  exact le_add_of_nonneg_right (by positivity)

@[simp] theorem exp_zeroPhaseSequence (n : ℕ) :
    Complex.exp (Complex.I * zeroPhaseSequence n) = 1 := by
  rw [show Complex.I * (zeroPhaseSequence n : ℂ) =
    (n : ℂ) * (2 * Real.pi * Complex.I) by
      dsimp [zeroPhaseSequence]; push_cast; ring]
  exact Complex.exp_nat_mul_two_pi_mul_I n

@[simp] theorem exp_quarterPhaseSequence (n : ℕ) :
    Complex.exp (Complex.I * quarterPhaseSequence n) = Complex.I := by
  rw [show Complex.I * (quarterPhaseSequence n : ℂ) =
    Complex.I * zeroPhaseSequence n + (Real.pi : ℂ) / 2 * Complex.I by
      dsimp [zeroPhaseSequence, quarterPhaseSequence]; push_cast; ring]
  rw [Complex.exp_add, exp_zeroPhaseSequence, one_mul, Complex.exp_pi_div_two_mul_I]

/-- A complex oscillatory coefficient cannot disappear into a smaller error
than its nonoscillating power envelope. -/
theorem oscillatory_coefficient_eq_zero {U : ℂ} {p : ℝ}
    (h : (fun x : ℝ => 2 * (U * Complex.exp (Complex.I * x)).re * x ^ (-p))
      =o[atTop] (fun x : ℝ => x ^ (-p))) : U = 0 := by
  have hlim : Tendsto (fun x : ℝ => 2 * (U * Complex.exp (Complex.I * x)).re)
      atTop (nhds 0) := by
    apply h.tendsto_div_nhds_zero.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_div_cancel_right₀ _ (ne_of_gt (Real.rpow_pos_of_pos hx (-p)))
  have hre : (2 : ℝ) * U.re = 0 := by
    have hh : Tendsto (fun _ : ℕ => (2 : ℝ) * U.re) atTop (nhds 0) := by
      simpa only [Function.comp_def, exp_zeroPhaseSequence, mul_one] using
        hlim.comp zeroPhaseSequence_tendsto
    exact tendsto_const_nhds_iff.mp hh
  have him : (2 : ℝ) * (-U.im) = 0 := by
    have hh : Tendsto (fun _ : ℕ => (2 : ℝ) * (-U.im)) atTop (nhds 0) := by
      simpa only [Function.comp_def, exp_quarterPhaseSequence, Complex.mul_re,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] using
        hlim.comp quarterPhaseSequence_tendsto
    exact tendsto_const_nhds_iff.mp hh
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;> linarith

/-- The two phase sequences recover both parts of the coefficient in Proposition 4.2. -/
theorem oscillatory_coefficient_unique {f : ℝ → ℝ} {U V : ℂ} {p : ℝ}
    (hU : (fun x : ℝ => f x -
      2 * (U * Complex.exp (Complex.I * x)).re * x ^ (-p))
      =o[atTop] (fun x : ℝ => x ^ (-p)))
    (hV : (fun x : ℝ => f x -
      2 * (V * Complex.exp (Complex.I * x)).re * x ^ (-p))
      =o[atTop] (fun x : ℝ => x ^ (-p))) : U = V := by
  have hdiff : (fun x : ℝ =>
      2 * ((U - V) * Complex.exp (Complex.I * x)).re * x ^ (-p))
      =o[atTop] (fun x : ℝ => x ^ (-p)) := by
    convert hV.sub hU using 1
    ext x
    simp only [sub_mul, Complex.sub_re]
    ring
  exact sub_eq_zero.mp (oscillatory_coefficient_eq_zero hdiff)

/-- Positive dilation preserves a power-envelope little-o remainder. -/
theorem isLittleO_rpow_comp_pos_mul {f : ℝ → ℝ} {p c : ℝ} (hc : 0 < c)
    (hf : f =o[atTop] (fun x : ℝ => x ^ p)) :
    (fun r : ℝ => f (c * r)) =o[atTop] (fun r : ℝ => r ^ p) := by
  have ht : Tendsto (fun r : ℝ => c * r) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  have h := hf.comp_tendsto ht
  have hs : (fun r : ℝ => f (c * r)) =o[atTop]
      (fun r : ℝ => c ^ p * r ^ p) := by
    apply h.congr' Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact Real.mul_rpow hc.le hr
  exact hs.of_const_mul_right

/-- The raw subcritical coefficient at a = β/2 has the exact unit-intensity scale. -/
theorem subcritical_physical_scale {H : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hraw : (fun x : ℝ => H x - (-2 / (β / 2)) * x ^ (-2 : ℝ))
      =o[atTop] (fun x : ℝ => x ^ (-2 : ℝ))) :
    (fun r : ℝ => H (2 * Real.pi * r) -
      (-1 / (Real.pi ^ 2 * β * r ^ 2))) =o[atTop]
      (fun r : ℝ => r ^ (-2 : ℝ)) := by
  have h := isLittleO_rpow_comp_pos_mul (by positivity : 0 < 2 * Real.pi) hraw
  apply h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hp : 0 ≤ 2 * Real.pi * r := by positivity
  simp only [Real.rpow_neg hp, Real.rpow_two]
  field_simp

/-- Inverse-square version matching the finite Fourier approximation directly. -/
theorem subcritical_physical_scale_inv_sq {H : ℝ → ℝ} {β : ℝ} (hβ : 0 < β)
    (hraw : (fun x : ℝ => H x - (-2 / (β / 2)) * (x⁻¹) ^ 2)
      =o[atTop] (fun x : ℝ => x ^ (-2 : ℝ))) :
    (fun r : ℝ => H (2 * Real.pi * r) -
      (-1 / (Real.pi ^ 2 * β * r ^ 2))) =o[atTop]
      (fun r : ℝ => r ^ (-2 : ℝ)) := by
  apply subcritical_physical_scale hβ
  apply hraw.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp [Real.rpow_neg hx.le, inv_pow]

/-- The real Gamma-squared amplitude at a = β/2 yields precisely the
oscillatory coefficient and nonoscillating envelope in equation (1). -/
theorem supercritical_physical_scale {H : ℝ → ℝ} {β : ℝ} (_hβ : 2 < β)
    (hraw : (fun x : ℝ => H x -
      2 * (((Real.Gamma (1 + 1 / (β / 2)) ^ 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * x)).re * x ^ (-(2 / (β / 2))))
      =o[atTop] (fun x : ℝ => x ^ (-(2 / (β / 2))))) :
    (fun r : ℝ => H (2 * Real.pi * r) -
      (2 * Real.Gamma (1 + 2 / β) ^ 2 / (2 * Real.pi) ^ (4 / β)) *
        Real.cos (2 * Real.pi * r) * r ^ (-4 / β)) =o[atTop]
      (fun r : ℝ => r ^ (-4 / β)) := by
  have harg : 1 / (β / 2) = 2 / β := by ring
  have hexp : 2 / (β / 2) = 4 / β := by ring
  simp only [harg, hexp] at hraw
  simp only [neg_div] at ⊢
  have h := isLittleO_rpow_comp_pos_mul (by positivity : 0 < 2 * Real.pi) hraw
  apply h.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) hr.le]
  rw [Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi)]
  ring

end SineBetaBKT
