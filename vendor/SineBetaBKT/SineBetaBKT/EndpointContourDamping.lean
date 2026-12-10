module

public import SineBetaBKT.ForresterEndpointReduction

/-! Contributions with at least one contour coordinate bounded away from
the real axis are exponentially small once their unoscillatory amplitude is integrable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Asymptotics
open scoped Topology

namespace SineBetaBKT.Selberg.Corners

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A uniform positive height yields exponential damping of the actual
complex oscillatory integral with an integrable amplitude. -/
theorem dampedIntegral_norm_le (Z : Ω → ℂ) (A : Ω → ℂ) (hA : Integrable A μ)
    {R x : ℝ} (hx : 0 ≤ x) (hheight : ∀ᵐ v ∂μ, R ≤ (Z v).im) :
    ‖∫ v, Complex.exp (Complex.I*(x:ℂ)*Z v)*A v ∂μ‖ ≤
      Real.exp (-(R*x)) * ∫ v, ‖A v‖ ∂μ := by
  have hdom : ∀ᵐ v ∂μ, ‖Complex.exp (Complex.I*(x:ℂ)*Z v)*A v‖ ≤ Real.exp (-(R*x))*‖A v‖ := by
    filter_upwards [hheight] with v hv
    rw [norm_mul, Complex.norm_exp]
    have hr : (Complex.I*(x:ℂ)*Z v).re = -(x*(Z v).im) := by simp [Complex.mul_re, Complex.mul_im]
    rw [hr]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hv hx]))
      (norm_nonneg _)
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  -- `integral_mono_of_nonneg` also handles a nonintegrable test integrand.
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hA.norm.const_mul _) hdom

/-- The positive-height bound remains negligible after the polynomial factor
in the Forrester profile, for every power-law envelope. -/
theorem dampedIntegral_weighted_isLittleO (Z : Ω → ℂ) (A : Ω → ℂ) (hA : Integrable A μ)
    {R : ℝ} (hR : 0 < R) (hheight : ∀ᵐ v ∂μ, R ≤ (Z v).im) (b p : ℝ) :
    (fun x : ℝ => (x^b:ℝ) • ∫ v, Complex.exp (Complex.I*(x:ℂ)*Z v)*A v ∂μ)
      =o[atTop] (fun x : ℝ => x^(-p)) := by
  have hpow : (fun x : ℝ => x^b) =O[atTop] (fun x : ℝ => x^b) := isBigO_refl _ _
  have hexp : (fun x : ℝ => Real.exp (-(R*x))) =o[atTop] (fun x : ℝ => x^(-p-b)) := by
    simpa only [neg_mul] using isLittleO_exp_neg_mul_rpow_atTop hR (-p-b)
  have hint : (fun x : ℝ => ∫ v, Complex.exp (Complex.I*(x:ℂ)*Z v)*A v ∂μ)
      =O[atTop] (fun x : ℝ => Real.exp (-(R*x))) := by
    apply IsBigO.of_bound (∫ v, ‖A v‖ ∂μ)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    simpa only [mul_comm (Real.exp (-(R*x)))] using dampedIntegral_norm_le Z A hA hx hheight
  have h := hpow.smul_isLittleO (hint.trans_isLittleO hexp)
  refine h.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  simpa only [smul_eq_mul, ← Real.rpow_add hx] using congrArg (fun r : ℝ => x^r) (show b+(-p-b) = -p by ring)

end SineBetaBKT.Selberg.Corners
