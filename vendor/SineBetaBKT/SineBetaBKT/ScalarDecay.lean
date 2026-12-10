module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Scalar integrating factors and power-law bounds used after equation (20) of §3.2. -/

@[expose] public section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Interval Topology

namespace SineBetaBKT

/-- Integrating factor for the scalar mode with frequency `k` and damping `d / x`. -/
noncomputable def scalarIntegratingFactor (k d x : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) * (x ^ d : ℝ)

/-- The integrating factor has modulus `x ^ d` on the positive half-line. -/
theorem norm_scalarIntegratingFactor (k d : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ‖scalarIntegratingFactor k d x‖ = x ^ d := by
  simp [scalarIntegratingFactor, Complex.norm_exp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx d)]

/-- Differentiating the scalar integrating factor on the positive half-line. -/
theorem hasDerivAt_scalarIntegratingFactor (k d : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (scalarIntegratingFactor k d)
      (scalarIntegratingFactor k d x * ((d : ℂ) / (x : ℂ) - Complex.I * (k : ℂ))) x := by
  have he := (((hasDerivAt_id x).ofReal_comp).const_mul
    (-Complex.I * (k : ℂ))).cexp
  have hp := (Real.hasDerivAt_rpow_const (p := d) (Or.inl hx.ne')).ofReal_comp
  convert he.mul hp using 1
  · rfl
  · simp only [scalarIntegratingFactor, mul_one, Real.rpow_sub_one hx.ne',
      Complex.ofReal_mul, Complex.ofReal_div, id_eq, Complex.ofReal_one]
    ring

/-- Multiplying the scalar ODE by its integrating factor cancels its homogeneous part. -/
theorem hasDerivAt_scalar_ode_integrating_factor
    {u f : ℝ → ℂ} {k d x : ℝ} (hx : 0 < x)
    (hu : HasDerivAt u ((Complex.I * (k : ℂ) - (d : ℂ) / (x : ℂ)) * u x + f x) x) :
    HasDerivAt (fun t => scalarIntegratingFactor k d t * u t)
      (scalarIntegratingFactor k d x * f x) x := by
  convert (hasDerivAt_scalarIntegratingFactor k d hx).mul hu using 1; ring

/-- Exact variation of constants on `[1,x]`, obtained by the fundamental theorem of calculus. -/
theorem scalar_ode_integrating_factor
    {u f : ℝ → ℂ} {k d : ℝ} (hf : ContinuousOn f (Ici 1))
    (hu : ∀ x : ℝ, 1 ≤ x →
      HasDerivAt u ((Complex.I * (k : ℂ) - (d : ℂ) / (x : ℂ)) * u x + f x) x)
    {x : ℝ} (hx : 1 ≤ x) :
    scalarIntegratingFactor k d x * u x = scalarIntegratingFactor k d 1 * u 1 +
      ∫ t in 1..x, scalarIntegratingFactor k d t * f t := by
  have hfactor : ContinuousOn (scalarIntegratingFactor k d) (Ici 1) := by
    intro t ht
    exact (hasDerivAt_scalarIntegratingFactor k d (by have := ht; change 1 ≤ t at this; linarith : 0 < t)).continuousAt.continuousWithinAt
  have hint : IntervalIntegrable (fun t => scalarIntegratingFactor k d t * f t) volume 1 x :=
    ((hfactor.mul hf).mono (Icc_subset_Ici_self : Icc 1 x ⊆ Ici 1)).intervalIntegrable_of_Icc hx
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => scalarIntegratingFactor k d t * u t)
    (f' := fun t => scalarIntegratingFactor k d t * f t)
    (fun t ht => hasDerivAt_scalar_ode_integrating_factor (by
      rw [uIcc_of_le hx] at ht
      linarith [ht.1]) (hu t (by rw [uIcc_of_le hx] at ht; exact ht.1))) hint
  simpa only [add_comm] using (sub_eq_iff_eq_add.mp hid.symm)

/-- Power-law decay from a forcing term one power faster, below the homogeneous exponent. -/
theorem scalar_ode_decay
    {u f : ℝ → ℂ} {k d γ C : ℝ} (hf : ContinuousOn f (Ici 1))
    (hu : ∀ x : ℝ, 1 ≤ x →
      HasDerivAt u ((Complex.I * (k : ℂ) - (d : ℂ) / (x : ℂ)) * u x + f x) x)
    (hγ : γ < d) (hC : 0 ≤ C)
    (hforcing : ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C * x ^ (-γ - 1))
    {x : ℝ} (hx : 1 ≤ x) :
    ‖u x‖ ≤ (‖u 1‖ + C / (d - γ)) * x ^ (-γ) := by
  have hxpos : 0 < x := by linarith
  have ha : 0 < d - γ := sub_pos.mpr hγ
  have hbound_cont : ContinuousOn (fun t : ℝ => C * t ^ (d - γ - 1)) (Icc 1 x) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht =>
      Or.inl (ne_of_gt (by linarith [ht.1] : 0 < t))))
  have hnorm_integral :
      ‖∫ t in 1..x, scalarIntegratingFactor k d t * f t‖ ≤
        C * ((x ^ (d - γ) - 1) / (d - γ)) := by
    calc
      _ ≤ ∫ t in 1..x, C * t ^ (d - γ - 1) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hx
          (Filter.Eventually.of_forall (fun t ht => ?_))
          (hbound_cont.intervalIntegrable_of_Icc hx)
        have htpos : 0 < t := by linarith [ht.1]
        rw [norm_mul, norm_scalarIntegratingFactor k d htpos.le]
        calc
          t ^ d * ‖f t‖ ≤ t ^ d * (C * t ^ (-γ - 1)) :=
            mul_le_mul_of_nonneg_left (hforcing t ht.1.le) (Real.rpow_nonneg htpos.le d)
          _ = C * t ^ (d - γ - 1) := by
            rw [mul_left_comm, ← Real.rpow_add htpos]
            congr 2; ring
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : -1 < d - γ - 1))]
        congr 2 <;> simp only [sub_add_cancel, Real.one_rpow]
  have hraw : x ^ d * ‖u x‖ ≤ ‖u 1‖ + C * ((x ^ (d - γ) - 1) / (d - γ)) := by
    calc
      _ = ‖scalarIntegratingFactor k d x * u x‖ := by
        rw [norm_mul, norm_scalarIntegratingFactor k d hxpos.le]
      _ = ‖scalarIntegratingFactor k d 1 * u 1 +
          ∫ t in 1..x, scalarIntegratingFactor k d t * f t‖ := by
        rw [scalar_ode_integrating_factor hf hu hx]
      _ ≤ ‖scalarIntegratingFactor k d 1 * u 1‖ +
          ‖∫ t in 1..x, scalarIntegratingFactor k d t * f t‖ := norm_add_le _ _
      _ ≤ _ := by
        simpa only [norm_mul, norm_scalarIntegratingFactor k d zero_le_one,
          Real.one_rpow, one_mul] using add_le_add_right hnorm_integral
            ‖scalarIntegratingFactor k d 1 * u 1‖
  have hxpower : 1 ≤ x ^ (d - γ) := Real.one_le_rpow hx ha.le
  have hcoarse : x ^ d * ‖u x‖ ≤ (‖u 1‖ + C / (d - γ)) * x ^ (d - γ) := by
    apply hraw.trans
    have hA := norm_nonneg (u 1)
    have hCa := div_nonneg hC ha.le
    have hAX := mul_le_mul_of_nonneg_left hxpower hA
    have hCX := mul_le_mul_of_nonneg_left hxpower hCa
    rw [← mul_div_assoc, mul_div_right_comm]
    nlinarith
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hxpos d)).mp
  calc
    x ^ d * ‖u x‖ ≤ (‖u 1‖ + C / (d - γ)) * x ^ (d - γ) := hcoarse
    _ = x ^ d * ((‖u 1‖ + C / (d - γ)) * x ^ (-γ)) := by
      rw [mul_left_comm (x ^ d), ← Real.rpow_add hxpos]
      congr 2

/-- A sufficiently fast power-law forcing is absolutely integrable after multiplication by
the integrating factor. -/
theorem integrableOn_scalarIntegratingFactor_mul
    {f : ℝ → ℂ} {k d b C : ℝ} (hf : ContinuousOn f (Ici 1))
    (hb : d + 1 < b) (hforcing : ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C * x ^ (-b)) :
    IntegrableOn (fun t => scalarIntegratingFactor k d t * f t) (Ioi 1) := by
  have hfactor : ContinuousOn (scalarIntegratingFactor k d) (Ioi 1) := by
    intro t ht
    exact (hasDerivAt_scalarIntegratingFactor k d (by have hlt : 1 < t := ht; linarith : 0 < t)).continuousAt.continuousWithinAt
  have hcont := hfactor.mul (hf.mono Ioi_subset_Ici_self)
  apply ((integrableOn_Ioi_rpow_of_lt (by linarith : d - b < -1) zero_lt_one).const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := by have hlt : 1 < t := ht; linarith
  change ‖scalarIntegratingFactor k d t * f t‖ ≤ C * t ^ (d - b)
  rw [norm_mul, norm_scalarIntegratingFactor k d htpos.le]
  calc
    t ^ d * ‖f t‖ ≤ t ^ d * (C * t ^ (-b)) :=
      mul_le_mul_of_nonneg_left (hforcing t ht.le) (Real.rpow_nonneg htpos.le d)
    _ = C * t ^ (d - b) := by
      rw [mul_left_comm, ← Real.rpow_add htpos]
      rfl

/-- With integrable transformed forcing, the corrected scalar mode converges to its initial
value plus the absolutely convergent forcing integral. -/
theorem scalar_ode_integrating_factor_tendsto
    {u f : ℝ → ℂ} {k d : ℝ} (hf : ContinuousOn f (Ici 1))
    (hu : ∀ x : ℝ, 1 ≤ x →
      HasDerivAt u ((Complex.I * (k : ℂ) - (d : ℂ) / (x : ℂ)) * u x + f x) x)
    (hint : IntegrableOn (fun t => scalarIntegratingFactor k d t * f t) (Ioi 1)) :
    Tendsto (fun x => scalarIntegratingFactor k d x * u x) atTop
      (𝓝 (scalarIntegratingFactor k d 1 * u 1 +
        ∫ t in Ioi 1, scalarIntegratingFactor k d t * f t)) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).const_add
    (scalarIntegratingFactor k d 1 * u 1)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (scalar_ode_integrating_factor hf hu hx).symm

/-- In particular, forcing of order `x⁻ᵇ` with `b > d+1` gives a first-mode limit. -/
theorem scalar_ode_limit_of_power_forcing
    {u f : ℝ → ℂ} {k d b C : ℝ} (hf : ContinuousOn f (Ici 1))
    (hu : ∀ x : ℝ, 1 ≤ x →
      HasDerivAt u ((Complex.I * (k : ℂ) - (d : ℂ) / (x : ℂ)) * u x + f x) x)
    (hb : d + 1 < b) (hforcing : ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C * x ^ (-b)) :
    ∃ L : ℂ, Tendsto (fun x => scalarIntegratingFactor k d x * u x) atTop (𝓝 L) := by
  exact ⟨_, scalar_ode_integrating_factor_tendsto hf hu
    (integrableOn_scalarIntegratingFactor_mul hf hb hforcing)⟩

end SineBetaBKT
