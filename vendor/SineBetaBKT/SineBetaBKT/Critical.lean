module

public import SineBetaBKT.Statements
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! The exact critical branch of equation (1), conditional on the unit-intensity
sine-kernel identity.  This does not assert the probabilistic identification of
that kernel with the continuous factorial two-point density. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

/-- The determinantal sine-kernel formula at unit intensity. -/
def HasUnitIntensitySineKernel (ρ : ℝ × ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, ρ (u, v) = 1 - Real.sinc (Real.pi * (u - v)) ^ 2

/-- Exact critical correlation in the physical, unit-intensity coordinate. -/
theorem truncated_eq_critical_of_sineKernel
    {ρ : ℝ × ℝ → ℝ} (hρ : HasUnitIntensitySineKernel ρ)
    {r : ℝ} (hr : 0 < r) :
    truncated ρ r =
      (Real.cos (2 * Real.pi * r) - 1) / (2 * Real.pi ^ 2 * r ^ 2) := by
  have hpr : Real.pi * r ≠ 0 := mul_ne_zero Real.pi_ne_zero (ne_of_gt hr)
  rw [truncated, hρ 0 r]
  simp only [zero_sub, mul_neg, Real.sinc_neg, Real.sinc_of_ne_zero hpr]
  have hc := Real.cos_two_mul (Real.pi * r)
  have hs := Real.sin_sq_add_cos_sq (Real.pi * r)
  rw [show 2 * Real.pi * r = 2 * (Real.pi * r) by ring]
  rw [hc]
  field_simp
  nlinarith


 
theorem bktAsymptotics_two_of_sineKernel
    {ρ : ℝ × ℝ → ℝ} (hρ : HasUnitIntensitySineKernel ρ) :
    BKTAsymptotics 2 (truncated ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    norm_num at h
  · intro _ r hr
    exact truncated_eq_critical_of_sineKernel hρ hr
  · intro h
    norm_num at h

/-- The one-mode expression in the raw coordinate of equation (8), at a = 1. -/
noncomputable def criticalMode (x : ℝ) : ℂ :=
  2 * (1 + Complex.I * x - Complex.exp (Complex.I * x)) / (x : ℂ) ^ 2

/-- Taking the real part of the critical first mode gives the raw correlation. -/
theorem neg_re_criticalMode (x : ℝ) :
    -(criticalMode x).re = 2 * (Real.cos x - 1) / x ^ 2 := by
  by_cases hx : x = 0
  · simp [criticalMode, hx]
  simp [criticalMode, Complex.div_re, Complex.exp_re, Complex.normSq,
    Complex.mul_re, Complex.mul_im, pow_two]
  field_simp
  ring

/-- The raw critical formula has exactly the physical scale used in equation (1). -/
theorem criticalMode_physical_scale (r : ℝ) :
    -(criticalMode (2 * Real.pi * r)).re =
      (Real.cos (2 * Real.pi * r) - 1) / (2 * Real.pi ^ 2 * r ^ 2) := by
  rw [neg_re_criticalMode]
  ring

/-- Direct substitution verifies equation (8) in its one-mode critical form. -/
theorem hasDerivAt_criticalMode {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt criticalMode
      ((Complex.I - 2 / (x : ℂ)) * criticalMode x + 2 / (x : ℂ)) x := by
  have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
    (hasDerivAt_id x).ofReal_comp
  have hn := ((hi.const_mul Complex.I).const_add 1).sub
    (hi.const_mul Complex.I).cexp
  have hd := (hn.const_mul 2).div (hi.pow 2) (pow_ne_zero 2 hz)
  convert hd using 1
  · rfl
  · dsimp [criticalMode]
    field_simp
    ring_nf
    simp [Complex.I_sq]

/-- Integrating-factor invariant for the critical one-mode equation. -/
theorem critical_integratingFactor_deriv
    {q : ℝ → ℂ} {x : ℝ} (hx : 0 < x)
    (hq : HasDerivAt q
      ((Complex.I - 2 / (x : ℂ)) * q x + 2 / (x : ℂ)) x) :
    HasDerivAt (fun t : ℝ =>
      Complex.exp (-Complex.I * t) *
        ((t : ℂ) ^ 2 * q t - 2 * (1 + Complex.I * t)) + 2) 0 x := by
  have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hi : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x :=
    (hasDerivAt_id x).ofReal_comp
  have hd := (((hi.const_mul (-Complex.I)).cexp).mul
    (((hi.pow 2).mul hq).sub
      (((hi.const_mul Complex.I).const_add 1).const_mul 2))).add_const 2
  convert hd using 1
  · dsimp
    field_simp
    ring_nf
    simp [Complex.I_sq]

/-- A bounded entrance at zero selects the explicit critical solution uniquely. -/
theorem criticalMode_unique_of_bounded_entrance
    {q : ℝ → ℂ}
    (hq : ∀ x : ℝ, 0 < x → HasDerivAt q
      ((Complex.I - 2 / (x : ℂ)) * q x + 2 / (x : ℂ)) x)
    (hb : Filter.IsBoundedUnder (· ≤ ·)
      (nhdsWithin 0 (Set.Ioi 0)) (fun x : ℝ => ‖q x‖))
    {x : ℝ} (hx : 0 < x) : q x = criticalMode x := by
  let F : ℝ → ℂ := fun t => Complex.exp (-Complex.I * t) *
    ((t : ℂ) ^ 2 * q t - 2 * (1 + Complex.I * t)) + 2
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F 0 t :=
    fun t ht => critical_integratingFactor_deriv ht (hq t ht)
  have hc : ∀ t ∈ Set.Ioi (0 : ℝ), F t = F x := fun t ht =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy => (hF y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hF y hy).deriv) ht hx
  have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
  have ht2 : Filter.Tendsto (fun t : ℝ => (t : ℂ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using ht.pow 2
  have htq := ht2.zero_mul_isBoundedUnder_le hb
  have he := (Filter.Tendsto.const_mul (-Complex.I) ht).cexp
  have hp := he.mul (htq.sub
    ((Filter.Tendsto.const_add 1 (Filter.Tendsto.const_mul Complex.I ht)).const_mul 2))
  have hl : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [F] using hp.add_const 2
  have hfzero : F x = 0 := tendsto_const_nhds_iff.mp <|
    hl.congr' (Filter.eventually_of_mem self_mem_nhdsWithin hc)
  have hz : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have heprod : Complex.exp (Complex.I * x) * Complex.exp (-Complex.I * x) = 1 := by
    rw [← Complex.exp_add]
    simp
  dsimp [F] at hfzero
  have hh := congrArg (fun z : ℂ => Complex.exp (Complex.I * x) * z) hfzero
  rw [mul_add, ← mul_assoc, heprod, one_mul, mul_zero] at hh
  dsimp [criticalMode]
  apply (eq_div_iff (pow_ne_zero 2 hz)).mpr
  linear_combination hh

/-- The independent ODE route gives the same exact raw critical correlation. -/
theorem neg_re_of_critical_ode
    {q : ℝ → ℂ}
    (hq : ∀ x : ℝ, 0 < x → HasDerivAt q
      ((Complex.I - 2 / (x : ℂ)) * q x + 2 / (x : ℂ)) x)
    (hb : Filter.IsBoundedUnder (· ≤ ·)
      (nhdsWithin 0 (Set.Ioi 0)) (fun x : ℝ => ‖q x‖))
    {x : ℝ} (hx : 0 < x) :
    -(q x).re = 2 * (Real.cos x - 1) / x ^ 2 := by
  rw [criticalMode_unique_of_bounded_entrance hq hb hx, neg_re_criticalMode]

end SineBetaBKT
