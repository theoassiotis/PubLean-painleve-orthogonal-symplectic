module

public import SineBetaBKT.FourierModes
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quantitative entrance bound (40) of arXiv:2610.13484v1. -/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace SineBetaBKT.Fourier

open Complex

private theorem le_half_sq_of_deriv_le_sqrt {h dh : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt h (dh x) x)
    (hn : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hb : ∀ x : ℝ, 0 < x → dh x ≤ Real.sqrt (2 * h x))
    (hzero : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 0)) {x : ℝ} (hx : 0 < x) :
    h x ≤ x ^ 2 / 2 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hε (ε : ℝ) (hεpos : 0 < ε) :
      Real.sqrt (h x + ε) ≤ Real.sqrt ε + Real.sqrt 2 / 2 * x := by
    let f := fun t : ℝ => Real.sqrt (h t + ε)
    have hfd (t : ℝ) (htpos : 0 < t) : HasDerivAt f
        (dh t / (2 * Real.sqrt (h t + ε))) t := by
      have hz : h t + ε ≠ 0 := (add_pos_of_nonneg_of_pos (hn t htpos) hεpos).ne'
      convert (Real.hasDerivAt_sqrt hz).comp t ((hd t htpos).add_const ε) using 1
      · rfl
      · ring
    have hbound (t : ℝ) (htpos : 0 < t) : deriv f t ≤ Real.sqrt 2 / 2 := by
      rw [(hfd t htpos).deriv]
      have hs : 0 < Real.sqrt (h t + ε) :=
        Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (hn t htpos) hεpos)
      apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (h t + ε))).2
      calc
        dh t ≤ Real.sqrt (2 * h t) := hb t htpos
        _ = Real.sqrt 2 * Real.sqrt (h t) := Real.sqrt_mul (by norm_num) _
        _ ≤ Real.sqrt 2 * Real.sqrt (h t + ε) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right hεpos.le))
            (Real.sqrt_nonneg _)
        _ = (Real.sqrt 2 / 2) * (2 * Real.sqrt (h t + ε)) := by ring
    have hc : ContinuousOn f (Ioi 0) := fun t htpos => (hfd t htpos).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ f (interior (Ioi 0)) := by
      rw [interior_Ioi]
      exact fun t htpos => (hfd t htpos).differentiableAt.differentiableWithinAt
    have hfd' (t : ℝ) (htpos : t ∈ interior (Ioi (0 : ℝ))) : deriv f t ≤ Real.sqrt 2 / 2 :=
      hbound t (interior_subset htpos)
    have hg : Tendsto (fun t => f t + (Real.sqrt 2 / 2) * (x - t))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt ε + Real.sqrt 2 / 2 * x)) := by
      have hft : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt ε)) := by
        simpa [f, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (hzero.add_const ε)
      simpa using hft.add ((tendsto_const_nhds.sub ht).const_mul (Real.sqrt 2 / 2))
    apply ge_of_tendsto hg
    filter_upwards [eventually_mem_nhdsWithin, (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds]
      with t htpos htlt
    have hh := (convex_Ioi (0 : ℝ)).image_sub_le_mul_sub_of_deriv_le hc hdiff hfd' t htpos x hx htlt.le
    dsimp only [f] at hh ⊢
    linarith
  have hl : Tendsto (fun ε => Real.sqrt (h x + ε)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (h x))) := by
    simpa only [add_zero, Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp (ht.const_add (h x))
  have hr : Tendsto (fun ε => Real.sqrt ε + Real.sqrt 2 / 2 * x) (𝓝[>] (0 : ℝ))
      (𝓝 (Real.sqrt 2 / 2 * x)) := by
    simpa only [Real.sqrt_zero, zero_add, Function.comp_def] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp ht).add tendsto_const_nhds
  have hs := le_of_tendsto_of_tendsto hl hr (eventually_mem_nhdsWithin.mono hε)
  have hs' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt (hn x hx), div_mul_eq_mul_div, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs'
  nlinarith

/-- The real deficit of the first Fourier mode. -/
noncomputable def firstDeficit (q : ℝ → Modes) (x : ℝ) : ℝ := 1 - (q x 1).re

private theorem hasDerivAt_firstDeficit {a : ℝ} (ha : 0 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 0 < x → q x 0 = 1)
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (firstDeficit q)
      ((q x 1).im + (decay a / x) * ((q x 1).re - 1) +
        ((1 - 1 / a) / x) * ((q x 2).re - 1)) x := by
  have hr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hq x hx 1))
  convert (hasDerivAt_const x (1 : ℝ)).sub hr using 1
  · rfl
  · have hlo : lower a 1 = (((1 + a) / a : ℝ) : ℂ) := by simp [lower]
    have hhi : upper a 1 = (((1 - a) / a : ℝ) : ℂ) := by simp [upper]
    change _ = 0 - (momentSlope a x (q x) 1).re
    simp only [momentSlope, Pi.add_apply, Pi.smul_apply, smul_eq_mul, B_apply,
      hlo, hhi, sub_self, hq0 x hx, one_add_one_eq_two, mul_one, ← Complex.ofReal_inv]
    simp [index, diagonal, Complex.mul_re, decay, Complex.add_re]
    field_simp [ha.ne', hx.ne']
    ring

/-- For the entrance moments of the supercritical hierarchy, (40) follows from the
unit-disk bounds and the limit of the first mode at zero. -/
theorem firstDeficit_le_half_sq {a : ℝ} (ha1 : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) (hq0 : ∀ x : ℝ, 0 < x → q x 0 = 1)
    (hqn : ∀ x : ℝ, 0 < x → ∀ n : ℤ, ‖q x n‖ ≤ 1)
    (hentry : Tendsto (fun x => q x 1) (𝓝[>] (0 : ℝ)) (𝓝 1))
    {x : ℝ} (hx : 0 < x) : firstDeficit q x ≤ x ^ 2 / 2 := by
  have ha : 0 < a := zero_lt_one.trans ha1
  have hr (t : ℝ) (ht : 0 < t) (n : ℤ) : (q t n).re ≤ 1 :=
    (Complex.re_le_norm _).trans (hqn t ht n)
  refine le_half_sq_of_deriv_le_sqrt (fun t ht => hasDerivAt_firstDeficit ha hq hq0 ht)
    (fun t ht => sub_nonneg.mpr (hr t ht 1)) (fun t ht => ?_) ?_ hx
  · have hterm₁ := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (div_nonneg (by norm_num) ha.le) ht.le : 0 ≤ decay a / t)
      (sub_nonpos.mpr (hr t ht 1))
    have hInv : 1 / a ≤ 1 := (div_le_iff₀ ha).2 (by simpa using ha1.le)
    have hterm₂ := mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.mpr hInv) ht.le) (sub_nonpos.mpr (hr t ht 2))
    have hn : ‖q t 1‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hqn t ht 1) 2
    have hs : (q t 1).im ^ 2 ≤ 2 * firstDeficit q t := by
      rw [Complex.sq_norm, Complex.normSq_apply] at hn
      dsimp [firstDeficit]
      nlinarith [sq_nonneg ((q t 1).re - 1)]
    linarith [Real.le_sqrt_of_sq_le hs]
  · have hl := Complex.continuous_re.continuousAt.tendsto.comp hentry
    change Tendsto (fun t => 1 - (q t 1).re) (𝓝[>] (0 : ℝ)) (𝓝 0)
    simpa [Function.comp_def] using hl.const_sub 1

end SineBetaBKT.Fourier
