module

public import SymplecticOrthogonal.JacobiBesselLaplaceEndpoint
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue

/-! The nonnegative-time Laplace derivatives, including the right derivatives
used in the Bessel Toda identity of Proposition 4.2. -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- Differentiate a damped integral on the closed positive half-line.
The first derivative of the integrand is dominated by the inverse-weight moment. -/
theorem hasDerivWithinAt_exp_neg_mul_weight_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p w : X → ℝ} (hp : Measurable p) (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hw : Integrable w μ) (hdw : Integrable (fun x => -p x * w x) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => ∫ x, Real.exp (-u * p x) * w x ∂μ)
      (∫ x, Real.exp (-t * p x) * (-p x * w x) ∂μ) (Ici 0) t := by
  let f (u : ℝ) (x : X) := Real.exp (-u * p x) * w x
  let f' (u : ℝ) (x : X) := Real.exp (-u * p x) * (-p x * w x)
  have hD (u : ℝ) (x : X) : HasDerivAt (fun v => f v x) (f' u x) u := by
    change HasDerivAt (fun v => Real.exp (-v * p x) * w x)
      (Real.exp (-u * p x) * (-p x * w x)) u
    convert (((hasDerivAt_id' u).neg.mul_const (p x)).exp).mul_const (w x) using 1
    simp only [Pi.neg_apply]
    ring
  have hI (u : ℝ) (hu : 0 ≤ u) : Integrable (f u) μ :=
    integrable_exp_neg_mul_weight hp hp₀ hw hu
  have hMeas (u : ℝ) : AEStronglyMeasurable (f u) μ :=
    ((hp.const_mul (-u)).exp).aestronglyMeasurable.mul hw.aestronglyMeasurable
  change HasDerivWithinAt (fun u => ∫ x, f u x ∂μ) (∫ x, f' t x ∂μ) (Ici 0) t
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine (tendsto_integral_filter_of_dominated_convergence
    (F := fun u x => slope (fun v => f v x) t u)
    (fun x => ‖-p x * w x‖) ?_ ?_ hdw.norm ?_).congr' ?_
  · exact Eventually.of_forall fun u => by
      simp only [slope_def_field, div_eq_mul_inv]
      exact ((hMeas u).sub (hMeas t)).mul aestronglyMeasurable_const
  · filter_upwards [self_mem_nhdsWithin] with u hu
    have hut : u ≠ t := by simpa using hu.2
    filter_upwards [hp₀] with x hx
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hut))]
    exact (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hD v x).hasDerivWithinAt)
      (fun v hv => norm_exp_neg_mul_weight_le hx hv) ht hu.1
  · exact ae_of_all _ fun x =>
      hasDerivWithinAt_iff_tendsto_slope.mp (hD t x).hasDerivWithinAt
  · filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [slope_def_field, integral_div, integral_sub (hI u hu.1) (hI t ht)]

private theorem iteratedDerivWithin_laplaceIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p : X → ℝ} (hp : Measurable p) (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x)
    (m : ℕ) (hM : ∀ j ≤ m, Integrable (fun x => (-p x) ^ j) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    iteratedDerivWithin m (fun u => ∫ x, Real.exp (-u * p x) ∂μ) (Ici 0) t =
      ∫ x, Real.exp (-t * p x) * (-p x) ^ m ∂μ := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
      have hEq (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :=
        ih (fun j hj => hM j (hj.trans (Nat.le_succ m))) hu
      rw [iteratedDerivWithin_succ, derivWithin_congr hEq (hEq t ht)]
      have hD := hasDerivWithinAt_exp_neg_mul_weight_integral hp hp₀
        (hM m (Nat.le_succ m)) (by simpa only [← pow_succ'] using hM (m + 1) le_rfl) ht
      simpa only [← pow_succ'] using hD.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)

private theorem integrable_bessel_firstPower_pow {a : ℝ} (ha : 0 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    (m : ℕ) (hm : (m : ℝ) < a + 1) :
    Integrable (fun ω => (-besselPowerSum 1 ω) ^ m) ν.toMeasure := by
  let n : Fin 0 → ℕ := fun _ => 0
  have hw : ((m + insertionWeight n : ℕ) : ℝ) < a + 1 := by
    simpa [insertionWeight, n] using hm
  have h := (tendsto_powerSumLaplaceIntegrand_zero ha (b := 0) (by norm_num) hν n m hw).2.1
  have hI : Integrable (fun ω => besselPowerSum 1 ω ^ m) ν.toMeasure := by
    simpa only [powerSumLaplaceIntegrand, neg_zero, zero_mul, Real.exp_zero, one_mul,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fin.val_zero, zero_add] using h
  refine (hI.const_mul ((-1 : ℝ) ^ m)).congr (ae_of_all _ fun ω => ?_)
  exact (neg_pow (besselPowerSum 1 ω) m).symm

/-- The pure Bessel Laplace derivatives use right derivatives at zero.
The strict inverse moment bound is sufficient up to the stated derivative order. -/
theorem iteratedDerivWithin_besselLaplace {a : ℝ} (ha : 0 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    (m : ℕ) (hm : (m : ℝ) < a + 1) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDerivWithin m (besselLaplace ν) (Ici 0) t =
      ∫ ω, Real.exp (-t * besselPowerSum 1 ω) * (-besselPowerSum 1 ω) ^ m ∂ν.toMeasure :=
  iteratedDerivWithin_laplaceIntegral (measurable_besselPowerSum 1)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) m
    (fun j hj => integrable_bessel_firstPower_pow ha hν j
      ((show (j : ℝ) ≤ m by exact_mod_cast hj).trans_lt hm)) ht

/-- On the same strict moment domain, the right derivatives themselves
extend continuously to zero. -/
theorem continuousWithinAt_iteratedDerivWithin_besselLaplace {a : ℝ} (ha : 0 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    (m : ℕ) (hm : (m : ℝ) < a + 1) :
    ContinuousWithinAt (iteratedDerivWithin m (besselLaplace ν) (Ici 0)) (Ici 0) 0 := by
  refine (continuousWithinAt_exp_neg_mul_weight_integral (measurable_besselPowerSum 1)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
    (integrable_bessel_firstPower_pow ha hν m hm)).congr
    (fun t ht => iteratedDerivWithin_besselLaplace ha hν m hm ht) ?_
  exact iteratedDerivWithin_besselLaplace ha hν m hm le_rfl

end SymplecticOrthogonal
