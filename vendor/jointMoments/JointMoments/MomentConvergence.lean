module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The bounded truncations and uniform-integrability argument in
Proposition 2.10 of arXiv:2005.13961v2. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace JointMoments

@[expose] public noncomputable section

private theorem continuous_abs_rpow (p : ℝ) (hp : 0 ≤ p) :
    Continuous (fun x : ℝ => |x| ^ p) :=
  (Real.continuous_rpow_const hp).comp continuous_abs

private def truncatedAbsRpow (p R : ℝ) (hp : 0 ≤ p) (hR : 0 ≤ R) :
    BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (|x| ^ p) R, (continuous_abs_rpow p hp).min continuous_const⟩ R
    (fun x y => by
      change dist (min (|x| ^ p) R) (min (|y| ^ p) R) ≤ R
      rw [Real.dist_eq, abs_le]
      have hx : 0 ≤ min (|x| ^ p) R := le_min (by positivity) hR
      have hy : 0 ≤ min (|y| ^ p) R := le_min (by positivity) hR
      constructor <;> linarith only [hx, hy, min_le_right (|x| ^ p) R, min_le_right (|y| ^ p) R])

private theorem integrable_truncatedAbsRpow (μ : ProbabilityMeasure ℝ)
    {p R : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) :
    Integrable (fun x : ℝ => min (|x| ^ p) R) (μ : Measure ℝ) :=
  (truncatedAbsRpow p R hp hR).integrable μ.toMeasure

/-- The higher-moment bound survives the weak limit by truncation. -/
private theorem absRpow_integrable_and_bounded_at_weak_limit {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} {q K : ℝ} (hq : 0 ≤ q)
    (hweak : Tendsto μ atTop (𝓝 ν))
    (hi : ∀ n, Integrable (fun x : ℝ => |x| ^ q) (μ n : Measure ℝ))
    (hbound : ∀ n, (∫ x : ℝ, |x| ^ q ∂(μ n : Measure ℝ)) ≤ K) :
    Integrable (fun x : ℝ => |x| ^ q) (ν : Measure ℝ) ∧
      (∫ x : ℝ, |x| ^ q ∂(ν : Measure ℝ)) ≤ K := by
  let f := fun n : ℕ => truncatedAbsRpow q n hq (Nat.cast_nonneg n)
  have hconst : 0 ≤ K := (integral_nonneg (fun _ => by positivity)).trans (hbound 0)
  have hcap (n : ℕ) : (∫ x, f n x ∂(ν : Measure ℝ)) ≤ K := by
    refine le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak (f n)) ?_
    exact Eventually.of_forall fun j => le_trans
      (integral_mono (integrable_truncatedAbsRpow (μ j) hq (Nat.cast_nonneg n)) (hi j)
        (fun x => min_le_left (|x| ^ q) (n : ℝ))) (hbound j)
  let g := fun n x => ENNReal.ofReal (f n x)
  have hmono : Monotone g := by
    intro n m hnm x
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hnm))
  have heq (x : ℝ) : ⨆ n, g n x = ENNReal.ofReal (|x| ^ q) := by
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · obtain ⟨n, hn⟩ := exists_nat_ge (|x| ^ q)
      have he : g n x = ENNReal.ofReal (|x| ^ q) := by
        change ENNReal.ofReal (min (|x| ^ q) (n : ℝ)) = _
        rw [min_eq_left hn]
      rw [← he]
      exact le_iSup (fun n => g n x) n
  have hlin : (∫⁻ x, ENNReal.ofReal (|x| ^ q) ∂(ν : Measure ℝ)) ≤ ENNReal.ofReal K := by
    have hg (n : ℕ) : Measurable (g n) := (f n).continuous.measurable.ennreal_ofReal
    simp_rw [← heq]
    rw [lintegral_iSup hg hmono]
    refine iSup_le fun n => ?_
    change (∫⁻ x, ENNReal.ofReal (f n x) ∂(ν : Measure ℝ)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ((f n).integrable ν.toMeasure)
      (Eventually.of_forall fun x => le_min (Real.rpow_nonneg (abs_nonneg x) _) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hcap n)
  have hqint : Integrable (fun x : ℝ => |x| ^ q) (ν : Measure ℝ) := by
    exact (lintegral_ofReal_ne_top_iff_integrable (continuous_abs_rpow q hq).aestronglyMeasurable
      (Eventually.of_forall fun _ => by positivity)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)
  refine ⟨hqint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hqint (Eventually.of_forall fun _ => by positivity)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff hconst).mp hlin

private theorem absRpow_truncation_error {p q R : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hR : 0 < R) (x : ℝ) :
    |x| ^ p - min (|x| ^ p) (R ^ p) ≤ R ^ (p - q) * |x| ^ q := by
  by_cases hx : |x| ≤ R
  · rw [min_eq_left (Real.rpow_le_rpow (abs_nonneg x) hx hp), sub_self]
    positivity
  · have hx' : R < |x| := lt_of_not_ge hx
    calc
      _ ≤ |x| ^ p := sub_le_self _ (le_min (by positivity) (by positivity))
      _ = |x| ^ (p - q) * |x| ^ q := by
        rw [← Real.rpow_add (hR.trans hx'), sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hR hx'.le (sub_nonpos.mpr hpq.le)) (by positivity)

private theorem absRpow_integrable_of_higher {μ : ProbabilityMeasure ℝ} {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hi : Integrable (fun x : ℝ => |x| ^ q) (μ : Measure ℝ)) :
    Integrable (fun x : ℝ => |x| ^ p) (μ : Measure ℝ) := by
  refine ((integrable_const (1 : ℝ)).add hi).mono' (continuous_abs_rpow p hp).aestronglyMeasurable ?_
  filter_upwards with x
  have he := absRpow_truncation_error hp hpq zero_lt_one x
  simp only [Real.one_rpow] at he
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
  change |x| ^ p ≤ 1 + |x| ^ q
  linarith [min_le_right (|x| ^ p) (1 : ℝ)]

/-- A uniform bound at a higher exponent gives convergence of the lower
absolute moments under weak convergence. -/
theorem tendsto_integral_absRpow_of_higher_bound {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} {p q K : ℝ} (hp : 0 ≤ p) (hpq : p < q)
    (hweak : Tendsto μ atTop (𝓝 ν))
    (hi : ∀ n, Integrable (fun x : ℝ => |x| ^ q) (μ n : Measure ℝ))
    (hbound : ∀ n, (∫ x : ℝ, |x| ^ q ∂(μ n : Measure ℝ)) ≤ K) :
    Integrable (fun x : ℝ => |x| ^ p) (ν : Measure ℝ) ∧
      Tendsto (fun n => ∫ x : ℝ, |x| ^ p ∂(μ n : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, |x| ^ p ∂(ν : Measure ℝ))) := by
  obtain ⟨hiν, hbν⟩ := absRpow_integrable_and_bounded_at_weak_limit (hp.trans hpq.le) hweak hi hbound
  refine ⟨absRpow_integrable_of_higher hp hpq hiν, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hdecay : Tendsto (fun R : ℝ => R ^ (p - q) * K) atTop (𝓝 0) := by
    simpa only [neg_sub, zero_mul] using (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).mul_const K
  obtain ⟨R, hR, hSmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Metric.tendsto_nhds.mp hdecay (ε / 3) (by positivity))).exists
  let f := truncatedAbsRpow p (R ^ p) hp (Real.rpow_nonneg hR.le p)
  have hnear (μ' : ProbabilityMeasure ℝ) (hi' : Integrable (fun x : ℝ => |x| ^ q) (μ' : Measure ℝ))
      (hb' : (∫ x : ℝ, |x| ^ q ∂(μ' : Measure ℝ)) ≤ K) :
      dist (∫ x : ℝ, |x| ^ p ∂(μ' : Measure ℝ)) (∫ x, f x ∂(μ' : Measure ℝ)) < ε / 3 := by
    have hI := absRpow_integrable_of_higher hp hpq hi'
    have hf : Integrable f (μ' : Measure ℝ) := f.integrable μ'.toMeasure
    have hd : (∫ x, f x ∂(μ' : Measure ℝ)) ≤ ∫ x : ℝ, |x| ^ p ∂(μ' : Measure ℝ) :=
      integral_mono hf hI (fun x => min_le_left _ _)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hd), ← integral_sub hI hf]
    calc
      _ ≤ ∫ x : ℝ, R ^ (p - q) * |x| ^ q ∂(μ' : Measure ℝ) :=
        integral_mono (hI.sub hf) (hi'.const_mul _) (absRpow_truncation_error hp hpq hR)
      _ ≤ R ^ (p - q) * K := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hb' (by positivity)
      _ < ε / 3 := by
        rw [Real.dist_eq, sub_zero] at hSmall
        exact (le_abs_self _).trans_lt hSmall
  filter_upwards [Metric.tendsto_nhds.mp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak f)
    (ε / 3) (by positivity)] with n hn
  have htri := dist_triangle4 (∫ x : ℝ, |x| ^ p ∂(μ n : Measure ℝ))
    (∫ x, f x ∂(μ n : Measure ℝ)) (∫ x, f x ∂(ν : Measure ℝ)) (∫ x : ℝ, |x| ^ p ∂(ν : Measure ℝ))
  rw [dist_comm (∫ x, f x ∂(ν : Measure ℝ))] at htri
  linarith [hnear (μ n) (hi n) (hbound n), hnear ν hiν hbν]

end

end JointMoments
