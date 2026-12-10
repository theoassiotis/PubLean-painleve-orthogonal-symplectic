import JointMoments.MomentConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The weak-convergence and uniform-integrability step in Proposition 2.10.
The measures may vary with the index. Uniform integrability is expressed by
the actual tails of the moment observable, without a higher-moment premise. -/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace JointMoments
noncomputable section

private def continuousCap (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    (R : ℝ) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min (f x) R, hf.min continuous_const⟩ R (fun x y => by
      change dist (min (f x) R) (min (f y) R) ≤ R
      rw [Real.dist_eq, abs_le]
      have hx : 0 ≤ min (f x) R := le_min (hf₀ x) hR
      have hy : 0 ≤ min (f y) R := le_min (hf₀ y) hR
      constructor <;> linarith only [hx, hy, min_le_right (f x) R, min_le_right (f y) R])

/-- Truncation transfers a uniform first-moment bound to a weak limit. -/
private theorem integrable_nonneg_at_weak_limit {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    {K : ℝ} (hweak : Tendsto μ atTop (𝓝 ν))
    (hi : ∀ n, Integrable f (μ n : Measure ℝ))
    (hb : ∀ n, (∫ x, f x ∂(μ n : Measure ℝ)) ≤ K) :
    Integrable f (ν : Measure ℝ) ∧ (∫ x, f x ∂(ν : Measure ℝ)) ≤ K := by
  let cap := fun n : ℕ => continuousCap f hf hf₀ n (Nat.cast_nonneg n)
  have hK : 0 ≤ K := (integral_nonneg hf₀).trans (hb 0)
  have hcap (n : ℕ) : (∫ x, cap n x ∂(ν : Measure ℝ)) ≤ K := by
    apply le_of_tendsto (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak (cap n))
    exact Eventually.of_forall fun j => (integral_mono ((cap n).integrable (μ j).toMeasure)
      (hi j) (fun x => min_le_left (f x) (n : ℝ))).trans (hb j)
  let g := fun n x => ENNReal.ofReal (cap n x)
  have hmono : Monotone g := by
    intro n m hnm x
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hnm))
  have heq (x : ℝ) : ⨆ n, g n x = ENNReal.ofReal (f x) := by
    apply le_antisymm
    · exact iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · obtain ⟨n, hn⟩ := exists_nat_ge (f x)
      have he : g n x = ENNReal.ofReal (f x) := by
        change ENNReal.ofReal (min (f x) (n : ℝ)) = _
        rw [min_eq_left hn]
      rw [← he]
      exact le_iSup (fun n => g n x) n
  have hlin : (∫⁻ x, ENNReal.ofReal (f x) ∂(ν : Measure ℝ)) ≤ ENNReal.ofReal K := by
    have hg (n : ℕ) : Measurable (g n) := (cap n).continuous.measurable.ennreal_ofReal
    simp_rw [← heq]
    rw [lintegral_iSup hg hmono]
    apply iSup_le
    intro n
    change (∫⁻ x, ENNReal.ofReal (cap n x) ∂(ν : Measure ℝ)) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal ((cap n).integrable ν.toMeasure)
      (Eventually.of_forall fun x => le_min (hf₀ x) (Nat.cast_nonneg n))]
    exact ENNReal.ofReal_le_ofReal (hcap n)
  have hiν : Integrable f (ν : Measure ℝ) :=
    (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable
      (Eventually.of_forall hf₀)).mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlin)
  refine ⟨hiν, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hiν (Eventually.of_forall hf₀)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff hK).mp hlin

private theorem integral_cap_error_le_tail (μ : ProbabilityMeasure ℝ)
    (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    (hi : Integrable f μ.toMeasure) (R : ℝ) (hR : 0 ≤ R) :
    (∫ x, f x - min (f x) R ∂μ.toMeasure) ≤
      ∫ x in {x : ℝ | R < f x}, f x ∂μ.toMeasure := by
  let cap := continuousCap f hf hf₀ R hR
  have hset : MeasurableSet {x : ℝ | R < f x} := (isOpen_lt continuous_const hf).measurableSet
  rw [← integral_indicator hset]
  apply integral_mono (hi.sub (cap.integrable μ.toMeasure)) (hi.indicator hset)
  intro x
  change f x - min (f x) R ≤ {x : ℝ | R < f x}.indicator f x
  by_cases hx : f x ≤ R
  · rw [min_eq_left hx, sub_self,
      Set.indicator_of_notMem (s := {x : ℝ | R < f x}) (a := x) (not_lt.mpr hx)]
  · rw [Set.indicator_of_mem (s := {x : ℝ | R < f x}) (a := x) (lt_of_not_ge hx)]
    exact sub_le_self _ (le_min (hf₀ x) hR)

/-- Weak convergence and uniformly vanishing moment tails imply convergence
of the corresponding integrals, even though the probability measures vary. -/
theorem tendsto_integral_of_weak_uniform_tails {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} (f : ℝ → ℝ) (hf : Continuous f) (hf₀ : ∀ x, 0 ≤ f x)
    (hweak : Tendsto μ atTop (𝓝 ν))
    (hi : ∀ n, Integrable f (μ n : Measure ℝ))
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (∫ x in {x : ℝ | R < f x}, f x ∂(μ n : Measure ℝ)) ≤ ε) :
    Integrable f (ν : Measure ℝ) ∧
      Tendsto (fun n => ∫ x, f x ∂(μ n : Measure ℝ)) atTop
        (𝓝 (∫ x, f x ∂(ν : Measure ℝ))) := by
  have herror (ε : ℝ) (R : ℝ) (hR : 0 < R)
      (hTail : ∀ n : ℕ, (∫ x in {x : ℝ | R < f x}, f x ∂(μ n : Measure ℝ)) ≤ ε) :
      Integrable (fun x => f x - min (f x) R) ν.toMeasure ∧
        (∫ x, f x - min (f x) R ∂ν.toMeasure) ≤ ε := by
    apply integrable_nonneg_at_weak_limit (fun x => f x - min (f x) R)
      (hf.sub (hf.min continuous_const)) (fun x => sub_nonneg.mpr (min_le_left _ _)) hweak
    · intro n
      exact (hi n).sub ((continuousCap f hf hf₀ R hR.le).integrable (μ n).toMeasure)
    · intro n
      exact (integral_cap_error_le_tail (μ n) f hf hf₀ (hi n) R hR.le).trans (hTail n)
  obtain ⟨R₀, hR₀, hTail₀⟩ := hUI 1 zero_lt_one
  have hIerror := (herror 1 R₀ hR₀ hTail₀).1
  have hiν : Integrable f ν.toMeasure := by
    have h := hIerror.add ((continuousCap f hf hf₀ R₀ hR₀.le).integrable ν.toMeasure)
    convert h using 1
    funext x
    change f x = (f x - min (f x) R₀) + min (f x) R₀
    ring
  refine ⟨hiν, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨R, hR, hTail⟩ := hUI (ε / 3) (by positivity)
  let cap := continuousCap f hf hf₀ R hR.le
  have hnear (μ' : ProbabilityMeasure ℝ) (hi' : Integrable f μ'.toMeasure)
      (herror' : (∫ x, f x - min (f x) R ∂μ'.toMeasure) ≤ ε / 3) :
      dist (∫ x, f x ∂μ'.toMeasure) (∫ x, cap x ∂μ'.toMeasure) ≤ ε / 3 := by
    have hc : (∫ x, cap x ∂μ'.toMeasure) ≤ ∫ x, f x ∂μ'.toMeasure :=
      integral_mono (cap.integrable μ'.toMeasure) hi' (fun x => min_le_left _ _)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc), ← integral_sub hi' (cap.integrable μ'.toMeasure)]
    exact herror'
  have hnearμ (n : ℕ) :
      dist (∫ x, f x ∂(μ n).toMeasure) (∫ x, cap x ∂(μ n).toMeasure) ≤ ε / 3 :=
    hnear (μ n) (hi n) ((integral_cap_error_le_tail (μ n) f hf hf₀ (hi n) R hR.le).trans (hTail n))
  have hnearν := hnear ν hiν (herror (ε / 3) R hR hTail).2
  filter_upwards [Metric.tendsto_nhds.mp
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak cap) (ε / 3) (by positivity)] with n hn
  have htri := dist_triangle4 (∫ x, f x ∂(μ n).toMeasure) (∫ x, cap x ∂(μ n).toMeasure)
    (∫ x, cap x ∂ν.toMeasure) (∫ x, f x ∂ν.toMeasure)
  rw [dist_comm (∫ x, cap x ∂ν.toMeasure)] at htri
  linarith [hnearμ n]

/-- The moment form needed in Proposition 2.10. The hypothesis is actual
uniform integrability of `|x| ^ p`, not a uniform higher-moment bound. -/
theorem tendsto_integral_absRpow_of_uniform_tails {μ : ℕ → ProbabilityMeasure ℝ}
    {ν : ProbabilityMeasure ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hweak : Tendsto μ atTop (𝓝 ν))
    (hi : ∀ n, Integrable (fun x : ℝ => |x| ^ p) (μ n : Measure ℝ))
    (hUI : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (∫ x in {x : ℝ | R < |x| ^ p}, |x| ^ p ∂(μ n : Measure ℝ)) ≤ ε) :
    Integrable (fun x : ℝ => |x| ^ p) (ν : Measure ℝ) ∧
      Tendsto (fun n => ∫ x : ℝ, |x| ^ p ∂(μ n : Measure ℝ)) atTop
        (𝓝 (∫ x : ℝ, |x| ^ p ∂(ν : Measure ℝ))) :=
  tendsto_integral_of_weak_uniform_tails (fun x : ℝ => |x| ^ p)
    ((Real.continuous_rpow_const hp).comp continuous_abs)
    (fun x => Real.rpow_nonneg (abs_nonneg x) p) hweak hi hUI

end
end JointMoments
