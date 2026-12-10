module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! Integer Laplace transforms determine weak convergence on the nonnegative half-line. -/

open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Topology Polynomial

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The continuous mapping theorem only requires continuity almost everywhere for the
limiting law. The proof uses the open-set form of Portmanteau. -/
theorem tendsto_probabilityMeasure_map_of_ae_continuousAt
    {α β ι : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] [HasOuterApproxClosed α]
    [MeasurableSpace β] [TopologicalSpace β] [OpensMeasurableSpace β]
    {l : Filter ι} [l.IsCountablyGenerated]
    {μs : ι → ProbabilityMeasure α} {μ : ProbabilityMeasure α}
    {f : α → β} (hf : Measurable f)
    (hc : ∀ᵐ x ∂(μ : Measure α), ContinuousAt f x)
    (hμ : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i => (μs i).map f) l (𝓝 (μ.map f)) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  have heq : (μ : Measure α) (interior (f ⁻¹' G)) = (μ : Measure α) (f ⁻¹' G) := by
    apply measure_congr
    filter_upwards [hc] with x hx
    exact propext ⟨fun h => interior_subset h, fun h =>
      mem_interior_iff_mem_nhds.mpr (hx.preimage_mem_nhds (hG.mem_nhds h))⟩
  rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hG.measurableSet, ← heq]
  refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_interior).trans ?_
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [] with i
  rw [ProbabilityMeasure.map_apply' _ hf.aemeasurable hG.measurableSet]
  exact measure_mono interior_subset

private theorem compact_integrable (ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (f : C((Set.Icc (0 : ℝ) 1), ℝ)) : Integrable f (ν : Measure (Set.Icc (0 : ℝ) 1)) :=
  (BoundedContinuousFunction.mkOfCompact f).integrable _

private theorem compact_integral_sub_bound (ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1))
    (f g : C((Set.Icc (0 : ℝ) 1), ℝ)) :
    |(∫ u : (Set.Icc (0 : ℝ) 1), f u ∂(ν : Measure (Set.Icc (0 : ℝ) 1))) - ∫ u : (Set.Icc (0 : ℝ) 1), g u ∂(ν : Measure (Set.Icc (0 : ℝ) 1))| ≤
      ‖f - g‖ := by
  rw [← integral_sub (compact_integrable ν f) (compact_integrable ν g), ← Real.norm_eq_abs]
  exact (BoundedContinuousFunction.mkOfCompact (f - g)).norm_integral_le_norm _

/-- Convergence of all integer moments on `[0,1]` implies weak convergence. -/
theorem tendsto_probabilityMeasure_Icc_of_moments {ι : Type*} {l : Filter ι}
    {νs : ι → ProbabilityMeasure (Set.Icc (0 : ℝ) 1)}
    {ν : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)}
    (hmom : ∀ k : ℕ, Tendsto (fun i => ∫ u : (Set.Icc (0 : ℝ) 1), (u : ℝ) ^ k ∂(νs i : Measure _)) l
      (𝓝 (∫ u : (Set.Icc (0 : ℝ) 1), (u : ℝ) ^ k ∂(ν : Measure _)))) :
    Tendsto νs l (𝓝 ν) := by
  have hpoly (p : ℝ[X]) :
      Tendsto (fun i => ∫ u : (Set.Icc (0 : ℝ) 1), p.eval (u : ℝ) ∂(νs i : Measure _)) l
        (𝓝 (∫ u : (Set.Icc (0 : ℝ) 1), p.eval (u : ℝ) ∂(ν : Measure _))) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.eval_add]
      have hadd (ρ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1)) :
          (∫ u : Set.Icc (0 : ℝ) 1, p.eval (u : ℝ) + q.eval (u : ℝ) ∂(ρ : Measure _)) =
            (∫ u : Set.Icc (0 : ℝ) 1, p.eval (u : ℝ) ∂(ρ : Measure _)) +
              ∫ u : Set.Icc (0 : ℝ) 1, q.eval (u : ℝ) ∂(ρ : Measure _) :=
        integral_add (compact_integrable ρ (p.toContinuousMapOn _))
          (compact_integrable ρ (q.toContinuousMapOn _))
      simpa only [hadd] using hp.add hq
    | monomial k a =>
      simp only [Polynomial.eval_monomial]
      simp_rw [integral_const_mul]
      exact (hmom k).const_mul a
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f.toContinuousMap
    (ε / 3) (by positivity)
  have hev := (Metric.tendsto_nhds.mp (hpoly p)) (ε / 3) (by positivity)
  filter_upwards [hev] with i hi
  rw [Real.dist_eq] at hi ⊢
  have hb₁ := compact_integral_sub_bound (νs i) (p.toContinuousMapOn _) f.toContinuousMap
  have hb₂ := compact_integral_sub_bound ν (p.toContinuousMapOn _) f.toContinuousMap
  have ht := abs_sub_le (∫ u : (Set.Icc (0 : ℝ) 1), f u ∂(νs i : Measure _))
    (∫ u : (Set.Icc (0 : ℝ) 1), p.eval (u : ℝ) ∂(νs i : Measure _)) (∫ u : (Set.Icc (0 : ℝ) 1), f u ∂(ν : Measure _))
  have ht' := abs_sub_le (∫ u : (Set.Icc (0 : ℝ) 1), p.eval (u : ℝ) ∂(νs i : Measure _))
    (∫ u : (Set.Icc (0 : ℝ) 1), p.eval (u : ℝ) ∂(ν : Measure _)) (∫ u : (Set.Icc (0 : ℝ) 1), f u ∂(ν : Measure _))
  change |(∫ u : (Set.Icc (0 : ℝ) 1), p.eval (u : ℝ) ∂(νs i : Measure _)) - ∫ u : (Set.Icc (0 : ℝ) 1), f u ∂(νs i : Measure _)| ≤ _ at hb₁
  change |(∫ u : (Set.Icc (0 : ℝ) 1), p.eval (u : ℝ) ∂(ν : Measure _)) - ∫ u : (Set.Icc (0 : ℝ) 1), f u ∂(ν : Measure _)| ≤ _ at hb₂
  rw [abs_sub_comm] at hb₁
  linarith

/-- The compactification used for the nonnegative half-line. The maximum makes this
a continuous function on all of `ℝ`. -/
def laplaceCompactify (y : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨Real.exp (-max 0 y), (Real.exp_pos _).le,
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _))⟩

theorem continuous_laplaceCompactify : Continuous laplaceCompactify := by
  apply Continuous.subtype_mk
  exact Real.continuous_exp.comp ((continuous_const.max continuous_id).neg)

private theorem compactify_pow {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    (laplaceCompactify y : ℝ) ^ k = Real.exp (-(k : ℝ) * y) := by
  change Real.exp (-max 0 y) ^ k = _
  rw [max_eq_right hy, ← Real.exp_nat_mul]
  congr 1
  ring

/-- Convergence of Laplace transforms at nonnegative integer times implies weak
convergence of probability laws supported on the nonnegative half-line. -/
theorem tendsto_probabilityMeasure_of_laplace_nat {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, ∀ᵐ y ∂(μs i : Measure ℝ), 0 ≤ y)
    (hμ : ∀ᵐ y ∂(μ : Measure ℝ), 0 ≤ y)
    (hlap : ∀ k : ℕ, Tendsto (fun i => ∫ y, Real.exp (-(k : ℝ) * y)
      ∂(μs i : Measure ℝ)) l (𝓝 (∫ y, Real.exp (-(k : ℝ) * y) ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) := by
  let νs (i : ι) := (μs i).map laplaceCompactify
  let ν := μ.map laplaceCompactify
  have hcompact : Tendsto νs l (𝓝 ν) := by
    apply tendsto_probabilityMeasure_Icc_of_moments
    intro k
    have hid (ρ : ProbabilityMeasure ℝ) (hρ : ∀ᵐ y ∂(ρ : Measure ℝ), 0 ≤ y) :
        (∫ u : Set.Icc (0 : ℝ) 1, (u : ℝ) ^ k ∂(ρ.map laplaceCompactify : Measure _)) =
          ∫ y, Real.exp (-(k : ℝ) * y) ∂(ρ : Measure ℝ) := by
      rw [ProbabilityMeasure.toMeasure_map,
        integral_map continuous_laplaceCompactify.measurable.aemeasurable (by fun_prop)]
      apply integral_congr_ae
      filter_upwards [hρ] with y hy
      exact compactify_pow hy k
    simpa only [νs, ν, hid μ hμ, hid _ (hμs _)] using hlap k
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun u => -Real.log (u : ℝ)
  have hg : Measurable g := Real.measurable_log.comp measurable_subtype_coe |>.neg
  have hc : ∀ᵐ u ∂(ν : Measure _), ContinuousAt g u := by
    have hpos : ∀ᵐ u : Set.Icc (0 : ℝ) 1 ∂(ν : Measure _), 0 < (u : ℝ) := by
      rw [show (ν : Measure _) = (μ : Measure ℝ).map laplaceCompactify from rfl]
      apply (ae_map_iff continuous_laplaceCompactify.measurable.aemeasurable
        (by measurability)).mpr
      exact ae_of_all _ fun y => Real.exp_pos _
    filter_upwards [hpos] with u hu
    exact ((Real.continuousAt_log hu.ne').comp continuous_subtype_val.continuousAt).neg
  have hback := tendsto_probabilityMeasure_map_of_ae_continuousAt hg hc hcompact
  have hidentity (ρ : ProbabilityMeasure ℝ) (hρ : ∀ᵐ y ∂(ρ : Measure ℝ), 0 ≤ y) :
      (ρ.map laplaceCompactify).map g = ρ := by
    apply Subtype.ext
    change ((ρ : Measure ℝ).map laplaceCompactify).map g = (ρ : Measure ℝ)
    rw [Measure.map_map hg continuous_laplaceCompactify.measurable]
    calc
      (ρ : Measure ℝ).map (g ∘ laplaceCompactify) = (ρ : Measure ℝ).map id := by
        apply Measure.map_congr
        filter_upwards [hρ] with y hy
        simp [g, laplaceCompactify, max_eq_right hy]
      _ = _ := Measure.map_id
  simpa only [νs, ν, hidentity μ hμ, hidentity _ (hμs _)] using hback

/-- The Laplace continuity theorem for random variables on varying probability spaces,
in the bounded-continuous-test form of weak convergence. Only integer times are needed. -/
theorem tendsto_integral_boundedContinuousFunction_of_laplace_nat
    {ι : Type*} {Ωs : ι → Type*} {Ω : Type*}
    [∀ i, MeasurableSpace (Ωs i)] [MeasurableSpace Ω]
    {μs : (i : ι) → Measure (Ωs i)} {μ : Measure Ω}
    [∀ i, IsProbabilityMeasure (μs i)] [IsProbabilityMeasure μ]
    {Xs : (i : ι) → Ωs i → ℝ} {X : Ω → ℝ}
    {l : Filter ι} [l.IsCountablyGenerated]
    (hXs : ∀ i, AEMeasurable (Xs i) (μs i)) (hX : AEMeasurable X μ)
    (hXs₀ : ∀ i, ∀ᵐ ω ∂(μs i), 0 ≤ Xs i ω)
    (hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hlap : ∀ k : ℕ, Tendsto (fun i => ∫ ω, Real.exp (-(k : ℝ) * Xs i ω) ∂(μs i)) l
      (𝓝 (∫ ω, Real.exp (-(k : ℝ) * X ω) ∂μ)))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun i => ∫ ω, f (Xs i ω) ∂(μs i)) l (𝓝 (∫ ω, f (X ω) ∂μ)) := by
  let laws (i : ι) : ProbabilityMeasure ℝ := (μs i).toProbabilityMeasure.map (Xs i)
  let law : ProbabilityMeasure ℝ := μ.toProbabilityMeasure.map X
  have hnonneg : ∀ i, ∀ᵐ y ∂(laws i : Measure ℝ), 0 ≤ y := by
    intro i
    exact (ae_map_iff (hXs i) measurableSet_Ici).mpr (hXs₀ i)
  have hnonneg' : ∀ᵐ y ∂(law : Measure ℝ), 0 ≤ y :=
    (ae_map_iff hX measurableSet_Ici).mpr hX₀
  have hlim : Tendsto laws l (𝓝 law) := by
    apply tendsto_probabilityMeasure_of_laplace_nat hnonneg hnonneg'
    intro k
    have hexp : Continuous (fun y : ℝ => Real.exp (-(k : ℝ) * y)) := by fun_prop
    simpa only [laws, law, ProbabilityMeasure.toMeasure_map,
      Measure.coe_toProbabilityMeasure, integral_map (hXs _) hexp.aestronglyMeasurable,
      integral_map hX hexp.aestronglyMeasurable] using hlap k
  have htest := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
  simpa only [laws, law, ProbabilityMeasure.toMeasure_map,
    Measure.coe_toProbabilityMeasure, integral_map (hXs _) f.continuous.aestronglyMeasurable,
    integral_map hX f.continuous.aestronglyMeasurable] using htest

end
end PainleveOrthogonalSymplectic
