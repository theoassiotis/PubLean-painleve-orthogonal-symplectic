module

public import Mathlib.MeasureTheory.Integral.Prod
public import LaguerreEvolution.Internal.ContinuousAdaptedDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.Tactic

/-! Integrable envelopes from genuine parameter derivatives and uniformly
bounded first absolute moments on a compact real interval. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open LaguerreGeneral.Internal
open scoped Topology NNReal ENNReal

namespace SineBetaBKT.ParameterDerivativeEnvelope

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Separate measurable sections and almost-sure continuous paths suffice for
integrability of the absolute path integral, under a uniform first moment. -/
theorem integrable_path_integral_norm (g : ℝ → Ω → ℝ)
    (hgm : ∀ t, AEMeasurable (g t) μ)
    (hgc : ∀ᵐ ω ∂μ, Continuous (fun t => g t ω))
    (hgi : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (g t) μ)
    (C : ℝ)
    (hmean : ∀ t ∈ Icc (0 : ℝ) 1, (∫ ω, ‖g t ω‖ ∂μ) ≤ C) :
    Integrable (fun ω => ∫ t in Ioc (0 : ℝ) 1, ‖g t ω‖) μ := by
  let H : ℝ≥0 → Ω → ℝ := fun t ω => g (t : ℝ) ω
  have hc : ∀ᵐ ω ∂μ, Continuous (fun t => H t ω) :=
    hgc.mono fun _ h => h.comp NNReal.continuous_coe
  have hs (n : ℕ) : AEStronglyMeasurable (predictableStepFunction H 1 n) (volume.prod μ) := by
    unfold predictableStepFunction
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _
    have hi : AEStronglyMeasurable (fun z : ℝ × Ω => H (uniformItoTime 1 n i) z.2)
        (volume.prod μ) := (hgm _).aestronglyMeasurable.comp_snd
    convert hi.indicator (measurable_fst (measurableSet_Ioc : MeasurableSet
      (Ioc (uniformItoTime 1 n i : ℝ) (uniformItoTime 1 n (i+1) : ℝ)))) using 1
    ext z
    by_cases hz : z.1 ∈ Ioc (uniformItoTime 1 n i : ℝ) (uniformItoTime 1 n (i+1) : ℝ)
    · simp [hz]
    · simp [hz]
  have hh : AEStronglyMeasurable (horizonIntegrand H 1) (volume.prod μ) :=
    aestronglyMeasurable_of_tendsto_ae atTop hs (predictableStepFunction_tendsto_ae H 1 hc)
  have htime : ∀ᵐ z ∂(volume.restrict (Ioc (0 : ℝ) 1)).prod μ, z.1 ∈ Ioc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc (0 : ℝ) 1)) (ν := μ)).ae
      (ae_restrict_mem measurableSet_Ioc)
  have hm : AEStronglyMeasurable (fun z : ℝ × Ω => g z.1 z.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) := by
    apply (hh.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr
    filter_upwards [htime] with z hz
    simp [horizonIntegrand, itoTimeWindow, hz, H, max_eq_left hz.1.le]
  have hM : Integrable (fun t => ∫ ω, ‖g t ω‖ ∂μ) (volume.restrict (Ioc (0 : ℝ) 1)) := by
    apply (integrable_const C).mono' hm.norm.integral_prod_right'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hmean t ⟨ht.1.le, ht.2⟩
  have hp : Integrable (fun z : ℝ × Ω => g z.1 z.2)
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod μ) := by
    apply (integrable_prod_iff hm).mpr
    refine ⟨?_, hM⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hgi t ⟨ht.1.le, ht.2⟩
  exact hp.integral_norm_prod_right

/-- The deterministic compact-interval derivative bound underlying the random
envelope. Derivatives are genuine `HasDerivAt` assertions. -/
lemma norm_le_base_add_integral_norm (f g : ℝ → ℝ)
    (hg : Continuous g)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f (g s) s)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f t‖ ≤ ‖f 0‖ + ∫ s in Ioc (0 : ℝ) 1, ‖g s‖ := by
  have hFTC : (∫ s in (0 : ℝ)..t, g s) = f t - f 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hd s ⟨hs.1, hs.2.trans ht.2⟩
    · exact hg.intervalIntegrable 0 t
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := g) ht.1
  have hmono := intervalIntegral.integral_mono_interval (μ := volume) (f := fun s => ‖g s‖)
    (show (0 : ℝ) ≤ 0 from le_rfl) ht.1 ht.2
    (Eventually.of_forall fun _ => norm_nonneg _) (hg.norm.intervalIntegrable 0 1)
  rw [hFTC] at hnorm
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)] at hmono
  have htriangle : ‖f t‖ ≤ ‖f 0‖ + ‖f t - f 0‖ := by
    have he : f 0 + (f t - f 0) = f t := by ring
    simpa only [he] using norm_add_le (f 0) (f t - f 0)
  linarith

/-- A single integrable envelope controls every parameter in `[0,1]`, outside
one null set. No random supremum measurability premise is needed. -/
theorem exists_integrable_envelope (f g : ℝ → Ω → ℝ)
    (hgm : ∀ t, AEMeasurable (g t) μ)
    (hgc : ∀ᵐ ω ∂μ, Continuous (fun t => g t ω))
    (hgi : ∀ t ∈ Icc (0 : ℝ) 1, Integrable (g t) μ)
    (C : ℝ)
    (hmean : ∀ t ∈ Icc (0 : ℝ) 1, (∫ ω, ‖g t ω‖ ∂μ) ≤ C)
    (hf0 : Integrable (f 0) μ)
    (hderiv : ∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s => f s ω) (g t ω) t) :
    ∃ H : Ω → ℝ, Integrable H μ ∧
      (∀ᵐ ω ∂μ, ∀ t ∈ Icc (0 : ℝ) 1, ‖f t ω‖ ≤ H ω) := by
  refine ⟨fun ω => ‖f 0 ω‖ + ∫ t in Ioc (0 : ℝ) 1, ‖g t ω‖,
    hf0.norm.add (integrable_path_integral_norm g hgm hgc hgi C hmean), ?_⟩
  filter_upwards [hgc, hderiv] with ω hc hd
  exact norm_le_base_add_integral_norm (fun t => f t ω) (fun t => g t ω) hc hd

end SineBetaBKT.ParameterDerivativeEnvelope
