module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Identify a joint law by comparing distributional and almost-sure limits. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace ExchangeableArrays

theorem map_eq_of_joint_limits {Ω Γ E : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace E] [TopologicalSpace E] [BorelSpace E] [HasOuterApproxClosed E]
    {μ : Measure Ω} {ν : Measure Γ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : ℕ → Ω → E} {g : Ω → E} {h : Γ → E}
    (hf : ∀ n, AEMeasurable (f n) μ) (hg : AEMeasurable g μ) (hh : AEMeasurable h ν)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    (hweak : ∀ test : BoundedContinuousFunction E ℝ,
      Tendsto (fun n => ∫ x, test (f n x) ∂μ) atTop (𝓝 (∫ y, test (h y) ∂ν))) :
    μ.map g = ν.map h := by
  let : IsFiniteMeasure (μ.map g) := Measure.isFiniteMeasure_map μ g
  let : IsFiniteMeasure (ν.map h) := Measure.isFiniteMeasure_map ν h
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro test
  rw [integral_map hg test.continuous.measurable.aestronglyMeasurable,
    integral_map hh test.continuous.measurable.aestronglyMeasurable]
  have hd := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => test (f n x)) (f := fun x => test (g x))
    (fun _ => ‖test‖)
    (fun n => (test.continuous.measurable.comp_aemeasurable (hf n)).aestronglyMeasurable)
    (integrable_const _)
    (fun n => ae_of_all _ (fun x => test.norm_coe_le_norm (f n x)))
    (hae.mono (fun _ hx => test.continuous.continuousAt.tendsto.comp hx))
  exact tendsto_nhds_unique hd (hweak test)

end ExchangeableArrays
