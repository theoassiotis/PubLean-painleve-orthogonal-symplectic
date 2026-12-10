module

public import SineBetaBKT.CircularMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.Order
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith


 

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory Set Filter
open scoped BigOperators Topology BoundedContinuousFunction CompactlySupported

noncomputable def injectiveAngles (N : ℕ) : Set (Fin N → ℝ) :=
  {θ | Function.Injective θ}

theorem isOpen_injectiveAngles (N : ℕ) : IsOpen (injectiveAngles N) := by
  have heq : injectiveAngles N = ⋂ j : Fin N, ⋂ k : Fin N,
      (if j = k then univ else {θ : Fin N → ℝ | θ j ≠ θ k}) := by
    ext θ
    constructor
    · intro hθ
      apply mem_iInter.mpr
      intro j
      apply mem_iInter.mpr
      intro k
      by_cases hjk : j = k
      · simp [hjk]
      · simp only [hjk, ite_false, mem_ofPred_eq]
        exact fun h => hjk (hθ h)
    · intro hθ j k he
      by_contra hjk
      have h := mem_iInter.mp (mem_iInter.mp hθ j) k
      have hne : θ j ≠ θ k := by simpa [hjk] using h
      exact hne he
  rw [heq]
  apply isOpen_iInter_of_finite
  intro j
  apply isOpen_iInter_of_finite
  intro k
  split_ifs with hjk
  · exact isOpen_univ
  · exact (isClosed_eq (continuous_apply j) (continuous_apply k)).isOpen_compl

private theorem injective_scaled_angles {N : ℕ} {θ : Fin N → ℝ}
    (hθ : Function.Injective θ) :
    Function.Injective (fun j => (N : ℝ) * θ j / (2 * Real.pi)) := by
  cases N with
  | zero => exact Function.injective_of_subsingleton _
  | succ N =>
    intro j k hjk
    apply hθ
    have hn : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    have h := (div_left_inj' hpi).mp hjk
    exact (mul_left_cancel₀ hn) h

/-- On distinct labels, the vague test sum is exactly the finite labelled sum. -/
theorem pointSum_circularConfiguration_of_injective
    {N : ℕ} {θ : Fin N → ℝ} (hθ : Function.Injective θ) (f : ℝ →C_c ℝ) :
    pointSum f (circularConfiguration N θ) =
      ∑ j : Fin N, f ((N : ℝ) * θ j / (2 * Real.pi)) := by
  let g : Fin N → ℝ := fun j => (N : ℝ) * θ j / (2 * Real.pi)
  have hg : Function.Injective g := injective_scaled_angles hθ
  let e : Fin N ≃ range g := Equiv.ofInjective g hg
  change (∑' u : range g, f (u : ℝ)) = ∑ j : Fin N, f (g j)
  rw [← e.tsum_eq (fun u : range g => f (u : ℝ))]
  simp only [e, Equiv.ofInjective_apply, tsum_fintype]

/-- The configuration map is continuous on the open set of injective labels,
for the exact initial vague topology specified in `Statements`. -/
theorem continuousOn_circularConfiguration (N : ℕ) :
    ContinuousOn (circularConfiguration N) (injectiveAngles N) := by
  rw [continuousOn_iff_continuous_domRestrict]
  change @Continuous (injectiveAngles N) Configuration _
    (⨅ f : ℝ →C_c ℝ, TopologicalSpace.induced (pointSum f) inferInstance)
    (fun θ => circularConfiguration N θ.val)
  rw [continuous_iInf_rng]
  intro f
  apply continuous_induced_rng.mpr
  have heq : (fun θ : injectiveAngles N => pointSum f (circularConfiguration N θ.val)) =
      (fun θ : injectiveAngles N => ∑ j : Fin N, f ((N : ℝ) * θ.val j / (2 * Real.pi))) := by
    ext θ
    exact pointSum_circularConfiguration_of_injective θ.property f
  change Continuous (fun θ : injectiveAngles N => pointSum f (circularConfiguration N θ.val))
  rw [heq]
  apply continuous_finsetSum
  intro j hj
  exact f.continuous.comp ((continuous_const.mul
    ((continuous_apply j).comp continuous_subtype_val)).div_const _)

/-- The finite circular map is almost-everywhere measurable under its source angle law. -/
theorem aemeasurable_circularConfiguration (N : ℕ) {β : ℝ} (hβ : 0 < β) :
    AEMeasurable (circularConfiguration N) (circularAngleMeasure N β) := by
  have h := (continuousOn_circularConfiguration N).aemeasurable (μ := circularAngleMeasure N β)
    (isOpen_injectiveAngles N).measurableSet
  have heq : (circularAngleMeasure N β).restrict (injectiveAngles N) = circularAngleMeasure N β :=
    Measure.restrict_eq_self_of_ae_mem (circularAngleMeasure_ae_injective N hβ)
  rwa [heq] at h

 
theorem integrable_boundedContinuous_circularConfiguration
    (N : ℕ) {β : ℝ} (hβ : 0 < β) (F : Configuration →ᵇ ℝ) :
    Integrable (F ∘ circularConfiguration N) (circularAngleMeasure N β) := by
  let _ : IsProbabilityMeasure (circularAngleMeasure N β) := isProbabilityMeasure_circularAngleMeasure N hβ
  have hm : AEMeasurable (F ∘ circularConfiguration N) (circularAngleMeasure N β) :=
    F.continuous.measurable.comp_aemeasurable (aemeasurable_circularConfiguration N hβ)
  apply (integrable_const ‖F‖).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall (fun θ => F.norm_coe_le_norm (circularConfiguration N θ))

end SineBetaBKT
