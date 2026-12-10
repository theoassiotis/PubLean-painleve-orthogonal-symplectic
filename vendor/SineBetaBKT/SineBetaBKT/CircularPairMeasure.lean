module

public import SineBetaBKT.CircularConfiguration
public import SineBetaBKT.EvenCorrelationTransfer
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual finite CβE second factorial moment measure, before the bulk limit. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory Filter Set
open scoped BigOperators CompactlySupported ENNReal

/-- The finite indices for ordered distinct labels. -/
abbrev DistinctPair (N : ℕ) := {p : Fin N × Fin N // p.1 ≠ p.2}

/-- One ordered pair of labelled angles, dilated by the chosen microscopic scale. -/
def scaledPair {N : ℕ} (c : ℝ) (p : DistinctPair N) (θ : Fin N → ℝ) : ℝ × ℝ :=
  c • (θ p.val.1, θ p.val.2)

theorem continuous_scaledPair {N : ℕ} (c : ℝ) (p : DistinctPair N) :
    Continuous (scaledPair c p) := by
  unfold scaledPair
  fun_prop

/-- On injective configurations, the factorial sum counts each ordered label pair once. -/
theorem pairSum_circularConfiguration_of_injective
    {N : ℕ} {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    (f : (ℝ × ℝ) →C_c ℝ) :
    pairSum f (circularConfiguration N θ) =
      ∑ p : DistinctPair N, f (scaledPair ((N : ℝ) / (2 * Real.pi)) p θ) := by
  let g : Fin N → ℝ := fun j => (N : ℝ) * θ j / (2 * Real.pi)
  have hg : Function.Injective g := by
    cases N with
    | zero => exact Function.injective_of_subsingleton _
    | succ N =>
      intro j k h
      have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hπ : 2 * Real.pi ≠ 0 := by positivity
      exact hθ (mul_left_cancel₀ hN ((div_left_inj' hπ).1 h))
  let e : Fin N ≃ range g := Equiv.ofInjective g hg
  let E : DistinctPair N ≃ {p : range g × range g // p.1 ≠ p.2} :=
    (e.prodCongr e).subtypeEquiv (fun p => not_congr e.injective.eq_iff.symm)
  change (∑' p : {p : range g × range g // p.1 ≠ p.2}, f (p.val.1.val, p.val.2.val)) = _
  rw [← E.tsum_eq (fun p => f (p.val.1.val, p.val.2.val)), tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Prod.ext
  · change (N : ℝ) * θ p.val.1 / (2 * Real.pi) = ((N : ℝ) / (2 * Real.pi)) * θ p.val.1
    ring
  · change (N : ℝ) * θ p.val.2 / (2 * Real.pi) = ((N : ℝ) / (2 * Real.pi)) * θ p.val.2
    ring

/-- Finite labelled CβE two-point measure, with both coordinate orderings. -/
noncomputable def circularPairMeasure (N : ℕ) (β c : ℝ) : Measure (ℝ × ℝ) :=
  ∑ p : DistinctPair N, (circularAngleMeasure N β).map (scaledPair c p)

theorem isFiniteMeasure_circularPairMeasure (N : ℕ) {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    IsFiniteMeasure (circularPairMeasure N β c) := by
  let _ : IsProbabilityMeasure (circularAngleMeasure N β) := isProbabilityMeasure_circularAngleMeasure N hβ
  unfold circularPairMeasure
  infer_instance

/-- The finite correlation tests agree exactly with the factorial sum on configurations. -/
theorem integral_circularPairMeasure_unit {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (f : (ℝ × ℝ) →C_c ℝ) :
    (∫ z, f z ∂circularPairMeasure N β ((N : ℝ) / (2 * Real.pi))) =
      ∫ θ, pairSum f (circularConfiguration N θ) ∂circularAngleMeasure N β := by
  let _ : IsProbabilityMeasure (circularAngleMeasure N β) := isProbabilityMeasure_circularAngleMeasure N hβ
  let c := (N : ℝ) / (2 * Real.pi)
  have hi' (p : DistinctPair N) :
      Integrable (fun z => f z) ((circularAngleMeasure N β).map (scaledPair c p)) :=
    f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  change (∫ z, f z ∂(∑ p : DistinctPair N, (circularAngleMeasure N β).map (scaledPair c p))) = _
  rw [integral_finsetSum_measure (fun p _ => hi' p)]
  have hmap (p : DistinctPair N) :
      (∫ z, f z ∂(circularAngleMeasure N β).map (scaledPair c p)) =
        (∫ θ, f (scaledPair c p θ) ∂circularAngleMeasure N β) :=
    integral_map (continuous_scaledPair c p).measurable.aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [hmap]
  have hint (p : DistinctPair N) :
      Integrable (fun θ => f (scaledPair c p θ)) (circularAngleMeasure N β) :=
    (integrable_map_measure f.continuous.aestronglyMeasurable
      (continuous_scaledPair c p).measurable.aemeasurable).1 (hi' p)
  rw [← integral_finsetSum Finset.univ (fun p _ => hint p)]
  apply integral_congr_ae
  filter_upwards [circularAngleMeasure_ae_injective N hβ] with θ hθ
  exact (pairSum_circularConfiguration_of_injective hθ f).symm


private theorem quasiMeasurePreserving_label_pair {N : ℕ} (p : DistinctPair N) :
    QuasiMeasurePreserving (fun θ : Fin N → ℝ => (θ p.val.1, θ p.val.2)) volume pairVolume := by
  classical
  let j := p.val.1
  let k := p.val.2
  have hjk : j ≠ k := p.property
  let P : Fin N → Prop := fun i => i = j ∨ i = k
  let j' : Subtype P := ⟨j, Or.inl rfl⟩
  let k' : Subtype P := ⟨k, Or.inr rfl⟩
  let e : Fin 2 ≃ Subtype P := {
    toFun := fun i => if i = 0 then j' else k'
    invFun := fun i => if i.val = j then 0 else 1
    left_inv := by
      intro i
      fin_cases i <;> simp [j', k', hjk.symm]
    right_inv := by
      intro i
      rcases i.property with h | h
      · simp [h, j', Subtype.ext_iff]
      · simp [h, k', hjk.symm, Subtype.ext_iff]
  }
  let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => ℝ) P
  let reindex := MeasurableEquiv.piCongrLeft (fun _ : Subtype P => ℝ) e
  let toPair := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hs : MeasurePreserving split volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin N => ℝ) P
  have hr : MeasurePreserving reindex.symm volume volume :=
    MeasurePreserving.symm reindex (volume_measurePreserving_piCongrLeft (fun _ : Subtype P => ℝ) e)
  have hp : MeasurePreserving toPair volume pairVolume :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => volume)
  have hfst : QuasiMeasurePreserving
      (Prod.fst : (Subtype P → ℝ) × ({x // ¬ P x} → ℝ) → (Subtype P → ℝ)) volume volume :=
    Measure.quasiMeasurePreserving_fst
  have hq := hp.quasiMeasurePreserving.comp
    (hr.quasiMeasurePreserving.comp (hfst.comp hs.quasiMeasurePreserving))
  convert hq using 1
  funext θ
  change (θ j, θ k) = toPair (reindex.symm (split θ).1)
  rw [show toPair (reindex.symm (split θ).1) =
    ((reindex.symm (split θ).1) 0, (reindex.symm (split θ).1) 1) by rfl]
  change (θ j, θ k) = (θ (e 0).val, θ (e 1).val)
  simp [e, j', k']

/-- Each scaled labelled pair is absolutely continuous, hence so is the full
second factorial measure. -/
theorem circularPairMeasure_absolutelyContinuous (N : ℕ) (β : ℝ) {c : ℝ} (hc : c ≠ 0) :
    circularPairMeasure N β c ≪ pairVolume := by
  have h (p : DistinctPair N) :
      (circularAngleMeasure N β).map (scaledPair c p) ≪ pairVolume := by
    have hp : QuasiMeasurePreserving (scaledPair c p) volume pairVolume :=
      (Measure.quasiMeasurePreserving_smul pairVolume hc).comp (quasiMeasurePreserving_label_pair p)
    have hmap := (circularAngleMeasure_absolutelyContinuous N β).map hp.measurable
    exact hmap.trans hp.absolutelyContinuous
  intro s hs
  unfold circularPairMeasure
  rw [Measure.finsetSum_apply _ _]
  exact Finset.sum_eq_zero fun p _ => h p hs

/-- The finite real density is a Radon–Nikodym representative. At raw scale take c=N.
Pointwise source limits use the chosen continuous representatives. -/
noncomputable def circularPairDensity (N : ℕ) (β c : ℝ) (z : ℝ × ℝ) : ℝ :=
  ((circularPairMeasure N β c).rnDeriv pairVolume z).toReal

theorem measurable_circularPairDensity (N : ℕ) (β c : ℝ) :
    Measurable (circularPairDensity N β c) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- A tested identity for the real finite density at either microscopic scale. -/
theorem integral_circularPairDensity {N : ℕ} {β c : ℝ} (hβ : 0 < β) (hc : c ≠ 0)
    (f : ℝ × ℝ → ℝ) :
    (∫ z, f z ∂circularPairMeasure N β c) =
      ∫ z, f z * circularPairDensity N β c z ∂pairVolume := by
  let ν := circularPairMeasure N β c
  let _ : IsFiniteMeasure ν := isFiniteMeasure_circularPairMeasure N hβ c
  have hν : pairVolume.withDensity (ν.rnDeriv pairVolume) = ν :=
    Measure.withDensity_rnDeriv_eq _ _ (circularPairMeasure_absolutelyContinuous N β hc)
  change (∫ z, f z ∂ν) = _
  rw [← hν, integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
    (Measure.rnDeriv_lt_top _ _) f]
  simp only [circularPairDensity, smul_eq_mul, mul_comm, ν]

end SineBetaBKT
