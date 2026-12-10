module

public import SineBetaBKT.CircularUnitIntensity
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.Topology.MetricSpace.PiNat



 

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction CompactlySupported NNReal ENNReal Topology

namespace SineBetaBKT

private def finiteUnitAtom : FiniteMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩

private theorem padded_ne_zero (μ : FiniteMeasure ℝ) : μ + finiteUnitAtom ≠ 0 := by
  intro h
  have h' := congrArg (fun p : FiniteMeasure ℝ => (p : Measure ℝ) Set.univ) h
  change (μ : Measure ℝ) Set.univ + (Measure.dirac (0:ℝ)) Set.univ = 0 at h'
  simp at h'

private def finiteMeasureCoordinates (μ : FiniteMeasure ℝ) : ℝ≥0 × ProbabilityMeasure ℝ :=
  ((μ + finiteUnitAtom).mass, (μ + finiteUnitAtom).normalize)

private theorem continuous_finiteMeasureCoordinates : Continuous finiteMeasureCoordinates := by
  have hadd : Continuous (fun μ : FiniteMeasure ℝ => μ+finiteUnitAtom) := continuous_id.add continuous_const
  apply Continuous.prodMk
  · exact FiniteMeasure.continuous_mass.comp hadd
  · apply continuous_iff_continuousAt.mpr
    intro μ
    exact FiniteMeasure.tendsto_normalize_of_tendsto hadd.continuousAt (padded_ne_zero μ)

private theorem integral_eq_of_finiteMeasureCoordinates (μ : FiniteMeasure ℝ) (f : ℝ →ᵇ ℝ) :
    (∫ t, f t ∂μ) =
      (finiteMeasureCoordinates μ).1 * (∫ t, f t ∂(finiteMeasureCoordinates μ).2) - f 0 := by
  let ρ := μ + finiteUnitAtom
  change _ = (ρ.mass:ℝ) * (∫ t, f t ∂ρ.normalize) - f 0
  have ha : Integrable (fun t => f t) (finiteUnitAtom : Measure ℝ) := f.integrable _
  have hm : Integrable (fun t => f t) (μ : Measure ℝ) := f.integrable _
  have h₁ : (∫ t, f t ∂ρ) = (∫ t, f t ∂μ) + f 0 := by
    rw [show (ρ : Measure ℝ) = (μ:Measure ℝ) + (finiteUnitAtom:Measure ℝ) from rfl,
      integral_add_measure hm ha]
    exact congrArg (_ + ·) (integral_dirac f 0)
  have h₂ : (∫ t, f t ∂ρ) = (ρ.mass:ℝ) * (∫ t, f t ∂ρ.normalize) := by
    have he := congrArg (fun μ : FiniteMeasure ℝ => ∫ t, f t ∂μ) ρ.self_eq_mass_smul_normalize
    have hcoe : (ρ.normalize.toFiniteMeasure : Measure ℝ) = (ρ.normalize : Measure ℝ) := rfl
    simpa only [FiniteMeasure.toMeasure_smul, hcoe, ← Measure.coe_nnreal_smul,
      integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul] using he
  linarith

private theorem exists_cutoff (n : ℕ) :
    ∃ f : ℝ →C_c ℝ, (∀ x ∈ Icc (-(n:ℝ)) n, f x = 1) ∧ (∀ x, 0 ≤ f x) := by
  obtain ⟨g,hg,_,hgc,hRange⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_Icc (a := -(n:ℝ)) (b := (n:ℝ)))
    (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
  exact ⟨⟨g,hgc⟩,hg,fun x => (hRange x).1⟩

private def exhaustionCutoff (n : ℕ) : ℝ →C_c ℝ := (exists_cutoff n).choose

private theorem exhaustionCutoff_one (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-(n:ℝ)) n) :
    exhaustionCutoff n x = 1 :=
  (exists_cutoff n).choose_spec.1 x hx

private theorem exhaustionCutoff_nonneg (n : ℕ) (x : ℝ) : 0 ≤ exhaustionCutoff n x :=
  (exists_cutoff n).choose_spec.2 x

private def cutoffCoordinates (c : Configuration) (n : ℕ) : ℝ≥0 × ProbabilityMeasure ℝ :=
  finiteMeasureCoordinates (cutoffMeasure (exhaustionCutoff n) c)

private theorem continuous_cutoffCoordinates : Continuous cutoffCoordinates :=
  continuous_pi fun n => continuous_finiteMeasureCoordinates.comp
    (continuous_cutoffMeasure _ (exhaustionCutoff_nonneg n))

/-- The configuration topology in the statement is pseudometrizable. -/
theorem configuration_pseudoMetrizableSpace : PseudoMetrizableSpace Configuration := by
  let : PseudoMetricSpace (ℝ≥0 × ProbabilityMeasure ℝ) := pseudoMetrizableSpacePseudoMetric _
  let : PseudoMetricSpace (ℕ → ℝ≥0 × ProbabilityMeasure ℝ) := PiCountable.pseudoMetricSpace
  apply Topology.IsInducing.pseudoMetrizableSpace (f := cutoffCoordinates)
  constructor
  apply le_antisymm continuous_cutoffCoordinates.le_induced
  let T := TopologicalSpace.induced cutoffCoordinates inferInstance
  change T ≤ ⨅ f : ℝ →C_c ℝ, TopologicalSpace.induced (pointSum f) inferInstance
  apply le_iInf
  intro f
  let : TopologicalSpace Configuration := T
  apply continuous_iff_le_induced.mp
  obtain ⟨B,hB⟩ := f.hasCompactSupport.bddAbove_image continuous_abs.continuousOn
  obtain ⟨n,hn⟩ := exists_nat_gt B
  have hOne : ∀ r ∈ tsupport f, exhaustionCutoff n r = 1 := by
    intro r hr
    apply exhaustionCutoff_one
    have h := (hB (mem_image_of_mem _ hr)).trans hn.le
    exact abs_le.mp h
  have hForm (c : Configuration) : pointSum f c =
      (cutoffCoordinates c n).1 * (∫ r, f r ∂(cutoffCoordinates c n).2) - f 0 := by
    rw [← integral_cutoffMeasure_eq_pointSum (exhaustionCutoff_nonneg n) c f hOne]
    exact integral_eq_of_finiteMeasureCoordinates _ f.toBoundedContinuousFunction
  have hT : Continuous cutoffCoordinates := continuous_induced_dom
  have h := (continuous_apply n).comp hT
  rw [funext hForm]
  exact ((NNReal.continuous_coe.comp h.fst).mul
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f.toBoundedContinuousFunction).comp
      h.snd)).sub continuous_const

/-- An ordinary vague limit of the specified finite circular measures is unique. -/
theorem isSineBeta_unique {β : ℝ} {P Q : Measure Configuration}
    (hP : IsSineBeta β P) (hQ : IsSineBeta β Q) : P = Q := by
  let : PseudoMetrizableSpace Configuration := configuration_pseudoMetrizableSpace
  let : IsProbabilityMeasure P := hP.1
  let : IsProbabilityMeasure Q := hQ.1
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  exact tendsto_nhds_unique (hP.2 f).2 (hQ.2 f).2

/-- Existence of the ordinary vague limit and the compact order-two
square bound suffice for the complete law statement. -/
theorem sineBetaLawStatement_of_existence_and_square_bounds
    (hExists : ∀ β : ℝ, 0 < β → ∃ P, IsSineBeta β P)
    (hSq : ∀ β : ℝ, 0 < β → HasCircularCompactPairSquareBound β) :
    sineBetaLawStatement := by
  intro β hβ
  obtain ⟨P,hP⟩ := hExists β hβ
  exact ⟨⟨P,hP,fun _ hQ => isSineBeta_unique hQ hP⟩,
    fun _ hQ => hasUnitIntensity_of_circular_squareBound hβ hQ (hSq β hβ)⟩

end SineBetaBKT
