import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Submodule
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Haar averaging and characters of continuous finite-dimensional representations

This develops the compact-group averaging input needed in the Bump–Gamburd
proof. The existing Mathlib average in `RepresentationTheory.Invariants` is
only for finite groups. Here the actual probability Haar integral is used.
-/

noncomputable section

namespace BaileyKeating

open MeasureTheory

variable (G V : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A continuous finite-dimensional complex representation, in operator norm. -/
structure CompactRepresentation where
  toRepresentation : Representation ℂ G V
  continuous : Continuous (fun g => (toRepresentation g).toContinuousLinearMap)

namespace CompactRepresentation

variable {G V}

def operator (ρ : CompactRepresentation G V) (g : G) : V →L[ℂ] V :=
  (ρ.toRepresentation g).toContinuousLinearMap

omit [IsTopologicalGroup G] in
theorem operator_integrable (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsFiniteMeasure μ] : Integrable ρ.operator μ :=
  ρ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup G] in
theorem orbit_integrable (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsFiniteMeasure μ] (v : V) : Integrable (fun g => ρ.toRepresentation g v) μ :=
  (ρ.continuous.clm_apply continuous_const).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The actual Haar average of representation operators. -/
def average (ρ : CompactRepresentation G V) (μ : Measure G) : V →L[ℂ] V :=
  ∫ g, ρ.operator g ∂μ

omit [IsTopologicalGroup G] in
theorem average_apply (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsFiniteMeasure μ] (v : V) :
    ρ.average μ v = ∫ g, ρ.toRepresentation g v ∂μ :=
  ContinuousLinearMap.integral_apply (ρ.operator_integrable μ) v

theorem average_invariant (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (v : V) :
    ρ.average μ v ∈ ρ.toRepresentation.invariants := by
  letI := FiniteDimensional.complete ℂ V
  intro h
  rw [average_apply]
  change ρ.operator h (∫ g, ρ.toRepresentation g v ∂μ) = _
  rw [← (ρ.operator h).integral_comp_comm (ρ.orbit_integrable μ v)]
  have he : (fun g => ρ.operator h (ρ.toRepresentation g v)) =
      (fun g => ρ.toRepresentation (h * g) v) := by
    funext g
    exact (congrArg (fun f : V →ₗ[ℂ] V => f v) (ρ.toRepresentation.map_mul h g)).symm
  rw [he]
  exact integral_mul_left_eq_self (μ := μ) (fun g => ρ.toRepresentation g v) h

omit [IsTopologicalGroup G] in
theorem average_fixed (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsProbabilityMeasure μ] (v : V) (hv : v ∈ ρ.toRepresentation.invariants) :
    ρ.average μ v = v := by
  letI := FiniteDimensional.complete ℂ V
  rw [average_apply]
  have he : (fun g => ρ.toRepresentation g v) = (fun _ : G => v) := funext hv
  rw [he]
  change (∫ _ : G, v ∂μ) = v
  rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Haar averaging is a projection onto the complete space of invariant vectors. -/
theorem average_isProj (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    LinearMap.IsProj ρ.toRepresentation.invariants (ρ.average μ).toLinearMap :=
  ⟨ρ.average_invariant μ, ρ.average_fixed μ⟩

theorem average_idempotent (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (v : V) :
    ρ.average μ (ρ.average μ v) = ρ.average μ v :=
  ρ.average_fixed μ _ (ρ.average_invariant μ v)

/-- The trace character of the given representation. -/
def character (ρ : CompactRepresentation G V) (g : G) : ℂ :=
  LinearMap.trace ℂ V (ρ.toRepresentation g)

def traceOperator : (V →L[ℂ] V) →L[ℂ] ℂ :=
  ((LinearMap.trace ℂ V).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem character_continuous (ρ : CompactRepresentation G V) : Continuous ρ.character :=
  (traceOperator (V := V)).continuous.comp ρ.continuous

omit [IsTopologicalGroup G] in
theorem integral_character_eq_trace_average (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsFiniteMeasure μ] :
    (∫ g, ρ.character g ∂μ) = LinearMap.trace ℂ V (ρ.average μ).toLinearMap := by
  letI := FiniteDimensional.complete ℂ V
  exact (traceOperator (V := V)).integral_comp_comm (ρ.operator_integrable μ)

/-- Compact-group character averaging counts invariant vectors. -/
theorem integral_character_eq_finrank_invariants (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    (∫ g, ρ.character g ∂μ) = (Module.finrank ℂ ρ.toRepresentation.invariants : ℂ) := by
  rw [integral_character_eq_trace_average]
  exact (ρ.average_isProj μ).trace

theorem integral_character_eq_zero_of_invariants_eq_bot
    (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (h : ρ.toRepresentation.invariants = ⊥) :
    (∫ g, ρ.character g ∂μ) = 0 := by
  rw [integral_character_eq_finrank_invariants, h]
  simp only [finrank_bot, Nat.cast_zero]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- An irreducible nontrivial representation has no invariant vectors. -/
theorem invariants_eq_bot_of_irreducible_nontrivial
    (ρ : CompactRepresentation G V)
    [IsSimpleOrder ρ.toRepresentation.invtSubmodule]
    (hn : ¬ ρ.toRepresentation.IsTrivial) : ρ.toRepresentation.invariants = ⊥ := by
  have hm : ρ.toRepresentation.invariants ∈ ρ.toRepresentation.invtSubmodule := by
    rw [Representation.mem_invtSubmodule]
    intro g
    rw [Module.End.mem_invtSubmodule]
    intro v hv
    change ρ.toRepresentation g v ∈ ρ.toRepresentation.invariants
    rw [hv g]
    exact hv
  let W : ρ.toRepresentation.invtSubmodule := ⟨ρ.toRepresentation.invariants, hm⟩
  rcases IsSimpleOrder.eq_bot_or_eq_top W with hb | ht
  · exact congrArg (fun p : ρ.toRepresentation.invtSubmodule => (p : Submodule ℂ V)) hb
  · have he : ρ.toRepresentation.invariants = ⊤ :=
      congrArg (fun p : ρ.toRepresentation.invtSubmodule => (p : Submodule ℂ V)) ht
    exfalso
    apply hn
    constructor
    intro g
    apply LinearMap.ext
    intro v
    have hv : v ∈ ρ.toRepresentation.invariants := by rw [he]; exact Submodule.mem_top
    exact hv g

/-- The vanishing character integral used for nontrivial irreducible compact representations. -/
theorem integral_irreducible_character_eq_zero
    (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [IsSimpleOrder ρ.toRepresentation.invtSubmodule]
    (hn : ¬ ρ.toRepresentation.IsTrivial) : (∫ g, ρ.character g ∂μ) = 0 :=
  ρ.integral_character_eq_zero_of_invariants_eq_bot μ
    (ρ.invariants_eq_bot_of_irreducible_nontrivial hn)

theorem integral_trivial_character (ρ : CompactRepresentation G V) (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [ρ.toRepresentation.IsTrivial] :
    (∫ g, ρ.character g ∂μ) = (Module.finrank ℂ V : ℂ) := by
  rw [integral_character_eq_finrank_invariants, Representation.invariants_eq_top]
  simp only [finrank_top]

end CompactRepresentation
end BaileyKeating
