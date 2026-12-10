module

public import SineBetaBKT.PhaseDifferenceQuotient
public import SineBetaBKT.FlowContinuousPathLp
public import SineBetaBKT.VariationalMomentEstimate

/-! The actual canonical finite phase as an `L²` random variable with values
in the continuous paths on the paper's last unit interval. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.FlowContinuousPathLp SineBetaBKT.VariationalMomentEstimate

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x θ : ℝ} (fam : Family P hB hC hBC a x θ) (ell : ℝ)

theorem phasePath_measurable (t : ℝ≥0) : Measurable (phasePath fam ell t) :=
  (phasePath_adapted fam ell).stronglyMeasurable.measurable

/-- Measurable continuous-path version of the real phase coordinate. -/
def phaseUnitPath : ContinuousPairPath → FlowContinuousPathLp.UnitPath :=
  unitPathVersion (phasePath fam ell) (phasePath_measurable fam ell) (phasePath_continuous fam ell)

theorem phaseUnitPath_ae_eq : ∀ᵐ w ∂P, ∀ t : Icc (0 : ℝ≥0) 1, phaseUnitPath fam ell w t = phasePath fam ell t w :=
  unitPathVersion_ae_eq (phasePath fam ell) (phasePath_measurable fam ell) (phasePath_continuous fam ell)

/-- The actual bounded-coefficient phase residual supplies a square-integrable
path supremum. The bound on the undifferentiated phase may depend on x. -/
theorem phaseUnitPath_memLp : MemLp (phaseUnitPath fam ell) 2 P := by
  let ℱ := continuousPathFiltration
  let X := fam.trajectory ell
  let Z := phasePath fam ell
  let D := fun t w => drift a x ell (X t w) 0
  let K := fun j t w => diffusion (X t w) 0 j
  have hDa : StronglyAdapted ℱ D := fun t =>
    (lipschitz_drift a x ell 0).continuous.comp_stronglyMeasurable (fam.adapted ell t)
  have hDc : ∀ᵐ w ∂P, Continuous (fun t => D t w) :=
    (fam.continuous ell).mono fun _ h => (lipschitz_drift a x ell 0).continuous.comp h
  have hKa j : StronglyAdapted ℱ (K j) := fun t =>
    (lipschitz_diffusion 0 j).continuous.comp_stronglyMeasurable (fam.adapted ell t)
  have hKc j : ∀ᵐ w ∂P, Continuous (fun t => K j t w) :=
    (fam.continuous ell).mono fun _ h => (lipschitz_diffusion 0 j).continuous.comp h
  have hD T := (bounded_horizon_energy ℱ D hDa hDc (driftBound a x ell) T
    (Eventually.of_forall fun w t => drift_norm_le_bound a x ell (X t w) 0)).1
  have hK j T := (bounded_horizon_energy ℱ (K j) (hKa j) (hKc j) 2 T
    (Eventually.of_forall fun w t => diffusion_norm_le_two (X t w) 0 j)).1
  have hZ0 : MemLp (Z 0) 2 P := (fam.memLp ell 0).eval 0
  obtain ⟨S, hSm, _, hSi, _, hS⟩ := scalar_residual_maximum_L2 continuousDrivers
    (continuousDrivers_isBrownian P hB hC) ℱ continuousDrivers_stronglyAdapted
    (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    Z D (phasePath_adapted fam ell) hDa hDc K hKa hKc hD hK hZ0
    ((fam.equation ell).mono fun _ h t => h t 0) 1
  exact unitPathVersion_memLp_of_envelope Z (phasePath_measurable fam ell) (phasePath_continuous fam ell)
    ((memLp_two_iff_integrable_sq hSm.aestronglyMeasurable).mpr hSi) hS

/-- The `L²` class of the actual finite phase on the last unit interval. -/
def phasePathL2 : Lp FlowContinuousPathLp.UnitPath 2 P := (phaseUnitPath_memLp fam ell).toLp (phaseUnitPath fam ell)

end SineBetaBKT.CanonicalPhaseFamily
