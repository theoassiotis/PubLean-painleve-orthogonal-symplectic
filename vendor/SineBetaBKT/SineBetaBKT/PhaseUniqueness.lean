module

public import SineBetaBKT.PhaseFinite
public import MatrixBougerol.GeneralLocalSDEUniqueness

/-! Pathwise uniqueness of the actual augmented finite-source phase equation.
The Brownian cross-driver and joint-past independence hypotheses required by
the pinned Matrix uniqueness theorem are retained explicitly. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators

namespace SineBetaPhaseFinite

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Two continuous adapted solutions of the globally clamped autonomous phase
system, with the same initial phase and the same Brownian drivers, are
indistinguishable. No moment or amplitude bounds on either solution are needed. -/
theorem augmented_phase_pathwise_unique (a x ell theta : ℝ)
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ u, IsBrownianReal (B u) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ u, StronglyAdapted ℱ (B u))
    (hind : ∀ u s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B u t ω - B u s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (X Y : ℝ≥0 → Ω → State)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t => Y t ω))
    (hX0 : X 0 =ᵐ[P] fun _ => initial theta)
    (hY0 : Y 0 =ᵐ[P] fun _ => initial theta)
    (hXeq : ∀ᵐ ω ∂P, ∀ T i, X T ω i - X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (X r.toNNReal ω) i) =
      ∑ u, phaseIto B hB ℱ hBa hind X hXa hXc i u T ω)
    (hYeq : ∀ᵐ ω ∂P, ∀ T i, Y T ω i - Y 0 ω i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (Y r.toNNReal ω) i) =
      ∑ u, phaseIto B hB ℱ hBa hind Y hYa hYc i u T ω) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  apply MatrixBougerol.GeneralLocalSDEUniqueness.globally_lipschitz_pathwise_unique
    2 2 B hB ℱ hBa hind hcross hjoint (drift a x ell) diffusion
    (driftLip a x ell) 1 (lipschitz_drift a x ell) lipschitz_diffusion
    (fun _ : Ω => initial theta) X Y hXa hYa hXc hYc
  · intro i T
    filter_upwards [hXeq, hX0] with ω he h0
    change X T ω i = initial theta i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (X r.toNNReal ω) i) +
      ∑ u, phaseIto B hB ℱ hBa hind X hXa hXc i u T ω
    have heq := he T i
    have hinit := congrFun h0 i
    linarith
  · intro i T
    filter_upwards [hYeq, hY0] with ω he h0
    change Y T ω i = initial theta i +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (Y r.toNNReal ω) i) +
      ∑ u, phaseIto B hB ℱ hBa hind Y hYa hYc i u T ω
    have heq := he T i
    have hinit := congrFun h0 i
    linarith

omit [IsProbabilityMeasure P] in
/-- Restriction of indistinguishability to the phase coordinate on the actual
source interval. The change of time is `t = u + 1`, for `-1 ≤ u ≤ 0`. -/
lemma source_interval_eq_of_indistinguishable
    (X Y : ℝ≥0 → Ω → State)
    (hXY : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    ∀ᵐ ω ∂P, ∀ u ∈ Icc (-1 : ℝ) 0,
      X (u + 1).toNNReal ω 0 = Y (u + 1).toNNReal ω 0 := by
  filter_upwards [hXY] with ω hω
  intro u _
  exact congrFun (hω (u + 1).toNNReal) 0

end SineBetaPhaseFinite
