module

public import SineBetaBKT.PhaseEntranceCanonicalBasis
public import SineBetaBKT.PhaseEntranceRealTime

/-! The receiving adapter for a two-sided complex phase. It builds the
canonical future basis, proves its independence from the starting phase,
and transports the source left sums to the actual real Itô equation. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.PhaseEntranceFuture
open MatrixBougerol.RelativeNullAugmentation

namespace SineBetaBKT.PhaseEntranceReceiving

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

/-- Receive a continuous phase in absolute time on a recentered future basis.
The phase law at zero is its image measure. -/
def actualPhaseEntranceOfRecenteredSource
    (a : ℝ) (W : ℝ → Ω → ℂ) (S : RecenteredFuture (P := P) (μ := μ) W (-1))
    (phase : ℝ → ℝ → Ω → ℝ)
    (hphase : ∀ x, 0 < x → ∀ u, Measurable[relativeCompletion μ (incrementPast W u)] (phase x u))
    (hc : ∀ x, 0 < x → ∀ᵐ w ∂μ, Continuous (fun u => phase x u w))
    (he : ∀ᵐ w ∂μ, Tendsto (fun u => phase 1 u w) atBot (𝓝 0))
    (hs : ∀ x, 0 < x → ∀ u, μ.map (phase x u) = μ.map (phase (x*Real.exp (a*u/2)) 0))
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (hR : ∀ x, 0 < x → ∀ T : ℝ≥0, T ≤ 1 →
      TendstoInMeasure μ
        (fun n => absoluteComplexPhaseLeftSum W (phase x) (-1) (-1+(T:ℝ)) (mesh n)) atTop
        (absolutePhaseResidual a x (phase x) (-1) (-1+(T:ℝ)))) :
    ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a (fun x => μ.map (phase x 0)) := by
  let F := S.basis
  have hphaseM (x : ℝ) (hx : 0 < x) (u : ℝ) : Measurable (phase x u) :=
    (hphase x hx u).mono (relativeCompletion_le μ _) le_rfl
  have hA (x : ℝ) (hx : 0 < x) : StronglyAdapted F.filtration (sourceWindow phase x) := by
    intro t
    apply Measurable.stronglyMeasurable
    change Measurable[F.filtration t] (phase x ((t:ℝ)-1))
    rw [S.filtration_eq, show (-1:ℝ)+(t:ℝ) = (t:ℝ)-1 by ring]
    exact hphase x hx _
  exact actualPhaseEntranceOfComplexLeftSums (hB := hB) (hC := hC) F a phase hphaseM hc he hs hA
    (fun x hx => S.initial_independent _ (hphase x hx (-1)))
    (recentered W (-1)) S.coords mesh hmesh
    (fun x hx T hT => (tendstoInMeasure_absolute_iff mesh a x W phase T).mp (hR x hx T hT))

/-- Receive a continuous phase given in absolute time. The law of the two
Brownian paths is identified with the same supported law used for every
coupling. The only phase-law equality required here is one-time scaling. -/
def actualPhaseEntranceOfRealTimeLeftSums
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    (a : ℝ) (W : ℝ → Ω → ℂ) (phase : ℝ → ℝ → Ω → ℝ)
    (hW : ∀ u, Measurable (W u))
    (hWc : ∀ᵐ w ∂μ, Continuous (fun u => W u w))
    (hLaw : HasStandardComplexIncrementLaw (μ := μ) W)
    (hind : ∀ u v, u ≤ v → Indep
      (MeasurableSpace.comap (fun w => W v w-W u w) (borel ℂ)) (incrementPast W u) μ)
    (hphase : ∀ x, 0 < x → ∀ u, Measurable[relativeCompletion μ (incrementPast W u)] (phase x u))
    (hc : ∀ x, 0 < x → ∀ᵐ w ∂μ, Continuous (fun u => phase x u w))
    (he : ∀ᵐ w ∂μ, Tendsto (fun u => phase 1 u w) atBot (𝓝 0))
    (hs : ∀ x, 0 < x → ∀ u, μ.map (phase x u) = μ.map (phase (x*Real.exp (a*u/2)) 0))
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (hR : ∀ x, 0 < x → ∀ T : ℝ≥0, T ≤ 1 →
      TendstoInMeasure μ
        (fun n => absoluteComplexPhaseLeftSum W (phase x) (-1) (-1+(T:ℝ)) (mesh n)) atTop
        (absolutePhaseResidual a x (phase x) (-1) (-1+(T:ℝ)))) :
    ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a (fun x => μ.map (phase x 0)) := by
  have hpair := recentered_brownian_pair W (hasIndepIncrements_of_indep_incrementPast W hind) hLaw
  let S := canonicalRecenteredFuture (hB := hB) (hC := hC) hBC W hW hWc hpair (-1)
  exact actualPhaseEntranceOfRecenteredSource (hB := hB) (hC := hC) a W S phase
    hphase hc he hs mesh hmesh hR

end SineBetaBKT.PhaseEntranceReceiving
