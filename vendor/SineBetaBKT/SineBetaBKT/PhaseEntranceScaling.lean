module

public import SineBetaBKT.PhaseEntranceAdapter
public import SineBetaBKT.PhaseEntranceScaleLimit
public import SineBetaBKT.PhaseEntranceWindowLaw

/-! Derivation of the one-time scale law from the real-time phase equation
for zero-initialized approximations and their monotone entrance limit. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.PhaseEntranceFuture SineBetaBKT.CanonicalPhaseFamily
open MatrixBougerol.RelativeNullAugmentation

namespace SineBetaBKT.PhaseEntranceReceiving

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

/-- Zero-initialized finite source phases on a common two-sided basis. The
indices of `finite` are spectral parameter, starting time and current time.
One may extend the trajectories by zero before their starting times. -/
structure FiniteStartPhaseData (a : ℝ) (W : ℝ → Ω → ℂ) (mesh : ℕ → ℕ)
    (phase : ℝ → ℝ → Ω → ℝ) where
  finite : ℝ → ℝ → ℝ → Ω → ℝ
  adapted : ∀ x, 0 < x → ∀ s r, Measurable[relativeCompletion μ (incrementPast W r)] (finite x s r)
  continuous : ∀ x, 0 < x → ∀ s, ∀ᵐ w ∂μ, Continuous (fun r => finite x s r w)
  zero_start : ∀ x, 0 < x → ∀ s, finite x s s =ᵐ[μ] fun _ => 0
  ordered_starts : ∀ x, 0 < x → ∀ s s' t, s ≤ s' → s' ≤ t →
    ∀ᵐ w ∂μ, finite x s' t w ≤ finite x s t w
  entrance_limit : ∀ x, 0 < x → ∀ t, ∀ᵐ w ∂μ,
    Tendsto (fun n : ℕ => finite x (-(n:ℝ)) t w) atTop (𝓝 (phase x t w))
  left_sums : ∀ x, 0 < x → ∀ s t, s ≤ t → ∀ T : ℝ≥0, T ≤ 1 →
    TendstoInMeasure μ
      (fun n => absoluteComplexPhaseLeftSum W (finite x s) t (t+(T:ℝ)) (mesh n)) atTop
      (absolutePhaseResidual a x (finite x s) t (t+(T:ℝ)))

include hB hC in
/-- The one-time part of Qu–Valkó's scale identity follows from the ordered
finite starts. The step laws come from actual Itô uniqueness and the full
future path distribution. -/
theorem FiniteStartPhaseData.scaleLaw {a : ℝ} {W : ℝ → Ω → ℂ}
    {mesh : ℕ → ℕ} {phase : ℝ → ℝ → Ω → ℝ}
    (D : FiniteStartPhaseData (μ := μ) a W mesh phase) (hmesh : Tendsto mesh atTop atTop)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    (future : ∀ s, RecenteredFuture (P := P) (μ := μ) W s)
    (hphase : ∀ x, 0 < x → ∀ u, AEMeasurable (phase x u) μ) :
    ∀ x, 0 < x → ∀ u, μ.map (phase x u) = μ.map (phase (x*Real.exp (a*u/2)) 0) := by
  let base : ∀ z θ : ℝ, Family P hB hC hBC a z θ :=
    fun z θ => canonicalFamily P hB hC hBC a z θ
  apply scaleLaw_of_finiteStarts a D.finite phase
    (fun x hx s t => ((D.adapted x hx s t).mono (relativeCompletion_le μ _) le_rfl).aemeasurable)
    hphase D.ordered_starts D.entrance_limit
  apply finiteStart_map_eq_of_unit_transition a D.finite (unitPhaseTransition base)
  · intro x hx s
    rw [Measure.map_congr (D.zero_start x hx s), Measure.map_const, measure_univ, one_smul]
  · intro x hx s t hst
    exact map_phase_add_one_eq_unitPhaseTransition base x t W (future t) (D.finite x s)
      (D.adapted x hx s) (D.continuous x hx s) mesh hmesh (D.left_sums x hx s t hst)

/-- Receive the entrance from source Brownian and phase data, with scaling
deduced from the supplied finite-start approximation. -/
def actualPhaseEntranceOfFiniteStarts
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
    (mesh : ℕ → ℕ) (hmesh : Tendsto mesh atTop atTop)
    (hR : ∀ x, 0 < x → ∀ T : ℝ≥0, T ≤ 1 →
      TendstoInMeasure μ
        (fun n => absoluteComplexPhaseLeftSum W (phase x) (-1) (-1+(T:ℝ)) (mesh n)) atTop
        (absolutePhaseResidual a x (phase x) (-1) (-1+(T:ℝ))))
    (D : FiniteStartPhaseData (μ := μ) a W mesh phase) :
    ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a (fun x => μ.map (phase x 0)) := by
  have hpair := recentered_brownian_pair W (hasIndepIncrements_of_indep_incrementPast W hind) hLaw
  let future := canonicalRecenteredFuture (hB := hB) (hC := hC) hBC W hW hWc hpair
  have hs := D.scaleLaw (hB := hB) (hC := hC) hmesh hBC future
    (fun x hx u => ((hphase x hx u).mono (relativeCompletion_le μ _) le_rfl).aemeasurable)
  exact actualPhaseEntranceOfRecenteredSource (hB := hB) (hC := hC) a W (future (-1)) phase
    hphase hc he hs mesh hmesh hR

end SineBetaBKT.PhaseEntranceReceiving
