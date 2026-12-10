module

public import SineBetaBKT.PhaseFinite
public import SineBetaBKT.PhaseItoCharacters

/-! The Fourier character equation for the actual augmented phase and the
adapter from finite-interval source laws to the terminal moment hierarchy. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.PhaseIto

open Set Filter MeasureTheory ProbabilityTheory SineBetaBKT.Fourier SineBetaPhaseFinite
open scoped NNReal ProbabilityTheory Topology BigOperators

section SourceDriver

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
variable (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
variable (hind : ∀ j s t, s ≤ t →
  Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
variable (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
  IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
variable (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
  Indep (MeasurableSpace.comap
    (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative at an interior time of the actual untilted finite phase, with
the time-dependent forcing included in the effective source parameter. -/
theorem hasDerivAt_augmented_phaseCharacter {a x : ℝ} (X : ℝ≥0 → Ω → State)
    (hXa : StronglyAdapted ℱ X) (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (heq : ∀ᵐ ω ∂P, ∀ T i, X T ω i - X 0 ω i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x 0 (X r.toNNReal ω) i) =
      ∑ j, phaseIto B hB ℱ hBa hind X hXa hXc i j T ω)
    {T : ℝ≥0} (hT : 0 < T) (hclock : ∀ᵐ ω ∂P, X T ω 1 = (T : ℝ))
    (hT1 : T ≤ 1) (n : ℤ) :
    HasDerivAt (fun t : ℝ => ∫ ω, phaseCharacter n (X t.toNNReal ω 0) ∂P)
      (∫ ω, phaseItoGenerator a (x * Real.exp (a * ((T : ℝ) - 1) / 2)) n (X T ω 0) ∂P)
      (T : ℝ) := by
  let U := fun (t : ℝ≥0) (ω : Ω) => X t ω 0
  let b := fun (t : ℝ≥0) (ω : Ω) => drift a x 0 (X t ω) 0
  let K := fun (j : Fin 2) (t : ℝ≥0) (ω : Ω) => diffusion (X t ω) 0 j
  have hUa : StronglyAdapted ℱ U := fun t => (continuous_apply 0).comp_stronglyMeasurable (hXa t)
  have hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω) :=
    hXc.mono fun _ h => (continuous_apply 0).comp h
  have hba : StronglyAdapted ℱ b := fun t =>
    (lipschitz_drift a x 0 0).continuous.comp_stronglyMeasurable (hXa t)
  have hbc : ∀ᵐ ω ∂P, Continuous (fun t => b t ω) :=
    hXc.mono fun _ h => (lipschitz_drift a x 0 0).continuous.comp h
  have hKa j : StronglyAdapted ℱ (K j) := fun t =>
    (lipschitz_diffusion 0 j).continuous.comp_stronglyMeasurable (hXa t)
  have hKc j : ∀ᵐ ω ∂P, Continuous (fun t => K j t ω) :=
    hXc.mono fun _ h => (lipschitz_diffusion 0 j).continuous.comp h
  have hbB : ∀ᵐ ω ∂P, ∀ t, ‖b t ω‖ ≤ (driftBound a x 0 : ℝ) :=
    Eventually.of_forall fun ω t => norm_drift_le a x 0 (X t ω) 0
  have hKB j : ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ ((2 : ℝ≥0) : ℝ) :=
    Eventually.of_forall fun ω t => norm_diffusion_le (X t ω) 0 j
  have hbT : ∀ᵐ ω ∂P, b T ω =
      a * (x * Real.exp (a * ((T : ℝ) - 1) / 2)) / 2 - a * Real.sin (U T ω) := by
    filter_upwards [hclock] with ω h
    have hc := clampClock_eq ⟨T.coe_nonneg, show (T : ℝ) ≤ 1 by exact_mod_cast hT1⟩
    simp only [b, U, drift, ↓reduceIte, SineBetaPhaseFinite.forcing, h, hc, zero_mul, add_zero]
    ring
  have hKT : ∀ᵐ ω ∂P, ∑ j, K j T ω * K j T ω = 2 * (1 - Real.cos (U T ω)) := by
    apply Eventually.of_forall
    intro ω
    rw [Fin.sum_univ_two]
    simpa [K, U, diffusion, pow_two] using phase_diffusion_sq (X T ω 0)
  refine hasDerivAt_phaseCharacter_expectation B hB ℱ hBa hind hcross hjoint U b
    hUa hUc hba hbc (driftBound a x 0) hbB K hKa hKc (fun _ => 2) hKB ?_ hT hbT hKT n
  exact fun S => heq.mono (fun _ h => h S 0)

end SourceDriver

/-- The source-time derivative follows from a canonical finite-window calculation
and the one-time shift law near its interior reference time. -/
theorem hasDerivAt_phaseMoments_of_source_window
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a x : ℝ} {ν : ℝ → Measure ℝ}
    {U : ℝ → Ω → ℝ} {T : ℝ} (hU : ∀ t, Measurable (U t))
    (hmap : ∀ᶠ t in 𝓝 T, P.map (U t) = ν (x * Real.exp (a * (t - T) / 2)))
    (n : ℤ)
    (hD : HasDerivAt (fun t : ℝ => ∫ ω, phaseCharacter n (U t ω) ∂P)
      (∫ ω, phaseItoGenerator a x n (U T ω) ∂P) T) :
    HasDerivAt (fun u : ℝ => phaseMoments ν (x * Real.exp (a * u / 2)) n)
      (∫ θ, phaseItoGenerator a x n θ ∂ν x) 0 := by
  have hmap0 : P.map (U T) = ν x := by simpa using hmap.self_of_nhds
  have hgen : AEStronglyMeasurable (phaseItoGenerator a x n) (P.map (U T)) := by
    have hc : Continuous (phaseItoGenerator a x n) := by
      unfold phaseItoGenerator phaseCharacter
      fun_prop
    exact hc.aestronglyMeasurable
  rw [← hmap0, integral_map (hU T).aemeasurable hgen]
  have ht : HasDerivAt (fun u : ℝ => u + T) 1 0 := (hasDerivAt_id 0).add_const T
  have h := hD.scomp_of_eq 0 ht (by simp)
  simp only [one_smul] at h
  apply h.congr_of_eventuallyEq
  have hnear : Tendsto (fun u : ℝ => u + T) (𝓝 0) (𝓝 T) := by
    simpa using ht.continuousAt.tendsto
  filter_upwards [hnear.eventually hmap] with u hu
  rw [add_sub_cancel_right] at hu
  rw [phaseMoments, ← hu,
    integral_map (hU _).aemeasurable (continuous_phaseCharacter n).aestronglyMeasurable]
  rfl

end SineBetaBKT.PhaseIto
