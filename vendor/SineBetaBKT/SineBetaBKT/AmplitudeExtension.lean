module

public import SineBetaBKT.FiniteAmplitudeBounds
public import SineBetaBKT.PhysicalAmplitude
public import SineBetaBKT.TrajectoryComparison
public import SineBetaBKT.HalfPlaneVitali
import Mathlib.Tactic.Linarith

/-! Passing from the holomorphic finite amplitudes to the physical amplitude. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open Fourier FiniteEnergy MeasureTheory Filter Set
open scoped Topology

/-- The additional one-time data from the Qu–Valkó phase entrance used in Lemma 4.1. -/
def HasSineBetaPhaseEntrance (q : ℝ → ℝ → Modes) : Prop :=
  ∀ a : ℝ, 1 < a → HasPhaseMarginals (q a) ∧
    Tendsto (fun x => q a x 1) (𝓝[>] (0 : ℝ)) (𝓝 1)

private theorem finiteAmplitude_construction :
    (∀ n, AnalyticOnNhd ℂ (fun a => trajectoryAmplitude a n) continuationDomain) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ continuationDomain → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℝ in atTop, ∀ a ∈ K, ∀ n : ℕ,
        ‖trajectoryAmplitude a n - finiteCorrectedExpression a (n + 2) x‖ < ε := by
  have hψ : ContinuousOn (fun a => entranceFourierWeight a 0) continuationDomain :=
    (analyticOnNhd_entranceFourierWeight 0).continuousOn
  have hp (a : ℂ) (ha : a ∈ continuationDomain) : (continuationExponent a).re < 2 := by
    rw [re_continuationExponent]
    linarith [(inv_re_bounds ha).2]
  have h := finiteWeightedAmplitude_construction isOpen_continuationDomain
    continuousOn_continuationExponent hψ hp
    (fun _ ha => continuousOn_trajectoryAmplitudeSource ha)
    (fun _ hK hΩ => trajectoryAmplitudeSource_compact_majorant hK hΩ)
    (fun _ ha n _ hx => hasDerivAt_amplitudeModes_corrected ha n (zero_lt_one.trans_le hx))
    (fun x _ n => (differentiableOn_finiteCorrectedExpression (n + 2) x).analyticOnNhd
      isOpen_continuationDomain)
  exact ⟨fun n => (h.1 n).2, h.2⟩

noncomputable def physicalCorrectedExpression (a : ℝ) (q : ℝ → Modes) (x : ℝ) : ℂ :=
  weightedIntegratingFactor (2 / (a : ℂ)) x *
    weightedFirstCorrection (2 / (a : ℂ)) (entranceFourierWeight a 0)
      (fun t => projectModes (weightedMode a (q t))) x

theorem tendsto_finiteCorrectedExpression_physical {q : ℝ → ℝ → Modes}
    (hdata : HasSineBetaFourierData q) (hentry : HasSineBetaPhaseEntrance q)
    {a x : ℝ} (ha : 1 < a) (hx : 0 < x) :
    Tendsto (fun n : ℕ => finiteCorrectedExpression a (n + 2) x) atTop
      (𝓝 (physicalCorrectedExpression a (q a) x)) := by
  obtain ⟨hq, hq0, hqn, _⟩ := hdata a (zero_lt_one.trans ha)
  obtain ⟨hm, he⟩ := hentry a ha
  have h (k : ℕ) := (tendsto_finiteTrajectory_physical ha hq hq0 hqn hm he hx k).comp
    (tendsto_add_atTop_nat 2)
  let p := continuationExponent (a : ℂ)
  let c := Complex.I * (x : ℂ)⁻¹
  have h₁ := ((h 1).const_mul (1 + p)).const_add (entranceFourierWeight a 0)
  have h' := (h 0).add (h₁.const_mul c)
  exact h'.const_mul (weightedIntegratingFactor p x)

private theorem tendsto_amplitudes_on_real {q : ℝ → ℝ → Modes} {U : ℝ → ℂ}
    (hdata : HasSineBetaFourierData q) (hentry : HasSineBetaPhaseEntrance q)
    (hdecay : HasUniformFourierDecay q) (hU : HasFirstModeAmplitude q U)
    (htails : ∀ K : Set ℂ, IsCompact K → K ⊆ continuationDomain → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℝ in atTop, ∀ a ∈ K, ∀ n : ℕ,
        ‖trajectoryAmplitude a n - finiteCorrectedExpression a (n + 2) x‖ < ε)
    {a : ℝ} (ha : 1 < a) :
    Tendsto (fun n : ℕ => trajectoryAmplitude a n) atTop
      (𝓝 (entranceFourierWeight a 0 * U a)) := by
  have ha' : (a : ℂ) ∈ continuationDomain := by simpa [continuationDomain] using ha
  have hP : Tendsto (physicalCorrectedExpression a (q a)) atTop
      (𝓝 (entranceFourierWeight a 0 * U a)) :=
    tendsto_physical_weighted_amplitude hdata hdecay hU ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hδ : 0 < ε / 3 := by linarith
  have ht := htails {(a : ℂ)} isCompact_singleton (singleton_subset_iff.mpr ha') (ε / 3) hδ
  obtain ⟨x, hx, ht, hprox⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and
      (ht.and (Metric.tendsto_nhds.mp hP (ε / 3) hδ))).exists
  have hn := Metric.tendsto_nhds.mp
    (tendsto_finiteCorrectedExpression_physical hdata hentry ha (zero_lt_one.trans_le hx))
    (ε / 3) hδ
  filter_upwards [hn] with n hn
  have hfirst : dist (trajectoryAmplitude a n) (finiteCorrectedExpression a (n + 2) x) <
      ε / 3 := by
    rw [dist_eq_norm]
    exact ht a (mem_singleton _) n
  have htri := dist_triangle4 (trajectoryAmplitude a n)
    (finiteCorrectedExpression a (n + 2) x) (physicalCorrectedExpression a (q a) x)
    (entranceFourierWeight a 0 * U a)
  linarith

/-- Lemma 4.1. The source phase moments determine a holomorphic extension of the
weighted first amplitude, with polynomial degree five on Re a>3. -/
theorem hasHolomorphicAmplitudeExtension_of_phase
    {q : ℝ → ℝ → Modes} {U : ℝ → ℂ}
    (hdata : HasSineBetaFourierData q) (hentry : HasSineBetaPhaseEntrance q)
    (hdecay : HasUniformFourierDecay q) (hU : HasFirstModeAmplitude q U) :
    HasHolomorphicAmplitudeExtension U := by
  obtain ⟨hhol, ht⟩ := finiteAmplitude_construction
  have hbounded (K : Set ℂ) (hK : IsCompact K) (hΩ : K ⊆ continuationDomain) :
      ∃ M : ℝ, ∀ n a, a ∈ K → ‖trajectoryAmplitude a n‖ ≤ M := by
    obtain ⟨M, hM⟩ := trajectoryAmplitude_compact_bound hK hΩ
    exact ⟨M, fun n a ha => hM a ha n⟩
  obtain ⟨A, hA, hagree, hpass⟩ := halfPlane_vitali_extension hhol hbounded
    (fun _ ha => tendsto_amplitudes_on_real hdata hentry hdecay hU ht ha)
  refine ⟨A, hA.differentiableOn, hagree, 7000, 5, by norm_num, ?_⟩
  let bound := fun a : ℂ => if 3 < a.re then 7000 * (1 + ‖a‖) ^ 5
    else sSup (Set.range (fun n => ‖trajectoryAmplitude a n‖))
  have hb (n : ℕ) (a : ℂ) (ha : 1 < a.re) : ‖trajectoryAmplitude a n‖ ≤ bound a := by
    unfold bound
    split
    · exact norm_trajectoryAmplitude_le_degree_five (by assumption) n
    · apply le_csSup _ (Set.mem_range_self n)
      obtain ⟨M, hM⟩ := hbounded {a} isCompact_singleton (singleton_subset_iff.mpr ha)
      refine ⟨M, ?_⟩
      rintro _ ⟨j, rfl⟩
      exact hM j a (mem_singleton a)
  intro a ha
  simpa only [bound, ite_eq_left ha] using hpass bound hb a (by linarith)

end SineBetaBKT
