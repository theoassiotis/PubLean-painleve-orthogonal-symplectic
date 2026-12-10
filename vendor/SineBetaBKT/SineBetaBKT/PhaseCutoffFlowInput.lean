module

public import SineBetaBKT.PhaseSmoothCutoff
public import SineBetaBKT.PhaseSmoothCanonicalVersion
public import SineBetaBKT.PhaseTiltJetMoments

/-! The precise finite-box smooth stochastic flow input from Kunita's
Theorem 1.4.1. The receiving theorem chooses the raw adapted version and
recovers the original canonical solutions at each fixed parameter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal SineBetaBKT.CappedBrownianShift
open SineBetaBKT.PhaseSmoothCutoff SineBetaBKT.PhaseSampleJets SineBetaBKT.PhaseSmoothCanonicalVersion

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x θ : ℝ} (fam : Family P hB hC hBC a x θ)

/-- A smooth version of each clipped-tilt family through the corresponding
finite time horizon. Sample versions can be extended constantly beyond
the horizon. Each section agrees with the canonical phase at the clipped
tilt. The hypothesis does not include any variational equation or moment. -/
def HasSmoothCutoffVersions : Prop :=
  ∀ N : ℕ, ∃ β : ℝ → ℝ≥0 → ContinuousPairPath → ℝ,
    HasSmoothSampleParameters P β ∧ ∀ l : ℝ, ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ N →
      β l t w = phasePath fam (cutoffTilt (N : ℝ≥0) l) t w

/-- The fixed-tilt equality supplied by the cutoff applies on each box.
The resulting versions patch on a common full event and solve the actual
canonical equation in the raw filtration. -/
theorem exists_smoothFamily_of_cutoff_versions (h : HasSmoothCutoffVersions fam) :
    ∃ g : Family P hB hC hBC a x θ, HasSmoothSampleParameters P (phasePath g) ∧
      ∀ l, ∀ᵐ w ∂P, ∀ t, g.trajectory l t w = fam.trajectory l t w := by
  choose β hβ hEq using h
  have hmatch (N : ℕ) (l : ℝ) (hl : |l| ≤ (N : ℝ)) :
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N l t w = phasePath fam l t w := by
    have hc : cutoffTilt (N : ℝ≥0) l = l := cutoffTilt_eq _ (by
      exact hl.trans (by simp only [NNReal.coe_natCast]; linarith))
    simpa only [hc] using hEq N l
  exact ⟨smoothFamilyFinite fam β hβ hmatch, smoothFamilyFinite_hasSmoothSampleParameters fam β hβ hmatch,
    smoothFamilyFinite_trajectory_ae_eq fam β hβ hmatch⟩

end SineBetaBKT.CanonicalPhaseFamily

namespace SineBetaBKT

open CanonicalPhaseFamily SineBetaBKT.Fourier

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable (base : ∀ a x θ : ℝ, Family P hB hC hBC a x θ)

/-- Fourier decay from finite-box smooth versions and the actual restart law.
Only the fixed-tilt equality of the canonical versions is used for the
integration over initial angle. -/
theorem hasAllPowerBounds_of_canonical_cutoff_samples
    (hSmooth : ∀ a x θ : ℝ, 0 < a → 1 ≤ x → HasSmoothCutoffVersions (base a x θ))
    {a : ℝ} (ha : 0 < a) {q : ℝ → Modes} {η : ℝ → Measure ℝ}
    (hη : ∀ x, 1 ≤ x → IsProbabilityMeasure (η x))
    (hRestart : ∀ x, 1 ≤ x → ∀ n : ℤ, q x n =
      ∫ θ, (∫ ω, phaseCharacter n (canonicalTerminalPhase base a x θ 0 ω) ∂P) ∂η x) :
    HasAllPowerBounds q 0 := by
  classical
  let g (a x θ : ℝ) : Family P hB hC hBC a x θ :=
    if h : 0 < a ∧ 1 ≤ x then
      (exists_smoothFamily_of_cutoff_versions (base a x θ) (hSmooth a x θ h.1 h.2)).choose
    else base a x θ
  have hS a (ha : 0 < a) : HasSmoothCanonicalTilt g a := by
    intro x hx θ
    simp only [g, dite_eq_left (show 0 < a ∧ 1 ≤ x from ⟨ha, hx⟩)]
    exact (exists_smoothFamily_of_cutoff_versions _ (hSmooth a x θ ha hx)).choose_spec.1
  apply hasAllPowerBounds_of_canonical_flow g
    (hasFinitePhaseFlowRegularity_of_smooth_sample_parameters g a ha (hS a ha)) hη
  intro x hx n
  rw [hRestart x hx n]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  apply integral_congr_ae
  have he := (exists_smoothFamily_of_cutoff_versions _ (hSmooth a x θ ha hx)).choose_spec.2 (0 : ℝ)
  filter_upwards [he] with w hw
  simp only [canonicalTerminalPhase, terminal, g,
    dite_eq_left (show 0 < a ∧ 1 ≤ x from ⟨ha, hx⟩), hw 1]


/-- The finite-box result is sufficient for the stochastic flow input to the
exact Theorem 1.1. The reference restart law may use any given canonical
version because the reconstructed family agrees sectionwise. -/
theorem theorem11_of_canonical_cutoff_samples {ν : ℝ → ℝ → Measure ℝ}
    (hprob : ∀ a : ℝ, 0 < a → ∀ x : ℝ, 0 < x → IsProbabilityMeasure (ν a x))
    (hIto : ∀ a : ℝ, 0 < a → HasPhaseItoExpectationEquation a (ν a))
    (hseries : HasQuValkoRawSeries ν)
    (hentrance : ∀ a : ℝ, 1 < a → Tendsto (fun x => phaseMoments (ν a) x 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hSmooth : ∀ a x θ : ℝ, 0 < a → 1 ≤ x → HasSmoothCutoffVersions (base a x θ))
    {η : ℝ → ℝ → Measure ℝ} (hη : ∀ a x : ℝ, 0 < a → 1 ≤ x → IsProbabilityMeasure (η a x))
    (hRestart : ∀ a x : ℝ, 0 < a → 1 ≤ x → ∀ n : ℤ, phaseMoments (ν a) x n =
      ∫ θ, (∫ ω, phaseCharacter n (canonicalTerminalPhase base a x θ 0 ω) ∂P) ∂η a x)
    {D : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hF : HasForresterEvenScaling D) (hAN : HasAssiotisNajnudelEvenPairConvergence D)
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) : theorem11Statement := by
  exact theorem11_of_raw_phase_and_selberg_inputs hprob hIto hseries hentrance
    (fun a ha => hasAllPowerBounds_of_canonical_cutoff_samples base hSmooth ha
      (fun x hx => hη a x ha hx) (fun x hx => hRestart a x ha hx)) hF hAN hLead

end SineBetaBKT
