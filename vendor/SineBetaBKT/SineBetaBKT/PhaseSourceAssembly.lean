module

public import SineBetaBKT.PhaseLemma31
public import SineBetaBKT.PhaseEntranceScaling
public import SineBetaBKT.CircularPalmIntervalLimit
public import SineBetaBKT.CircularPalmAnchoredSquareBound
public import SineBetaBKT.CircularPairTestTransfer

/-! The Qu–Valkó receiving route can use a separate source sample space
for each coupling. Its bulk inputs are compact-test limits for the
ordinary and anchored circular ensembles. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.CircularPalm
open SineBetaBKT.PhasePalmCount SineBetaBKT.PhasePalmFourier SineBetaBKT.Fourier

namespace SineBetaBKT

universe u

variable {P : Measure ContinuousPairPath}
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

/-- A phase entrance together with the terminal-angle count representation
and the finite-to-bulk anchored point tests at this coupling. -/
structure RepresentedPhaseEntrance (a : ℝ) (ν : ℝ → Measure ℝ) where
  Sample : Type u
  [sampleMeasurable : MeasurableSpace Sample]
  law : Measure Sample
  [lawProbability : IsProbabilityMeasure law]
  entrance : ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := law) a ν
  configurations : Sample × ℝ → Configuration
  spectral_regular : ∀ x y, 0 < x → x ≤ y → ∀ᵐ w ∂law,
    ContinuousOn (fun r => entrance.phase r 0 w) (Icc x y) ∧
    StrictMonoOn (fun r => entrance.phase r 0 w) (Icc x y)
  levels : ∀ᵐ p ∂law.prod (terminalAngleMeasure a),
    (configurations p).val = {r | ∃ k : ℤ, p.2+(k:ℝ)*(2*Real.pi) = entrance.phase r 0 p.1}
  anchored_tests : HasAnchoredPointTestLimit (2*a) (law.prod (terminalAngleMeasure a)) configurations

/-- The ordinary compact pair square bound is sufficient for both the
ordinary and the anchored first-moment tests. -/
def RepresentedPhaseEntrance.ofAnchoredVagueLimit
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) {ν : ℝ → Measure ℝ}
    (E : ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a ν)
    (C : Ω × ℝ → Configuration)
    (hReg : ∀ x y, 0 < x → x ≤ y → ∀ᵐ w ∂μ,
      ContinuousOn (fun r => E.phase r 0 w) (Icc x y) ∧
      StrictMonoOn (fun r => E.phase r 0 w) (Icc x y))
    (hLevel : ∀ᵐ p ∂μ.prod (terminalAngleMeasure a),
      (C p).val = {r | ∃ k : ℤ, p.2+(k:ℝ)*(2*Real.pi) = E.phase r 0 p.1})
    (hCmeas : AEMeasurable C (μ.prod (terminalAngleMeasure a)))
    (hVague : HasAnchoredVagueLimit (2*a) (μ.prod (terminalAngleMeasure a)) C)
    (hSq : HasCircularCompactPairSquareBound (2*a)) :
    RepresentedPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a ν := by
  let _ := terminalAngleMeasure_isProbability ha
  have hβ := mul_pos two_pos ha
  exact {
    Sample := Ω
    law := μ
    entrance := E
    configurations := C
    spectral_regular := hReg
    levels := hLevel
    anchored_tests := anchoredPointTestLimit_of_vague_and_squareBounds hβ hCmeas hVague
      (hasAnchoredCompactPointSquareBound_of_circular hβ hSq) }

/-- Actual source entrance, level crossings and both compact-test limits
supply the physical density premise of the Qu–Valkó series. -/
theorem palmWeightDensity_of_represented_entrances
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a → Nonempty (RepresentedPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a (ν a)))
    (hPair : ∀ a, 0 < a → ∀ (Q : Measure Configuration), IsSineBeta (2*a) Q →
      ∀ (ρ : ℝ × ℝ → ℝ), IsContinuousFactorialTwoPoint Q ρ →
        HasCircularFactorialTestLimit (2*a) ρ) :
    HasQuValkoPalmWeightDensity ν := by
  intro a ha Q hQ ρ hρ x hx
  obtain ⟨S⟩ := hPhase a ha
  let _ := S.sampleMeasurable
  let _ := S.lawProbability
  exact continuous_rawPairDensity_of_phase_counts S.entrance ha hBC hρ S.configurations
    S.spectral_regular S.levels
    (hasRawPalmIntervalCounts_of_compact_limits ha S.configurations hρ
      (hPair a ha Q hQ ρ hρ) S.anchored_tests) hx

/-- The exact BKT statement with the Qu–Valkó input exposed as the actual
source phase, the level-crossing representation and the bulk compact tests.
The source probability space may vary with the coupling. -/
theorem theorem11_of_represented_phase_entrances [IsProbabilityMeasure P]
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a → Nonempty (RepresentedPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a (ν a)))
    (hPair : ∀ a, 0 < a → ∀ (Q : Measure Configuration), IsSineBeta (2*a) Q →
      ∀ (ρ : ℝ × ℝ → ℝ), IsContinuousFactorialTwoPoint Q ρ →
        HasCircularFactorialTestLimit (2*a) ρ)
    {D : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hF : HasForresterEvenScaling D) (hAN : HasAssiotisNajnudelEvenPairConvergence D)
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) :
    theorem11Statement := by
  have hSource (a : ℝ) (ha : 0 < a) :
      (∀ x, 0 < x → IsProbabilityMeasure (ν a x)) ∧
      HasPhaseItoExpectationEquation a (ν a) ∧
      Tendsto (fun x => phaseMoments (ν a) x 1) (𝓝[>] (0:ℝ)) (𝓝 1) ∧
      HasAllPowerBounds (phaseMoments (ν a)) 0 := by
    obtain ⟨S⟩ := hPhase a ha
    let _ := S.sampleMeasurable
    let _ := S.lawProbability
    exact ⟨S.entrance.probability, S.entrance.ito_expectation (hBC := hBC),
      S.entrance.entrance_moments ha 1, lemma31_all_power_bounds hBC ha S.entrance⟩
  have hWeight := palmWeightDensity_of_represented_entrances hBC hPhase hPair
  have hSeries := hasQuValkoRawSeries_of_weight_density (fun a ha => (hSource a ha).1) hWeight
  exact theorem11_of_raw_phase_and_selberg_inputs
    (fun a ha => (hSource a ha).1) (fun a ha => (hSource a ha).2.1) hSeries
    (fun a ha => (hSource a (zero_lt_one.trans ha)).2.2.1)
    (fun a ha => (hSource a ha).2.2.2) hF hAN hLead

/-- The ordinary compact-test convergence used in the Palm and even
comparisons follows once from vague convergence and square bounds. -/
theorem theorem11_of_represented_phase_entrances_and_squareBounds [IsProbabilityMeasure P]
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a → Nonempty (RepresentedPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a (ν a)))
    (hSq : ∀ a, 0 < a → HasCircularCompactPairSquareBound (2*a))
    {D : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hF : HasForresterEvenScaling D) (hBulk : HasEvenBulkLawsAndKernelBounds D)
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) : theorem11Statement := by
  have hPair (a : ℝ) (ha : 0 < a) (Q : Measure Configuration) (hQ : IsSineBeta (2*a) Q)
      (ρ : ℝ × ℝ → ℝ) (hρ : IsContinuousFactorialTwoPoint Q ρ) :
      HasCircularFactorialTestLimit (2*a) ρ :=
    hasCircularFactorialTestLimit_of_squareBound (mul_pos two_pos ha) hQ hρ (hSq a ha)
  exact theorem11_of_represented_phase_entrances hBC hPhase hPair hF
    (hasAssiotisNajnudelEvenPairConvergence_of_unit_tests hBulk hPair) hLead

end SineBetaBKT
