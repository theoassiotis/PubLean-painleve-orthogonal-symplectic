module

public import SineBetaBKT.FangBKT
public import SineBetaBKT.CircularPalmNumericalCountLimit
public import SineBetaBKT.CircularPalmAnchoredDirectLimit
public import SineBetaBKT.PhaseCountSourceAssembly
public import SineBetaBKT.PhaseEntranceSpectralOrder

/-! The physical Palm series can be received from the laws of numerical
terminal-angle counts. Only two rational endpoint evaluations are
required on the source sample space for each such law. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.CircularPalm
open SineBetaBKT.PhasePalmCount SineBetaBKT.PhasePalmFourier SineBetaBKT.Fourier
open SineBetaBKT.PhaseEntranceReceiving SineBetaBKT.PhaseEntranceFuture

namespace SineBetaBKT

/-- The numerical count of a half-open terminal phase interval, against
one independent angular coordinate. -/
def terminalNumericalCount {Ω : Type*} (phase : ℝ → Ω → ℝ) (u v : ℚ) (p : Ω × ℝ) : ℝ :=
  (angleCount (2*Real.pi) (phase u p.1) (phase v p.1) p.2).toReal

theorem terminalNumericalCount_measurable {Ω : Type*} [MeasurableSpace Ω]
    (phase : ℝ → Ω → ℝ) {u v : ℚ} (hu : Measurable (phase u)) (hv : Measurable (phase v)) :
    Measurable (terminalNumericalCount phase u v) :=
  (measurable_angleCount_of_endpoints (hu.comp measurable_fst) (hv.comp measurable_fst)
    measurable_snd _).ennreal_toReal

theorem terminalNumericalCount_nonneg {Ω : Type*}
    (phase : ℝ → Ω → ℝ) (u v : ℚ) (p : Ω × ℝ) : 0 ≤ terminalNumericalCount phase u v p :=
  ENNReal.toReal_nonneg

theorem ofReal_terminalNumericalCount {Ω : Type*} (phase : ℝ → Ω → ℝ)
    (u v : ℚ) (p : Ω × ℝ) :
    ENNReal.ofReal (terminalNumericalCount phase u v p) =
      angleCount (2*Real.pi) (phase u p.1) (phase v p.1) p.2 := by
  unfold terminalNumericalCount
  apply ENNReal.ofReal_toReal
  rw [angleCount_eq_ncard Real.two_pi_pos]
  simp

private theorem hasRawPalmRationalAngleCounts_of_matching_means
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (phase : ℝ → Ω → ℝ)
    (hm : ∀ x : ℝ, 0 < x → Measurable (phase x))
    {ρ : ℝ × ℝ → ℝ}
    (hSq : HasCircularCompactPairSquareBound (2*a))
    (hLaw : HasAnchoredPositiveRationalNumericalCountLawLimit (2*a)
      (μ.prod (terminalAngleMeasure a)) (terminalNumericalCount phase))
    (hFinite : ∀ u v : ℚ, 0 < u → u < v →
      Tendsto (fun n : ℕ => ∫ θ, realCount (u:ℝ) (v:ℝ) (anchoredRawConfiguration n θ)
        ∂anchoredMeasure n (2*a))
        atTop (𝓝 ((2*Real.pi)*∫ r in Ioc (u:ℝ) (v:ℝ), rawPairDensity (2*Real.pi) ρ (0,r)))) :
    HasRawPalmRationalAngleCounts (μ := μ) a phase ρ := by
  let _ := terminalAngleMeasure_isProbability ha
  have hmeans := numerical_count_means_of_laws (mul_pos two_pos ha) hSq (terminalNumericalCount phase)
    (fun u v hu huv => (terminalNumericalCount_measurable phase
      (hm u (Rat.cast_pos.mpr hu)) (hm v (Rat.cast_pos.mpr (hu.trans huv)))).aemeasurable)
    (fun u v _ _ => ae_of_all _ (terminalNumericalCount_nonneg phase u v)) hLaw
  intro u v hu huv
  have hu' : 0 < u := Rat.cast_pos.mp hu
  obtain ⟨hi,hl⟩ := hmeans u v hu' huv
  have hEq := tendsto_nhds_unique hl (hFinite u v hu' huv)
  simpa only [ofReal_terminalNumericalCount, hEq] using
    (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (terminalNumericalCount_nonneg phase u v))).symm

universe u

variable {P : Measure ContinuousPairPath}
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

/-- The actual phase and sufficient numerical count laws at one coupling. -/
structure NumericalPhaseEntrance (a : ℝ) (ν : ℝ → Measure ℝ) where
  Sample : Type u
  [sampleMeasurable : MeasurableSpace Sample]
  law : Measure Sample
  [lawProbability : IsProbabilityMeasure law]
  entrance : ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := law) a ν
  rationalOrder : HasRationalTerminalPhaseOrder (μ := law) (fun r => entrance.phase r 0)
  countLaws : HasAnchoredPositiveRationalNumericalCountLawLimit (2*a)
    (law.prod (terminalAngleMeasure a)) (terminalNumericalCount (fun r => entrance.phase r 0))

/-- Package the actual entrance with numerical count laws when its
ordered zero-start approximation is supplied. Terminal order is derived. -/
def NumericalPhaseEntrance.ofFiniteStarts [IsProbabilityMeasure P]
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) {ν : ℝ → Measure ℝ}
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    (E : ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a ν)
    {W : ℝ → Ω → ℂ} {mesh : ℕ → ℕ}
    (D : FiniteStartPhaseData (μ := μ) a W mesh E.phase) (hmesh : Tendsto mesh atTop atTop)
    (future : ∀ s, RecenteredFuture (P := P) (μ := μ) W s)
    (hCounts : HasAnchoredPositiveRationalNumericalCountLawLimit (2*a)
      (μ.prod (terminalAngleMeasure a)) (terminalNumericalCount (fun r => E.phase r 0))) :
    NumericalPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a ν where
  Sample := Ω
  law := μ
  entrance := E
  rationalOrder := D.rational_terminal_order (hB := hB) (hC := hC) ha.le hmesh hBC future
  countLaws := hCounts

/-- Ordinary compact pair tests, the independent-angle count laws and the
actual phase order supply the physical Palm weight. -/
theorem palmWeightDensity_of_numerical_phase_entrances
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a → Nonempty (NumericalPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a (ν a)))
    (hSq : ∀ a, 0 < a → HasCircularCompactPairSquareBound (2*a)) :
    HasQuValkoPalmWeightDensity ν := by
  intro a ha Q hQ ρ hρ x hx
  obtain ⟨S⟩ := hPhase a ha
  let _ := S.sampleMeasurable
  let _ := S.lawProbability
  have hβ : 0 < 2*a := mul_pos two_pos ha
  have hPair := hasCircularFactorialTestLimit_of_squareBound hβ hQ hρ (hSq a ha)
  have hCounts := hasRawPalmRationalAngleCounts_of_matching_means ha (fun r => S.entrance.phase r 0)
    (fun r hr => S.entrance.measurable_phase r hr 0) (hSq a ha) S.countLaws
    (fun q r _ _ => anchored_interval_mean_tendsto_of_factorial hβ hρ.1 hPair q r)
  exact continuous_rawPairDensity_of_rational_angle_counts S.entrance ha hBC hρ S.rationalOrder hCounts hx

/-- The exact BKT conclusion from the numerical phase handoff and
the Selberg leading asymptotic. -/
theorem theorem11_of_numerical_phase_entrances_and_selbergLeading [IsProbabilityMeasure P]
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a → Nonempty (NumericalPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a (ν a)))
    (hSq : ∀ a, 0 < a → HasCircularCompactPairSquareBound (2*a))
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) : theorem11Statement := by
  have hSource (a : ℝ) (ha : 0 < a) :
      (∀ x, 0 < x → IsProbabilityMeasure (ν a x)) ∧
      HasPhaseItoExpectationEquation a (ν a) ∧
      (∀ n : ℤ, Tendsto (fun x => phaseMoments (ν a) x n) (𝓝[>] (0:ℝ)) (𝓝 1)) ∧
      HasAllPowerBounds (phaseMoments (ν a)) 0 := by
    obtain ⟨S⟩ := hPhase a ha
    let _ := S.sampleMeasurable
    let _ := S.lawProbability
    exact ⟨S.entrance.probability, S.entrance.ito_expectation (hBC := hBC),
      S.entrance.entrance_moments ha, lemma31_all_power_bounds hBC ha S.entrance⟩
  exact theorem11_of_phase_laws_and_selbergLeading
    (fun a ha => (hSource a ha).1) (fun a ha => (hSource a ha).2.1)
    (fun a ha => (hSource a ha).2.2.1) (fun a ha => (hSource a ha).2.2.2)
    (palmWeightDensity_of_numerical_phase_entrances hBC hPhase hSq) hLead

end SineBetaBKT
