module

public import SineBetaBKT.FangComparison
public import SineBetaBKT.FangKrawtchoukODE
public import SineBetaBKT.FangSelbergSystem
public import SineBetaBKT.PhaseSourceAssembly

/-! The direct even-coupling comparison supplies the exact integer
asymptotic input of BKT Proposition 4.2. This route works in the raw
phase variable and uses the physical scale only in the Palm adapter. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology ComplexConjugate
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.PhasePalmFourier SineBetaBKT.Fourier

namespace SineBetaBKT.Fang

/-- Fang's direct comparison at positive separation for the actual
closed hierarchy and the Selberg integral. -/
theorem one_add_fourierSeries_eq_selbergProfile {m : ℕ} (hm : 0 < m)
    {q : ℝ → Modes} (hq : HasMomentHierarchy (m:ℝ) q)
    (h₀ : ∀ x, 0 < x → q x 0 = 1)
    (hconj : ∀ x, 0 < x → ∀ n : ℕ, 0 < n → n ≤ m → q x (-(n:ℤ)) = conj (q x (n:ℤ)))
    (hentrance : ∀ n : ℤ, Tendsto (fun x => q x n) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    ∀ x : ℝ, 0 < x → 1+fourierSeries (m:ℝ) (q x) = Selberg.evenProfile m x := by
  intro x hx
  have hs := trace_first_eq_selbergProfile_of_entrances hm
    (Krawtchouk.hasTraceODE_of_momentHierarchy hm hq)
    (Krawtchouk.hasTraceEntrance_of_momentEntrance m hentrance)
    (hasTraceODE_selbergTrace hm) (selbergTrace_right_entrance hm) (selbergTrace_zero_zero hm)
    (selbergTrace_zero_eq_centeredFourier m) x hx
  rw [Krawtchouk.transformed_firstRow m q x (h₀ x hx) (hconj x hx)] at hs
  exact hs

private theorem phaseMoments_conj (ν : ℝ → Measure ℝ) (x : ℝ) (n : ℤ) :
    phaseMoments ν x (-n) = conj (phaseMoments ν x n) := by
  rw [phaseMoments,phaseMoments,← integral_conj]
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  simp only [phaseCharacter]
  rw [← Complex.exp_conj]
  congr 1
  simp

/-- The direct comparison and the leading Selberg term supply the
integer input to the holomorphic coefficient identification. -/
theorem hasEvenCouplingAsymptotics_of_selbergLeading {ν : ℝ → ℝ → Measure ℝ}
    (hprob : ∀ a : ℝ, 0 < a → ∀ x : ℝ, 0 < x → IsProbabilityMeasure (ν a x))
    (hIto : ∀ a : ℝ, 0 < a → HasPhaseItoExpectationEquation a (ν a))
    (hentrance : ∀ a : ℝ, 0 < a → ∀ n : ℤ,
      Tendsto (fun x => phaseMoments (ν a) x n) (𝓝[>] (0:ℝ)) (𝓝 1))
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) :
    HasEvenCouplingAsymptotics (fun a => phaseMoments (ν a)) := by
  intro m hm
  have hm₀ : 0 < m := by omega
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm₀
  have hq := hasMomentHierarchy_phaseMoments hmR (hprob _ hmR) (hIto _ hmR)
  have hEq := one_add_fourierSeries_eq_selbergProfile hm₀ hq
    (fun x hx => phaseMoments_zero (hprob _ hmR x hx))
    (fun x _ n _ _ => phaseMoments_conj (ν m) x n) (hentrance _ hmR)
  refine (hLead m hm).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [← hEq x hx]
  ring

end SineBetaBKT.Fang

namespace SineBetaBKT

universe u

variable {P : Measure ContinuousPairPath}
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

/-- The source phase laws and Palm weight feed the integer comparison
through Fang's checked identity. -/
theorem theorem11_of_phase_laws_and_selbergLeading {ν : ℝ → ℝ → Measure ℝ}
    (hProb : ∀ a, 0 < a → ∀ x, 0 < x → IsProbabilityMeasure (ν a x))
    (hIto : ∀ a, 0 < a → HasPhaseItoExpectationEquation a (ν a))
    (hEntrance : ∀ a, 0 < a → ∀ n : ℤ,
      Tendsto (fun x => phaseMoments (ν a) x n) (𝓝[>] (0:ℝ)) (𝓝 1))
    (hDecay : ∀ a, 0 < a → HasAllPowerBounds (phaseMoments (ν a)) 0)
    (hPalm : HasQuValkoPalmWeightDensity ν)
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) :
    theorem11Statement := by
  have hData := hasSineBetaFourierData_of_phase_laws hProb hIto
    (hasQuValkoRawSeries_of_weight_density hProb hPalm)
  have he := hasSineBetaPhaseEntrance_of_phase_laws
    (fun a ha => hProb a (zero_lt_one.trans ha)) (fun a ha => hEntrance a (zero_lt_one.trans ha) 1)
  exact theorem11_of_phase_inputs hData hDecay
    (Fang.hasEvenCouplingAsymptotics_of_selbergLeading hProb hIto hEntrance hLead)
    (fun _ h => hasHolomorphicAmplitudeExtension_of_phase hData he hDecay h)

/-- Theorem 1.1 using the direct phase–Selberg comparison at even
couplings and the actual two-sided phase and Palm inputs. -/
theorem theorem11_of_represented_phase_entrances_and_selbergLeading [IsProbabilityMeasure P]
    (hBC : IndepFun (fun w t => continuousFirstDriver t w) (fun w t => continuousSecondDriver t w) P)
    {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a, 0 < a → Nonempty (RepresentedPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a (ν a)))
    (hSq : ∀ a, 0 < a → HasCircularCompactPairSquareBound (2*a))
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) :
    theorem11Statement := by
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
  have hProb (a : ℝ) (ha : 0 < a) := (hSource a ha).1
  have hIto (a : ℝ) (ha : 0 < a) := (hSource a ha).2.1
  have hEntrance (a : ℝ) (ha : 0 < a) := (hSource a ha).2.2.1
  have hDecay (a : ℝ) (ha : 0 < a) := (hSource a ha).2.2.2
  have hPalm := palmWeightDensity_of_represented_entrances hBC hPhase
    (fun a ha _ hQ _ hρ => hasCircularFactorialTestLimit_of_squareBound (mul_pos two_pos ha) hQ hρ (hSq a ha))
  exact theorem11_of_phase_laws_and_selbergLeading hProb hIto hEntrance hDecay hPalm hLead

end SineBetaBKT
