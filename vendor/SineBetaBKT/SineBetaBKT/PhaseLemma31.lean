module

public import SineBetaBKT.PhaseProjectiveSmooth
public import SineBetaBKT.PhaseEntranceInputs

/-! Lemma 3.1 on the supplied actual Qu–Valkó entrance, and the resulting
Theorem 1.1 with the remaining published phase and correlation inputs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology
open LaguerreGeneral.Internal SineBetaBKT.CappedBrownianShift
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.Fourier

namespace SineBetaBKT

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable (hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

include hBC

/-- Lemma 3.1 for the fixed positive coupling a. All estimates are proved
from the actual finite-window Itô equation and the entrance/restart laws. -/
theorem lemma31_all_power_bounds {a : ℝ} {ν : ℝ → Measure ℝ} (ha : 0 < a)
    (S : ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a ν) :
    HasAllPowerBounds (phaseMoments ν) 0 := by
  let base := canonicalFamily P hB hC hBC
  exact hasAllPowerBounds_of_canonical_cutoff_samples base
    (fun a x θ _ _ => PhaseProjective.hasSmoothCutoffVersions (base a x θ))
    ha (fun x _ => S.initialLaw_probability x)
    (fun x hx n => S.restart (base a) x (zero_lt_one.trans_le hx) n)

/-- The real-exponent version of the paper's uniform Fourier bound, with a
constant independent of the spatial parameter and Fourier index. -/
theorem lemma31_of_actual_phase_entrance {a : ℝ} {ν : ℝ → Measure ℝ} (ha : 0 < a)
    (S : ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a ν) (s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ n : ℤ,
      (1 + |(n : ℝ)|) ^ s * ‖phaseMoments ν x n‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := lemma31_all_power_bounds hBC ha S ⌈s⌉₊
  refine ⟨C, hC, fun x hx n => ?_⟩
  change modeWeight n ^ s * ‖phaseMoments ν x n‖ ≤ C
  calc
    _ ≤ modeWeight n ^ (⌈s⌉₊ : ℝ) * ‖phaseMoments ν x n‖ :=
      mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_modeWeight n) (Nat.le_ceil s))
        (norm_nonneg _)
    _ ≤ C := by simpa only [Real.rpow_natCast, neg_zero, Real.rpow_zero, mul_one] using hb x hx n

/-- The exact Theorem 1.1 conditional on the genuine Qu–Valkó entrances and
raw correlation series, and the separately identified even-coupling inputs.
The stochastic flow, all Fourier bounds, and the restart averaging are
consequences of the receiving Lean proofs. -/
theorem theorem11_of_actual_phase_entrances {ν : ℝ → ℝ → Measure ℝ}
    (hPhase : ∀ a : ℝ, 0 < a →
      ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a (ν a))
    (hseries : HasQuValkoRawSeries ν)
    {D : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hF : HasForresterEvenScaling D) (hAN : HasAssiotisNajnudelEvenPairConvergence D)
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) : theorem11Statement :=
  theorem11_of_raw_phase_and_selberg_inputs
    (fun a ha => (hPhase a ha).probability)
    (fun a ha => (hPhase a ha).ito_expectation (hBC := hBC))
    hseries
    (fun a ha => (hPhase a (zero_lt_one.trans ha)).entrance_moments (zero_lt_one.trans ha) 1)
    (fun a ha => lemma31_all_power_bounds hBC ha (hPhase a ha))
    hF hAN hLead

end SineBetaBKT
