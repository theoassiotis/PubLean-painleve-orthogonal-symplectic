module

public import SineBetaBKT.Theorem11
public import SineBetaBKT.PhaseGenerator
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Exact adapters for the one-time phase laws, the source-time entrance at
minus infinity, and the raw Qu–Valkó correlation series. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open Complex Filter Fourier MeasureTheory Set
open scoped Topology

/-- The right entrance of the phase moments follows by bounded dominated convergence
from the source entrance at minus infinity and its one-time shift law. -/
theorem tendsto_phaseMoments_of_source_entrance
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) {ν : ℝ → Measure ℝ} {α : ℝ → Ω → ℝ}
    (hmeas : ∀ u, Measurable (α u))
    (hshift : ∀ u, μ.map (α u) = ν (Real.exp (a * u / 2)))
    (hentrance : ∀ᵐ ω ∂μ, Tendsto (fun u => α u ω) atBot (𝓝 0)) (n : ℤ) :
    Tendsto (fun x => phaseMoments ν x n) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let T : ℝ → ℝ := fun x => (2 / a) * Real.log x
  have hT : Tendsto T (𝓝[>] (0 : ℝ)) atBot :=
    (tendsto_const_mul_atBot_of_pos (div_pos (by norm_num) ha)).2 Real.tendsto_log_nhdsGT_zero
  have h1 : phaseCharacter n 0 = 1 := by simp [phaseCharacter]
  have hpoint : ∀ᵐ ω ∂μ, Tendsto (fun x => phaseCharacter n (α (T x) ω))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    filter_upwards [hentrance] with ω hω
    have hcont : Tendsto (phaseCharacter n) (𝓝 (0 : ℝ)) (𝓝 1) := by
      rw [← h1]
      exact (continuous_phaseCharacter n).continuousAt.tendsto
    exact hcont.comp (hω.comp hT)
  have h := tendsto_integral_filter_of_dominated_convergence (f := fun _ : Ω => (1 : ℂ))
    (fun _ : Ω => (1 : ℝ))
    (Eventually.of_forall (fun x =>
      (((continuous_phaseCharacter n).measurable).comp (hmeas (T x))).aestronglyMeasurable))
    (Eventually.of_forall (fun x => ae_of_all μ (fun ω => by simp)))
    (integrable_const _) hpoint
  have h' : Tendsto (fun x => ∫ ω, phaseCharacter n (α (T x) ω) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [integral_const, probReal_univ, one_smul, Function.comp_apply] using h
  refine h'.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have he : Real.exp (a * T x / 2) = x := by
    have harg : a * T x / 2 = Real.log x := by dsimp [T]; field_simp [ha.ne']
    rw [harg, Real.exp_log hx']
  have hm : μ.map (α (T x)) = ν x := by simpa only [he] using hshift (T x)
  rw [phaseMoments, ← hm, integral_map (hmeas _).aemeasurable
    (continuous_phaseCharacter n).aestronglyMeasurable]


 
def HasQuValkoRawSeries (ν : ℝ → ℝ → Measure ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ (P : Measure Configuration), IsSineBeta (2 * a) P →
    ∀ (ρ : ℝ × ℝ → ℝ), IsContinuousFactorialTwoPoint P ρ →
      ∀ x : ℝ, 0 < x → rawPairDensity (2 * Real.pi) ρ (0, x) =
        ((2 * Real.pi) ^ 2)⁻¹ * (1 + fourierSeries a (phaseMoments (ν a) x))

/-- The source-time Itô expectation identity and the raw correlation series give the
phase-data input at the required unit intensity. -/
theorem hasSineBetaFourierData_of_phase_laws {ν : ℝ → ℝ → Measure ℝ}
    (hprob : ∀ a : ℝ, 0 < a → ∀ x : ℝ, 0 < x → IsProbabilityMeasure (ν a x))
    (hIto : ∀ a : ℝ, 0 < a → HasPhaseItoExpectationEquation a (ν a))
    (hseries : HasQuValkoRawSeries ν) :
    HasSineBetaFourierData (fun a => phaseMoments (ν a)) := by
  intro a ha
  refine ⟨hasMomentHierarchy_phaseMoments ha (hprob a ha) (hIto a ha),
    fun x hx => phaseMoments_zero (hprob a ha x hx),
    fun x hx n => norm_phaseMoments_le_one (hprob a ha x hx) n, ?_⟩
  intro P hP ρ hρ r hr
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hp : c • (0, r) = ((0 : ℝ), c * r) := by simp [smul_eq_mul]
  have h := rawPairDensity_at_scaled hc ρ (0, r)
  rw [hp, hseries a ha P hP ρ hρ (c * r) (mul_pos hc hr), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul] at h
  unfold truncated
  rw [← h]
  ring

theorem hasSineBetaPhaseEntrance_of_phase_laws {ν : ℝ → ℝ → Measure ℝ}
    (hprob : ∀ a : ℝ, 1 < a → ∀ x : ℝ, 0 < x → IsProbabilityMeasure (ν a x))
    (hlimit : ∀ a : ℝ, 1 < a → Tendsto (fun x => phaseMoments (ν a) x 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    HasSineBetaPhaseEntrance (fun a => phaseMoments (ν a)) :=
  fun a ha => ⟨hasPhaseMarginals_phaseMoments (hprob a ha), hlimit a ha⟩

/-- The conditional theorem with the Qu–Valkó phase laws exposed at source time
and the correlation formula exposed at raw intensity. -/
theorem theorem11_of_raw_phase_and_published_inputs {ν : ℝ → ℝ → Measure ℝ}
    (hprob : ∀ a : ℝ, 0 < a → ∀ x : ℝ, 0 < x → IsProbabilityMeasure (ν a x))
    (hIto : ∀ a : ℝ, 0 < a → HasPhaseItoExpectationEquation a (ν a))
    (hseries : HasQuValkoRawSeries ν)
    (hentrance : ∀ a : ℝ, 1 < a → Tendsto (fun x => phaseMoments (ν a) x 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hdecay : HasUniformFourierDecay (fun a => phaseMoments (ν a)))
    {D : ℕ → ℕ → ℝ × ℝ → ℝ} {S : ℕ → ℝ → ℝ}
    (hlim : HasEvenCorrelationLimits D S) (hForrester : HasForresterEvenLeadingTerm S) :
    theorem11Statement :=
  theorem11_of_published_inputs (hasSineBetaFourierData_of_phase_laws hprob hIto hseries)
    (hasSineBetaPhaseEntrance_of_phase_laws (fun a ha => hprob a (zero_lt_one.trans ha)) hentrance)
    hdecay hlim hForrester

end SineBetaBKT
