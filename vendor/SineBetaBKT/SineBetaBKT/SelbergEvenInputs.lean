module

public import SineBetaBKT.QuValkoAdapters
public import SineBetaBKT.CircularPairMeasure
public import SineBetaBKT.SelbergEvenProfile

/-! The finite-`N` objects and the bulk profile appearing in the two published
even-coupling inputs. The same concrete finite factorial measure occurs in both. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open Filter Fourier MeasureTheory
open scoped CompactlySupported Topology

/-- Forrester's finite-to-bulk limit, using a representative of the actual scaled
finite factorial pair measure. The kernel is relative to both raw angle coordinates. -/
structure HasForresterEvenScaling (D : ℕ → ℕ → ℝ × ℝ → ℝ) : Prop where
  measurable : ∀ m N, Measurable (D m N)
  represents : ∀ m N : ℕ, 4 ≤ m → 3 ≤ N →
    ∀ f : (ℝ × ℝ) →C_c ℝ,
      (∫ z, f z ∂circularPairMeasure N (2 * (m : ℝ)) (N : ℝ)) =
        ∫ z, f z * D m N z ∂pairVolume
  selberg_limit : ∀ m : ℕ, 4 ≤ m → ∀ z : ℝ × ℝ,
    Tendsto (fun N => D m N z) atTop
      (𝓝 (((2 * Real.pi) ^ 2)⁻¹ * Selberg.evenProfile m (z.2 - z.1)))

/-- Order-two Assiotis–Najnudel test convergence in raw microscopic coordinates.
The uniform bound is for the same representative used in the pointwise limit. -/
def HasAssiotisNajnudelEvenPairConvergence (D : ℕ → ℕ → ℝ × ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ (P : Measure Configuration) (ρ : ℝ × ℝ → ℝ),
    IsSineBeta (2 * (m : ℝ)) P ∧ IsContinuousFactorialTwoPoint P ρ ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N → ∀ᵐ z ∂pairVolume, ‖D m N z‖ ≤ C) ∧
    ∀ f : (ℝ × ℝ) →C_c ℝ, (∀ z, 0 ≤ f z) →
      Tendsto (fun N => ∫ z, f z ∂circularPairMeasure N (2 * (m : ℝ)) (N : ℝ)) atTop
        (𝓝 (∫ z, f z * rawPairDensity (2 * Real.pi) ρ z ∂pairVolume))

theorem hasEvenCorrelationLimits_of_selberg {D : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hF : HasForresterEvenScaling D) (hAN : HasAssiotisNajnudelEvenPairConvergence D) :
    HasEvenCorrelationLimits D Selberg.evenProfile where
  measurable := hF.measurable
  selberg_limit := hF.selberg_limit
  continuous_profile := fun _ hm => Selberg.continuous_evenProfile (by omega)
  tests := by
    intro m hm
    obtain ⟨P, ρ, hP, hρ, hbound, htest⟩ := hAN m hm
    refine ⟨P, ρ, hP, hρ, hbound, fun f hf => (htest f hf).congr' ?_⟩
    exact (eventually_ge_atTop (3 : ℕ)).mono (fun N hN => hF.represents m N hm hN f)

/-- Theorem 1.1 with explicit Qu–Valkó phase data and published inputs tied to
the actual even-coupling CβE factorial measures and the Selberg profile. -/
theorem theorem11_of_raw_phase_and_selberg_inputs {ν : ℝ → ℝ → Measure ℝ}
    (hprob : ∀ a : ℝ, 0 < a → ∀ x : ℝ, 0 < x → IsProbabilityMeasure (ν a x))
    (hIto : ∀ a : ℝ, 0 < a → HasPhaseItoExpectationEquation a (ν a))
    (hseries : HasQuValkoRawSeries ν)
    (hentrance : ∀ a : ℝ, 1 < a → Tendsto (fun x => phaseMoments (ν a) x 1)
      (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hdecay : HasUniformFourierDecay (fun a => phaseMoments (ν a)))
    {D : ℕ → ℕ → ℝ × ℝ → ℝ}
    (hF : HasForresterEvenScaling D) (hAN : HasAssiotisNajnudelEvenPairConvergence D)
    (hLead : HasForresterEvenLeadingTerm Selberg.evenProfile) : theorem11Statement :=
  theorem11_of_raw_phase_and_published_inputs hprob hIto hseries hentrance hdecay
    (hasEvenCorrelationLimits_of_selberg hF hAN) hLead

end SineBetaBKT
