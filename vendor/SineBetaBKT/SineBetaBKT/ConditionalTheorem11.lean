module

public import SineBetaBKT.ConditionalBKT
public import SineBetaBKT.CoefficientContinuation
public import SineBetaBKT.EntranceWeights
import Mathlib.Tactic.Linarith

/-! Theorem 1.1 from the four named inputs still needed by the project. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open Fourier

/-- Lemma 4.1, with the same zeroth Fourier weight and polynomial growth as the source. -/
def HasHolomorphicAmplitudeExtension (U : ℝ → ℂ) : Prop :=
  ∃ A : ℂ → ℂ,
    DifferentiableOn ℂ A {a | 1 < a.re} ∧
    (∀ a : ℝ, 1 < a → A (a : ℂ) = entranceFourierWeight (a : ℂ) 0 * U a) ∧
    ∃ (C : ℝ) (M : ℕ), 0 < C ∧
      ∀ a : ℂ, 3 < a.re → ‖A a‖ ≤ C * (1 + ‖a‖) ^ M

/-- Proposition 4.2, from Lemma 4.1 and the even-coupling asymptotic. -/
theorem firstModeAmplitude_eq_gamma {q : ℝ → ℝ → Modes} {U : ℝ → ℂ}
    (hdata : HasSineBetaFourierData q) (hdecay : HasUniformFourierDecay q)
    (heven : HasEvenCouplingAsymptotics q) (hU : HasFirstModeAmplitude q U)
    (hcontinuation : HasHolomorphicAmplitudeExtension U) :
    ∀ a : ℝ, 1 < a → U a = ((Real.Gamma (1 + 1 / a) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨A, hA, hagree, C, M, hC, hgrowth⟩ := hcontinuation
  have hlookup (m : ℕ) (hm : 4 ≤ m) : U (m : ℝ) = gammaAmplitude (m : ℂ) := by
    rw [← Complex.ofReal_natCast, gammaAmplitude_ofReal]
    exact firstModeAmplitude_eq_gamma_at_integers hdata hdecay hU heven m hm
  have h := eq_gammaAmplitude_of_holomorphic_weighted_extension
    ((analyticOnNhd_entranceFourierWeight 0).differentiableOn)
    (fun a ha => norm_entranceFourierWeight_le_one (by linarith : 1 < a.re) 0)
    (fun _ ha => entranceFourierWeight_zero_ne_zero ha)
    hA hagree hC.le hgrowth hlookup
  intro a ha
  simpa only [gammaAmplitude_ofReal] using h a ha

/-- Theorem 1.1 under the phase representation and hierarchy, Lemma 3.1, the integer-coupling
correlation asymptotic and the holomorphic extension of Lemma 4.1. -/
theorem theorem11_of_phase_inputs {q : ℝ → ℝ → Modes}
    (hdata : HasSineBetaFourierData q) (hdecay : HasUniformFourierDecay q)
    (heven : HasEvenCouplingAsymptotics q)
    (hcontinuation : ∀ U : ℝ → ℂ, HasFirstModeAmplitude q U → HasHolomorphicAmplitudeExtension U) :
    theorem11Statement := by
  obtain ⟨U, hU⟩ := exists_firstModeAmplitude hdata hdecay
  exact theorem11_of_identified_amplitude hdata hdecay hU
    (firstModeAmplitude_eq_gamma hdata hdecay heven hU (hcontinuation U hU))

end SineBetaBKT
