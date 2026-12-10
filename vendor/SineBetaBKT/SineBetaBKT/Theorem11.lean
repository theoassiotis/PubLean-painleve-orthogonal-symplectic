module

public import SineBetaBKT.AmplitudeExtension
public import SineBetaBKT.EvenCorrelationTransfer

/-! Theorem 1.1 from the phase data, the stochastic decay estimate, and the
separate published even-coupling correlation results. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open Fourier

/-- Theorem 1.1 from the source phase representation, Lemma 3.1 and the even-coupling data.
The deterministic argument, including Lemma 4.1 and Proposition 4.2, is proved in Lean. -/
theorem theorem11_of_published_inputs {q : ℝ → ℝ → Modes}
    (hdata : HasSineBetaFourierData q) (hentrance : HasSineBetaPhaseEntrance q)
    (hdecay : HasUniformFourierDecay q)
    {D : ℕ → ℕ → ℝ × ℝ → ℝ} {S : ℕ → ℝ → ℝ}
    (hlim : HasEvenCorrelationLimits D S) (hForrester : HasForresterEvenLeadingTerm S) :
    theorem11Statement :=
  theorem11_of_phase_inputs hdata hdecay
    (hasEvenCouplingAsymptotics_of_published_inputs hdata hlim hForrester)
    (fun _ hU => hasHolomorphicAmplitudeExtension_of_phase hdata hentrance hdecay hU)

end SineBetaBKT
