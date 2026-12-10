module

public import SineBetaBKT.FourierAsymptotics
public import SineBetaBKT.OscillatoryIdentification
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The bridge from the paper's raw Fourier series to Theorem 1.1. -/

@[expose] public section

set_option autoImplicit false

open Filter Asymptotics
open scoped Asymptotics Topology

namespace SineBetaBKT

open Fourier

/-- The moment ODEs and correlation identification from Qu–Valkó, in the normalisation of §2. -/
def HasSineBetaFourierData (q : ℝ → ℝ → Modes) : Prop :=
  ∀ a : ℝ, 0 < a →
    HasMomentHierarchy a (q a) ∧
    (∀ x : ℝ, 0 < x → q a x 0 = 1) ∧
    (∀ x : ℝ, 0 < x → ∀ n : ℤ, ‖q a x n‖ ≤ 1) ∧
    ∀ (P : MeasureTheory.Measure Configuration), IsSineBeta (2 * a) P →
      ∀ (ρ : ℝ × ℝ → ℝ), IsContinuousFactorialTwoPoint P ρ →
        ∀ r : ℝ, 0 < r → truncated ρ r = fourierSeries a (q a (2 * Real.pi * r))

/-- The bounds of Lemma 3.1, restricted to nonnegative integer weights. -/
def HasUniformFourierDecay (q : ℝ → ℝ → Modes) : Prop :=
  ∀ a : ℝ, 0 < a → HasAllPowerBounds (q a) 0

/-- The amplitude in (16), from the first mode and the first Fourier coefficient of the density. -/
def HasFirstModeAmplitude (q : ℝ → ℝ → Modes) (U : ℝ → ℂ) : Prop :=
  ∀ a : ℝ, 1 < a → ∃ L : ℂ, (fourierWeight a 1 : ℂ) * L = U a ∧
    Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
      (q a x 1 - (x : ℂ)⁻¹ * coefficient a 1 1)) atTop (𝓝 L)

theorem exists_firstModeAmplitude {q : ℝ → ℝ → Modes}
    (hdata : HasSineBetaFourierData q) (hdecay : HasUniformFourierDecay q) :
    ∃ U : ℝ → ℂ, HasFirstModeAmplitude q U := by
  classical
  have h (a : ℝ) : ∃ L : ℂ, 1 < a → Tendsto (fun x => scalarIntegratingFactor 1 (decay a) x *
      (q a x 1 - (x : ℂ)⁻¹ * coefficient a 1 1)) atTop (𝓝 L) := by
    by_cases ha1 : 1 < a
    · have ha : 0 < a := zero_lt_one.trans ha1
      obtain ⟨hq, hq0, _, _⟩ := hdata a ha
      obtain ⟨L, hL⟩ := supercritical_first_mode_limit ha1 hq
        (fun x hx => hq0 x (zero_lt_one.trans_le hx)) (hdecay a ha)
      exact ⟨L, fun _ => hL⟩
    · exact ⟨0, fun h => (ha1 h).elim⟩
  exact ⟨fun a => (fourierWeight a 1 : ℂ) * Classical.choose (h a), fun a ha =>
    ⟨Classical.choose (h a), rfl, Classical.choose_spec (h a) ha⟩⟩

/-- The even-index bulk asymptotic used in Proposition 4.2, after identifying the two correlations. -/
def HasEvenCouplingAsymptotics (q : ℝ → ℝ → Modes) : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    (fun x : ℝ => fourierSeries (m : ℝ) (q (m : ℝ) x) -
      2 * Real.Gamma (1 + 1 / (m : ℝ)) ^ 2 * Real.cos x * x ^ (-decay (m : ℝ)))
      =o[atTop] (fun x : ℝ => x ^ (-decay (m : ℝ)))

/-- The even-coupling asymptotics determine the complex first-mode amplitude on the integers. -/
theorem firstModeAmplitude_eq_gamma_at_integers
    {q : ℝ → ℝ → Modes} {U : ℝ → ℂ} (hdata : HasSineBetaFourierData q)
    (hdecay : HasUniformFourierDecay q) (hU : HasFirstModeAmplitude q U)
    (heven : HasEvenCouplingAsymptotics q) (m : ℕ) (hm : 4 ≤ m) :
    U (m : ℝ) = ((Real.Gamma (1 + 1 / (m : ℝ)) ^ 2 : ℝ) : ℂ) := by
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hpos : 0 < (m : ℝ) := zero_lt_one.trans hm'
  obtain ⟨hq, hq0, _, _⟩ := hdata (m : ℝ) hpos
  obtain ⟨L, hUeq, hL⟩ := hU (m : ℝ) hm'
  have hraw := supercritical_fourier_series_of_limit hm' hq
    (fun x hx => hq0 x (zero_lt_one.trans_le hx)) (hdecay (m : ℝ) hpos) hL
  rw [hUeq] at hraw
  apply oscillatory_coefficient_unique hraw
  apply (heven m hm).congr ?_ (fun _ => rfl)
  intro x
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  ring

/-- Theorem 1.1 follows from the real moment estimates and the identified leading amplitude. -/
theorem theorem11_of_identified_amplitude {q : ℝ → ℝ → Modes} {U : ℝ → ℂ}
    (hdata : HasSineBetaFourierData q) (hdecay : HasUniformFourierDecay q)
    (hU : HasFirstModeAmplitude q U)
    (hGamma : ∀ a : ℝ, 1 < a → U a = ((Real.Gamma (1 + 1 / a) ^ 2 : ℝ) : ℂ)) :
    theorem11Statement := by
  intro β hβ P hP ρ hρ
  let a := β / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have haβ : 2 * a = β := by dsimp [a]; ring
  obtain ⟨hq, hq0, hqNorm, hsum⟩ := hdata a ha
  have hβlaw : IsSineBeta (2 * a) P := haβ ▸ hP
  have hseries (r : ℝ) (hr : 0 < r) := hsum P hβlaw ρ hρ r hr
  have hq0' (x : ℝ) (hx : 1 ≤ x) : q a x 0 = 1 := hq0 x (zero_lt_one.trans_le hx)
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have ha1 : a < 1 := by dsimp [a]; linarith
    have hraw := subcritical_fourier_series ha ha1 hq hq0' (hdecay a ha)
    have hscaled := subcritical_physical_scale_inv_sq hβ
      (H := fun x => fourierSeries a (q a x)) (by simpa only [decay, a, neg_div] using hraw)
    apply hscaled.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [hseries r hr]
  · intro heq r hr
    have ha1 : a = 1 := by dsimp [a]; linarith
    rw [hseries r hr, ha1]
    rw [critical_fourier_series (by simpa only [ha1] using hq)
      (by simpa only [ha1] using hq0) (fun x hx => by simpa only [ha1] using hqNorm x hx 1)
      (by positivity : 0 < 2 * Real.pi * r)]
    ring
  · intro hgt
    have ha1 : 1 < a := by dsimp [a]; linarith
    obtain ⟨L, hUeq, hL⟩ := hU a ha1
    have hraw := supercritical_fourier_series_of_limit ha1 hq hq0' (hdecay a ha) hL
    rw [hUeq, hGamma a ha1] at hraw
    have hscaled := supercritical_physical_scale hgt
      (H := fun x => fourierSeries a (q a x)) (by simpa only [decay, a] using hraw)
    apply hscaled.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [hseries r hr]

end SineBetaBKT
