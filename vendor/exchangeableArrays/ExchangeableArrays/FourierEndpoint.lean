module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! Right limits of the Fourier moments in (15) and (16). -/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ExchangeableArrays

/-- The negative-sign Fourier factor has norm one for real time and position. -/
theorem norm_fourierPhase (t y : ℝ) : ‖Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ))‖ = 1 := by
  rw [show -Complex.I * (t : ℂ) * (y : ℂ) = (↑(-t * y : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The weighted Fourier expectation is continuous even at `t = 0`.
The sole integrability input is the unoscillated observable. -/
theorem continuous_integral_fourier_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x : Ω → ℝ} {w : Ω → ℂ}
    (hx : Measurable x) (hw : Integrable w μ) :
    Continuous (fun t : ℝ => ∫ a, Complex.exp (-Complex.I * (t : ℂ) * (x a : ℂ)) * w a ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun a => ‖w a‖)
  · apply Eventually.of_forall
    intro u
    have hphase : Measurable (fun a => Complex.exp (-Complex.I * (u : ℂ) * (x a : ℂ))) := by
      fun_prop
    exact hphase.aestronglyMeasurable.mul hw.aestronglyMeasurable
  · apply Eventually.of_forall
    intro u
    exact ae_of_all _ (fun a => by rw [norm_mul, norm_fourierPhase, one_mul])
  · exact hw.norm
  · exact ae_of_all _ (fun a => by
      have h : Continuous (fun u : ℝ => Complex.exp (-Complex.I * (u : ℂ) * (x a : ℂ)) * w a) := by
        fun_prop
      exact h.continuousAt)

/-- Equality to a continuous moment at positive times gives the right endpoint
value of the quotient, even when its denominator vanishes at zero. -/
theorem tendsto_from_right_of_eqOn {f g : ℝ → ℂ} (hf : ContinuousAt f 0)
    (hfg : ∀ t : ℝ, 0 < t → g t = f t) :
    Tendsto g (nhdsWithin 0 (Ioi 0)) (𝓝 (f 0)) :=
  tendsto_nhdsWithin_congr (fun t ht => (hfg t ht).symm) hf.continuousWithinAt

end ExchangeableArrays
