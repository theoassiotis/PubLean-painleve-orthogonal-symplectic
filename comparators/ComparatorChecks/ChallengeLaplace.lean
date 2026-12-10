import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.MGFAnalytic

/-! Lemma 6.2 with its transform, positive powers and Gamma factor written out. -/

open Filter MeasureTheory Set

namespace OrthosymplecticComparator

theorem lemma6_2 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY₀ : ∀ᵐ ω ∂μ, 0 < Y ω) (h : ℂ) (n : ℕ) (hn : h.re < n)
    (hAbs : let L := fun z : ℝ => ∫ ω, Real.exp (-z * Y ω) ∂μ
      IntegrableOn (fun z : ℝ => Real.rpow z ((n : ℝ) - h.re - 1) *
        |iteratedDeriv n L z|) (Ioi 0)) :
    let L := fun z : ℝ => ∫ ω, Real.exp (-z * Y ω) ∂μ
    let pow := fun (x : ℝ) (w : ℂ) =>
      if 0 < x then Complex.exp ((Real.log x : ℂ) * w) else if w = 0 then 1 else 0
    let f := fun z : ℝ => pow z ((n : ℂ) - h - 1) * ((iteratedDeriv n L z : ℝ) : ℂ)
    Integrable (fun ω => pow (Y ω) h) μ ∧ IntegrableOn f (Ioi 0) ∧
      (∫ ω, pow (Y ω) h ∂μ) =
        (-1 : ℂ) ^ n / Complex.Gamma ((n : ℂ) - h) * (∫ z in Ioi 0, f z) := by
  sorry

end OrthosymplecticComparator
