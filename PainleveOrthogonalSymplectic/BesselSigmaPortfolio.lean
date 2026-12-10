import PainleveOrthogonalSymplectic.BesselSigmaEquation
import DistinguishedPainleve.Section3BesselLimit

/-! The full-range positive-time scalar Painlevé equation, using the pinned
Bessel Theorem 3.1. -/

set_option autoImplicit false

open MeasureTheory

namespace PainleveOrthogonalSymplectic

/-- The logarithmic derivative of the corrected Bessel statistic's Laplace
transform is analytic at positive time and satisfies equation (9). -/
theorem besselLimitSigma_analytic_equation {a : ℝ} (ha : -1 < a)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : SymplecticOrthogonal.IsBesselLaw a μ) :
    (∀ z > 0, AnalyticAt ℝ (besselLimitSigma μ) z) ∧ SigmaIIIEquation a (besselLimitSigma μ) :=
  besselLimitSigma_analytic_equation_of_theorem3_1 DistinguishedPainleve.theorem3_1 ha hμ

end PainleveOrthogonalSymplectic
