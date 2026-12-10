import InverseWishart.Kernels
import Mathlib.Analysis.Calculus.Deriv.Basic

open Filter MeasureTheory Set
open scoped Topology

namespace DistinguishedPainleve

noncomputable section

/-- The Bessel process (81), represented by the descending sequence of
transformed points `8/x`. Zero coordinates are padding. -/
def IsBesselInversePointLaw (ν : ℝ) (μ : ProbabilityMeasure InverseWishart.Omega) : Prop :=
  InverseWishart.HasDeterminantalPositiveSpectrum μ (InverseWishart.inverseBesselKernel ν)

/-- Equation (82) in the reciprocal coordinates of the pinned inverse Wishart law. -/
def besselPointSum (ω : InverseWishart.Omega) : ℝ :=
  (∑' j : ℕ, InverseWishart.alphaPlus ω j) / 8

def besselLaplace (μ : ProbabilityMeasure InverseWishart.Omega) (t : ℝ) : ℝ :=
  ∫ ω, Real.exp (-4 * t * besselPointSum ω) ∂μ.toMeasure

def besselSigma (ν : ℝ) (μ : ProbabilityMeasure InverseWishart.Omega) (t : ℝ) : ℝ :=
  ν ^ 2 / 4 + t * derivWithin (fun u => Real.log (besselLaplace μ u)) (Ici 0) t

def BesselPainleveIII (ν : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop :=
  (t * deriv (deriv f) t) ^ 2 =
    4 * deriv f t ^ 2 * (f t - t * deriv f t) + 2 * ν * deriv f t + 1

/-- Theorem 3.1, (81)–(84), with the endpoint derivative taken from the right.
The scalar conclusion depends only on the positive points of the representative. -/
def Theorem3_1 : Prop :=
  ∀ (ν : ℝ), -1 < ν →
    (∃ μ : ProbabilityMeasure InverseWishart.Omega, IsBesselInversePointLaw ν μ) ∧
    ∀ μ : ProbabilityMeasure InverseWishart.Omega, IsBesselInversePointLaw ν μ →
      (∀ᵐ ω ∂μ.toMeasure, Summable (InverseWishart.alphaPlus ω)) ∧
      (∀ t : ℝ, 0 < t → AnalyticAt ℝ (besselSigma ν μ) t ∧
        BesselPainleveIII ν (besselSigma ν μ) t) ∧
      (0 < ν → ContinuousWithinAt (besselSigma ν μ) (Ici 0) 0 ∧
        besselSigma ν μ 0 = ν ^ 2 / 4) ∧
      (1 < ν → HasDerivWithinAt (besselSigma ν μ) (-1 / ν) (Ici 0) 0)

end

end DistinguishedPainleve
