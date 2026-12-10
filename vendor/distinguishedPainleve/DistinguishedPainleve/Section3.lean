import DistinguishedPainleve.Bessel
import DistinguishedPainleve.Section2
import InverseWishart.HardEdgeScaling
import InverseWishart.LaguerreFixedWindow
import InverseWishart.LaguerreHardEdge
import InverseWishart.ReciprocalDensity
import InverseWishart.UniformSmallParticles

open Filter MeasureTheory
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

/-- The statistic in (90). The underlying Laguerre measure is on the
descending chamber, which leaves this symmetric statistic unchanged. -/
def finiteLaguerreInverseMean {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, 1 / ((N : ℝ) * x j)

def finiteBesselLaplaceComplex (N : ℕ) (ν : ℝ) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (-z * (finiteLaguerreInverseMean x : ℂ)) ∂
    InverseWishart.laguerreEigenvalueLaw ν N

def finiteBesselLaplace (N : ℕ) (ν t : ℝ) : ℝ :=
  ∫ x, Real.exp (-t * finiteLaguerreInverseMean x) ∂InverseWishart.laguerreEigenvalueLaw ν N

def finiteBesselXi (N : ℕ) (ν t : ℝ) : ℝ :=
  t * derivWithin (fun u => Real.log (finiteBesselLaplace N ν u)) (Set.Ici 0) t

/-- The weak limit in (89) at the scaling of (90). -/
def LaguerreInverseMeanLimit : Prop :=
  ∀ (ν : ℝ), -1 < ν →
    ∀ μ : ProbabilityMeasure InverseWishart.Omega, IsBesselInversePointLaw ν μ →
    ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n : ℕ =>
        ∫ x, f (finiteLaguerreInverseMean x) ∂InverseWishart.laguerreEigenvalueLaw ν (n + 1))
        atTop (𝓝 (∫ ω, f (4 * besselPointSum ω) ∂μ.toMeasure))

/-- Proposition 3.2, equation (91). -/
def Proposition3_2 : Prop :=
  ∀ (N : ℕ) (ν t : ℝ), 0 < N → -1 < ν → 0 < t →
    let ξ := finiteBesselXi N ν
    let p := deriv ξ t
    (t * deriv (deriv ξ) t) ^ 2 =
      -4 * t * p ^ 3 + (ν ^ 2 + 4 * ξ t + 4 * t / (N : ℝ)) * p ^ 2 +
        (2 * ν - 4 / (N : ℝ) * ξ t) * p + 1

/-- Proposition 3.3, equations (92)–(93). -/
def Proposition3_3 : Prop :=
  ∀ (ν : ℝ), -1 < ν →
    ∀ μ : ProbabilityMeasure InverseWishart.Omega, IsBesselInversePointLaw ν μ →
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g rightHalfPlane ∧
      (∀ n : ℕ, AnalyticOnNhd ℂ (finiteBesselLaplaceComplex (n + 1) ν) rightHalfPlane) ∧
      (∀ t : ℝ, 0 ≤ t → g (t : ℂ) = (besselLaplace μ t : ℂ) ∧
        ∀ n : ℕ, finiteBesselLaplaceComplex (n + 1) ν (t : ℂ) =
          (finiteBesselLaplace (n + 1) ν t : ℂ)) ∧
      ∀ (z : ℂ), z ∈ rightHalfPlane → ∀ p : ℕ,
        Tendsto (fun n : ℕ => iteratedDeriv p (finiteBesselLaplaceComplex (n + 1) ν) z) atTop
          (𝓝 (iteratedDeriv p g z))

theorem laguerreHardEdge : InverseWishart.Draft.LaguerreHardEdgeLimit :=
  InverseWishart.laguerreHardEdgeLimit

theorem inverseLaguerreHardEdge : InverseWishart.Draft.InverseLaguerreKernelLimit :=
  InverseWishart.inverseLaguerreKernelLimit_of_hardEdge laguerreHardEdge

theorem inverseLaguerre_smallParticles : InverseWishart.Draft.UniformSmallParticles :=
  InverseWishart.uniformSmallParticles_of_wavefunctionBounds
    (InverseWishart.laguerreWavefunctionBounds_of_intermediate
      InverseWishart.laguerreIntermediateWavefunctionBounds)

end

end DistinguishedPainleve
