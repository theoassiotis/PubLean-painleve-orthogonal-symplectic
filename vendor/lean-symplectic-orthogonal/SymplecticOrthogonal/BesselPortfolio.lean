import SymplecticOrthogonal.BesselScale
import SymplecticOrthogonal.BesselExistence
import SymplecticOrthogonal.Painleve
import DistinguishedPainleve.Section3BesselLimit

/-! The checked canonical Bessel law and scalar Painlevé equation from
`lean-distinguished-Painleve` at the revision pinned in `lakefile.toml`.
This consumer uses legacy imports because the upstream proof does. -/

open MeasureTheory Set

namespace SymplecticOrthogonal

noncomputable section

/-- The Laplace transforms have the same time at the paper's quarter scale. -/
theorem besselLaplace_eq_distinguished {a : ℝ} {ν : ProbabilityMeasure InverseWishart.Omega}
    (ha : -1 < a) (hν : IsBesselLaw a ν) :
    besselLaplace ν = DistinguishedPainleve.besselLaplace ν := by
  funext t
  unfold besselLaplace DistinguishedPainleve.besselLaplace
  apply integral_congr_ae
  filter_upwards [DistinguishedPainleve.ae_summable_alphaPlus_of_isBesselInversePointLaw ha hν]
    with ω hsum
  rw [bessel_firstPowerSum_eq hsum]
  congr 1
  unfold DistinguishedPainleve.besselPointSum
  ring

/-- The scalar equation (5) at positive time, together with its stated right
endpoint value and first derivative. -/
theorem bessel_painleveIII : BesselPainleveIII := by
  intro a ν ha hν
  have hLaplace := besselLaplace_eq_distinguished ha hν
  have hSigma : DistinguishedPainleve.besselSigma a ν =
      (fun t => a ^ 2 / 4 + besselSigma ν t) := by
    unfold DistinguishedPainleve.besselSigma besselSigma
    rw [hLaplace]
  have hDerivEq : deriv (DistinguishedPainleve.besselSigma a ν) = deriv (besselSigma ν) := by
    rw [hSigma, deriv_const_add']
  have hUnshift : besselSigma ν = (fun t => DistinguishedPainleve.besselSigma a ν t - a ^ 2 / 4) := by
    funext t
    rw [hSigma]
    ring
  obtain ⟨_, hODE, hBoundary, hDeriv⟩ := (DistinguishedPainleve.theorem3_1 a ha).2 ν hν
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have hEq := (hODE t ht).2
    unfold DistinguishedPainleve.BesselPainleveIII at hEq
    rw [hDerivEq, hSigma] at hEq
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    linear_combination hEq
  · intro h₀
    obtain ⟨hc, hval⟩ := hBoundary h₀
    rw [hUnshift]
    exact ⟨hc.sub continuousWithinAt_const, sub_eq_zero.mpr hval⟩
  · intro h₁
    rw [hUnshift]
    exact (hDeriv h₁).sub_const _

end

end SymplecticOrthogonal
