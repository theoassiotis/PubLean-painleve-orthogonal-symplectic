import PainleveOrthogonalSymplectic.Statements
import DistinguishedPainleve.Bessel
import SymplecticOrthogonal.BesselScale
import SymplecticOrthogonal.BesselSummability
import SymplecticOrthogonal.JacobiLaplaceAnalytic
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The half-time and affine normalization from the standard Bessel sigma
equation to equation (9) of arXiv:2610.29947v1. The RH coefficient identification
is separate from this scalar normalization. -/

open Filter MeasureTheory Set
open scoped Topology

namespace PainleveOrthogonalSymplectic

noncomputable section

private def halfTimeSigma (a : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  f (z / 2) - a ^ 2 / 4 - z

private theorem halfTimeSigma_hasDerivAt {a : ℝ} {f : ℝ → ℝ} {z : ℝ}
    (hf : DifferentiableAt ℝ f (z / 2)) :
    HasDerivAt (halfTimeSigma a f) (deriv f (z / 2) / 2 - 1) z := by
  convert ((hf.hasDerivAt.comp z ((hasDerivAt_id z).div_const 2)).sub_const
    (a ^ 2 / 4)).sub (hasDerivAt_id z) using 1 <;>
    first | (ext u; simp [halfTimeSigma, div_eq_mul_inv]) | simp [div_eq_mul_inv]

private theorem halfTimeSigma_secondDeriv {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ z > 0, AnalyticAt ℝ f z) {z : ℝ} (hz : 0 < z) :
    iteratedDeriv 2 (halfTimeSigma a f) z = deriv (deriv f) (z / 2) / 4 := by
  have heq : deriv (halfTimeSigma a f) =ᶠ[𝓝 z]
      fun u => deriv f (u / 2) / 2 - 1 := by
    filter_upwards [Ioi_mem_nhds hz] with u hu
    exact (halfTimeSigma_hasDerivAt (hf (u / 2) (div_pos hu (by norm_num))).differentiableAt).deriv
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [heq.deriv_eq]
  have hp := (hf (z / 2) (by positivity)).deriv.differentiableAt.hasDerivAt
  have h := ((hp.comp z ((hasDerivAt_id z).div_const 2)).div_const 2).sub_const 1
  convert h.deriv using 1 <;> first | rfl | ring

/-- The scalar polynomial and chain-rule normalization uses no endpoint
moments and therefore retains the full admissible Bessel parameter range. -/
theorem sigmaIIIEquation_of_besselPainleveIII (a : ℝ) (f : ℝ → ℝ)
    (hf : ∀ z > 0, AnalyticAt ℝ f z)
    (hODE : ∀ z > 0, DistinguishedPainleve.BesselPainleveIII a f z) :
    SigmaIIIEquation a (fun z => f (z / 2) - a ^ 2 / 4 - z) := by
  intro z hz
  have h1 := (halfTimeSigma_hasDerivAt (a := a)
    (hf (z / 2) (by positivity)).differentiableAt).deriv
  have h2 := halfTimeSigma_secondDeriv (a := a) hf hz
  change (z * iteratedDeriv 2 (halfTimeSigma a f) z) ^ 2 +
    4 * (deriv (halfTimeSigma a f) z + 1) ^ 2 *
      (z * deriv (halfTimeSigma a f) z - halfTimeSigma a f z) -
    (a * deriv (halfTimeSigma a f) z + a + 1 / 2) ^ 2 = 0
  rw [h1, h2]
  have h := hODE (z / 2) (by positivity)
  unfold DistinguishedPainleve.BesselPainleveIII at h
  dsimp only [halfTimeSigma]
  nlinarith [h]

/-- The Laplace transform of the corrected limiting statistic `1 + 2e(a)`. -/
def besselLimitLaplace (μ : ProbabilityMeasure InverseWishart.Omega) (z : ℝ) : ℝ :=
  laplace μ.toMeasure limitStatistic z

/-- Its positive-time scaled logarithmic derivative. -/
def besselLimitSigma (μ : ProbabilityMeasure InverseWishart.Omega) (z : ℝ) : ℝ :=
  z * deriv (Real.log ∘ besselLimitLaplace μ) z


 
theorem standardBesselInverseSum_eq_besselPointSum {ω : InverseWishart.Omega}
    (hω : Summable (InverseWishart.alphaPlus ω)) :
    standardBesselInverseSum ω = DistinguishedPainleve.besselPointSum ω := by
  rw [standardBesselInverseSum, SymplecticOrthogonal.bessel_firstPowerSum_eq hω]
  unfold DistinguishedPainleve.besselPointSum
  ring

/-- The shift and half-time change are exact at the level of Laplace
transforms; summability is needed only almost surely. -/
theorem besselLimitLaplace_eq_of_ae_summable
    (μ : ProbabilityMeasure InverseWishart.Omega)
    (hμ : ∀ᵐ ω ∂μ.toMeasure, Summable (InverseWishart.alphaPlus ω)) (z : ℝ) :
    besselLimitLaplace μ z =
      Real.exp (-z) * DistinguishedPainleve.besselLaplace μ (z / 2) := by
  unfold besselLimitLaplace laplace DistinguishedPainleve.besselLaplace
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hμ] with ω hω
  rw [limitStatistic, standardBesselInverseSum_eq_besselPointSum hω, ← Real.exp_add]
  congr 1
  ring


private theorem distinguished_besselLaplace_eq_portfolio
    (μ : ProbabilityMeasure InverseWishart.Omega)
    (hμ : ∀ᵐ ω ∂μ.toMeasure, Summable (InverseWishart.alphaPlus ω)) :
    DistinguishedPainleve.besselLaplace μ = SymplecticOrthogonal.besselLaplace μ := by
  funext t
  unfold DistinguishedPainleve.besselLaplace SymplecticOrthogonal.besselLaplace
  apply integral_congr_ae
  filter_upwards [hμ] with ω hω
  rw [SymplecticOrthogonal.bessel_firstPowerSum_eq hω]
  unfold DistinguishedPainleve.besselPointSum
  congr 1
  ring

/-- On positive times, the corrected limit's sigma is the half-time
and affine change of the distinguished Bessel sigma. -/
theorem besselLimitSigma_eq_distinguished {a : ℝ} (ha : -1 < a)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : SymplecticOrthogonal.IsBesselLaw a μ) :
    EqOn (besselLimitSigma μ)
      (fun z => DistinguishedPainleve.besselSigma a μ (z / 2) - a ^ 2 / 4 - z) (Ioi 0) := by
  intro z hz
  have hz₀ : 0 < z := hz
  have hz₂ : 0 < z / 2 := by positivity
  have hsum := SymplecticOrthogonal.ae_summable_alphaPlus_of_isBesselLaw ha hμ
  have hD := distinguished_besselLaplace_eq_portfolio μ hsum
  let g := Real.log ∘ DistinguishedPainleve.besselLaplace μ
  have hG : AnalyticAt ℝ g (z / 2) := by
    unfold g
    rw [hD]
    exact (SymplecticOrthogonal.besselLaplace_analytic_pos μ _ hz₂).1.log
      (SymplecticOrthogonal.besselLaplace_analytic_pos μ _ hz₂).2
  have he : Real.log ∘ besselLimitLaplace μ =ᶠ[𝓝 z] fun u => -u + g (u / 2) := by
    filter_upwards [Ioi_mem_nhds hz₀] with u hu
    have hu₂ : 0 < u / 2 := div_pos (mem_Ioi.mp hu) (by norm_num)
    have hP : 0 < DistinguishedPainleve.besselLaplace μ (u / 2) := by
      rw [hD]
      exact (SymplecticOrthogonal.besselLaplace_analytic_pos μ _ hu₂).2
    change Real.log (besselLimitLaplace μ u) =
      -u + Real.log (DistinguishedPainleve.besselLaplace μ (u / 2))
    rw [besselLimitLaplace_eq_of_ae_summable μ hsum,
      Real.log_mul (Real.exp_ne_zero _) hP.ne', Real.log_exp]
  have hDeriv : HasDerivAt (fun u : ℝ => -u + g (u / 2)) (-1 + deriv g (z / 2) / 2) z := by
    convert ((hasDerivAt_id z).neg).add
      (hG.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).div_const 2)) using 1 <;> first | rfl | ring
  change besselLimitSigma μ z = DistinguishedPainleve.besselSigma a μ (z / 2) - a ^ 2 / 4 - z
  unfold besselLimitSigma DistinguishedPainleve.besselSigma
  rw [he.deriv_eq, hDeriv.deriv, derivWithin_of_mem_nhds (Ici_mem_nhds hz₂)]
  change z * (-1 + deriv g (z / 2) / 2) = a ^ 2 / 4 + z / 2 * deriv g (z / 2) - a ^ 2 / 4 - z
  ring

/-- The exact positive-time consequence of the donor's Bessel Theorem 3.1
for the normalized scalar limit in this paper. -/
theorem besselLimitSigma_analytic_equation_of_theorem3_1
    (h31 : DistinguishedPainleve.Theorem3_1) {a : ℝ} (ha : -1 < a)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : SymplecticOrthogonal.IsBesselLaw a μ) :
    (∀ z > 0, AnalyticAt ℝ (besselLimitSigma μ) z) ∧ SigmaIIIEquation a (besselLimitSigma μ) := by
  let f := DistinguishedPainleve.besselSigma a μ
  have hDonor := ((h31 a ha).2 μ hμ).2.1
  have hAnalytic (z : ℝ) (hz : 0 < z) : AnalyticAt ℝ f z := (hDonor z hz).1
  have hEq := besselLimitSigma_eq_distinguished ha hμ
  have hLoc (z : ℝ) (hz : 0 < z) : besselLimitSigma μ =ᶠ[𝓝 z] halfTimeSigma a f := by
    filter_upwards [Ioi_mem_nhds hz] with u hu
    exact hEq hu
  refine ⟨?_, ?_⟩
  · intro z hz
    have hHalf : AnalyticAt ℝ (fun u : ℝ => u / 2) z := analyticAt_id.div_const
    have hF : AnalyticAt ℝ (halfTimeSigma a f) z :=
      (((hAnalytic (z / 2) (by positivity)).comp_of_eq hHalf rfl).sub analyticAt_const).sub analyticAt_id
    exact hF.congr (hLoc z hz).symm
  · have hEqn : SigmaIIIEquation a (halfTimeSigma a f) :=
      sigmaIIIEquation_of_besselPainleveIII a f hAnalytic fun z hz => (hDonor z hz).2
    intro z hz
    have hJ := hLoc z hz
    have hVal : besselLimitSigma μ z = halfTimeSigma a f z := hEq hz
    rw [hJ.iteratedDeriv_eq 2, hJ.deriv_eq, hVal]
    exact hEqn z hz

end

end PainleveOrthogonalSymplectic
