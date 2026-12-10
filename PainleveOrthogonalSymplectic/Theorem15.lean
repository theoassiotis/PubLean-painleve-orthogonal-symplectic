import PainleveOrthogonalSymplectic.Theorem13
import PainleveOrthogonalSymplectic.JacobiPainleve
import PainleveOrthogonalSymplectic.SigmaReconstruction
import PainleveOrthogonalSymplectic.MellinIntegrability
import PainleveOrthogonalSymplectic.RHUniqueness
import SymplecticOrthogonal.BesselExistence
import SymplecticOrthogonal.BesselOrderedLaw

/-! Exact conditional assembly of Theorem 1.5.
The remaining hypotheses are the RH coefficient representation and its
identification with the Bessel logarithmic derivative. All scalar analyticity,
Painlevé, reconstruction, uniqueness and complex Mellin assertions are proved
from the checked results imported here. -/

set_option autoImplicit false

open Filter MeasureTheory Set SymplecticOrthogonal
open scoped Topology

namespace PainleveOrthogonalSymplectic

noncomputable section

theorem besselLimitSigma_eq_laplaceLogSigma (ν : ProbabilityMeasure InverseWishart.Omega) :
    besselLimitSigma ν = laplaceLogSigma (limitStatisticLaplace ν) := rfl

/-- Theorem 1.5's complex moment integral follows directly from the finite
Bessel moment and the positive-time sigma identification. No additional
small-time transform estimate is required as a hypothesis. -/
theorem painleveMomentIdentity_of_besselSigma_match {a : ℝ} (ha : -1 < a)
    {σ : ℝ → ℝ}
    (hσ : ∀ ν : ProbabilityMeasure InverseWishart.Omega, IsBesselLaw a ν →
      EqOn σ (besselLimitSigma ν) (Ioi 0)) : PainleveMomentIdentity a σ := by
  intro ν h hν hh
  have hMoment := (jacobiMomentConvergence a 0 ν h ha (by norm_num) hν hh).1
  have hpos : ∀ᵐ ω ∂ν.toMeasure, 0 < limitStatistic ω :=
    ae_of_all _ fun ω => zero_lt_one.trans_le (one_le_limitStatistic ω)
  obtain ⟨hAbs, hMellin, hIdentity⟩ := laplace_moment_identity_of_moment
    (μ := ν.toMeasure) measurable_limitStatistic hpos h (momentOrder h)
    (re_lt_momentOrder h) hMoment
  have hσlog : EqOn σ (laplaceLogSigma (limitStatisticLaplace ν)) (Ioi 0) := by
    rw [← besselLimitSigma_eq_laplaceLogSigma]
    exact hσ ν hν
  have hDeriv : EqOn (iteratedDeriv (momentOrder h) (sigmaTau σ))
      (iteratedDeriv (momentOrder h) (limitStatisticLaplace ν)) (Ioi 0) := by
    intro z hz
    have he : sigmaTau σ =ᶠ[𝓝 z] limitStatisticLaplace ν := by
      filter_upwards [Ioi_mem_nhds hz] with u hu
      exact (limitStatisticLaplace_eq_sigmaTau hσlog hu).2
    exact he.iteratedDeriv_eq _
  refine ⟨hMoment, hMellin.congr_fun (fun z hz => ?_) measurableSet_Ioi, ?_⟩
  · exact congrArg (fun r : ℝ => positiveCpow z ((momentOrder h : ℂ) - h - 1) * (r : ℂ))
      (hDeriv hz).symm
  · change besselMoment ν h = laplaceMoment (limitStatisticLaplace ν) h (momentOrder h) at hIdentity
    refine hIdentity.trans ?_
    unfold laplaceMoment
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    dsimp only
    rw [hDeriv hz]


 
theorem modelRHWellPosed_of_modelSigma (σ : ℝ → ℝ → ℝ)
    (hModel : ∀ a > (-1 : ℝ), IsModelSigma a (σ a)) : ModelRHWellPosed := by
  apply modelRHWellPosed_iff_exists.mpr
  intro a ha x hx
  obtain ⟨Ψ, C, hRH, _⟩ := hModel a ha x hx
  exact ⟨(Ψ, C), hRH⟩


 
theorem theorem1_5For_of_model_match (σ : ℝ → ℝ → ℝ)
    (hModel : ∀ a > (-1 : ℝ), IsModelSigma a (σ a))
    (hMatch : ∀ a > (-1 : ℝ), ∀ ν : ProbabilityMeasure InverseWishart.Omega,
      IsBesselLaw a ν → EqOn (σ a) (besselLimitSigma ν) (Ioi 0)) :
    Theorem1_5For σ := by
  refine ⟨modelRHWellPosed_of_modelSigma σ hModel, fun a ha => ?_⟩
  obtain ⟨ν, hν⟩ := bessel_lawExists a ha
  have hσ := hMatch a ha ν hν
  have hσAn : AnalyticOnNhd ℝ (σ a) (Ioi 0) := by
    intro z hz
    apply (analyticAt_besselLimitSigma ν hz).congr
    filter_upwards [Ioi_mem_nhds hz] with u hu
    exact (hσ hu).symm
  have hσODE : SigmaIIIEquation a (σ a) := by
    intro z hz
    have he : σ a =ᶠ[𝓝 z] besselLimitSigma ν := by
      filter_upwards [Ioi_mem_nhds hz] with u hu
      exact hσ hu
    rw [hσ hz, he.deriv_eq, he.iteratedDeriv_eq 2]
    exact besselLimitSigma_equation ha hν z hz
  have hσlog : EqOn (σ a) (laplaceLogSigma (limitStatisticLaplace ν)) (Ioi 0) := by
    rw [← besselLimitSigma_eq_laplaceLogSigma]
    exact hσ
  exact ⟨hModel a ha, hσAn, hσODE,
    fun z hz => (limitStatisticLaplace_eq_sigmaTau hσlog hz).1,
    painleveMomentIdentity_of_besselSigma_match ha (hMatch a ha)⟩

theorem theorem1_5_of_model_match (σ : ℝ → ℝ → ℝ)
    (hModel : ∀ a > (-1 : ℝ), IsModelSigma a (σ a))
    (hMatch : ∀ a > (-1 : ℝ), ∀ ν : ProbabilityMeasure InverseWishart.Omega,
      IsBesselLaw a ν → EqOn (σ a) (besselLimitSigma ν) (Ioi 0)) : Theorem1_5 :=
  ⟨σ, theorem1_5For_of_model_match σ hModel hMatch⟩

/-- The corrected statistic is a measurable function of the ordered Bessel
points. This equality also fixes the factor in the standard-kernel scaling. -/
theorem limitStatistic_eq_besselPoint_statistic (ω : InverseWishart.Omega) :
    limitStatistic ω = 1 + infinitePowerSum 1 (besselPoint ω) / 2 := by
  unfold limitStatistic standardBesselInverseSum besselPowerSum
  ring

/-- Equality of the ordered Bessel laws makes the entire totalized Laplace
functions independent of the chosen representative. -/
theorem besselLimitLaplace_eq_of_isBesselLaw {a : ℝ} (ha : -1 < a)
    {ν μ : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) (hμ : IsBesselLaw a μ) :
    besselLimitLaplace ν = besselLimitLaplace μ := by
  have he := congrArg ProbabilityMeasure.toMeasure (besselPoint_map_eq_of_isBesselLaw ha hν hμ)
  simp only [ProbabilityMeasure.toMeasure_map] at he
  funext z
  let f (p : ℕ → ℝ) : ℝ := Real.exp (-z * (1 + infinitePowerSum 1 p / 2))
  have hf : Measurable f :=
    (((measurable_infinitePowerSum 1).div_const 2).const_add 1 |>.const_mul (-z)).exp
  unfold besselLimitLaplace laplace
  simp_rw [limitStatistic_eq_besselPoint_statistic]
  calc
    _ = ∫ p, f p ∂ν.toMeasure.map besselPoint :=
      (integral_map measurable_besselPoint.aemeasurable hf.aestronglyMeasurable).symm
    _ = ∫ p, f p ∂μ.toMeasure.map besselPoint := by rw [he]
    _ = _ := integral_map measurable_besselPoint.aemeasurable hf.aestronglyMeasurable

theorem besselLimitSigma_eq_of_isBesselLaw {a : ℝ} (ha : -1 < a)
    {ν μ : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) (hμ : IsBesselLaw a μ) :
    besselLimitSigma ν = besselLimitSigma μ :=
  congrArg (fun L : ℝ → ℝ => fun z => z * deriv (Real.log ∘ L) z)
    (besselLimitLaplace_eq_of_isBesselLaw ha hν hμ)

/-- A canonical scalar sigma, defined by any checked Bessel representative.
The definition outside the admissible parameter range is immaterial. -/
def canonicalBesselSigma (a : ℝ) : ℝ → ℝ :=
  if ha : -1 < a then besselLimitSigma (Classical.choose (bessel_lawExists a ha))
  else fun _ => 0

theorem canonicalBesselSigma_eq {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) :
    canonicalBesselSigma a = besselLimitSigma ν := by
  rw [canonicalBesselSigma, dite_eq_left ha]
  exact besselLimitSigma_eq_of_isBesselLaw ha (Classical.choose_spec (bessel_lawExists a ha)) hν


 
theorem theorem1_5For_canonical_of_modelSigma
    (hModel : ∀ a > (-1 : ℝ), IsModelSigma a (canonicalBesselSigma a)) :
    Theorem1_5For canonicalBesselSigma :=
  theorem1_5For_of_model_match canonicalBesselSigma hModel
    (fun _ ha _ hν _ _ => congrFun (canonicalBesselSigma_eq ha hν) _)

theorem theorem1_5_canonical_of_modelSigma
    (hModel : ∀ a > (-1 : ℝ), IsModelSigma a (canonicalBesselSigma a)) : Theorem1_5 :=
  ⟨canonicalBesselSigma, theorem1_5For_canonical_of_modelSigma hModel⟩

end

end PainleveOrthogonalSymplectic
