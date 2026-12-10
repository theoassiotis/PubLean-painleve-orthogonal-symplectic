module

public import PainleveOrthogonalSymplectic.MomentConvergence
import SymplecticOrthogonal.JacobiLaplaceAnalytic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Integration from zero in (7) and (10). A finite inverse first mean is
unnecessary: the negative logarithm of a Laplace transform is increasing,
continuous at zero, and differentiable at strictly positive times. -/

open Filter MeasureTheory Set SymplecticOrthogonal
open scoped Topology

namespace PainleveOrthogonalSymplectic

@[expose] public noncomputable section

/-- The scaled logarithmic derivative of a real Laplace transform. -/
def laplaceLogSigma (L : ℝ → ℝ) (z : ℝ) : ℝ :=
  z * deriv (fun u => Real.log (L u)) z

theorem analyticAt_laplaceLogSigma {L : ℝ → ℝ} {z : ℝ}
    (hL : AnalyticAt ℝ L z) (hpos : 0 < L z) :
    AnalyticAt ℝ (laplaceLogSigma L) z :=
  analyticAt_id.mul (hL.log hpos).deriv

private theorem continuousOn_laplace_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY₀ : 0 ≤ᵐ[μ] Y) : ContinuousOn (laplace μ Y) (Ici 0) := by
  apply continuousOn_of_dominated (bound := fun _ => 1)
  · exact fun u _ => (hY.const_mul (-u)).exp.aestronglyMeasurable
  · intro u hu
    filter_upwards [hY₀] with ω hω
    change ‖Real.exp (-u * Y ω)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hω
  · exact integrable_const _
  · exact ae_of_all _ fun ω => (show Continuous (fun u : ℝ => Real.exp (-u * Y ω)) by
      fun_prop).continuousOn

/-- Reconstruct a normalized transform by integrating its scaled logarithmic derivative.
The integrability assertion holds even when the first moment of the law is infinite. -/
theorem laplace_reconstruct_from_sigma {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY₀ : 0 ≤ᵐ[μ] Y) {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable (fun u => laplaceLogSigma (laplace μ Y) u / u) volume 0 z ∧
    sigmaTau (laplaceLogSigma (laplace μ Y)) z = laplace μ Y z := by
  let L := laplace μ Y
  let F (u : ℝ) := Real.log (L u)
  have hLzero : L 0 = 1 := by simp [L, laplace, measureReal_def]
  have hL (u : ℝ) (hu : 0 < u) : AnalyticAt ℝ L u ∧ 0 < L u :=
    analyticAt_positiveLaplace hY hY₀ hu
  have hLpos (u : ℝ) (hu : 0 ≤ u) : 0 < L u := by
    rcases hu.eq_or_lt with he | hp
    · rw [← he, hLzero]
      norm_num
    · exact (hL u hp).2
  have hFc : ContinuousOn F (Icc 0 z) :=
    ((continuousOn_laplace_nonneg hY hY₀).mono fun _ hu => hu.1).log
      (fun u hu => (hLpos u hu.1).ne')
  have hD (u : ℝ) (hu : 0 < u) : HasDerivAt F (deriv F u) u :=
    ((hL u hu).1.differentiableAt.log (hL u hu).2.ne').hasDerivAt
  have hDneg (u : ℝ) (hu : 0 < u) : 0 ≤ -deriv F u := by
    have hd := iteratedDeriv_laplace hY hY₀ 1 hu
    simp only [iteratedDeriv_one, pow_one, neg_one_mul] at hd
    change 0 ≤ -deriv (fun v => Real.log (L v)) u
    rw [deriv.log (hL u hu).1.differentiableAt (hL u hu).2.ne']
    change 0 ≤ -(deriv (laplace μ Y) u / L u)
    rw [hd, neg_div, neg_neg]
    apply div_nonneg _ (hL u hu).2.le
    apply integral_nonneg_of_ae
    exact hY₀.mono fun ω hω => mul_nonneg (by simpa using hω) (Real.exp_nonneg _)
  have hIntNeg : IntervalIntegrable (fun u => -deriv F u) volume 0 z := by
    apply intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le |>.2
    exact intervalIntegral.integrableOn_deriv_of_nonneg hFc.neg
      (fun u hu => (hD u hu.1).neg) (fun u hu => hDneg u hu.1)
  have hInt : IntervalIntegrable (deriv F) volume 0 z := by
    simpa only [Pi.neg_def, neg_neg] using hIntNeg.neg
  have hσ (u : ℝ) (hu : 0 < u) : deriv F u = laplaceLogSigma L u / u := by
    change _ = (u * deriv F u) / u
    rw [mul_comm, mul_div_cancel_right₀ _ hu.ne']
  refine ⟨hInt.congr (by
    rw [uIoc_of_le hz.le]
    exact fun u hu => hσ u hu.1), ?_⟩
  have he : (∫ u in (0 : ℝ)..z, laplaceLogSigma L u / u) =
      ∫ u in (0 : ℝ)..z, deriv F u :=
    intervalIntegral.integral_congr_Ioo_of_le hz.le fun u hu => (hσ u hu.1).symm
  have hFzero : F 0 = 0 := by simp [F, hLzero]
  rw [sigmaTau, sigmaIntegral, he,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.le hFc (fun u hu => hD u hu.1) hInt,
    hFzero, sub_zero, show F z = Real.log (L z) from rfl, Real.exp_log (hL z hz).2]

/-- Formula (7) when a sigma function agrees with the positive-time log derivative. -/
theorem limitStatisticLaplace_eq_sigmaTau {ν : ProbabilityMeasure InverseWishart.Omega}
    {σ : ℝ → ℝ} (hσ : EqOn σ (laplaceLogSigma (limitStatisticLaplace ν)) (Ioi 0))
    {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable (fun u => σ u / u) volume 0 z ∧
    sigmaTau σ z = limitStatisticLaplace ν z := by
  obtain ⟨hI, hL⟩ := laplace_reconstruct_from_sigma (μ := ν.toMeasure)
    measurable_limitStatistic (ae_of_all _ fun ω => zero_le_one.trans (one_le_limitStatistic ω)) hz
  have hE (u : ℝ) (hu : 0 < u) :
      σ u / u = laplaceLogSigma (limitStatisticLaplace ν) u / u :=
    congrArg (· / u) (hσ hu)
  refine ⟨hI.congr (by rw [uIoc_of_le hz.le]; exact fun u hu => (hE u hu.1).symm), ?_⟩
  rw [show sigmaTau σ z = sigmaTau (laplaceLogSigma (limitStatisticLaplace ν)) z by
    unfold sigmaTau sigmaIntegral
    congr 1
    exact intervalIntegral.integral_congr_Ioo_of_le hz.le fun u hu => hE u hu.1]
  exact hL

/-- Theorem 1.5's moment integral from the positive-time sigma identification,
the small-time derivative estimate and the Section 5 distributional limit. -/
theorem painleveMomentIdentity_of_logSigma (hConv : Proposition1_11) {a : ℝ} (ha : -1 < a)
    {σ : ℝ → ℝ}
    (hσ : ∀ ν : ProbabilityMeasure InverseWishart.Omega, IsBesselLaw a ν →
      EqOn σ (laplaceLogSigma (limitStatisticLaplace ν)) (Ioi 0))
    (hSmall : ∀ h : ℂ, h.re < a + 1 → ∃ δ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (0 : ℝ),
      ∀ᶠ N in atTop, ∀ z ∈ Ioc 0 δ,
        |iteratedDeriv (momentOrder h) (jacobiStatisticLaplace N a 0) z| ≤
          C * rho a (momentOrder h) z) :
    PainleveMomentIdentity a σ := by
  intro ν h hν hh
  obtain ⟨δ, hδ, C, hC, hD⟩ := hSmall h hh
  obtain ⟨hI, _, hM, hm⟩ := jacobiMoment_tendsto_of_small_time_bound hConv ha
    (show -1 < (0 : ℝ) by norm_num) hν hh hδ.1 hδ.2 hC hD
  have hDeriv : EqOn (iteratedDeriv (momentOrder h) (sigmaTau σ))
      (iteratedDeriv (momentOrder h) (limitStatisticLaplace ν)) (Ioi 0) := by
    intro z hz
    have he : sigmaTau σ =ᶠ[𝓝 z] limitStatisticLaplace ν := by
      filter_upwards [Ioi_mem_nhds hz] with u hu
      exact (limitStatisticLaplace_eq_sigmaTau (hσ ν hν) hu).2
    exact he.iteratedDeriv_eq _
  refine ⟨hI, hM.congr_fun (fun z hz => ?_) measurableSet_Ioi, hm.trans ?_⟩
  · simp only [mellinJet, hDeriv hz]
  · unfold laplaceMoment
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro z hz
    simp only [hDeriv hz]

end
end PainleveOrthogonalSymplectic
