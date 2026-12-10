module

public import SymplecticOrthogonal.BesselLaplaceRightDerivatives

import SymplecticOrthogonal.BesselKernelFirstMean
import SymplecticOrthogonal.JacobiFirstMean
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Moments.Basic

/-! Recover the normalized Laplace transforms from their sigma functions. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem continuousOn_exp_neg_mul_weight_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p w : X → ℝ} (hp : Measurable p) (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hw : Integrable w μ) :
    ContinuousOn (fun t => ∫ x, Real.exp (-t * p x) * w x ∂μ) (Ici 0) := by
  apply continuousOn_of_dominated (bound := fun x => ‖w x‖)
  · exact fun u _ => ((hp.const_mul (-u)).exp).aestronglyMeasurable.mul hw.aestronglyMeasurable
  · exact fun u hu => hp₀.mono fun _ hx => norm_exp_neg_mul_weight_le hx hu
  · exact hw.norm
  · exact ae_of_all _ fun x => (show Continuous (fun u : ℝ => Real.exp (-u * p x) * w x) by
      fun_prop).continuousOn

private theorem exp_integral_sigma_eq_laplace {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {p : X → ℝ}
    (hp : Measurable p) (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x) (hpI : Integrable p μ)
    {t : ℝ} (ht : 0 ≤ t) :
    let F := fun u => ∫ x, Real.exp (-u * p x) ∂μ
    Real.exp (∫ u in 0..t, (u * deriv (fun v => Real.log (F v)) u) / u) = F t := by
  let F (u : ℝ) := ∫ x, Real.exp (-u * p x) ∂μ
  let G (u : ℝ) := ∫ x, Real.exp (-u * p x) * (-p x) ∂μ
  have hF₀ : F 0 = 1 := by simp [F]
  have hFc : ContinuousOn F (Ici 0) := by
    simpa only [mul_one] using continuousOn_exp_neg_mul_weight_integral hp hp₀
      (integrable_const (1 : ℝ))
  have hGc : ContinuousOn G (Ici 0) :=
    continuousOn_exp_neg_mul_weight_integral hp hp₀ hpI.neg
  have hpos (u : ℝ) (hu : 0 ≤ u) : 0 < F u := by
    have hI := integrable_exp_neg_mul_weight hp hp₀ (integrable_const (1 : ℝ)) hu
    simp only [mul_one] at hI
    have hm := mgf_pos (X := fun x => -p x) (t := u)
      (by simpa only [mul_neg, neg_mul] using hI)
    simpa only [mgf, mul_neg, ← neg_mul, F] using hm
  have hsub : Icc 0 t ⊆ Ici (0 : ℝ) := fun _ hu => hu.1
  have hc : ContinuousOn (fun u => Real.log (F u)) (Icc 0 t) :=
    (hFc.mono hsub).log fun u hu => (hpos u hu.1).ne'
  have hD (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun v => Real.log (F v)) (G u / F u) u := by
    have hNeg : Integrable (fun x => -p x) μ := hpI.neg
    have hNegOne : Integrable (fun x => -p x * (1 : ℝ)) μ := by
      simpa only [mul_one] using hNeg
    have h0 := hasDerivWithinAt_exp_neg_mul_weight_integral hp hp₀
      (integrable_const (1 : ℝ)) hNegOne hu.le
    have h1 : HasDerivAt F (G u) u := by
      simpa only [mul_one, F, G] using h0.hasDerivAt (Ici_mem_nhds hu)
    exact h1.log (hpos u hu.le).ne'
  have hQuot : ContinuousOn (fun u => G u / F u) (Icc 0 t) :=
    (hGc.mono hsub).div (hFc.mono hsub) fun u hu => (hpos u hu.1).ne'
  have hInt : IntervalIntegrable (fun u => G u / F u) volume 0 t :=
    ContinuousOn.intervalIntegrable_of_Icc ht hQuot
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hc
    (fun u hu => hD u hu.1) hInt
  change Real.exp (∫ u in 0..t, (u * deriv (fun v => Real.log (F v)) u) / u) = F t
  have he :
      (∫ u in 0..t, (u * deriv (fun v => Real.log (F v)) u) / u) = ∫ u in 0..t, G u / F u := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro u hu
    change u * deriv (fun v => Real.log (F v)) u / u = G u / F u
    rw [(hD u hu.1).deriv, mul_comm, mul_div_cancel_right₀ _ hu.1.ne']
  rw [he, h, hF₀, Real.log_one, sub_zero, Real.exp_log (hpos t ht)]

/-- The Bessel transform appearing in (6) is the exponential integral of
the sigma function of (5), with value one at zero. -/
theorem besselLaplace_eq_exp_integral_sigma {a : ℝ} (ha : 0 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    {t : ℝ} (ht : 0 ≤ t) :
    besselLaplace ν t = Real.exp (∫ u in 0..t, besselSigma ν u / u) := by
  have hpI : Integrable (besselPowerSum 1) ν.toMeasure := by
    apply integrable_toReal_of_lintegral_ne_top
      (((measurable_infinitePowerSumENNReal 1).comp measurable_besselPoint).aemeasurable)
    change (∫⁻ ω, infinitePowerSumENNReal 1 (besselPoint ω) ∂ν.toMeasure) ≠ ∞
    rw [bessel_firstInverseMean a ν ha hν]
    exact ENNReal.ofReal_ne_top
  have he :
      (∫ u in 0..t, besselSigma ν u / u) =
        ∫ u in 0..t, (u * deriv (fun v => Real.log (besselLaplace ν v)) u) / u := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht
    intro u hu
    have hu₀ : 0 < u := hu.1
    change besselSigma ν u / u =
      (u * deriv (fun v => Real.log (besselLaplace ν v)) u) / u
    rw [besselSigma, derivWithin_of_mem_nhds (Ici_mem_nhds hu₀)]
  rw [he]
  exact (exp_integral_sigma_eq_laplace (measurable_besselPowerSum 1)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) hpI ht).symm

/-- The unscaled Jacobi transform in (8) is reconstructed by the same
integral, on the real parameter range with a finite inverse first mean. -/
theorem jacobiUnscaledLaplace_eq_exp_integral_sigma (N : ℕ) {a b t : ℝ}
    (ha : 0 < a) (hb : -1 < b) (ht : 0 ≤ t) :
    (∫ x, Real.exp (-t * finitePowerSum 1 x) ∂jacobiLaw N a b) =
      Real.exp (∫ u in 0..t, jacobiSigma N a b u / u) := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b (by linarith) hb
  have hp₀ : ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ finitePowerSum 1 x :=
    (ae_jacobiLaw_strictMono_pos N a b).mono fun x hx =>
      nonneg_finitePowerSum 1 x fun i => (hx.2 i).le
  exact (exp_integral_sigma_eq_laplace (measurable_finitePowerSum N 1) hp₀
    (jacobi_firstInverseMean N a b ha hb).1 ht).symm

end SymplecticOrthogonal
