import DistinguishedPainleve.Section3BesselAnalytic
import DistinguishedPainleve.Section3BesselEndpoint
import DistinguishedPainleve.Section3BesselFiniteODE
import DistinguishedPainleve.Section3BesselMomentBounds

/-! The passage from the finite equation (91) to (83). The endpoint uses
separate moment input, as in the proof of Theorem 3.1. -/

open Filter MeasureTheory Set
open scoped Topology

namespace DistinguishedPainleve

noncomputable section

/-- The unshifted scaled logarithmic derivative of the limiting Laplace transform. -/
def besselXi (μ : ProbabilityMeasure InverseWishart.Omega) (t : ℝ) : ℝ :=
  t * derivWithin (fun x => Real.log (besselLaplace μ x)) (Ici 0) t

private theorem iteratedDeriv_scaledLogDerivativeWithin_eq (q : ℝ → ℝ) (k : ℕ)
    {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun x => x * derivWithin (fun y => Real.log (q y)) (Ici 0) x) t =
      iteratedDeriv k (fun x => x * deriv (fun y => Real.log (q y)) x) t := by
  apply Filter.EventuallyEq.iteratedDeriv_eq k
  filter_upwards [Ioi_mem_nhds ht] with x hx
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx)]

/-- The logarithmic derivative jets needed in (91) converge at positive time. -/
theorem tendsto_iteratedDeriv_finiteBesselXi {ν : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => iteratedDeriv k (finiteBesselXi (n + 1) ν) t) atTop
      (𝓝 (iteratedDeriv k (besselXi μ) t)) := by
  have h := tendsto_iteratedDeriv_scaledLogDerivative
    (fun n => analyticOnNhd_finiteBesselLaplaceComplex ν hν (Nat.succ_pos n))
    (analyticOnNhd_besselLaplaceComplex μ)
    (tendstoLocallyUniformlyOn_finiteBesselLaplaceComplex hν hμ)
    (fun n x _ => finiteBesselLaplaceComplex_ofReal (n + 1) ν x)
    (fun x _ => besselLaplaceComplex_ofReal μ x)
    (fun n _ hx => finiteBesselLaplace_pos ν hν (Nat.succ_pos n) hx.le)
    (fun _ hx => besselLaplace_pos μ hx.le) k ht
  unfold finiteBesselXi besselXi
  simp only [iteratedDeriv_scaledLogDerivativeWithin_eq _ k ht]
  exact h

/-- The real-analytic conclusion of Theorem 3.1 at positive time. -/
theorem analyticAt_besselSigma {ν : ℝ} (μ : ProbabilityMeasure InverseWishart.Omega)
    {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ (besselSigma ν μ) t := by
  have hC : (t : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using ht
  have hLaplace : AnalyticAt ℝ (besselLaplace μ) t := by
    apply ((analyticOnNhd_besselLaplaceComplex μ) _ hC).re_ofReal.congr
    exact Eventually.of_forall fun x => by
      change (besselLaplaceComplex μ (x : ℂ)).re = _
      rw [besselLaplaceComplex_ofReal, Complex.ofReal_re]
  have hlog : AnalyticAt ℝ (fun x => Real.log (besselLaplace μ x)) t :=
    hLaplace.log (besselLaplace_pos μ ht.le)
  have h : AnalyticAt ℝ (fun x => ν ^ 2 / 4 + x * deriv (fun y => Real.log (besselLaplace μ y)) x) t :=
    analyticAt_const.add (analyticAt_id.mul hlog.deriv)
  apply h.congr
  filter_upwards [Ioi_mem_nhds ht] with x hx
  simp only [besselSigma, derivWithin_of_mem_nhds (Ici_mem_nhds (mem_Ioi.mp hx))]

/-- Taking the three jet limits in (91) and shifting by `ν²/4` gives (83). -/
theorem besselPainleveIII_of_proposition3_2 (h32 : Proposition3_2) {ν : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ)
    {t : ℝ} (ht : 0 < t) : BesselPainleveIII ν (besselSigma ν μ) t := by
  let Q (n : ℕ) := finiteBesselXi (n + 1) ν t
  let P (n : ℕ) := deriv (finiteBesselXi (n + 1) ν) t
  let R (n : ℕ) := deriv (deriv (finiteBesselXi (n + 1) ν)) t
  let q := besselXi μ t
  let p := deriv (besselXi μ) t
  let r := deriv (deriv (besselXi μ)) t
  let e (n : ℕ) : ℝ := (((n + 1 : ℕ) : ℝ))⁻¹
  have hQ : Tendsto Q atTop (𝓝 q) := by
    simpa only [iteratedDeriv_zero, Q, q] using tendsto_iteratedDeriv_finiteBesselXi hν hμ 0 ht
  have hP : Tendsto P atTop (𝓝 p) := by
    simpa only [iteratedDeriv_one, P, p] using tendsto_iteratedDeriv_finiteBesselXi hν hμ 1 ht
  have hR : Tendsto R atTop (𝓝 r) := by
    simpa only [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_zero, R, r] using
      tendsto_iteratedDeriv_finiteBesselXi hν hμ 2 ht
  have hE : Tendsto e atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hleft := (hR.const_mul t).pow 2
  have hright := ((hP.pow 3).const_mul (-4 * t)).add
    (((hQ.const_mul 4).const_add (ν ^ 2)).add (hE.const_mul (4 * t)) |>.mul (hP.pow 2)) |>.add
    (((hE.const_mul 4 |>.mul hQ).const_sub (2 * ν)).mul hP) |>.add_const 1
  simp only [mul_zero, add_zero, zero_mul, sub_zero] at hright
  have hEq : (t * r) ^ 2 = -4 * t * p ^ 3 + (ν ^ 2 + 4 * q) * p ^ 2 + 2 * ν * p + 1 := by
    apply tendsto_nhds_unique hleft
    apply hright.congr
    intro n
    simpa only [e, Q, P, R, div_eq_mul_inv, mul_assoc] using
      (h32 (n + 1) ν t (Nat.succ_pos n) hν ht).symm
  have hSigma : deriv (besselSigma ν μ) = deriv (besselXi μ) :=
    deriv_const_add' (ν ^ 2 / 4)
  simp only [BesselPainleveIII, hSigma]
  change (t * r) ^ 2 = 4 * p ^ 2 * (ν ^ 2 / 4 + q - t * p) + 2 * ν * p + 1
  rw [hEq, besselPainleve_shift_polynomial]

/-- The inverse Bessel point sum, its Painlevé III equation, and the
separate right endpoint conclusions of Theorem 3.1. -/
theorem theorem3_1 : Theorem3_1 := by
  intro ν hν
  refine ⟨exists_besselInversePointLaw ν hν, fun μ hμ => ?_⟩
  refine ⟨ae_summable_alphaPlus_of_isBesselInversePointLaw hν hμ, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨analyticAt_besselSigma μ ht,
      besselPainleveIII_of_proposition3_2 proposition3_2 hν hμ ht⟩
  · intro hν₀
    have hI : Integrable (fun ω => 4 * besselPointSum ω) μ.toMeasure := by
      simpa only [Real.rpow_one] using
        (tendsto_finiteLaguerreInverseMean_rpow hν (p := 1) hμ le_rfl (by linarith)).1
    have h := besselSigma_endpoint_of_integrable (ν := ν) μ hI
    exact ⟨h.1, h.2.1⟩
  · intro hν₁
    let Y (ω : InverseWishart.Omega) : ℝ := 4 * besselPointSum ω
    have hY : Measurable Y := measurable_besselPointSum.const_mul 4
    have hY₂ : Integrable (fun ω => Y ω ^ 2) μ.toMeasure := by
      simpa only [Y, Real.rpow_two] using
        (tendsto_finiteLaguerreInverseMean_rpow hν (p := 2) hμ (by norm_num) (by linarith)).1
    have hI : Integrable Y μ.toMeasure := by
      apply ((integrable_const (1 : ℝ)).add hY₂).mono' hY.aestronglyMeasurable
      exact ae_of_all _ fun ω => by
        have hy : 0 ≤ Y ω := mul_nonneg (by norm_num) (besselPointSum_nonneg ω)
        change ‖Y ω‖ ≤ 1 + Y ω ^ 2
        rw [Real.norm_of_nonneg hy]
        nlinarith [sq_nonneg (Y ω - 1 / 2)]
    have h := (besselSigma_endpoint_of_integrable (ν := ν) μ hI).2.2
    simpa only [integral_four_besselPointSum_eq_one_div_of_limit (by linarith) hμ, neg_div] using h

end

end DistinguishedPainleve
