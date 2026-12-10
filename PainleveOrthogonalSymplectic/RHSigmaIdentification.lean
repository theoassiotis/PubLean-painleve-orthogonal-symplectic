import PainleveOrthogonalSymplectic.FiniteLogJetBridge
import PainleveOrthogonalSymplectic.RHLaxEstimates
import PainleveOrthogonalSymplectic.Theorem15

/-! The identification in Section 6.3 through the finite-rank representation.
The order-zero correction estimate suffices for the identification. Its integrable
majorant at zero and positive-time Laplace convergence give a local equality.
Real analyticity then extends the equality to every positive time. -/

set_option autoImplicit false

open Filter MeasureTheory Set SymplecticOrthogonal
open scoped Topology

namespace PainleveOrthogonalSymplectic

noncomputable section

theorem tendsto_jacobi_laplaceLogSigma {a b z : ℝ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) (hz : 0 < z) :
    Tendsto (fun N => laplaceLogSigma (jacobiStatisticLaplace N a b) z) atTop
      (𝓝 (besselLimitSigma ν z)) := by
  let F (N : ℕ) := jacobiStatisticLaplace N a b
  let G := limitStatisticLaplace ν
  let _ : ∀ N, IsProbabilityMeasure (jacobiLaw N a b) :=
    fun N => jacobi_isProbability N a b ha hb
  have hF (N : ℕ) : AnalyticAt ℝ (F N) z ∧ 0 < F N z :=
    analyticAt_positiveLaplace (measurable_jacobiStatistic N)
      ((ae_one_le_jacobiStatistic N a b).mono fun _ hx => zero_le_one.trans hx) hz
  have hG : AnalyticAt ℝ G z ∧ 0 < G z :=
    analyticAt_positiveLaplace measurable_limitStatistic
      (ae_of_all _ fun ω => zero_le_one.trans (one_le_limitStatistic ω)) hz
  have hJets (k : ℕ) : Tendsto (fun N => iteratedDeriv k (F N) z) atTop
      (𝓝 (iteratedDeriv k G z)) :=
    tendsto_iteratedDeriv_laplace_of_weak (μ := fun N => jacobiLaw N a b)
      (Y := fun N => @jacobiStatistic N) (X := limitStatistic)
      measurable_jacobiStatistic measurable_limitStatistic
      (fun N => ae_one_le_jacobiStatistic N a b) (ae_of_all _ one_le_limitStatistic)
      (jacobiStatistic_weak_of_proposition1_11 proposition1_11 ha hb hν) k hz
  have h0 : Tendsto (fun N => F N z) atTop (𝓝 (G z)) := by
    simpa only [iteratedDeriv_zero] using hJets 0
  have h1 : Tendsto (fun N => deriv (F N) z) atTop (𝓝 (deriv G z)) := by
    simpa only [iteratedDeriv_one] using hJets 1
  rw [besselLimitSigma_eq_laplaceLogSigma]
  change Tendsto (fun N => laplaceLogSigma (F N) z) atTop (𝓝 (laplaceLogSigma G z))
  have hEqN (N : ℕ) : laplaceLogSigma (F N) z = z * (deriv (F N) z / F N z) := by
    rw [laplaceLogSigma, deriv.log (hF N).1.differentiableAt (hF N).2.ne']
  have hEq : laplaceLogSigma G z = z * (deriv G z / G z) := by
    rw [laplaceLogSigma, deriv.log hG.1.differentiableAt hG.2.ne']
  simp only [hEqN, hEq]
  exact (h1.div h0 hG.2.ne').const_mul z

private theorem tendsto_correction_integral_zero {a δ z C : ℝ} {N₀ : ℕ}
    {correction : ℕ → ℝ → ℝ} (ha : -1 < a) (hδ : δ ≤ 1) (hz : z ∈ Ioc 0 δ)
    (hI : ∀ N ≥ N₀, IntervalIntegrable (correction N) volume 0 z)
    (hBound : ∀ N ≥ N₀, ∀ x ∈ Ioc 0 δ,
      |correction N x| ≤ C * (rho a 1 x / (N : ℝ)) * (1 + 1 / (N : ℝ))) :
    Tendsto (fun N => ∫ x in (0 : ℝ)..z, correction N x) atTop (𝓝 0) := by
  let K (N : ℕ) := C * (1 / (N : ℝ)) * (1 + 1 / (N : ℝ))
  let R := ∫ x in (0 : ℝ)..z, rho a 1 x
  have hρ := intervalIntegrable_rho_one ha hz.1.le (hz.2.trans hδ)
  have hInv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0)).comp
        tendsto_natCast_atTop_atTop
  have hK : Tendsto K atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero, K] using
      (hInv.const_mul C).mul (hInv.const_add 1)
  have hKR : Tendsto (fun N => K N * R) atTop (𝓝 0) := by
    simpa only [zero_mul] using hK.mul_const R
  have hEst : ∀ᶠ N in atTop, ‖∫ x in (0 : ℝ)..z, correction N x‖ ≤ K N * R := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    refine (intervalIntegral.norm_integral_le_integral_norm hz.1.le).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on_of_le_Ioo hz.1.le (hI N hN).norm (hρ.const_mul _)
    intro x hx
    have h := hBound N hN x ⟨hx.1, hx.2.le.trans hz.2⟩
    rw [Real.norm_eq_abs]
    convert h using 1
    unfold K
    simp only [div_eq_mul_inv, one_mul]
    ring
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_zero_right]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hKR
    (Eventually.of_forall fun _ => norm_nonneg _) hEst

/-- Proposition 1.8 identifies any analytic reference sigma with the positive-time
Bessel logarithmic derivative throughout the paper's parameter range. -/
theorem eqOn_besselLimitSigma_of_proposition1_8 {σ : ℝ → ℝ → ℝ}
    (hProp : Proposition1_8 σ) {a : ℝ} (ha : -1 < a)
    (hσ : AnalyticOnNhd ℝ (σ a) (Ioi 0))
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) :
    EqOn (σ a) (besselLimitSigma ν) (Ioi 0) := by
  obtain ⟨N₀, hN₀, δ, hδ, hCorr⟩ := hProp a ha
  obtain ⟨f, hRep, hSmooth, hC⟩ := hCorr 0 (by norm_num)
  obtain ⟨C, _, hBound⟩ := hC 0
  have hBound' : ∀ N ≥ N₀, ∀ x ∈ Ioc 0 (δ 0),
      |f N x| ≤ C * (rho a 1 x / (N : ℝ)) * (1 + 1 / (N : ℝ)) := by
    simpa only [iteratedDeriv_zero, zero_add] using hBound
  have hSmall (z : ℝ) (hz : z ∈ Ioc 0 (δ 0)) : σ a z = besselLimitSigma ν z := by
    have hI (N : ℕ) (hN : N₀ ≤ N) := (hRep N (hN₀.trans_le hN) z hz.1).1
    have hIntegral := tendsto_correction_integral_zero ha (hδ 0).2.le hz hI hBound'
    have hFromRep : Tendsto (fun N => laplaceLogSigma (jacobiStatisticLaplace N a 0) z)
        atTop (𝓝 (σ a z)) := by
      have hAdd : Tendsto (fun N => σ a z + ∫ x in (0 : ℝ)..z, f N x) atTop (𝓝 (σ a z)) := by
        simpa only [add_zero] using hIntegral.const_add (σ a z)
      refine hAdd.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hData u hu := hRep N (hN₀.trans_le hN) u hu
      have hD := hasDerivAt_log_of_finite_representation (L := jacobiStatisticLaplace N a 0)
        (hσ.continuousOn) (hSmooth N hN).continuousOn
        (fun u hu => ⟨(hData u hu).1, (hData u hu).2.1, (hData u hu).2.2.1⟩)
        (fun u hu => by
          rw [jacobiStatisticLaplace_eq_exp_mul_half, (hData u hu).2.2.2, mul_assoc]) hz.1
      rw [laplaceLogSigma, hD.deriv]
      field_simp [hz.1.ne']
    exact tendsto_nhds_unique hFromRep (tendsto_jacobi_laplaceLogSigma ha (by norm_num) hν hz.1)
  have hmid : δ 0 / 2 ∈ Ioo 0 (δ 0) := ⟨by linarith [(hδ 0).1], by linarith [(hδ 0).1]⟩
  refine hσ.eqOn_of_preconnected_of_eventuallyEq (fun z hz => analyticAt_besselLimitSigma ν hz)
    (convex_Ioi _).isPreconnected hmid.1 ?_
  filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with z hz
  exact hSmall z ⟨hz.1, hz.2.le⟩


 
theorem theorem1_5For_of_model_proposition1_8 {σ : ℝ → ℝ → ℝ}
    (hModel : ∀ a > (-1 : ℝ), IsModelSigma a (σ a))
    (hσ : ∀ a > (-1 : ℝ), AnalyticOnNhd ℝ (σ a) (Ioi 0))
    (hProp : Proposition1_8 σ) : Theorem1_5For σ :=
  theorem1_5For_of_model_match σ hModel
    (fun a ha _ hν => eqOn_besselLimitSigma_of_proposition1_8 hProp ha (hσ a ha) hν)

/-- Section 6's path to both group statements of Theorem 1.3. The reference
derivative hypotheses refer to the actual positive-time function. -/
theorem group_theorem1_3_of_proposition1_8 {σ : ℝ → ℝ → ℝ}
    (hP : Proposition1_8 σ)
    (hσ : ∀ a > (-1 : ℝ), ContDiffOn ℝ ⊤ (σ a) (Ioi 0))
    (hZero : ∀ a > (-1 : ℝ), Tendsto (σ a) (𝓝[>] 0) (𝓝 0))
    (hRef : ∀ a > (-1 : ℝ), ∀ j, ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Ioc 0 δ, |iteratedDeriv j (deriv (σ a)) x| ≤ C * rho a (j + 1) x) :
    USpTheorem1_3 ∧ SOTheorem1_3 := by
  have hConv : JacobiMomentConvergence := fun a b ν h ha hb hν hh => by
    obtain ⟨hIn, hLimit, _, _⟩ := jacobiMoment_tendsto_of_proposition1_8 hP proposition1_11
      ha hb (hσ a ha) (hZero a ha) (hRef a ha) hν hh
    exact ⟨hIn, hLimit⟩
  exact ⟨usp_theorem1_3_of_jacobiMomentConvergence hConv, so_theorem1_3_of_jacobiMomentConvergence hConv⟩

end
end PainleveOrthogonalSymplectic
