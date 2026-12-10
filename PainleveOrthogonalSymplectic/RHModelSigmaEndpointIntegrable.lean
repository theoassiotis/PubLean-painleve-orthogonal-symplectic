module

public import PainleveOrthogonalSymplectic.RHModelSigmaAnalytic
public import PainleveOrthogonalSymplectic.FiniteLogJetBridge
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The endpoint identities for the scalar in (10) used in Section 6.1.
The constant at zero is fixed by the actual zero-time model and the
integrable first-derivative majorant also controls the endpoint average. -/

open Filter MeasureTheory Set
open scoped ContDiff Interval Matrix Matrix.Norms.Operator Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private theorem IsModelSigma.eq_model_value {a x : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (hx : 0 < x) {Ψ : ℂ → RHMatrix} {C : RHMatrix}
    (hΨ : ModelRH a x Ψ C) : σ x = rhModelSigmaValue a x C := by
  obtain ⟨Φ, D, hΦ, hD⟩ := hσ x hx
  rw [hΦ.coefficient_unique hΨ] at hD
  exact Complex.ofReal_injective (hD.trans hΨ.sigmaValue_eq.symm)

/-- The cancellation of the two constant terms in (10) at the endpoint. -/
theorem IsModelSigma.tendsto_centered_zero {a : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (ha : -1 < a) :
    Tendsto (fun x => σ x + x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, ε, K, hε, hK, hData, hV, hFTC⟩ := exists_smallTimeModel_v_integral ha
  have hReal : Tendsto (fun x => (rhModelV (C x)).re) (𝓝[>] 0)
      (𝓝 ((1 - 4 * a ^ 2) / 8)) := by
    simpa only [Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp hV)
  have hLim : Tendsto (fun x => (1 - 4 * a ^ 2) / 16 - (rhModelV (C x)).re / 2)
      (𝓝[>] 0) (𝓝 0) := by
    convert tendsto_const_nhds.sub (hReal.div_const 2) using 1
    congr 1
    ring
  apply hLim.congr'
  filter_upwards [Ioc_mem_nhdsGT hε] with x hx
  obtain ⟨Ψ, hΨ⟩ := (hData x hx).1
  rw [hσ.eq_model_value hx.1 hΨ, rhModelSigmaValue]
  ring

/-- The one-sided limit of the actual model scalar is zero. -/
theorem IsModelSigma.tendsto_zero {a : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (ha : -1 < a) : Tendsto σ (𝓝[>] 0) (𝓝 0) := by
  have hId : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [id_eq, add_sub_cancel_right, sub_zero] using (hσ.tendsto_centered_zero ha).sub hId

/-- The actual centered scalar inherits every small-time coefficient jet bound. -/
theorem IsModelSigma.exists_centered_iteratedDeriv_rho_bound {a : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (ha : -1 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |iteratedDeriv k (fun y => σ y + y) x| ≤ K * rho a k x := by
  obtain ⟨C, ε, hε, hCs, hC, hCbound⟩ := exists_smallTimeModel_coefficient_higher_derivatives ha
  let δ := min (ε / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
  have hδ₁ : δ ≤ 1 := min_le_right _ _
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let L : RHMatrix →L[ℝ] ℝ := (-1 / 2 : ℝ) • Complex.reCLM.comp
    ((Complex.I • rhEntryCLM 0 1).restrictScalars ℝ)
  let e : ℝ := (1 - 4 * a ^ 2) / 16
  have h₀ (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) ε) : 0 ≤ x := hx.1.le
  have hSmooth (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) ε) : ContDiffAt ℝ ∞ C x :=
    hCs.contDiffAt (Ioo_mem_nhds hx.1 hx.2)
  have hL := exists_iteratedDeriv_clm_comp_rho_bound L h₀ hSmooth hCbound
  have hBound := exists_iteratedDeriv_const_add_rho_bound e h₀ hL
  refine ⟨δ, hδ, hδ₁, fun k => ?_⟩
  obtain ⟨K, hK, hKbound⟩ := hBound k
  refine ⟨K, hK, fun x hx => ?_⟩
  have hx' : x ∈ Ioo (0 : ℝ) ε := ⟨hx.1, hx.2.trans_lt hδε⟩
  have heq : (fun y => σ y + y) =ᶠ[𝓝 x] fun y => e + L (C y) := by
    filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
    obtain ⟨Ψ, hΨ⟩ := hC y hy
    rw [hσ.eq_model_value hy.1 hΨ, rhModelSigmaValue]
    change -(Complex.I * C y 0 1).re / 2 + (1 - 4 * a ^ 2) / 16 - y + y =
      (1 - 4 * a ^ 2) / 16 + (-1 / 2) * (Complex.I * C y 0 1).re
    ring
  rw [heq.iteratedDeriv_eq k, ← Real.norm_eq_abs]
  exact hKbound x hx'

/-- Every small-time derivative of the scalar in (10) has its stated rho bound. -/
theorem IsModelSigma.exists_iteratedDeriv_rho_bound {a : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (ha : -1 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |iteratedDeriv k σ x| ≤ K * rho a k x := by
  obtain ⟨δ, hδ, hδ₁, hBound⟩ := hσ.exists_centered_iteratedDeriv_rho_bound ha
  let S (x : ℝ) := σ x + x
  refine ⟨δ, hδ, hδ₁, fun k => ?_⟩
  obtain ⟨K, hK, hKbound⟩ := hBound k
  refine ⟨K + 1, by positivity, fun x hx => ?_⟩
  have hS : ContDiffAt ℝ k S x := ((hσ.analyticOnNhd ha x hx.1).add analyticAt_id).contDiffAt
  have heq : σ = S - id := by
    funext y
    simp [S]
  have hi : |iteratedDeriv k (id : ℝ → ℝ) x| ≤ 1 := by
    rw [iteratedDeriv_id]
    split_ifs <;> simp [abs_of_nonneg hx.1.le, hx.2.trans hδ₁]
  calc
    |iteratedDeriv k σ x| = |iteratedDeriv k S x - iteratedDeriv k id x| := by
      nth_rw 1 [heq]
      rw [iteratedDeriv_sub hS contDiffAt_id]
    _ ≤ |iteratedDeriv k S x| + |iteratedDeriv k id x| := abs_sub _ _
    _ ≤ K * rho a k x + 1 := add_le_add (hKbound x hx) hi
    _ ≤ (K + 1) * rho a k x := by linarith [rho_one_le a k hx.1.le]

/-- The jet bounds in the form used directly by the endpoint averaging argument. -/
theorem IsModelSigma.exists_iteratedDeriv_deriv_rho_bound {a : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (ha : -1 < a) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ j : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |iteratedDeriv j (deriv σ) x| ≤ K * rho a (j + 1) x := by
  obtain ⟨δ, hδ, hδ₁, hBound⟩ := hσ.exists_iteratedDeriv_rho_bound ha
  exact ⟨δ, hδ, hδ₁, by simpa only [iteratedDeriv_succ'] using fun j => hBound (j + 1)⟩

private theorem intervalIntegrable_extend_from_zero {f : ℝ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hf : ContinuousOn f (Ioi 0)) (hI : IntervalIntegrable f volume 0 δ)
    {z : ℝ} (hz : 0 < z) : IntervalIntegrable f volume 0 z := by
  by_cases hzδ : z ≤ δ
  · exact hI.mono_set' (by
      rw [uIoc_of_le hz.le, uIoc_of_le hδ.le]
      exact Ioc_subset_Ioc le_rfl hzδ)
  · exact hI.trans ((hf.mono (fun _ hx => hδ.trans_le hx.1)).intervalIntegrable_of_Icc
      (le_of_not_ge hzδ))

/-- For the actual formula (10), the derivative of the centered scalar is
integrable across zero at every positive endpoint and recovers the scalar. -/
theorem IsModelSigma.integral_deriv_centered_eq {a : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (ha : -1 < a) {z : ℝ} (hz : 0 < z) :
    let S := fun x => σ x + x
    IntervalIntegrable (deriv S) volume 0 z ∧ (∫ t in (0 : ℝ)..z, deriv S t) = S z := by
  let S (x : ℝ) := σ x + x
  have hS : AnalyticOnNhd ℝ S (Ioi 0) := fun t ht =>
    (hσ.analyticOnNhd ha t ht).add analyticAt_id
  obtain ⟨δ, hδ, hδ₁, hBound⟩ := hσ.exists_centered_iteratedDeriv_rho_bound ha
  obtain ⟨K, hK, hKB⟩ := hBound 1
  have hBd (x : ℝ) (hx : x ∈ Ioc 0 δ) : |deriv S x| ≤ K * rho a 1 x := by
    simpa only [S, iteratedDeriv_one] using hKB x hx
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt S (deriv S x) x :=
    (hS x hx).differentiableAt.hasDerivAt
  have hEnd := hσ.tendsto_centered_zero ha
  have hLocal := (integral_deriv_sigma_eq ha hδ₁ hK.le hS.differentiableOn hEnd hBd
    (z := δ) ⟨hδ, le_rfl⟩).1
  have hI := intervalIntegrable_extend_from_zero hδ hS.deriv.continuousOn hLocal hz
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz
    (fun x hx => hD x hx.1) hI hEnd
    ((hD z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨hI, by simpa only [sub_zero] using hEq⟩

/-- The endpoint average of the centered scalar in (10) is integrable for
every positive upper endpoint and throughout `a > -1`. -/
theorem IsModelSigma.intervalIntegrable_centered_div {a : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (ha : -1 < a) {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable (fun x => (σ x + x) / x) volume 0 z := by
  let S (x : ℝ) := σ x + x
  have hS : AnalyticOnNhd ℝ S (Ioi 0) := fun t ht =>
    (hσ.analyticOnNhd ha t ht).add analyticAt_id
  have hCont : ContinuousOn (fun x => S x / x) (Ioi 0) :=
    hS.continuousOn.div continuousOn_id (fun _ hx => ne_of_gt hx)
  obtain ⟨δ, hδ, hδ₁, hBound⟩ := hσ.exists_centered_iteratedDeriv_rho_bound ha
  obtain ⟨K, hK, hKB⟩ := hBound 1
  obtain ⟨B, hB, hAvg⟩ := weighted_average_rho_bound ha (j := 1) (k := 0) le_rfl
  have hBd (x : ℝ) (hx : x ∈ Ioc 0 δ) : |S x / x| ≤ (K * B) * rho a 1 x := by
    obtain ⟨_, hAvgBound⟩ := hAvg hK.le hS.deriv.continuousOn
      (fun t ht => by simpa only [S, iteratedDeriv_one] using hKB t ht) x hx
    simp only [pow_zero, one_mul] at hAvgBound
    rw [intervalIntegral.integral_comp_mul_left _ hx.1.ne', mul_zero, mul_one, smul_eq_mul,
      ← div_eq_inv_mul, (hσ.integral_deriv_centered_eq ha hx.1).2] at hAvgBound
    exact hAvgBound
  have hLocal : IntervalIntegrable (fun x => S x / x) volume 0 δ := by
    refine ((intervalIntegrable_rho_one_at_zero ha hδ.le hδ₁).const_mul (K * B)).mono_fun' ?_ ?_
    · rw [uIoc_of_le hδ.le]
      exact (hCont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
    · rw [uIoc_of_le hδ.le]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      simpa only [Real.norm_eq_abs] using hBd x hx
  exact intervalIntegrable_extend_from_zero hδ hCont hLocal hz

/-- The unshifted integrand appearing in the limiting tau representation. -/
theorem IsModelSigma.intervalIntegrable_div {a : ℝ} {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) (ha : -1 < a) {z : ℝ} (hz : 0 < z) :
    IntervalIntegrable (fun x => σ x / x) volume 0 z := by
  apply ((hσ.intervalIntegrable_centered_div ha hz).sub intervalIntegrable_const).congr
  rw [uIoc_of_le hz.le]
  intro x hx
  change (σ x + x) / x - 1 = σ x / x
  rw [add_div, div_self hx.1.ne', add_sub_cancel_right]

end PainleveOrthogonalSymplectic
