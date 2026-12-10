import PainleveOrthogonalSymplectic.JacobiFIKIdentity
import PainleveOrthogonalSymplectic.LaplaceSigmaDerivative
import PainleveOrthogonalSymplectic.RHModelSigmaEndpointIntegrable
import Mathlib.Tactic

/-! Section 6.1's finite-rank correction as the exact difference of the
scaled logarithmic derivatives. The endpoint decomposition is valid for
all positive ranks, including those outside a uniform asymptotic range. -/

open Filter MeasureTheory Set SymplecticOrthogonal
open scoped Topology

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem jacobiHalfStatistic_eq_scaled {N : ℕ} (x : Fin N → ℝ) :
    jacobiInverseSum x / 2 = (2 * (N : ℝ) ^ 2)⁻¹ * finitePowerSum 1 x := by
  simp only [jacobiInverseSum, scaledJacobiPowerSum_eq, Nat.mul_one, div_eq_mul_inv, mul_inv_rev]
  ring

private theorem measurable_jacobiHalfStatistic (N : ℕ) :
    Measurable (fun x : Fin N → ℝ => jacobiInverseSum x / 2) := by
  simp only [jacobiHalfStatistic_eq_scaled]
  exact (measurable_finitePowerSum N 1).const_mul _

private theorem ae_nonneg_jacobiHalfStatistic (N : ℕ) (a b : ℝ) :
    ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ jacobiInverseSum x / 2 := by
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  rw [jacobiHalfStatistic_eq_scaled]
  exact mul_nonneg (by positivity) (nonneg_finitePowerSum 1 x fun i => (hx.2 i).le)

theorem analyticAt_jacobiLaplaceAtHalf (N : ℕ) {a b x : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hx : 0 < x) :
    AnalyticAt ℝ (jacobiLaplaceAtHalf N a b) x ∧ 0 < jacobiLaplaceAtHalf N a b x := by
  let _ := jacobi_isProbability N a b ha hb
  exact analyticAt_positiveLaplace (measurable_jacobiHalfStatistic N) (ae_nonneg_jacobiHalfStatistic N a b) hx

/-- The finite logarithmic derivative in the moment integral uses the same
sigma function as (161), at the precise time `x/(2N²)`. -/
theorem laplaceLogSigma_jacobiLaplaceAtHalf_eq (N : ℕ) (hN : 0 < N) {a b x : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hx : 0 < x) :
    laplaceLogSigma (jacobiLaplaceAtHalf N a b) x = jacobiSigma N a b (x / (2 * (N : ℝ) ^ 2)) := by
  let _ := jacobi_isProbability N a b ha hb
  let c : ℝ := 2 * (N : ℝ) ^ 2
  let F := laplace (jacobiLaw N a b) (finitePowerSum 1)
  let L := jacobiLaplaceAtHalf N a b
  have hc : 0 < c := by dsimp [c]; positivity
  have hEq (y : ℝ) : L y = F (y / c) := by
    unfold L F jacobiLaplaceAtHalf laplace
    apply integral_congr_ae
    filter_upwards with ω
    rw [jacobiHalfStatistic_eq_scaled]
    congr 1
    simp only [div_eq_mul_inv, neg_mul, neg_inj, c]
    ring
  have hYA : ∀ᵐ ω ∂jacobiLaw N a b, 0 ≤ finitePowerSum 1 ω :=
    (ae_jacobiLaw_strictMono_pos N a b).mono fun ω hω => nonneg_finitePowerSum 1 ω (fun i => (hω.2 i).le)
  have hAnalytic : AnalyticAt ℝ F (x / c) ∧ 0 < F (x / c) :=
    analyticAt_positiveLaplace (measurable_finitePowerSum N 1) hYA (div_pos hx hc)
  have hD := ((hAnalytic.1.log hAnalytic.2).differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id' x).div_const c))
  have hLog : (fun y => Real.log (L y)) = fun y => Real.log (F (y / c)) := by
    funext y
    rw [hEq]
  change x * deriv (fun y => Real.log (L y)) x =
    (x / c) * deriv (fun y => Real.log (F y)) (x / c)
  rw [hLog, show deriv (fun y => Real.log (F (y / c))) x = _ from hD.deriv]
  ring

/-- Exact normalisation of the correction in (172). -/
def finiteJacobiRHSigmaCorrection (σ : ℝ → ℝ) (N : ℕ) (a b : ℝ) : ℝ → ℝ :=
  fun x => deriv (laplaceLogSigma (jacobiLaplaceAtHalf N a b)) x - deriv (fun y => σ y + y) x

theorem finiteJacobiRHSigmaCorrection_eq_fik {σ : ℝ → ℝ} {a b x : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hx : 0 < x) (n : ℕ) :
    let c : ℝ := 2 * ((n + 1 : ℕ) : ℝ) ^ 2
    let t := x / c
    let ht : 0 ≤ t := by dsimp [t, c]; positivity
    (finiteJacobiRHSigmaCorrection σ (n + 1) a b x : ℂ) =
      (-(2 * ((n + 1 : ℕ) : ℂ) + (a : ℂ) + (b : ℂ)) *
        (jacobiFIKMatrix ha hb ht n 0 0 1 * jacobiFIKMatrix ha hb ht n 0 1 0) -
        ((n + 1 : ℕ) : ℂ)) / (c : ℂ) - ((deriv (fun y => σ y + y) x : ℝ) : ℂ) := by
  dsimp only
  let c : ℝ := 2 * ((n + 1 : ℕ) : ℝ) ^ 2
  have hNear : (laplaceLogSigma (jacobiLaplaceAtHalf (n + 1) a b)) =ᶠ[𝓝 x]
      (fun y => jacobiSigma (n + 1) a b (y / c)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact laplaceLogSigma_jacobiLaplaceAtHalf_eq (n + 1) (Nat.succ_pos n) ha hb hy
  rw [finiteJacobiRHSigmaCorrection, Complex.ofReal_sub, hNear.deriv_eq]
  rw [show ((deriv (fun y => jacobiSigma (n + 1) a b (y / c)) x : ℝ) : ℂ) = _ from
    jacobiSigma_standardTime_deriv_eq_fik ha hb hx n]

theorem analyticAt_finiteJacobiRHSigmaCorrection {σ : ℝ → ℝ} {a b x : ℝ} (N : ℕ)
    (ha : -1 < a) (hb : -1 < b) (hx : 0 < x) (hσ : AnalyticAt ℝ σ x) :
    AnalyticAt ℝ (finiteJacobiRHSigmaCorrection σ N a b) x := by
  obtain ⟨hL, hpos⟩ := analyticAt_jacobiLaplaceAtHalf N ha hb hx
  exact (analyticAt_laplaceLogSigma hL hpos).deriv.sub (hσ.add analyticAt_id).deriv

/-- Exact integrated representation for every finite rank. The two model
endpoint hypotheses follow from the small-time model coefficient bounds. -/
theorem jacobiLaplaceAtHalf_eq_of_finiteJacobiRHSigmaCorrection {σ : ℝ → ℝ} {a b z : ℝ} (N : ℕ)
    (ha : -1 < a) (hb : -1 < b) (hz : 0 < z)
    (hSI : IntervalIntegrable (fun x => (σ x + x) / x) volume 0 z)
    (hSD : ∀ w ∈ Ioc 0 z, IntervalIntegrable (deriv (fun x => σ x + x)) volume 0 w ∧
      (∫ t in (0 : ℝ)..w, deriv (fun x => σ x + x) t) = σ w + w) :
    let f := finiteJacobiRHSigmaCorrection σ N a b
    IntervalIntegrable f volume 0 z ∧
      IntervalIntegrable (fun x => (∫ t in (0 : ℝ)..x, f t) / x) volume 0 z ∧
      jacobiLaplaceAtHalf N a b z =
        Real.exp (∫ x in (0 : ℝ)..z, (σ x + x) / x) *
        Real.exp (∫ x in (0 : ℝ)..z, (∫ t in (0 : ℝ)..x, f t) / x) := by
  let _ := jacobi_isProbability N a b ha hb
  let G := laplaceLogSigma (jacobiLaplaceAtHalf N a b)
  let S : ℝ → ℝ := fun u => σ u + u
  let f := finiteJacobiRHSigmaCorrection σ N a b
  have hGL (u : ℝ) (hu : 0 < u) : IntervalIntegrable (deriv G) volume 0 u ∧
      (∫ v in (0 : ℝ)..u, deriv G v) = G u :=
    laplaceLogSigma_integral_deriv (measurable_jacobiHalfStatistic N) (ae_nonneg_jacobiHalfStatistic N a b) hu
  have hPrimitive (u : ℝ) (hu : u ∈ Ioc 0 z) :
      (∫ t in (0 : ℝ)..u, f t) = G u - S u := by
    change (∫ t in (0 : ℝ)..u, deriv G t - deriv S t) = _
    rw [intervalIntegral.integral_sub (hGL u hu.1).1 (hSD u hu).1, (hGL u hu.1).2, (hSD u hu).2]
  obtain ⟨hGI, hL⟩ := laplace_reconstruct_from_sigma (measurable_jacobiHalfStatistic N)
    (ae_nonneg_jacobiHalfStatistic N a b) hz
  change IntervalIntegrable (fun x => G x / x) volume 0 z at hGI
  have hGrad (u : ℝ) (hu : u ∈ Ioc 0 z) :
      (∫ t in (0 : ℝ)..u, f t) / u = G u / u - S u / u := by
    rw [hPrimitive u hu, sub_div]
  have hInt : IntervalIntegrable (fun x => (∫ t in (0 : ℝ)..x, f t) / x) volume 0 z :=
    (hGI.sub hSI).congr (by
      rw [uIoc_of_le hz.le]
      exact fun u hu => (hGrad u hu).symm)
  refine ⟨(hGL z hz).1.sub (hSD z ⟨hz, le_rfl⟩).1, hInt, ?_⟩
  have hI : (∫ x in (0 : ℝ)..z, (∫ t in (0 : ℝ)..x, f t) / x) =
      (∫ x in (0 : ℝ)..z, G x / x) - (∫ x in (0 : ℝ)..z, S x / x) := by
    rw [← intervalIntegral.integral_sub hGI hSI]
    exact intervalIntegral.integral_congr_Ioo_of_le hz.le fun u hu => hGrad u ⟨hu.1, hu.2.le⟩
  change jacobiLaplaceAtHalf N a b z = Real.exp (∫ x in (0 : ℝ)..z, S x / x) * _
  change Real.exp (∫ x in (0 : ℝ)..z, G x / x) = jacobiLaplaceAtHalf N a b z at hL
  rw [← hL, hI, ← Real.exp_add]
  congr 1
  ring

/-- The canonical RH correction satisfies every exact representation and
regularity clause of Proposition 1.8 once its uniform derivative bound is
proved. Finite exceptional ranks require no asymptotic estimate. -/
theorem proposition1_8_of_finiteJacobiRHSigmaCorrection_bounds {σ : ℝ → ℝ → ℝ}
    (hModel : ∀ a > (-1 : ℝ), IsModelSigma a (σ a))
    (hBound : ∀ a > (-1 : ℝ), ∃ N₀ : ℕ, 0 < N₀ ∧ ∃ δ : ℕ → ℝ,
      (∀ j, δ j ∈ Ioo 0 1) ∧ ∀ b > (-1 : ℝ), ∀ j : ℕ, ∃ C > (0 : ℝ),
        ∀ N ≥ N₀, ∀ x ∈ Ioc 0 (δ j),
          |iteratedDeriv j (finiteJacobiRHSigmaCorrection (σ a) N a b) x| ≤
            C * (rho a (j + 1) x / (N : ℝ)) * (1 + 1 / (N : ℝ))) : Proposition1_8 σ := by
  intro a ha
  obtain ⟨N₀, hN₀, δ, hδ, hB⟩ := hBound a ha
  refine ⟨N₀, hN₀, δ, hδ, fun b hb => ⟨fun N => finiteJacobiRHSigmaCorrection (σ a) N a b, ?_, ?_, hB b hb⟩⟩
  · intro N _ z hz
    obtain ⟨hI, hII, hL⟩ := jacobiLaplaceAtHalf_eq_of_finiteJacobiRHSigmaCorrection N ha hb hz
      ((hModel a ha).intervalIntegrable_centered_div ha hz)
      (fun u hu => (hModel a ha).integral_deriv_centered_eq ha hu.1)
    exact ⟨hI, hII, (hModel a ha).intervalIntegrable_centered_div ha hz, hL⟩
  · intro N _ x hx
    exact (analyticAt_finiteJacobiRHSigmaCorrection N ha hb hx
      ((hModel a ha).analyticOnNhd ha x hx)).contDiffAt.contDiffWithinAt

end
end PainleveOrthogonalSymplectic
