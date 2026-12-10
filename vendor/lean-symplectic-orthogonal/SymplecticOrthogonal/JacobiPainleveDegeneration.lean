import SymplecticOrthogonal.JacobiLaplaceAnalytic
import SymplecticOrthogonal.JacobiPainlevePortfolio
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! The finite Jacobi sigma-PV equation degenerates to sigma-PIII′ under
Jacobi hard-edge scaling. -/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

namespace SymplecticOrthogonal

private def logLaplaceSigma (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * deriv (fun u => Real.log (F u)) t

private def laplaceRatio (F : ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ := iteratedDeriv m F t / F t

private def sigmaSlope (t A B : ℝ) : ℝ := A + t * (B - A ^ 2)

private def sigmaCurvature (t A B C : ℝ) : ℝ :=
  2 * (B - A ^ 2) + t * (C - B * A - 2 * A * (B - A ^ 2))

private theorem logLaplaceSigma_eq {F : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ F t)
    (hpos : 0 < F t) : logLaplaceSigma F t = t * laplaceRatio F 1 t := by
  simp only [logLaplaceSigma, deriv.log hf.differentiableAt hpos.ne', laplaceRatio, iteratedDeriv_one]

private theorem hasDerivAt_laplaceRatio {F : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ F t)
    (hpos : 0 < F t) (m : ℕ) :
    HasDerivAt (laplaceRatio F m)
      (laplaceRatio F (m + 1) t - laplaceRatio F m t * laplaceRatio F 1 t) t := by
  have hD : DifferentiableAt ℝ (iteratedDeriv m F) t := by
    rw [iteratedDeriv_eq_iterate]
    exact (hf.iterated_deriv m).differentiableAt
  have h := hD.hasDerivAt.div hf.differentiableAt.hasDerivAt hpos.ne'
  rw [← iteratedDeriv_succ, ← iteratedDeriv_one] at h
  convert h using 1
  · rfl
  · unfold laplaceRatio
    field_simp

private theorem hasDerivAt_logLaplaceSigma {F : ℝ → ℝ} {t : ℝ}
    (hF : ∀ u, 0 < u → AnalyticAt ℝ F u ∧ 0 < F u) (ht : 0 < t) :
    HasDerivAt (logLaplaceSigma F) (sigmaSlope t (laplaceRatio F 1 t) (laplaceRatio F 2 t)) t := by
  obtain ⟨hf, hpos⟩ := hF t ht
  have h := (hasDerivAt_id t).mul (hasDerivAt_laplaceRatio hf hpos 1)
  have heq : logLaplaceSigma F =ᶠ[𝓝 t] fun u => u * laplaceRatio F 1 u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact logLaplaceSigma_eq (hF u hu).1 (hF u hu).2
  apply HasDerivAt.congr_of_eventuallyEq _ heq
  convert h using 1
  · rfl
  · simp [sigmaSlope, pow_two]

private theorem iteratedDeriv_two_logLaplaceSigma {F : ℝ → ℝ} {t : ℝ}
    (hF : ∀ u, 0 < u → AnalyticAt ℝ F u ∧ 0 < F u) (ht : 0 < t) :
    iteratedDeriv 2 (logLaplaceSigma F) t =
      sigmaCurvature t (laplaceRatio F 1 t) (laplaceRatio F 2 t) (laplaceRatio F 3 t) := by
  obtain ⟨hf, hpos⟩ := hF t ht
  have hA := hasDerivAt_laplaceRatio hf hpos 1
  have hB := hasDerivAt_laplaceRatio hf hpos 2
  have h := hA.add ((hasDerivAt_id t).mul (hB.sub (hA.pow 2)))
  have heq : deriv (logLaplaceSigma F) =ᶠ[𝓝 t] fun u =>
      sigmaSlope u (laplaceRatio F 1 u) (laplaceRatio F 2 u) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact (hasDerivAt_logLaplaceSigma hF hu).deriv
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  have h' : HasDerivAt (fun u => sigmaSlope u (laplaceRatio F 1 u) (laplaceRatio F 2 u))
      (sigmaCurvature t (laplaceRatio F 1 t) (laplaceRatio F 2 t) (laplaceRatio F 3 t)) t := by
    convert h using 1
    · rfl
    · norm_num [sigmaCurvature, Pi.sub_apply, Pi.pow_apply]
      ring
  exact h'.deriv

private theorem reparametrize_jacobiSigma (N : ℕ) (a b : ℝ) :
    logLaplaceSigma (jacobiLaplace N a b) =
      fun u => jacobiSigma N a b (((N : ℝ) ^ 2)⁻¹ * u) := by
  let F (s : ℝ) := ∫ x, Real.exp (-s * finitePowerSum 1 x) ∂jacobiLaw N a b
  let c := ((N : ℝ) ^ 2)⁻¹
  have heq : (fun u => Real.log (jacobiLaplace N a b u)) =
      ((fun u => Real.log (F u)) <| c * ·) := by
    funext u
    unfold jacobiLaplace F
    simp only [scaledJacobiPowerSum_eq, Nat.mul_one, c, div_eq_mul_inv]
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun x => congrArg Real.exp (by ring)
  funext u
  have h : deriv (fun v => Real.log (jacobiLaplace N a b v)) u =
      c * deriv (fun v => Real.log (F v)) (c * u) := by
    rw [heq]
    simpa only [smul_eq_mul] using deriv_comp_mul_left c (fun v => Real.log (F v)) u
  rw [logLaplaceSigma, h]
  change u * (c * deriv (fun v => Real.log (F v)) (c * u)) =
    c * u * deriv (fun v => Real.log (F v)) (c * u)
  ring

private theorem iteratedDeriv_precompose_mul (S : ℝ → ℝ) (c : ℝ) (m : ℕ) :
    iteratedDeriv m (S <| c * ·) = fun u => c ^ m * iteratedDeriv m S (c * u) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [iteratedDeriv_succ, ih, deriv_const_mul_field']
      funext u
      rw [iteratedDeriv_succ, deriv_comp_mul_left, smul_eq_mul, pow_succ, mul_assoc]

private theorem normalizedJacobiSigma_ode {N : ℕ} (hN : 0 < N) {a b t : ℝ}
    (ha : 0 < a) (hb : -1 < b) (ht : 0 < t) :
    let S := logLaplaceSigma (jacobiLaplace N a b)
    (t * iteratedDeriv 2 S t) ^ 2 = scaledJacobiSigmaRhs (1 / (N : ℝ)) a b t (S t) (deriv S t) := by
  let n : ℝ := N
  let s := t / n ^ 2
  let S := logLaplaceSigma (jacobiLaplace N a b)
  let σ := jacobiSigma N a b
  have hn₀ : 0 < n := by
    dsimp only [n]
    exact_mod_cast hN
  have hn : n ≠ 0 := hn₀.ne'
  have hs : 0 < s := div_pos ht (pow_pos hn₀ 2)
  have hR : (n ^ 2)⁻¹ * t = s := by simp only [s, div_eq_mul_inv, mul_comm]
  have hS : S = fun u => σ ((n ^ 2)⁻¹ * u) := reparametrize_jacobiSigma N a b
  have h₀ : S t = σ s := by
    rw [hS]
    exact congrArg σ hR
  have hJet (m : ℕ) : iteratedDeriv m σ s = (n ^ 2) ^ m * iteratedDeriv m S t := by
    rw [hS, iteratedDeriv_precompose_mul]
    change iteratedDeriv m σ s = (n ^ 2) ^ m *
      ((n ^ 2)⁻¹ ^ m * iteratedDeriv m σ ((n ^ 2)⁻¹ * t))
    rw [hR, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hn), one_pow, one_mul]
  have h₁ : deriv σ s = n ^ 2 * deriv S t := by
    simpa only [iteratedDeriv_one, pow_one] using hJet 1
  have h₂ : iteratedDeriv 2 σ s = n ^ 4 * iteratedDeriv 2 S t := by
    simpa only [← pow_mul] using hJet 2
  have h := jacobi_painleveV N a b s hN ha hb hs
  change (s * iteratedDeriv 2 σ s) ^ 2 = jacobiSigmaRhs n a b s (σ s) (deriv σ s) at h
  rw [h₁, h₂, ← h₀] at h
  change ((t / n ^ 2) * (n ^ 4 * iteratedDeriv 2 S t)) ^ 2 = _ at h
  rw [jacobiSigmaRhs_rescale n a b t (S t) (deriv S t) hn] at h
  dsimp only
  change (t * iteratedDeriv 2 S t) ^ 2 = scaledJacobiSigmaRhs (1 / n) a b t (S t) (deriv S t)
  apply mul_left_cancel₀ (pow_ne_zero 4 hn)
  calc
    _ = ((t / n ^ 2) * (n ^ 4 * iteratedDeriv 2 S t)) ^ 2 := by
      field_simp
    _ = _ := h

set_option maxHeartbeats 800000 in
/-- At positive times the limiting sigma-PIII′ equation follows directly
from the finite Jacobi sigma-PV equation and hard-edge convergence of its
Laplace jets. Here `a > 0` is the range of the checked Jacobi convergence. -/
theorem bessel_painleveIII_of_jacobi {a b t : ℝ} {ν : ProbabilityMeasure InverseWishart.Omega}
    (ha : 0 < a) (hb : -1 < b) (hν : IsBesselLaw a ν) (ht : 0 < t) :
    let τ := besselSigma ν
    (t * iteratedDeriv 2 τ t) ^ 2 + 4 * deriv τ t ^ 2 * (t * deriv τ t - τ t) -
      (a * deriv τ t + 1) ^ 2 = 0 := by
  dsimp only
  let F (N : ℕ) := jacobiLaplace N a b
  let G := besselLaplace ν
  let S (N : ℕ) := logLaplaceSigma (F N)
  let T := logLaplaceSigma G
  have ha' : -1 < a := (by norm_num : (-1 : ℝ) < 0).trans ha
  have hF (N : ℕ) (u : ℝ) (hu : 0 < u) :
      AnalyticAt ℝ (F N) u ∧ 0 < F N u := jacobiLaplace_analytic_pos N ha' hb u hu
  have hG (u : ℝ) (hu : 0 < u) :
      AnalyticAt ℝ G u ∧ 0 < G u := besselLaplace_analytic_pos ν u hu
  have hj (m : ℕ) : Tendsto (fun N => iteratedDeriv m (F N) t) atTop
      (𝓝 (iteratedDeriv m G t)) := tendsto_iteratedDeriv_jacobiLaplace ha hb hν m ht
  have h0 : Tendsto (fun N => F N t) atTop (𝓝 (G t)) := by
    simpa only [iteratedDeriv_zero] using hj 0
  have hRatio (m : ℕ) : Tendsto (fun N => laplaceRatio (F N) m t) atTop (𝓝 (laplaceRatio G m t)) :=
    (hj m).div h0 (hG t ht).2.ne'
  have hS : Tendsto (fun N => S N t) atTop (𝓝 (T t)) := by
    have hSN (N : ℕ) : S N t = t * laplaceRatio (F N) 1 t :=
      logLaplaceSigma_eq (hF N t ht).1 (hF N t ht).2
    have hT : T t = t * laplaceRatio G 1 t := logLaplaceSigma_eq (hG t ht).1 (hG t ht).2
    simp_rw [hSN, hT]
    exact (hRatio 1).const_mul t
  have hP : Tendsto (fun N => deriv (S N) t) atTop (𝓝 (deriv T t)) := by
    have hSN (N : ℕ) : deriv (S N) t = sigmaSlope t (laplaceRatio (F N) 1 t) (laplaceRatio (F N) 2 t) :=
      (hasDerivAt_logLaplaceSigma (hF N) ht).deriv
    have hT : deriv T t = sigmaSlope t (laplaceRatio G 1 t) (laplaceRatio G 2 t) :=
      (hasDerivAt_logLaplaceSigma hG ht).deriv
    simp_rw [hSN, hT, sigmaSlope]
    exact (hRatio 1).add (((hRatio 2).sub ((hRatio 1).pow 2)).const_mul t)
  have hQ : Tendsto (fun N => iteratedDeriv 2 (S N) t) atTop (𝓝 (iteratedDeriv 2 T t)) := by
    have hSN (N : ℕ) : iteratedDeriv 2 (S N) t =
        sigmaCurvature t (laplaceRatio (F N) 1 t) (laplaceRatio (F N) 2 t) (laplaceRatio (F N) 3 t) :=
      iteratedDeriv_two_logLaplaceSigma (hF N) ht
    have hT : iteratedDeriv 2 T t =
        sigmaCurvature t (laplaceRatio G 1 t) (laplaceRatio G 2 t) (laplaceRatio G 3 t) :=
      iteratedDeriv_two_logLaplaceSigma hG ht
    simp_rw [hSN, hT]
    have hc : Continuous (fun x : ℝ × ℝ × ℝ => sigmaCurvature t x.1 x.2.1 x.2.2) := by
      unfold sigmaCurvature
      fun_prop
    exact hc.continuousAt.tendsto.comp ((hRatio 1).prodMk_nhds ((hRatio 2).prodMk_nhds (hRatio 3)))
  have hInv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [one_div] using h
  have hRhs : Tendsto (fun N : ℕ => scaledJacobiSigmaRhs (1 / (N : ℝ)) a b t
        (S N t) (deriv (S N) t)) atTop (𝓝 (scaledJacobiSigmaRhs 0 a b t (T t) (deriv T t))) := by
    have hc : Continuous (fun x : ℝ × ℝ × ℝ => scaledJacobiSigmaRhs x.1 a b t x.2.1 x.2.2) := by
      unfold scaledJacobiSigmaRhs
      dsimp only
      fun_prop
    have hInput := hInv.prodMk_nhds (hS.prodMk_nhds hP)
    have hContinuous := hc.continuousAt (x := (0, T t, deriv T t))
    simpa only [Function.comp_def] using hContinuous.tendsto.comp hInput
  have hEq : ∀ᶠ N : ℕ in atTop, (t * iteratedDeriv 2 (S N) t) ^ 2 =
      scaledJacobiSigmaRhs (1 / (N : ℝ)) a b t (S N t) (deriv (S N) t) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact normalizedJacobiSigma_ode hN ha hb ht
  have hLimit := tendsto_nhds_unique ((hQ.const_mul t).pow 2)
    (hRhs.congr' (hEq.mono fun _ h => h.symm))
  have hB : scaledJacobiSigmaRhs 0 a b t (T t) (deriv T t) =
      scaledJacobiSigmaRhs 0 a 0 t (T t) (deriv T t) := by
    unfold scaledJacobiSigmaRhs
    ring
  rw [hB] at hLimit
  have hτ : besselSigma ν =ᶠ[𝓝 t] T := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [besselSigma, derivWithin_of_mem_nhds (Ici_mem_nhds hu)]
    rfl
  rw [hτ.iteratedDeriv_eq 2, hτ.deriv_eq, hτ.eq_of_nhds,
    ← scaledJacobiSigma_residual_zero]
  exact sub_eq_zero.mpr hLimit

end SymplecticOrthogonal
