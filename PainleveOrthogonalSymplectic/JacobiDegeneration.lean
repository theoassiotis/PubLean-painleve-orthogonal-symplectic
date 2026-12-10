import PainleveOrthogonalSymplectic.BesselSigmaEquation
import PainleveOrthogonalSymplectic.MomentConvergence
import PainleveOrthogonalSymplectic.Proposition11
import SymplecticOrthogonal.JacobiLaplaceAnalytic
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! The positive-time Jacobi sigma-PV degeneration of (196)–(197). The scalar logarithmic-derivative jets and rank-rescaling identities use the bundled `SymplecticOrthogonal.JacobiPainleveDegeneration` module. 


-/

set_option autoImplicit false

open Filter MeasureTheory Set SymplecticOrthogonal
open scoped Topology

open private halfTimeSigma halfTimeSigma_hasDerivAt halfTimeSigma_secondDeriv
  from PainleveOrthogonalSymplectic.BesselSigmaEquation

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- Equation (20) in unscaled time at the full Jacobi parameter range. -/
def JacobiPainleveVAllRange : Prop :=
  ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < a → -1 < b → 0 < t →
    (t * iteratedDeriv 2 (jacobiSigma N a b) t) ^ 2 =
      jacobiSigmaRhs (N : ℝ) a b t (jacobiSigma N a b t) (deriv (jacobiSigma N a b) t)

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

private theorem normalizedJacobiSigma_ode (hV : JacobiPainleveVAllRange)
    {N : ℕ} (hN : 0 < N) {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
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
  have h := hV N a b s hN ha hb hs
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

private theorem jacobiStatisticLaplace_eq_exp_mul (N : ℕ) (a b z : ℝ) :
    jacobiStatisticLaplace N a b z =
      Real.exp (-z) * jacobiLaplace N a b (z / 2) := by
  unfold jacobiStatisticLaplace laplace jacobiLaplace
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [jacobiStatistic, jacobiInverseSum, ← Real.exp_add]
  congr 1
  ring

private theorem analyticAt_logLaplaceSigma {F : ℝ → ℝ} {z : ℝ}
    (hF : AnalyticAt ℝ F z) (hPos : 0 < F z) :
    AnalyticAt ℝ (logLaplaceSigma F) z :=
  analyticAt_id.mul (hF.log hPos).deriv

private theorem logLaplaceSigma_exp_mul_half {F G : ℝ → ℝ}
    (hF : ∀ t > 0, AnalyticAt ℝ F t ∧ 0 < F t)
    (hG : EqOn G (fun z => Real.exp (-z) * F (z / 2)) (Ioi 0)) :
    EqOn (logLaplaceSigma G) (halfTimeSigma 0 (logLaplaceSigma F)) (Ioi 0) := by
  intro z hz
  have hz' : 0 < z := hz
  let g (t : ℝ) := Real.log (F t)
  have he : (fun t => Real.log (G t)) =ᶠ[𝓝 z] (fun u => -u + g (u / 2)) := by
    filter_upwards [Ioi_mem_nhds hz'] with u hu
    have hPos := (hF (u / 2) (div_pos (mem_Ioi.mp hu) (by norm_num))).2
    rw [hG hu]
    change Real.log (Real.exp (-u) * F (u / 2)) = -u + g (u / 2)
    rw [Real.log_mul (Real.exp_ne_zero _) hPos.ne', Real.log_exp]
  obtain ⟨hA, hPos⟩ := hF (z / 2) (by positivity)
  have hd : HasDerivAt (fun u : ℝ => -u + g (u / 2)) (-1 + deriv g (z / 2) / 2) z := by
    convert ((hasDerivAt_id z).neg).add
      ((hA.log hPos).differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).div_const 2)) using 1 <;>
      first | rfl | ring
  change logLaplaceSigma G z = halfTimeSigma 0 (logLaplaceSigma F) z
  unfold logLaplaceSigma halfTimeSigma
  rw [he.deriv_eq, hd.deriv]
  change z * (-1 + deriv g (z / 2) / 2) = z / 2 * deriv g (z / 2) - (0 : ℝ) ^ 2 / 4 - z
  ring

/-- The rescaled polynomial of (20), written in the Laplace time of (11). -/
private theorem shiftedJacobiSigma_ode (hV : JacobiPainleveVAllRange)
    {N : ℕ} (hN : 0 < N) {a b z : ℝ} (ha : -1 < a) (hb : -1 < b) (hz : 0 < z) :
    let S := logLaplaceSigma (jacobiStatisticLaplace N a b)
    (z * iteratedDeriv 2 S z) ^ 2 =
      scaledJacobiSigmaRhs (1 / (N : ℝ)) a b (z / 2) (S z + z) (2 * (deriv S z + 1)) / 4 := by
  let T := logLaplaceSigma (jacobiLaplace N a b)
  let S := logLaplaceSigma (jacobiStatisticLaplace N a b)
  have hT (t : ℝ) (ht : 0 < t) : AnalyticAt ℝ T t := by
    obtain ⟨hA, hPos⟩ := jacobiLaplace_analytic_pos N ha hb t ht
    exact analyticAt_logLaplaceSigma hA hPos
  have hEq : EqOn S (halfTimeSigma 0 T) (Ioi 0) :=
    logLaplaceSigma_exp_mul_half (fun t ht => jacobiLaplace_analytic_pos N ha hb t ht)
      (fun t _ => jacobiStatisticLaplace_eq_exp_mul N a b t)
  have hNear : S =ᶠ[𝓝 z] halfTimeSigma 0 T := by
    filter_upwards [Ioi_mem_nhds hz] with t ht
    exact hEq ht
  have h0 : S z + z = T (z / 2) := by
    change S z + z = _
    rw [hNear.eq_of_nhds]
    simp [halfTimeSigma]
  have h1 : 2 * (deriv S z + 1) = deriv T (z / 2) := by
    rw [hNear.deriv_eq, (halfTimeSigma_hasDerivAt (a := 0)
      (hT (z / 2) (by positivity)).differentiableAt).deriv]
    ring
  have h2 : iteratedDeriv 2 S z = iteratedDeriv 2 T (z / 2) / 4 := by
    rw [hNear.iteratedDeriv_eq 2, halfTimeSigma_secondDeriv hT hz]
    simp only [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_zero]
  dsimp only
  change (z * iteratedDeriv 2 S z) ^ 2 =
    scaledJacobiSigmaRhs (1 / (N : ℝ)) a b (z / 2) (S z + z) (2 * (deriv S z + 1)) / 4
  rw [h0, h1, h2]
  calc
    _ = ((z / 2) * iteratedDeriv 2 T (z / 2)) ^ 2 / 4 := by ring
    _ = _ := by rw [normalizedJacobiSigma_ode hV hN ha hb (by positivity : 0 < z / 2)]

set_option maxHeartbeats 800000 in
/-- At positive times, the checked Jacobi hard-edge limit and the full-range
finite sigma-PV equation give equation (9) for the corrected Bessel statistic.
This statement uses only the finite equation as an additional mathematical premise. -/
theorem besselLimitSigma_equation_of_jacobi (hV : JacobiPainleveVAllRange)
    {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) :
    SigmaIIIEquation a (besselLimitSigma ν) := by
  intro z hz
  let F (N : ℕ) := jacobiStatisticLaplace N a b
  let G := besselLimitLaplace ν
  let S (N : ℕ) := logLaplaceSigma (F N)
  let T := logLaplaceSigma G
  let _ : ∀ N, IsProbabilityMeasure (jacobiLaw N a b) :=
    fun N => jacobi_isProbability N a b ha hb
  have hF (N : ℕ) (u : ℝ) (hu : 0 < u) : AnalyticAt ℝ (F N) u ∧ 0 < F N u :=
    analyticAt_positiveLaplace (measurable_jacobiStatistic N)
      ((ae_one_le_jacobiStatistic N a b).mono fun _ hx => zero_le_one.trans hx) hu
  have hG (u : ℝ) (hu : 0 < u) : AnalyticAt ℝ G u ∧ 0 < G u :=
    analyticAt_positiveLaplace measurable_limitStatistic (ae_of_all _ fun _ =>
      zero_le_one.trans (one_le_limitStatistic _)) hu
  have hj (m : ℕ) : Tendsto (fun N => iteratedDeriv m (F N) z) atTop
      (𝓝 (iteratedDeriv m G z)) :=
    tendsto_iteratedDeriv_laplace_of_weak (μ := fun N => jacobiLaw N a b)
      (Y := fun N => @jacobiStatistic N) (X := limitStatistic)
      measurable_jacobiStatistic measurable_limitStatistic
      (fun N => ae_one_le_jacobiStatistic N a b) (ae_of_all _ one_le_limitStatistic)
      (jacobiStatistic_weak_of_proposition1_11 proposition1_11 ha hb hν) m hz
  have h0 : Tendsto (fun N => F N z) atTop (𝓝 (G z)) := by
    simpa only [iteratedDeriv_zero] using hj 0
  have hRatio (m : ℕ) : Tendsto (fun N => laplaceRatio (F N) m z) atTop
      (𝓝 (laplaceRatio G m z)) :=
    (hj m).div h0 (hG z hz).2.ne'
  have hS : Tendsto (fun N => S N z) atTop (𝓝 (T z)) := by
    have hSN (N : ℕ) : S N z = z * laplaceRatio (F N) 1 z :=
      logLaplaceSigma_eq (hF N z hz).1 (hF N z hz).2
    have hT : T z = z * laplaceRatio G 1 z := logLaplaceSigma_eq (hG z hz).1 (hG z hz).2
    simp_rw [hSN, hT]
    exact (hRatio 1).const_mul z
  have hP : Tendsto (fun N => deriv (S N) z) atTop (𝓝 (deriv T z)) := by
    have hSN (N : ℕ) : deriv (S N) z = sigmaSlope z (laplaceRatio (F N) 1 z) (laplaceRatio (F N) 2 z) :=
      (hasDerivAt_logLaplaceSigma (hF N) hz).deriv
    have hT : deriv T z = sigmaSlope z (laplaceRatio G 1 z) (laplaceRatio G 2 z) :=
      (hasDerivAt_logLaplaceSigma hG hz).deriv
    simp_rw [hSN, hT, sigmaSlope]
    exact (hRatio 1).add (((hRatio 2).sub ((hRatio 1).pow 2)).const_mul z)
  have hQ : Tendsto (fun N => iteratedDeriv 2 (S N) z) atTop (𝓝 (iteratedDeriv 2 T z)) := by
    have hSN (N : ℕ) : iteratedDeriv 2 (S N) z =
        sigmaCurvature z (laplaceRatio (F N) 1 z) (laplaceRatio (F N) 2 z) (laplaceRatio (F N) 3 z) :=
      iteratedDeriv_two_logLaplaceSigma (hF N) hz
    have hT : iteratedDeriv 2 T z =
        sigmaCurvature z (laplaceRatio G 1 z) (laplaceRatio G 2 z) (laplaceRatio G 3 z) :=
      iteratedDeriv_two_logLaplaceSigma hG hz
    simp_rw [hSN, hT]
    have hc : Continuous (fun x : ℝ × ℝ × ℝ => sigmaCurvature z x.1 x.2.1 x.2.2) := by
      unfold sigmaCurvature
      fun_prop
    exact hc.continuousAt.tendsto.comp ((hRatio 1).prodMk_nhds ((hRatio 2).prodMk_nhds (hRatio 3)))
  have hInv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [one_div] using h
  let R (v s p : ℝ) := scaledJacobiSigmaRhs v a b (z / 2) (s + z) (2 * (p + 1)) / 4
  have hRhs : Tendsto (fun N : ℕ => R (1 / (N : ℝ)) (S N z) (deriv (S N) z)) atTop
      (𝓝 (R 0 (T z) (deriv T z))) := by
    have hc : Continuous (fun x : ℝ × ℝ × ℝ => R x.1 x.2.1 x.2.2) := by
      unfold R scaledJacobiSigmaRhs
      dsimp only
      fun_prop
    have hInput := hInv.prodMk_nhds (hS.prodMk_nhds hP)
    have hContinuous := hc.continuousAt (x := (0, T z, deriv T z))
    simpa only [Function.comp_def] using hContinuous.tendsto.comp hInput
  have hEq : ∀ᶠ N : ℕ in atTop, (z * iteratedDeriv 2 (S N) z) ^ 2 =
      R (1 / (N : ℝ)) (S N z) (deriv (S N) z) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    exact shiftedJacobiSigma_ode hV hN ha hb hz
  have hLimit := tendsto_nhds_unique ((hQ.const_mul z).pow 2)
    (hRhs.congr' (hEq.mono fun _ h => h.symm))
  change (z * iteratedDeriv 2 T z) ^ 2 + 4 * (deriv T z + 1) ^ 2 *
      (z * deriv T z - T z) - (a * deriv T z + a + 1 / 2) ^ 2 = 0
  rw [hLimit]
  unfold R scaledJacobiSigmaRhs
  ring


/-- The scalar limit is analytic at positive time throughout the Bessel range. -/
theorem analyticAt_besselLimitSigma (ν : ProbabilityMeasure InverseWishart.Omega)
    {z : ℝ} (hz : 0 < z) : AnalyticAt ℝ (besselLimitSigma ν) z := by
  have h := analyticAt_positiveLaplace (μ := ν.toMeasure) measurable_limitStatistic
    (ae_of_all _ fun ω => zero_le_one.trans (one_le_limitStatistic ω)) hz
  exact analyticAt_logLaplaceSigma h.1 h.2

end

end PainleveOrthogonalSymplectic
