import DistinguishedPainleve.Section2FiniteRepresentation
import DistinguishedPainleve.Section2LaguerreHankel
import DistinguishedPainleve.Section2Limit

/-! The specialization (alpha=lambda=s), rescaling (u=t/N), and
reflection in Proposition 2.1, equations (38) and (45). -/

open Filter Set
open scoped Topology

namespace DistinguishedPainleve

noncomputable section

private theorem deriv_comp_div_const (g : ℝ → ℝ) (a t : ℝ) :
    deriv (fun x => g (x / a)) t = deriv g (t / a) / a := by
  simpa only [div_eq_inv_mul, smul_eq_mul] using deriv_comp_mul_left a⁻¹ g t

/-- The exact finite change of dependent and independent variables in (45). -/
theorem deformedLaguerreSigma_eq_finiteTau (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (n : ℕ)
    {t : ℝ} (ht : 0 < t) :
    deformedLaguerreSigma (n + 1) s s (t / ((n + 1 : ℕ) : ℝ)) =
      finiteTau (n + 1) s t + t / 2 := by
  let N := n + 1
  let c := (N.factorial : ℝ) / laguerreMassConstant N s
  let D := deformedLaguerreHankel N s s
  let F := JointMoments.normalizedTraceCharacteristic N s
  let L : ℝ → ℝ := fun v => Real.log (F v).re
  have hc : 0 < c := div_pos (by exact_mod_cast Nat.factorial_pos N) (laguerreMassConstant_pos N hs)
  have hN : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hpos : ∀ v, 0 < (F v).re :=
    (finitePhi_phi_re_pos finiteIntegralRepresentation
      (proposition2_4_of_finiteIntegral finiteIntegralRepresentation) s hs).1 n
  have hD (v : ℝ) (hv : 0 < v) : (F v).re = c * Real.exp (-v / 2) * D (v / (N : ℝ)) := by
    change (JointMoments.normalizedTraceCharacteristic N s v).re = _
    rw [finiteIntegralRepresentation N s v (Nat.succ_pos n) hs hv.le,
      laguerrePhi_ofReal_eq N s hv.le, Complex.ofReal_re,
      integral_laguerreRealIntegrand_eq_hankel N hs (div_nonneg hv.le hN.le)]
    unfold c D
    ring
  have hL (v : ℝ) (hv : 0 < v) :
      Real.log (D (v / (N : ℝ))) = L v + v / 2 - Real.log c := by
    have hD0 : D (v / (N : ℝ)) ≠ 0 := by
      intro hzero
      have h := hpos v
      rw [hD v hv, hzero, mul_zero] at h
      exact (lt_irrefl _ h)
    unfold L
    rw [hD v hv, Real.log_mul (mul_ne_zero hc.ne' (Real.exp_pos _).ne') hD0,
      Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hFanal : AnalyticAt ℝ (fun v => (F v).re) t := by
    have htC : (t : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using ht
    apply ((analyticOnNhd_laguerrePhi (Nat.succ_pos n) hs) (t : ℂ) htC).re_ofReal.congr
    filter_upwards [Ioi_mem_nhds ht] with v hv
    rw [show F v = laguerrePhi N s (v : ℂ) from
      finiteIntegralRepresentation N s v (Nat.succ_pos n) hs (show 0 < v from hv).le]
  have hLderiv := (hFanal.differentiableAt.log (hpos t).ne').hasDerivAt
  have hLinear := (hasDerivAt_id (t : ℝ)).div_const 2
  have hEq : (fun v => Real.log (D (v / (N : ℝ)))) =ᶠ[𝓝 t]
      fun v => L v + v / 2 - Real.log c := by
    filter_upwards [Ioi_mem_nhds ht] with v hv
    exact hL v hv
  have h := (((hLderiv.add hLinear).sub_const (Real.log c)).congr_of_eventuallyEq hEq).deriv
  change deriv (fun v => (Real.log ∘ D) (v / (N : ℝ))) t = deriv L t + 1 / 2 at h
  rw [deriv_comp_div_const] at h
  change deriv (fun u => Real.log (D u)) (t / (N : ℝ)) / (N : ℝ) = deriv L t + 1 / 2 at h
  change (t / (N : ℝ)) * deriv (fun v => Real.log (D v)) (t / (N : ℝ)) =
    t * deriv L t + t / 2
  linear_combination t * h

private theorem deriv_neg_of_even {g : ℝ → ℝ} (he : Function.Even g) (t : ℝ) :
    deriv g (-t) = -deriv g t := by
  have h := deriv_comp_neg g t
  rw [funext he] at h
  linarith

private theorem second_deriv_neg_of_even {g : ℝ → ℝ} (he : Function.Even g) (t : ℝ) :
    deriv (deriv g) (-t) = deriv (deriv g) t := by
  have h := deriv_comp_neg (deriv g) t
  rw [funext (deriv_neg_of_even he)] at h
  change deriv (-(deriv g)) t = -deriv (deriv g) (-t) at h
  rw [deriv.neg] at h
  linarith

private theorem scaledSigmaPainleveV_reflect {g : ℝ → ℝ} (he : Function.Even g)
    (s r t : ℝ) (h : JointMoments.scaledSigmaPainleveV s r g t) :
    JointMoments.scaledSigmaPainleveV s r g (-t) := by
  unfold JointMoments.scaledSigmaPainleveV at h ⊢
  rw [he t, deriv_neg_of_even he, second_deriv_neg_of_even he]
  convert h using 1 <;> ring

/-- The finite trace equation (38) follows from the deformed Laguerre
equation (49), by the scaling (45) and reflection. -/
theorem proposition2_1_of_proposition2_3 (h23 : Proposition2_3) : Proposition2_1 := by
  intro N s t hN hs ht
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  let N := n + 1
  let H := deformedLaguerreSigma N s s
  let Q := finiteTau N s
  have hNr : 0 < (N : ℝ) := by dsimp [N]; positivity
  have he : Function.Even Q := even_scaledLogDerivative (finitePhi_even s hs n)
  have hAnal (v : ℝ) (hv : 0 < v) : AnalyticAt ℝ Q v :=
    analyticAt_finiteTau_of_pos finiteIntegralRepresentation s hs n hv
  have hPositive (v : ℝ) (hv : 0 < v) :
      JointMoments.scaledSigmaPainleveV s (N : ℝ)⁻¹ Q v := by
    have hValue (x : ℝ) (hx : 0 < x) : H (x / (N : ℝ)) = Q x + x / 2 :=
      deformedLaguerreSigma_eq_finiteTau s hs n hx
    have hFirst (x : ℝ) (hx : 0 < x) :
        deriv H (x / (N : ℝ)) = (N : ℝ) * (deriv Q x + 1 / 2) := by
      have hNear : (fun z => H (z / (N : ℝ))) =ᶠ[𝓝 x] fun z => Q z + z / 2 := by
        filter_upwards [Ioi_mem_nhds hx] with z hz
        exact hValue z hz
      have h := (((hAnal x hx).differentiableAt.hasDerivAt.add
        ((hasDerivAt_id x).div_const 2)).congr_of_eventuallyEq hNear).deriv
      change deriv (fun z => H (z / (N : ℝ))) x = deriv Q x + 1 / 2 at h
      rw [deriv_comp_div_const] at h
      exact ((div_eq_iff hNr.ne').mp h).trans (mul_comm _ _)
    have hSecond :
        deriv (deriv H) (v / (N : ℝ)) = (N : ℝ) ^ 2 * deriv (deriv Q) v := by
      have hNear : (fun z => deriv H (z / (N : ℝ))) =ᶠ[𝓝 v]
          fun z => (N : ℝ) * (deriv Q z + 1 / 2) := by
        filter_upwards [Ioi_mem_nhds hv] with z hz
        exact hFirst z hz
      have h := ((((hAnal v hv).deriv.differentiableAt.hasDerivAt.add_const (1 / 2)).const_mul
        (N : ℝ)).congr_of_eventuallyEq hNear).deriv
      rw [deriv_comp_div_const] at h
      exact (div_eq_iff hNr.ne').mp h |>.trans (by ring)
    have h := h23 N s s (v / (N : ℝ)) (Nat.succ_pos n) (by linarith) (div_pos hv hNr)
    dsimp only at h
    change ((v / (N : ℝ)) * deriv (deriv H) (v / (N : ℝ))) ^ 2 = _ at h
    have hValue' : deformedLaguerreSigma N s s (v / (N : ℝ)) = Q v + v / 2 := hValue v hv
    rw [hSecond, hFirst v hv, hValue'] at h
    have hu : v / (N : ℝ) * ((N : ℝ) * (deriv Q v + 1 / 2)) -
        (Q v + v / 2) = v * deriv Q v - Q v := by
      field_simp
      ring
    rw [hu, add_assoc (2 * (N : ℝ)), add_assoc (N : ℝ), ← two_mul s] at h
    unfold JointMoments.scaledSigmaPainleveV
    calc
      _ = (v / (N : ℝ) * ((N : ℝ) ^ 2 * deriv (deriv Q) v)) ^ 2 / (N : ℝ) ^ 2 := by
        field_simp [hNr.ne'] <;> ring
      _ = _ := (congrArg (fun x : ℝ => x / (N : ℝ) ^ 2) h).trans
        (finitePainleve_rescale_polynomial (N : ℝ) s v (Q v) (deriv Q v) hNr.ne')
  rcases lt_or_gt_of_ne ht with ht | ht
  · simpa only [neg_neg] using scaledSigmaPainleveV_reflect he s (N : ℝ)⁻¹ (-t)
      (hPositive (-t) (neg_pos.mpr ht))
  · exact hPositive t ht

end

end DistinguishedPainleve
