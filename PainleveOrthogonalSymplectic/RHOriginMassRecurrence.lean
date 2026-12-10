module

public import PainleveOrthogonalSymplectic.RHOriginMassExpansion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! The exact time derivatives and the integration-by-parts differential
equation of the scalar origin mass in the fixed-circle expansion. -/

open Filter MeasureTheory Real Set
open scoped Topology

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

theorem iteratedDeriv_rhOriginMass (a : ℝ) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (rhOriginMass a) x = (-2 : ℝ)^k * rhOriginMass (a-k) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hEq : iteratedDeriv k (rhOriginMass a) =ᶠ[𝓝 x]
        fun y => (-2 : ℝ)^k * rhOriginMass (a-k) y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact ih hy
    rw [iteratedDeriv_succ,hEq.deriv_eq,
      ((hasDerivAt_rhOriginMass (a-(k:ℝ)) hx).const_mul ((-2:ℝ)^k)).deriv]
    simp only [pow_succ,Nat.cast_succ,mul_assoc]
    rw [show a-(k:ℝ)-1 = a-((k:ℝ)+1) by ring]

private def originMassFlux (s x v : ℝ) : ℝ :=
  if v = 0 then 0 else rhOriginPositiveDensity s x v

private theorem continuousWithinAt_originMassFlux_zero (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ContinuousWithinAt (originMassFlux s x) (Ici 0) 0 := by
  rw [← Set.Ioi_insert,continuousWithinAt_insert_self]
  change Tendsto (originMassFlux s x) (𝓝[>] 0) (𝓝 (originMassFlux s x 0))
  simp only [originMassFlux,ite_true]
  have he : Tendsto (fun v : ℝ => Real.exp (-v)) (𝓝[>] 0) (𝓝 1) := by
    change Tendsto (Real.exp ∘ fun v : ℝ => -v) (𝓝[>] 0) (𝓝 1)
    apply Real.tendsto_exp_nhds_zero_nhds_one.comp
    simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  have hTail := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (-s) (2*x)
    (by positivity)).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  have h := hTail.mul he
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have hv' : 0 < v := hv
  simp only [originMassFlux,ite_eq_right hv'.ne',rhOriginPositiveDensity,
    Function.comp_apply,Real.rpow_neg_eq_inv_rpow,inv_inv,div_eq_mul_inv]
  rw [mul_assoc,← Real.exp_add,show -(2*x)*v⁻¹ + -v = -v - 2*x*v⁻¹ by ring]

private theorem tendsto_originMassFlux_atTop (s x : ℝ) :
    Tendsto (originMassFlux s x) atTop (𝓝 0) := by
  have he : Tendsto (fun v : ℝ => Real.exp (-(2*x/v))) atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ fun v : ℝ => -(2*x/v)) atTop (𝓝 1)
    apply Real.tendsto_exp_nhds_zero_nhds_one.comp
    have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (2*x)
    simpa only [div_eq_mul_inv,mul_zero,neg_zero] using h.neg
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s 1 zero_lt_one).mul he
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with v hv
  simp [originMassFlux,(show 0 < v from hv).ne',rhOriginPositiveDensity,sub_eq_add_neg,Real.exp_add,mul_assoc]

private theorem hasDerivAt_originMassFlux (a x : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (originMassFlux (a+1) x)
      ((a+1)*rhOriginPositiveDensity a x v - rhOriginPositiveDensity (a+1) x v +
        (2*x)*rhOriginPositiveDensity (a-1) x v) v := by
  have hPow := Real.hasDerivAt_rpow_const (p := a+1) (Or.inl hv.ne')
  have hArg : HasDerivAt (fun w : ℝ => -w - 2*x/w) (-1 + 2*x/v^2) v := by
    convert (hasDerivAt_id v).neg.sub
      ((hasDerivAt_const v (2*x)).div (hasDerivAt_id v) hv.ne') using 1
    · rfl
    · simp only [id_eq,zero_mul,mul_one,zero_sub,neg_div,sub_neg_eq_add]
  have hd := hPow.mul hArg.exp
  have heq :
      (a+1)*rhOriginPositiveDensity a x v - rhOriginPositiveDensity (a+1) x v +
        (2*x)*rhOriginPositiveDensity (a-1) x v =
      (a+1)*v^(a+1-1)*Real.exp (-v-2*x/v) +
        v^(a+1)*(Real.exp (-v-2*x/v)*(-1+2*x/v^2)) := by
    simp only [rhOriginPositiveDensity,show a+1-1 = a by ring]
    rw [Real.rpow_sub hv a 1,Real.rpow_add hv a 1,Real.rpow_one]
    field_simp
    ring
  have hD : HasDerivAt (rhOriginPositiveDensity (a+1) x)
      ((a+1)*rhOriginPositiveDensity a x v - rhOriginPositiveDensity (a+1) x v +
        (2*x)*rhOriginPositiveDensity (a-1) x v) v := by
    rw [heq]
    exact hd
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hv] with w hw
  exact ite_eq_right (ne_of_gt (show 0 < w from hw))

/-- Exact integration by parts in the scalar origin integral. -/
theorem rhOriginMass_recurrence (a : ℝ) {x : ℝ} (hx : 0 < x) :
    rhOriginMass (a+1) x = (a+1)*rhOriginMass a x + (2*x)*rhOriginMass (a-1) x := by
  let F (v : ℝ) := (a+1)*rhOriginPositiveDensity a x v - rhOriginPositiveDensity (a+1) x v +
        (2*x)*rhOriginPositiveDensity (a-1) x v
  have h₀ := integrableOn_rhOriginPositiveDensity_of_pos a hx
  have h₁ := integrableOn_rhOriginPositiveDensity_of_pos (a+1) hx
  have h₂ := integrableOn_rhOriginPositiveDensity_of_pos (a-1) hx
  have hF : IntegrableOn F (Ioi 0) :=
    (((h₀.const_mul (a+1)).sub h₁).add (h₂.const_mul (2*x)))
  have hIntegral : ∫ v in Ioi 0, F v = 0 := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto
      (continuousWithinAt_originMassFlux_zero (a+1) hx)
      (fun _ hv => hasDerivAt_originMassFlux a x hv) hF (tendsto_originMassFlux_atTop (a+1) x)
    simpa only [originMassFlux,ite_true,sub_zero] using h
  have hSum := integral_add ((h₀.const_mul (a+1)).sub h₁) (h₂.const_mul (2*x))
  have hSub := integral_sub (h₀.const_mul (a+1)) h₁
  simp only [Pi.sub_apply] at hSum
  unfold F at hIntegral
  rw [hSum,hSub,integral_const_mul,integral_const_mul] at hIntegral
  unfold rhOriginMass
  linarith

/-- The regular-singular scalar equation underlying the fractional and
logarithmic origin-mass series. -/
theorem rhOriginMass_ode (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x * iteratedDeriv 2 (rhOriginMass a) x - a * deriv (rhOriginMass a) x -
      2 * rhOriginMass a x = 0 := by
  have h := rhOriginMass_recurrence (a-1) hx
  rw [show a-1+1 = a by ring,show a-1-1 = a-2 by ring] at h
  rw [iteratedDeriv_rhOriginMass a 2 hx,(hasDerivAt_rhOriginMass a hx).deriv]
  push_cast
  nlinarith

end PainleveOrthogonalSymplectic
