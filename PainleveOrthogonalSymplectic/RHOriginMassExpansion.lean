module

public import PainleveOrthogonalSymplectic.RHOriginMomentLeading
import all PainleveOrthogonalSymplectic.RHOriginMomentLeading
import all PainleveOrthogonalSymplectic.RHOriginParameter
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Tactic

/-! Small-time expansions of the actual origin mass. A positive shift of
the shape integrates the previous expansion once, with the constant fixed
by the unperturbed Gamma integral. -/

open Filter MeasureTheory Set
open scoped Asymptotics BigOperators Topology

open private hasDerivAt_rhOriginPositiveDensity rhOriginPositiveDensity_le_tail
  rhOriginPositiveDensity_antitone rhOriginPositiveDensity_nonneg integrableOn_rpow_mul_exp
  inverseExponentialWeight inverseExponentialWeight_change_variables
  from PainleveOrthogonalSymplectic.RHOriginParameter
open private expNegSubOne abs_expNegSubOne_le from PainleveOrthogonalSymplectic.RHOriginMomentLeading

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The unweighted moment of the actual exponential density in (30). -/
def rhOriginMass (a x : ℝ) : ℝ := ∫ v : ℝ in Ioi 0, rhOriginPositiveDensity a x v

theorem rhOriginMass_zero {a : ℝ} (ha : -1 < a) : rhOriginMass a 0 = Real.Gamma (a + 1) := by
  rw [rhOriginMass, Real.Gamma_eq_integral (s := a + 1) (by linarith)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  simp only [rhOriginPositiveDensity, zero_mul, zero_div, sub_zero, add_sub_cancel_right, mul_comm]

theorem continuousOn_rhOriginMass_nonneg {a : ℝ} (ha : -1 < a) :
    ContinuousOn (rhOriginMass a) (Ici 0) := by
  apply continuousOn_of_dominated (bound := fun v => v ^ a * Real.exp (-v))
  · exact fun x hx => (measurable_rhOriginPositiveDensity a x).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    rw [Real.norm_of_nonneg (rhOriginPositiveDensity_nonneg a x hv.le)]
    exact rhOriginPositiveDensity_le_tail a hx hv
  · exact integrableOn_rpow_mul_exp ha
  · filter_upwards with v
    unfold rhOriginPositiveDensity
    fun_prop

/-- On positive time the shape lowering derivative is valid at every real
shape, including those below the integrability threshold at time zero. -/
theorem hasDerivAt_rhOriginMass (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rhOriginMass a) (-2 * rhOriginMass (a - 1) x) x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let d (y v : ℝ) := -2 * rhOriginPositiveDensity (a - 1) y v
  let B (v : ℝ) := 2 * rhOriginPositiveDensity (a - 1) (x / 2) v
  have hB : Integrable B μ := ((integrableOn_rhOriginPositiveDensity_of_pos (a - 1) (half_pos hx)).const_mul 2)
  have hM (y : ℝ) : AEStronglyMeasurable (rhOriginPositiveDensity a y) μ :=
    (measurable_rhOriginPositiveDensity a y).aestronglyMeasurable
  have hDM : AEStronglyMeasurable (d x) μ :=
    ((measurable_rhOriginPositiveDensity (a - 1) x).const_mul (-2)).aestronglyMeasurable
  have hBound : ∀ᵐ v ∂μ, ∀ y ∈ Ioi (x / 2), ‖d y v‖ ≤ B v := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv y hy
    dsimp only [d, B]
    rw [norm_mul, norm_neg, Real.norm_ofNat,
      Real.norm_of_nonneg (rhOriginPositiveDensity_nonneg _ _ hv.le)]
    exact mul_le_mul_of_nonneg_left (rhOriginPositiveDensity_antitone _ hv hy.le) zero_le_two
  have hDiff : ∀ᵐ v ∂μ, ∀ y ∈ Ioi (x / 2),
      HasDerivAt (fun z => rhOriginPositiveDensity a z v) (d y v) y := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv y _
    exact hasDerivAt_rhOriginPositiveDensity a y hv
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds (half_lt_self hx))
    (Eventually.of_forall hM) (integrableOn_rhOriginPositiveDensity_of_pos a hx) hDM hBound hB hDiff).2
  change HasDerivAt (fun y : ℝ => ∫ v : ℝ in Ioi 0, rhOriginPositiveDensity a y v)
    (-2 * ∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (a - 1) x v) x
  simpa only [d, integral_const_mul, μ] using h

/-- The coefficient of `x^k` in the regular part of the mass expansion. -/
def rhOriginMassRegularCoefficient (a : ℝ) (k : ℕ) : ℝ :=
  (-2 : ℝ) ^ k * Real.Gamma (a + 1 - (k : ℝ)) / (k.factorial : ℝ)

/-- The analytic terms through degree `m+1` and the first fractional term
for shape `b + m`, where `-1 < b < 0`. -/
def rhOriginNonintegerMassApprox (b : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (m + 2), rhOriginMassRegularCoefficient (b + m) k * x ^ k) +
    (2 * x) ^ (b + m + 1) * Real.Gamma (-b - m - 1)

private theorem originMassRegularCoefficient_step (a : ℝ) (k : ℕ) :
    rhOriginMassRegularCoefficient (a + 1) (k + 1) * ((k : ℝ) + 1) =
      -2 * rhOriginMassRegularCoefficient a k := by
  simp only [rhOriginMassRegularCoefficient, Nat.cast_add, Nat.cast_one, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  rw [show a + 1 + 1 - ((k : ℝ) + 1) = a + 1 - (k : ℝ) by ring]
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  field_simp [hk.ne', hf.ne']

private theorem rhOriginNonintegerMassApprox_zero {b : ℝ} (hb : -1 < b) (m : ℕ) :
    rhOriginNonintegerMassApprox b m 0 = Real.Gamma (b + m + 1) := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have he : b + (m : ℝ) + 1 ≠ 0 := by linarith
  unfold rhOriginNonintegerMassApprox
  rw [mul_zero, Real.zero_rpow he, zero_mul, add_zero, Finset.sum_range_succ']
  simp [rhOriginMassRegularCoefficient]

private theorem continuous_rhOriginNonintegerMassApprox {b : ℝ} (hb : -1 < b) (m : ℕ) :
    Continuous (rhOriginNonintegerMassApprox b m) := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have he : 0 ≤ b + (m : ℝ) + 1 := by linarith
  unfold rhOriginNonintegerMassApprox
  exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_id.pow k)).add
    (((continuous_const.mul continuous_id).rpow_const fun _ => Or.inr he).mul continuous_const)

private theorem hasDerivAt_rhOriginNonintegerMassApprox_succ {b x : ℝ} (hb : -1 < b)
    (m : ℕ) (hx : 0 < x) :
    HasDerivAt (rhOriginNonintegerMassApprox b (m + 1))
      (-2 * rhOriginNonintegerMassApprox b m x) x := by
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have he : -b - ((m : ℝ) + 1) - 1 ≠ 0 := by linarith
  have hsum : HasDerivAt (fun y => ∑ k ∈ Finset.range (m + 1 + 2),
      rhOriginMassRegularCoefficient (b + (↑(m + 1) : ℝ)) k * y ^ k)
      (∑ k ∈ Finset.range (m + 1 + 2),
        rhOriginMassRegularCoefficient (b + (↑(m + 1) : ℝ)) k * ((k : ℝ) * x ^ (k - 1))) x := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hasDerivAt_pow k x).const_mul _
  have hPow : HasDerivAt (fun y : ℝ => (2 * y) ^ (b + (↑(m + 1) : ℝ) + 1))
      ((b + (↑(m + 1) : ℝ) + 1) * (2 * x) ^ (b + (↑(m + 1) : ℝ) + 1 - 1) * 2) x := by
    exact (Real.hasDerivAt_rpow_const (x := 2 * x) (Or.inl (by positivity))).comp x
      (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2)
  have hS : (∑ k ∈ Finset.range (m + 1 + 2),
        rhOriginMassRegularCoefficient (b + (↑(m + 1) : ℝ)) k * ((k : ℝ) * x ^ (k - 1))) =
      -2 * ∑ k ∈ Finset.range (m + 2), rhOriginMassRegularCoefficient (b + m) k * x ^ k := by
    rw [show m + 1 + 2 = m + 2 + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show b + ((m : ℝ) + 1) = b + (m : ℝ) + 1 by ring, ← mul_assoc,
      originMassRegularCoefficient_step]
    ring
  have hFrac : ((b + (↑(m + 1) : ℝ) + 1) * (2 * x) ^ (b + (↑(m + 1) : ℝ) + 1 - 1) * 2) *
        Real.Gamma (-b - (↑(m + 1) : ℝ) - 1) =
      -2 * ((2 * x) ^ (b + (m : ℝ) + 1) * Real.Gamma (-b - (m : ℝ) - 1)) := by
    simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    have hShift : -b - (m : ℝ) - 1 = (-b - ((m : ℝ) + 1) - 1) + 1 := by ring
    rw [hShift, Real.Gamma_add_one he, show b + ((m : ℝ) + 1) = b + (m : ℝ) + 1 by ring]
    ring
  unfold rhOriginNonintegerMassApprox
  convert hsum.fun_add (hPow.mul_const _) using 1
  rw [hS, hFrac]
  ring

private theorem abs_endpoint_primitive_le_power {F : ℝ → ℝ} {p K x : ℝ}
    (hp : -1 < p) (hF : ContinuousOn F (Ici 0)) (hF₀ : F 0 = 0)
    (hD : ∀ y > (0 : ℝ), DifferentiableAt ℝ F y) (hx : 0 < x)
    (hB : ∀ y > (0 : ℝ), |deriv F y| ≤ K * y ^ p) :
    |F x| ≤ (K / (p + 1)) * x ^ (p + 1) := by
  have hi : IntervalIntegrable (fun y : ℝ => K * y ^ p) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' hp).const_mul K
  have hdI : IntervalIntegrable (deriv F) volume 0 x := by
    apply hi.mono_fun' (measurable_deriv _).aestronglyMeasurable
    rw [uIoc_of_le hx.le]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    exact hB y hy.1
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
    (hF.mono Icc_subset_Ici_self) (fun y hy => (hD y hy.1).hasDerivAt) hdI
  rw [hF₀, sub_zero] at hEq
  calc
    |F x| = ‖∫ y in (0 : ℝ)..x, deriv F y‖ := by rw [hEq, Real.norm_eq_abs]
    _ ≤ ∫ y in (0 : ℝ)..x, ‖deriv F y‖ := intervalIntegral.norm_integral_le_integral_norm hx.le
    _ ≤ ∫ y in (0 : ℝ)..x, K * y ^ p :=
      intervalIntegral.integral_mono_on_of_le_Ioo hx.le hdI.norm hi fun y hy => hB y hy.1
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hp),
        Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
      ring

/-- All shapes `b+m` with `-1<b<0` admit the same expansion pattern, with an
explicitly given finite polynomial and the first noninteger power. -/
theorem exists_abs_rhOriginMass_sub_nonintegerApprox_le {b : ℝ} (hb : -1 < b) (hb₀ : b < 0)
    (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ),
      |rhOriginMass (b + m) x - rhOriginNonintegerMassApprox b m x| ≤ C * x ^ (b + m + 2) := by
  induction m with
  | zero =>
    let C := (1 / (b + 1) + 1 / (-b)) * (2 : ℝ) ^ (b + 2)
    have hb' : 0 < b + 1 := by linarith
    have hnB : 0 < -b := neg_pos.mpr hb₀
    refine ⟨C, by dsimp only [C]; positivity, fun x hx => ?_⟩
    have hGamma : Real.Gamma b = Real.Gamma (b + 1) / b := by
      rw [Real.Gamma_add_one hb₀.ne, mul_div_cancel_left₀ _ hb₀.ne]
    have hA : rhOriginNonintegerMassApprox b 0 x =
        Real.Gamma (b + 1) + (2 * x) ^ (b + 1) * Real.Gamma (-b - 1) -
          (2 * x) * (Real.Gamma (b + 1) / b) := by
      norm_num [rhOriginNonintegerMassApprox, rhOriginMassRegularCoefficient, Finset.sum_range_succ, hGamma]
      ring
    simp only [Nat.cast_zero, add_zero, hA]
    apply (abs_rhOriginMass_sub_negativeShapeLeading_le hb hb₀ hx).trans_eq
    rw [Real.mul_rpow zero_le_two hx.le, mul_assoc]
  | succ m ih =>
    obtain ⟨C, hC, hBound⟩ := ih
    let a : ℝ := b + (m : ℝ)
    have ha : -1 < a := by dsimp only [a]; linarith [Nat.cast_nonneg (α := ℝ) m]
    let F (x : ℝ) := rhOriginMass (a + 1) x - rhOriginNonintegerMassApprox b (m + 1) x
    have hFa : ContinuousOn F (Ici 0) :=
      ((continuousOn_rhOriginMass_nonneg (by linarith : -1 < a + 1)).sub
        (continuous_rhOriginNonintegerMassApprox hb (m + 1)).continuousOn)
    have hF₀ : F 0 = 0 := by
      dsimp only [F, a]
      rw [rhOriginMass_zero (by linarith : -1 < b + (m : ℝ) + 1),
        rhOriginNonintegerMassApprox_zero hb (m + 1), Nat.cast_add, Nat.cast_one]
      ring_nf
    have hDeriv (x : ℝ) (hx : 0 < x) :
        HasDerivAt F (-2 * (rhOriginMass a x - rhOriginNonintegerMassApprox b m x)) x := by
      convert (hasDerivAt_rhOriginMass (a + 1) hx).sub
          (hasDerivAt_rhOriginNonintegerMassApprox_succ hb m hx) using 1
      rw [add_sub_cancel_right]
      dsimp only [a]
      ring
    have hPow : 0 < a + 2 + 1 := by linarith
    refine ⟨(2 * C) / (a + 2 + 1), by positivity, fun x hx => ?_⟩
    have h := abs_endpoint_primitive_le_power (p := a + 2) (K := 2 * C)
      (by linarith) hFa hF₀ (fun y hy => (hDeriv y hy).differentiableAt) hx ?_
    · simpa only [F, a, Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one, add_assoc,
        show (1 : ℝ) + 2 = 2 + 1 by norm_num] using h
    · intro y hy
      rw [(hDeriv y hy).deriv, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hBound y hy) zero_le_two

/-- The nonnegative noninteger shapes of the paper are covered by the
previous statement with `m = floor(a) + 1` and `b = a - m`. -/
theorem exists_rhOriginMass_noninteger_expansion {a : ℝ} (ha : 0 ≤ a)
    (hna : ¬ isNonnegativeInteger a) :
    let m := ⌊a⌋₊ + 1
    let b := a - (m : ℝ)
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ),
      |rhOriginMass a x - rhOriginNonintegerMassApprox b m x| ≤ C * x ^ (a + 2) := by
  let m := ⌊a⌋₊ + 1
  let b := a - (m : ℝ)
  have hlt : (⌊a⌋₊ : ℝ) < a := lt_of_le_of_ne (Nat.floor_le ha) (fun h => hna ⟨⌊a⌋₊, h.symm⟩)
  have hUpper : a < (m : ℝ) := by
    simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one a
  have hb : -1 < b := by dsimp only [b, m]; push_cast; linarith
  have hb₀ : b < 0 := sub_neg.mpr hUpper
  obtain ⟨C, hC, hB⟩ := exists_abs_rhOriginMass_sub_nonintegerApprox_le hb hb₀ m
  have hba : b + (m : ℝ) = a := sub_add_cancel a _
  exact ⟨C, hC, fun x hx => by simpa only [hba] using hB x hx⟩

private def originLogLow (v : ℝ) : ℝ := v⁻¹ * expNegSubOne v
private def originLogHigh (v : ℝ) : ℝ := v⁻¹ * Real.exp (-v)

private theorem integrableOn_originLogLow {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn originLogLow (Ioc 0 t) := by
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp intervalIntegrable_const
  have hM : Measurable originLogLow := measurable_id.inv.mul
    ((Real.continuous_exp.measurable.comp measurable_id.neg).sub_const 1)
  apply hOne.mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
  rw [originLogLow, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hv.1.le), Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_expNegSubOne_le hv.1.le).1 (inv_nonneg.mpr hv.1.le)).trans_eq
    (inv_mul_cancel₀ hv.1.ne')

private theorem integrableOn_originLogHigh {t : ℝ} (ht : 0 < t) :
    IntegrableOn originLogHigh (Ioi t) := by
  have hI := (integrableOn_rpow_mul_exp (s := 0) (by norm_num)).mono_set (Ioi_subset_Ioi ht.le)
  have hE : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ioi t) :=
    hI.congr_fun (fun v _ => by simp only [Real.rpow_zero, one_mul]) measurableSet_Ioi
  have hM : Measurable originLogHigh := measurable_id.inv.mul (Real.continuous_exp.measurable.comp measurable_id.neg)
  apply (hE.const_mul t⁻¹).mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  have hv₀ : 0 < v := ht.trans hv
  rw [originLogHigh, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hv₀.le) (Real.exp_nonneg _))]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ ht hv.le) (Real.exp_nonneg _)

private theorem originLogLow_integral_add_high_eq_neg_gamma :
    (∫ v : ℝ in Ioc 0 1, originLogLow v) + (∫ v : ℝ in Ioi 1, originLogHigh v) =
      -Real.eulerMascheroniConstant := by
  let G (v : ℝ) := Real.log v * Real.exp (-v)
  let L (v : ℝ) := Real.log v * expNegSubOne v
  have hgM : Measurable G := Real.measurable_log.mul (Real.continuous_exp.measurable.comp measurable_id.neg)
  have hGL : IntegrableOn G (Ioc 0 1) := by
    have hLog : IntegrableOn Real.log (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log'
    apply hLog.norm.mono' hgM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    rw [show ‖G v‖ = ‖Real.log v‖ * Real.exp (-v) by
      dsimp only [G]; rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.1.le))
  have hGH : IntegrableOn G (Ioi 1) := by
    apply ((integrableOn_rpow_mul_exp (s := 1) (by norm_num)).mono_set
      (Ioi_subset_Ioi zero_le_one)).mono' hgM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv₀ : 0 < v := zero_lt_one.trans hv
    rw [show ‖G v‖ = Real.log v * Real.exp (-v) by
      exact Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hv.le) (Real.exp_nonneg _)), Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hv₀]) (Real.exp_nonneg _)
  have hDL (v : ℝ) (hv : 0 < v) : HasDerivAt L (originLogLow v - G v) v := by
    have h := (Real.hasDerivAt_log hv.ne').mul (((hasDerivAt_id' v).neg.exp).sub_const 1)
    dsimp only [L, G, originLogLow, expNegSubOne]
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have hDG (v : ℝ) (hv : 0 < v) : HasDerivAt G (originLogHigh v - G v) v := by
    have h := (Real.hasDerivAt_log hv.ne').mul ((hasDerivAt_id' v).neg.exp)
    dsimp only [G, originLogHigh]
    convert h using 1
    simp only [Pi.neg_apply]
    ring
  have hLlim : Tendsto L (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun v : ℝ => |Real.log v * v|) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.rpow_one, abs_zero] using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).abs
    apply squeeze_zero_norm' _ ht
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with v hv
    have hv₀ : 0 < v := hv
    rw [show ‖L v‖ = |Real.log v| * |expNegSubOne v| by dsimp only [L]; rw [Real.norm_eq_abs, abs_mul],
      abs_mul, abs_of_nonneg hv₀.le]
    exact mul_le_mul_of_nonneg_left (abs_expNegSubOne_le hv₀.le).1 (abs_nonneg _)
  have hGlim : Tendsto G atTop (𝓝 0) := by
    have ht : Tendsto (fun v : ℝ => v * Real.exp (-v)) atTop (𝓝 0) := by
      simpa only [Real.rpow_one, neg_mul, one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 zero_lt_one
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    have hv₀ : 0 < v := zero_lt_one.trans_le hv
    rw [show ‖G v‖ = Real.log v * Real.exp (-v) by
      exact Real.norm_of_nonneg (mul_nonneg (Real.log_nonneg hv) (Real.exp_nonneg _))]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hv₀]) (Real.exp_nonneg _)
  have hLInt : IntervalIntegrable (fun v => originLogLow v - G v) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_originLogLow zero_le_one).sub hGL)
  have hLC : Tendsto L (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [L, Real.log_one, zero_mul] using
      ((hDL 1 zero_lt_one).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hLow := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun v hv => hDL v hv.1) hLInt hLlim hLC
  rw [sub_zero, intervalIntegral.integral_of_le zero_le_one,
    integral_sub (integrableOn_originLogLow zero_le_one) hGL, sub_eq_zero] at hLow
  have hHigh := integral_Ioi_of_hasDerivAt_of_tendsto
    (hDG 1 zero_lt_one).continuousAt.continuousWithinAt
    (fun v hv => hDG v (zero_lt_one.trans hv))
    ((integrableOn_originLogHigh zero_lt_one).sub hGH) hGlim
  rw [show G 1 = 0 by simp [G], sub_zero,
    integral_sub (integrableOn_originLogHigh zero_lt_one) hGH, sub_eq_zero] at hHigh
  rw [hLow, hHigh, Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (setIntegral_union (disjoint_left.mpr fun _ hl hh => (lt_irrefl 1) (hh.trans_le hl.2))
    measurableSet_Ioi hGL hGH).symm

private theorem originIntegral_Ioc_split {f : ℝ → ℝ} {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (hL : IntegrableOn f (Ioc a t)) (hH : IntegrableOn f (Ioc t b)) :
    (∫ v : ℝ in Ioc a b, f v) = (∫ v : ℝ in Ioc a t, f v) + ∫ v : ℝ in Ioc t b, f v := by
  rw [← Ioc_union_Ioc_eq_Ioc hat htb]
  exact setIntegral_union (disjoint_left.mpr fun _ hl hh => (lt_irrefl t) (hh.1.trans_le hl.2))
    measurableSet_Ioc hL hH

private theorem originIntegral_Ioi_split {f : ℝ → ℝ} {a t : ℝ} (hat : a ≤ t)
    (hL : IntegrableOn f (Ioc a t)) (hH : IntegrableOn f (Ioi t)) :
    (∫ v : ℝ in Ioi a, f v) = (∫ v : ℝ in Ioc a t, f v) + ∫ v : ℝ in Ioi t, f v := by
  rw [← Ioc_union_Ioi_eq_Ioi hat]
  exact setIntegral_union (disjoint_left.mpr fun _ hl hh => (lt_irrefl t) (hh.trans_le hl.2))
    measurableSet_Ioi hL hH

private theorem integrableOn_inv_Ioc_of_pos {t r : ℝ} (ht : 0 < t) :
    IntegrableOn (fun v : ℝ => v⁻¹) (Ioc t r) := by
  have hC : ContinuousOn (fun v : ℝ => v⁻¹) (Icc t r) :=
    continuousOn_id.inv₀ fun v hv => (ht.trans_le hv.1).ne'
  exact hC.integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem integral_originLogHigh_eq {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    (∫ v : ℝ in Ioi t, originLogHigh v) =
      -Real.log t - Real.eulerMascheroniConstant - ∫ v : ℝ in Ioc 0 t, originLogLow v := by
  have hL := integrableOn_originLogLow (t := 1) zero_le_one
  have hLt := hL.mono_set (Ioc_subset_Ioc ht.le (le_refl 1))
  have hI := integrableOn_inv_Ioc_of_pos (r := 1) ht
  have hHt : IntegrableOn originLogHigh (Ioc t 1) :=
    (integrableOn_originLogHigh ht).mono_set Ioc_subset_Ioi_self
  have hEq : (∫ v : ℝ in Ioc t 1, originLogHigh v) =
      -Real.log t + ∫ v : ℝ in Ioc t 1, originLogLow v := by
    have he (v : ℝ) (_ : v ∈ Ioc t 1) : originLogHigh v = v⁻¹ + originLogLow v := by
      unfold originLogHigh originLogLow expNegSubOne
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc he, integral_add hI hLt, ← intervalIntegral.integral_of_le ht₁,
      integral_inv_of_pos ht zero_lt_one, one_div, Real.log_inv]
  rw [originIntegral_Ioi_split ht₁ hHt (integrableOn_originLogHigh zero_lt_one), hEq]
  have hSplit := originIntegral_Ioc_split ht.le ht₁ (integrableOn_originLogLow ht.le) hLt
  have hGamma := originLogLow_integral_add_high_eq_neg_gamma
  linarith only [hSplit, hGamma]

private theorem abs_integral_originLogLow_le {t : ℝ} (ht : 0 < t) :
    |∫ v : ℝ in Ioc 0 t, originLogLow v| ≤ t := by
  have hOne : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp intervalIntegrable_const
  calc
    _ ≤ ∫ v : ℝ in Ioc 0 t, |originLogLow v| := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ℝ in Ioc 0 t, (1 : ℝ) :=
      setIntegral_mono_on (integrableOn_originLogLow ht.le).abs hOne measurableSet_Ioc fun v hv => by
        rw [originLogLow, abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.1.le)]
        exact (mul_le_mul_of_nonneg_left (abs_expNegSubOne_le hv.1.le).1 (inv_nonneg.mpr hv.1.le)).trans_eq
          (inv_mul_cancel₀ hv.1.ne')
    _ = _ := by rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul, mul_one]

private def originLogLowError (t v : ℝ) : ℝ := originLogLow v * expNegSubOne (t / v)
private def originLogHighError (t v : ℝ) : ℝ := originLogHigh v * expNegSubOne (t / v)

private theorem originLogLowError_bounds {t v : ℝ} (ht : 0 < t) (hv : 0 < v) :
    |originLogLowError t v| ≤ 1 ∧ |originLogLowError t v| ≤ t * v⁻¹ := by
  have hV : |originLogLow v| ≤ 1 := by
    rw [originLogLow, abs_mul, abs_of_nonneg (inv_nonneg.mpr hv.le)]
    exact (mul_le_mul_of_nonneg_left (abs_expNegSubOne_le hv.le).1 (inv_nonneg.mpr hv.le)).trans_eq
      (inv_mul_cancel₀ hv.ne')
  have hExp := abs_expNegSubOne_le (div_nonneg ht.le hv.le)
  rw [originLogLowError, abs_mul]
  rw [← div_eq_mul_inv]
  exact ⟨(mul_le_of_le_one_left (abs_nonneg _) hV).trans hExp.2,
    (mul_le_of_le_one_left (abs_nonneg _) hV).trans hExp.1⟩

private theorem originLogHighError_bound {t v : ℝ} (ht : 0 < t) (hv : 1 ≤ v) :
    |originLogHighError t v| ≤ t * Real.exp (-v) := by
  have hv₀ : 0 < v := zero_lt_one.trans_le hv
  have hi : v⁻¹ ≤ 1 := (inv_le_one₀ hv₀).mpr hv
  have hE := (abs_expNegSubOne_le (div_nonneg ht.le hv₀.le)).1
  rw [originLogHighError, originLogHigh, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hv₀.le)
    (Real.exp_nonneg _))]
  calc
    _ ≤ (v⁻¹ * Real.exp (-v)) * (t / v) :=
      mul_le_mul_of_nonneg_left hE (mul_nonneg (inv_nonneg.mpr hv₀.le) (Real.exp_nonneg _))
    _ = (t * Real.exp (-v)) * (v⁻¹ * v⁻¹) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_right (mul_nonneg ht.le (Real.exp_nonneg _))
      ((mul_le_of_le_one_right (inv_nonneg.mpr hv₀.le) hi).trans hi)

private theorem integral_originLogLowError_abs_le {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    IntegrableOn (originLogLowError t) (Ioc 0 1) ∧
      |∫ v : ℝ in Ioc 0 1, originLogLowError t v| ≤ t * (1 + |Real.log t|) := by
  let R := originLogLowError t
  have hM : Measurable R := by
    unfold R originLogLowError originLogLow expNegSubOne
    fun_prop
  have hI₀ : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp intervalIntegrable_const
  have hI₁ : IntegrableOn (fun v : ℝ => t * v⁻¹) (Ioc t 1) :=
    (integrableOn_inv_Ioc_of_pos ht).const_mul _
  have hL : IntegrableOn R (Ioc 0 t) := by
    apply hI₀.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    exact (originLogLowError_bounds ht hv.1).1
  have hH : IntegrableOn R (Ioc t 1) := by
    apply hI₁.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    exact (originLogLowError_bounds ht (ht.trans hv.1)).2
  refine ⟨?_, ?_⟩
  · rw [← Ioc_union_Ioc_eq_Ioc ht.le ht₁]
    exact hL.union hH
  · have hSplit := originIntegral_Ioc_split ht.le ht₁ hL.abs hH.abs
    calc
      |∫ v : ℝ in Ioc 0 1, R v| ≤ ∫ v : ℝ in Ioc 0 1, |R v| := abs_integral_le_integral_abs
      _ = _ := hSplit
      _ ≤ (∫ _ : ℝ in Ioc 0 t, (1 : ℝ)) + ∫ v : ℝ in Ioc t 1, t * v⁻¹ :=
        add_le_add (setIntegral_mono_on hL.abs hI₀ measurableSet_Ioc fun v hv =>
          (originLogLowError_bounds ht hv.1).1) (setIntegral_mono_on hH.abs hI₁ measurableSet_Ioc fun v hv =>
          (originLogLowError_bounds ht (ht.trans hv.1)).2)
      _ = _ := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le ht.le, sub_zero, smul_eq_mul, mul_one,
          integral_const_mul, ← intervalIntegral.integral_of_le ht₁, integral_inv_of_pos ht zero_lt_one,
          one_div, Real.log_inv, abs_of_nonpos (Real.log_nonpos ht.le ht₁), mul_add, mul_one]

private theorem integral_originLogHighError_abs_le {t : ℝ} (ht : 0 < t) :
    IntegrableOn (originLogHighError t) (Ioi 1) ∧
      |∫ v : ℝ in Ioi 1, originLogHighError t v| ≤ t := by
  let R := originLogHighError t
  have hM : Measurable R := by
    unfold R originLogHighError originLogHigh expNegSubOne
    fun_prop
  have hE : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using (integrableOn_rpow_mul_exp (s := 0) (by norm_num))
  have hI : IntegrableOn (fun v : ℝ => t * Real.exp (-v)) (Ioi 1) :=
    (hE.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
  have hR : IntegrableOn R (Ioi 1) := by
    apply hI.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact originLogHighError_bound ht hv.le
  refine ⟨hR, ?_⟩
  have hGamma : (∫ v : ℝ in Ioi 0, Real.exp (-v)) = 1 := by
    simpa only [sub_self, Real.rpow_zero, mul_one, Real.Gamma_one] using (Real.Gamma_eq_integral zero_lt_one).symm
  calc
    _ ≤ ∫ v : ℝ in Ioi 1, |R v| := abs_integral_le_integral_abs
    _ ≤ ∫ v : ℝ in Ioi 1, t * Real.exp (-v) :=
      setIntegral_mono_on hR.abs hI measurableSet_Ioi fun _ hv => originLogHighError_bound ht hv.le
    _ ≤ t * ∫ v : ℝ in Ioi 0, Real.exp (-v) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ ht.le
      exact setIntegral_mono_set hE (ae_of_all _ fun _ => Real.exp_nonneg _)
        (Eventually.of_forall fun _ hv => zero_lt_one.trans hv)
    _ = _ := by rw [hGamma, mul_one]

/-- The logarithmic endpoint divergence of the derivative of the zero-shape
mass, including its exact finite part. -/
theorem abs_rhOriginMass_negOne_sub_log_le {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    |rhOriginMass (-1) (t / 2) + Real.log t + 2 * Real.eulerMascheroniConstant| ≤
      t * (3 + |Real.log t|) := by
  let M := rhOriginPositiveDensity (-1) (t / 2)
  let P := inverseExponentialWeight (-1) t
  let EL := originLogLowError t
  let EH := originLogHighError t
  have hMI := integrableOn_rhOriginPositiveDensity_of_pos (-1) (half_pos ht)
  obtain ⟨hPI, hP⟩ := inverseExponentialWeight_change_variables (-1) ht
  have hPL : (∫ v : ℝ in Ioc 0 1, P v) = ∫ v : ℝ in Ioi t, originLogHigh v := by
    simpa only [P, show (-1 : ℝ) + 1 = 0 by norm_num, show -(-1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_zero, one_mul, Real.rpow_neg_one, integral_Ici_eq_integral_Ioi, originLogHigh] using hP
  obtain ⟨hEL, hEBL⟩ := integral_originLogLowError_abs_le ht ht₁
  obtain ⟨hEH, hEBH⟩ := integral_originLogHighError_abs_le ht
  have hLI := integrableOn_originLogLow (t := 1) zero_le_one
  have hHI := integrableOn_originLogHigh (t := 1) zero_lt_one
  have hML (v : ℝ) (_ : v ∈ Ioc 0 1) : M v = (P v + originLogLow v) + EL v := by
    simp only [M, rhOriginPositiveDensity, P, inverseExponentialWeight, originLogLow, EL,
      originLogLowError, expNegSubOne, Real.rpow_neg_one,
      show 2 * (t / 2) = t by ring, Real.exp_sub, div_eq_mul_inv (Real.exp (-v)), ← Real.exp_neg]
    ring
  have hMH (v : ℝ) (_ : v ∈ Ioi 1) : M v = originLogHigh v + EH v := by
    simp only [M, rhOriginPositiveDensity, originLogHigh, EH, originLogHighError, expNegSubOne,
      Real.rpow_neg_one, show 2 * (t / 2) = t by ring, Real.exp_sub, div_eq_mul_inv (Real.exp (-v)), ← Real.exp_neg]
    ring
  have hIL : (∫ v : ℝ in Ioc 0 1, M v) =
      ((∫ v : ℝ in Ioc 0 1, P v) + ∫ v : ℝ in Ioc 0 1, originLogLow v) + ∫ v : ℝ in Ioc 0 1, EL v := by
    have hp : IntegrableOn P (Ioc 0 1) := hPI
    have hpL : IntegrableOn (fun v => P v + originLogLow v) (Ioc 0 1) := hp.add hLI
    have he : IntegrableOn EL (Ioc 0 1) := hEL
    rw [setIntegral_congr_fun measurableSet_Ioc hML, integral_add hpL he, integral_add hp hLI]
  have hIH : (∫ v : ℝ in Ioi 1, M v) =
      (∫ v : ℝ in Ioi 1, originLogHigh v) + ∫ v : ℝ in Ioi 1, EH v := by
    have he : IntegrableOn EH (Ioi 1) := hEH
    rw [setIntegral_congr_fun measurableSet_Ioi hMH, integral_add hHI he]
  have hMS : rhOriginMass (-1) (t / 2) + Real.log t + 2 * Real.eulerMascheroniConstant =
      -(∫ v : ℝ in Ioc 0 t, originLogLow v) + (∫ v : ℝ in Ioc 0 1, EL v) + ∫ v : ℝ in Ioi 1, EH v := by
    change (∫ v : ℝ in Ioi 0, M v) + Real.log t + 2 * Real.eulerMascheroniConstant = _
    rw [originIntegral_Ioi_split zero_le_one (hMI.mono_set Ioc_subset_Ioi_self)
      (hMI.mono_set (Ioi_subset_Ioi zero_le_one)), hIL, hIH, hPL, integral_originLogHigh_eq ht ht₁]
    linarith only [originLogLow_integral_add_high_eq_neg_gamma]
  rw [hMS]
  calc
    _ ≤ |-(∫ v : ℝ in Ioc 0 t, originLogLow v) + ∫ v : ℝ in Ioc 0 1, EL v| +
        |∫ v : ℝ in Ioi 1, EH v| := abs_add_le _ _
    _ ≤ t + t * (1 + |Real.log t|) + t := by
      apply add_le_add ((abs_add_le _ _).trans _) hEBH
      rw [abs_neg]
      exact add_le_add (abs_integral_originLogLow_le ht) hEBL
    _ = _ := by ring

private theorem abs_le_endpoint_majorant {F P F' P' : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hF : ContinuousOn F (Icc 0 x)) (hP : ContinuousOn P (Icc 0 x))
    (hF₀ : F 0 = 0) (hP₀ : P 0 = 0)
    (hFD : ∀ y ∈ Ioo 0 x, HasDerivAt F (F' y) y)
    (hPD : ∀ y ∈ Ioo 0 x, HasDerivAt P (P' y) y)
    (hB : ∀ y ∈ Ioo 0 x, |F' y| ≤ P' y) : |F x| ≤ P x := by
  have hplus : MonotoneOn (fun t => P t + F t) (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => P' t + F' t)
      (convex_Icc 0 x) (hP.add hF)
    · rw [interior_Icc]
      exact fun y hy => ((hPD y hy).add (hFD y hy)).hasDerivWithinAt
    · rw [interior_Icc]
      intro y hy
      linarith [(abs_le.mp (hB y hy)).1]
  have hminus : MonotoneOn (fun t => P t - F t) (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => P' t - F' t)
      (convex_Icc 0 x) (hP.sub hF)
    · rw [interior_Icc]
      exact fun y hy => ((hPD y hy).sub (hFD y hy)).hasDerivWithinAt
    · rw [interior_Icc]
      intro y hy
      exact sub_nonneg.mpr ((abs_le.mp (hB y hy)).2)
  have hp := hplus ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx.le
  have hm := hminus ⟨le_rfl, hx.le⟩ ⟨hx.le, le_rfl⟩ hx.le
  simp only [hF₀, hP₀, add_zero, sub_zero] at hp hm
  exact abs_le.mpr ⟨by linarith, le_of_sub_nonneg hm⟩

/-- The constant and logarithmic terms in the origin mass at shape zero. -/
def rhOriginZeroMassApprox (x : ℝ) : ℝ :=
  1 + 2 * x * (Real.log (2 * x) + 2 * Real.eulerMascheroniConstant - 1)

private theorem continuous_rhOriginZeroMassApprox : Continuous rhOriginZeroMassApprox := by
  have he (y : ℝ) : rhOriginZeroMassApprox y =
      1 + ((2 * y) * Real.log (2 * y) + (2 * y) * (2 * Real.eulerMascheroniConstant - 1)) := by
    unfold rhOriginZeroMassApprox
    ring
  rw [show rhOriginZeroMassApprox = _ from funext he]
  exact continuous_const.add ((Real.continuous_mul_log.comp
    (continuous_const.mul continuous_id)).add ((continuous_const.mul continuous_id).mul continuous_const))

private theorem hasDerivAt_rhOriginZeroMassApprox {x : ℝ} (hx : 0 < x) :
    HasDerivAt rhOriginZeroMassApprox (2 * (Real.log (2 * x) + 2 * Real.eulerMascheroniConstant)) x := by
  have hT : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
  have hL := hT.log (by positivity : (2 : ℝ) * x ≠ 0)
  have h := (hT.mul ((hL.add_const (2 * Real.eulerMascheroniConstant)).sub_const 1)).const_add 1
  unfold rhOriginZeroMassApprox
  convert h using 1
  field_simp [hx.ne']
  ring

/-- The exact Euler–Mascheroni term at shape zero, with a quantitative
`x²(1+|log x|)` error bound. -/
theorem abs_rhOriginMass_zeroShape_sub_approx_le {x : ℝ} (hx : 0 < x) (hx₁ : 2 * x ≤ 1) :
    |rhOriginMass 0 x - rhOriginZeroMassApprox x| ≤ x ^ 2 * (7 - 2 * Real.log (2 * x)) := by
  let F (y : ℝ) := rhOriginMass 0 y - rhOriginZeroMassApprox y
  let P (y : ℝ) := y ^ 2 * (7 - 2 * Real.log (2 * y))
  have hF : ContinuousOn F (Icc 0 x) :=
    ((continuousOn_rhOriginMass_nonneg (a := 0) (by norm_num)).sub
      continuous_rhOriginZeroMassApprox.continuousOn).mono Icc_subset_Ici_self
  have hF₀ : F 0 = 0 := by
    simp only [F, rhOriginMass_zero (a := 0) (by norm_num), zero_add, Real.Gamma_one,
      rhOriginZeroMassApprox, mul_zero, zero_mul, add_zero, sub_self]
  have hP₀ : P 0 = 0 := by simp [P]
  have hP : Continuous P := by
    have he (y : ℝ) : P y = 7 * y ^ 2 - y * ((2 * y) * Real.log (2 * y)) := by
      dsimp only [P]
      ring
    rw [show P = _ from funext he]
    exact (continuous_const.mul (continuous_id.pow 2)).sub
      (continuous_id.mul (Real.continuous_mul_log.comp (continuous_const.mul continuous_id)))
  have hPD (y : ℝ) (hy : 0 < y) : HasDerivAt P (4 * y * (3 - Real.log (2 * y))) y := by
    have hT : HasDerivAt (fun z : ℝ => 2 * z) 2 y := by
      simpa only [mul_one] using (hasDerivAt_id' y).const_mul 2
    have hL := hT.log (by positivity : (2 : ℝ) * y ≠ 0)
    have h := (hasDerivAt_pow 2 y).mul ((hL.const_mul 2).const_sub 7)
    convert h using 1
    norm_num
    field_simp [hy.ne']
    ring
  have hFD (y : ℝ) (hy : 0 < y) : HasDerivAt F
      (-2 * (rhOriginMass (-1) y + Real.log (2 * y) + 2 * Real.eulerMascheroniConstant)) y := by
    have h := (hasDerivAt_rhOriginMass 0 hy).sub (hasDerivAt_rhOriginZeroMassApprox hy)
    convert h using 1
    rw [zero_sub]
    ring
  apply abs_le_endpoint_majorant hx hF hP.continuousOn hF₀ hP₀
    (fun y hy => hFD y hy.1) (fun y hy => hPD y hy.1)
  intro y hy
  have hy₁ : (2 : ℝ) * y ≤ 1 := (mul_le_mul_of_nonneg_left hy.2.le zero_le_two).trans hx₁
  have ht : 0 < (2 : ℝ) * y := mul_pos zero_lt_two hy.1
  have h := abs_rhOriginMass_negOne_sub_log_le ht hy₁
  rw [show (2 * y) / 2 = y by ring,
    abs_of_nonpos (Real.log_nonpos ht.le hy₁)] at h
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left h zero_le_two).trans_eq (by ring)

/-- The regular terms through degree `m` and the first logarithmic term of
the integer-shape origin mass. -/
def rhOriginIntegerMassApprox (m : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range (m + 1), rhOriginMassRegularCoefficient m k * x ^ k) +
    ((-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)) * ((2 * x) ^ (m + 1) *
      (Real.log (2 * x) + (2 * Real.eulerMascheroniConstant - (harmonic (m + 1) : ℝ))))

private theorem rhOriginIntegerMassApprox_zeroShape : rhOriginIntegerMassApprox 0 = rhOriginZeroMassApprox := by
  funext x
  have hh : (harmonic 1 : ℝ) = 1 := by norm_num [show 1 = (0 : ℕ) + 1 by rfl, harmonic_succ, harmonic_zero]
  have hr : rhOriginMassRegularCoefficient 0 0 = 1 := by norm_num [rhOriginMassRegularCoefficient]
  simp only [rhOriginIntegerMassApprox, rhOriginZeroMassApprox, Nat.zero_add, Finset.range_one,
    Finset.sum_singleton, Nat.cast_zero, hr, hh, pow_zero, pow_one, Nat.factorial_one, Nat.cast_one,
    div_one, one_mul]
  ring

private theorem rhOriginIntegerMassApprox_at_zero (m : ℕ) :
    rhOriginIntegerMassApprox m 0 = Real.Gamma ((m : ℝ) + 1) := by
  unfold rhOriginIntegerMassApprox
  rw [Finset.sum_range_succ']
  simp [rhOriginMassRegularCoefficient]

private theorem continuous_rhOriginIntegerMassApprox (m : ℕ) :
    Continuous (rhOriginIntegerMassApprox m) := by
  let q := 2 * Real.eulerMascheroniConstant - (harmonic (m + 1) : ℝ)
  have hT : Continuous (fun y : ℝ => 2 * y) := continuous_const.mul continuous_id
  have hLog : Continuous (fun y : ℝ => (2 * y) ^ (m + 1) * (Real.log (2 * y) + q)) := by
    have he (y : ℝ) : (2 * y) ^ (m + 1) * (Real.log (2 * y) + q) =
        (2 * y) ^ m * ((2 * y) * Real.log (2 * y)) + (2 * y) ^ (m + 1) * q := by
      rw [pow_succ]
      ring
    simp_rw [he]
    exact ((hT.pow m).mul (Real.continuous_mul_log.comp hT)).add ((hT.pow (m + 1)).mul continuous_const)
  unfold rhOriginIntegerMassApprox
  exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_id.pow k)).add
    (continuous_const.mul hLog)

private theorem hasDerivAt_originMassRegularPoly_succ (a : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (fun y => ∑ k ∈ Finset.range (m + 1), rhOriginMassRegularCoefficient (a + 1) k * y ^ k)
      (-2 * ∑ k ∈ Finset.range m, rhOriginMassRegularCoefficient a k * x ^ k) x := by
  have h : HasDerivAt (fun y => ∑ k ∈ Finset.range (m + 1),
      rhOriginMassRegularCoefficient (a + 1) k * y ^ k)
      (∑ k ∈ Finset.range (m + 1), rhOriginMassRegularCoefficient (a + 1) k * ((k : ℝ) * x ^ (k - 1))) x := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hasDerivAt_pow k x).const_mul _
  convert h using 1
  symm
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← mul_assoc, originMassRegularCoefficient_step]
  ring

private theorem hasDerivAt_scaledPow_mul_log_add (m : ℕ) (q : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => (2 * y) ^ (m + 1) * (Real.log (2 * y) + q))
      (2 * (2 * x) ^ m * (((m : ℝ) + 1) * (Real.log (2 * x) + q) + 1)) x := by
  have hT : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
  have hL := (hT.log (by positivity : (2 : ℝ) * x ≠ 0)).add_const q
  have h := (hT.pow (m + 1)).mul hL
  convert h using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply]
  rw [pow_succ (2 * x) m]
  field_simp [hx.ne']

private theorem hasDerivAt_rhOriginIntegerMassApprox_succ (m : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rhOriginIntegerMassApprox (m + 1)) (-2 * rhOriginIntegerMassApprox m x) x := by
  let q := 2 * Real.eulerMascheroniConstant - (harmonic (m + 1 + 1) : ℝ)
  let q₀ := 2 * Real.eulerMascheroniConstant - (harmonic (m + 1) : ℝ)
  let c := (-1 : ℝ) ^ (m + 1) / ((m + 1 + 1).factorial : ℝ)
  let c₀ := (-1 : ℝ) ^ m / ((m + 1).factorial : ℝ)
  have hP := hasDerivAt_originMassRegularPoly_succ (m := m + 1) (a := (m : ℝ)) x
  have hPow := (hasDerivAt_scaledPow_mul_log_add (m + 1) q hx).const_mul c
  have hQ : q = q₀ - (((m : ℝ) + 1) + 1)⁻¹ := by
    have hr : (harmonic (m + 1 + 1) : ℝ) = (harmonic (m + 1) : ℝ) + ((m : ℝ) + 1 + 1)⁻¹ := by
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add, Nat.cast_one,
        Nat.cast_add, Nat.cast_one]
    dsimp only [q, q₀]
    rw [hr]
    ring
  have he : ((m : ℝ) + 1) + 1 ≠ 0 := by positivity
  have hc : c * (((m : ℝ) + 1) + 1) = -c₀ := by
    dsimp only [c, c₀]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one]
    have hf : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [he, hf]
  have hFactor : (((m : ℝ) + 1) + 1) * (Real.log (2 * x) + q) + 1 =
      (((m : ℝ) + 1) + 1) * (Real.log (2 * x) + q₀) := by
    rw [hQ]
    field_simp [he]
    ring
  unfold rhOriginIntegerMassApprox
  convert hP.fun_add hPow using 1
  · simp only [Nat.cast_add, Nat.cast_one, q, c]
  · simp only [Nat.cast_add, Nat.cast_one, c₀] at hc ⊢
    rw [hFactor]
    change -2 * ((∑ k ∈ Finset.range (m + 1), rhOriginMassRegularCoefficient (m : ℝ) k * x ^ k) +
        c₀ * ((2 * x) ^ (m + 1) * (Real.log (2 * x) + q₀))) =
      -2 * (∑ k ∈ Finset.range (m + 1), rhOriginMassRegularCoefficient (m : ℝ) k * x ^ k) +
        c * (2 * (2 * x) ^ (m + 1) * ((((m : ℝ) + 1) + 1) * (Real.log (2 * x) + q₀)))
    rw [show c * (2 * (2 * x) ^ (m + 1) * ((((m : ℝ) + 1) + 1) * (Real.log (2 * x) + q₀))) =
        (c * (((m : ℝ) + 1) + 1)) * (2 * (2 * x) ^ (m + 1) * (Real.log (2 * x) + q₀)) by ring,
      hc]
    ring

private theorem continuous_pow_mul_one_sub_log (k : ℕ) :
    Continuous (fun y : ℝ => y ^ (k + 1) * (1 - Real.log (2 * y))) := by
  have he (y : ℝ) : y ^ (k + 1) * (1 - Real.log (2 * y)) =
      y ^ (k + 1) - (1 / 2 : ℝ) * (y ^ k * ((2 * y) * Real.log (2 * y))) := by
    rw [pow_succ]
    ring
  simp_rw [he]
  exact (continuous_id.pow (k + 1)).sub (continuous_const.mul ((continuous_id.pow k).mul
    (Real.continuous_mul_log.comp (continuous_const.mul continuous_id))))

private theorem hasDerivAt_pow_mul_one_sub_log (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => y ^ (k + 1) * (1 - Real.log (2 * y)))
      (x ^ k * (((k : ℝ) + 1) * (1 - Real.log (2 * x)) - 1)) x := by
  have hT : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
  have hL := (hT.log (by positivity : (2 : ℝ) * x ≠ 0)).const_sub 1
  have h := (hasDerivAt_pow (k + 1) x).mul hL
  convert h using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  rw [pow_succ x k]
  field_simp [hx.ne']
  ring

/-- The mass at every nonnegative integer shape has its regular terms and
the exact leading logarithmic term, with a remainder of order
`x^(m+2) (1+|log(2*x)|)`. -/
theorem exists_rhOriginMass_integer_expansion (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ 1 →
      |rhOriginMass (m : ℝ) x - rhOriginIntegerMassApprox m x| ≤
        C * (x ^ (m + 2) * (1 + |Real.log (2 * x)|)) := by
  induction m with
  | zero =>
    refine ⟨7, by norm_num, fun x hx hx₁ => ?_⟩
    rw [rhOriginIntegerMassApprox_zeroShape, Nat.cast_zero, Nat.zero_add]
    have h := abs_rhOriginMass_zeroShape_sub_approx_le hx hx₁
    apply h.trans
    rw [abs_of_nonpos (Real.log_nonpos (by positivity) hx₁)]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (Real.log_nonpos (by positivity) hx₁)]
  | succ m ih =>
    obtain ⟨C, hC, hBound⟩ := ih
    refine ⟨2 * C, by positivity, fun x hx hx₁ => ?_⟩
    let F (y : ℝ) := rhOriginMass ((m : ℝ) + 1) y - rhOriginIntegerMassApprox (m + 1) y
    let P (y : ℝ) := (2 * C) * (y ^ (m + 2 + 1) * (1 - Real.log (2 * y)))
    have hC' : 0 ≤ 2 * C := mul_nonneg zero_le_two hC.le
    have hm₁ : -1 < (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hF : ContinuousOn F (Icc 0 x) :=
      ((continuousOn_rhOriginMass_nonneg hm₁).sub
        (continuous_rhOriginIntegerMassApprox (m + 1)).continuousOn).mono Icc_subset_Ici_self
    have hF₀ : F 0 = 0 := by
      dsimp only [F]
      rw [rhOriginMass_zero hm₁,
        rhOriginIntegerMassApprox_at_zero, Nat.cast_add, Nat.cast_one, sub_self]
    have hP : Continuous P := continuous_const.mul (continuous_pow_mul_one_sub_log (m + 2))
    have hP₀ : P 0 = 0 := by simp [P]
    have hFD (y : ℝ) (hy : 0 < y) : HasDerivAt F
        (-2 * (rhOriginMass (m : ℝ) y - rhOriginIntegerMassApprox m y)) y := by
      have h := (hasDerivAt_rhOriginMass ((m : ℝ) + 1) hy).sub (hasDerivAt_rhOriginIntegerMassApprox_succ m hy)
      convert h using 1
      rw [add_sub_cancel_right]
      ring
    have hPD (y : ℝ) (hy : 0 < y) : HasDerivAt P
        ((2 * C) * (y ^ (m + 2) * ((((m + 2 : ℕ) : ℝ) + 1) * (1 - Real.log (2 * y)) - 1))) y :=
      (hasDerivAt_pow_mul_one_sub_log (m + 2) hy).const_mul (2 * C)
    have h := abs_le_endpoint_majorant hx hF hP.continuousOn hF₀ hP₀
      (fun y hy => hFD y hy.1) (fun y hy => hPD y hy.1) ?_
    · simpa only [F, P, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one, add_assoc,
        show (1 : ℕ) + 2 = 2 + 1 by decide, ← sub_eq_add_neg,
        abs_of_nonpos (Real.log_nonpos (by positivity) hx₁)] using h
    · intro y hy
      have hy₁ : (2 : ℝ) * y ≤ 1 := (mul_le_mul_of_nonneg_left hy.2.le zero_le_two).trans hx₁
      have hlog := Real.log_nonpos (mul_nonneg zero_le_two hy.1.le) hy₁
      have hUnit : 1 ≤ 1 - Real.log (2 * y) := by linarith
      have hm : (1 : ℝ) ≤ (((m + 2 : ℕ) : ℝ)) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
      have hProd : 1 ≤ (((m + 2 : ℕ) : ℝ)) * (1 - Real.log (2 * y)) := one_le_mul_of_one_le_of_one_le hm hUnit
      have hB := hBound y hy.1 hy₁
      rw [abs_of_nonpos hlog] at hB
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc
        _ ≤ 2 * (C * (y ^ (m + 2) * (1 - Real.log (2 * y)))) :=
          mul_le_mul_of_nonneg_left hB zero_le_two
        _ = (2 * C) * (y ^ (m + 2) * (1 - Real.log (2 * y))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith only [hProd])
          (pow_nonneg hy.1.le _)) hC'

end PainleveOrthogonalSymplectic
