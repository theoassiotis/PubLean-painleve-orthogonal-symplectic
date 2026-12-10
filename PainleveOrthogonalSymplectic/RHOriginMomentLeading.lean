module

public import PainleveOrthogonalSymplectic.RHOriginParameter
import all PainleveOrthogonalSymplectic.RHOriginParameter
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! The first three terms of the real origin mass for negative shape.
The fractional term comes from a convergent compensated Mellin integral.
The linear term is the same Mellin integral at the original shape. -/

open Filter MeasureTheory Set
open scoped Asymptotics Topology

open private integrableOn_rpow_mul_exp from PainleveOrthogonalSymplectic.RHOriginParameter

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private def expNegSubOne (v : ℝ) : ℝ := Real.exp (-v) - 1

private theorem abs_expNegSubOne_le {v : ℝ} (hv : 0 ≤ v) :
    |expNegSubOne v| ≤ v ∧ |expNegSubOne v| ≤ 1 := by
  have hE := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)
  rw [expNegSubOne, abs_of_nonpos (sub_nonpos.mpr hE)]
  constructor
  · linarith [Real.add_one_le_exp (-v)]
  · linarith [Real.exp_nonneg (-v)]

private theorem expNegSubOne_add_bounds {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ expNegSubOne v + v ∧ expNegSubOne v + v ≤ v ∧ expNegSubOne v + v ≤ v ^ 2 := by
  have h₀ : 0 ≤ expNegSubOne v + v := by
    unfold expNegSubOne
    linarith [Real.add_one_le_exp (-v)]
  have h₁ : expNegSubOne v + v ≤ v := by
    unfold expNegSubOne
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv)]
  refine ⟨h₀, h₁, ?_⟩
  by_cases h : v ≤ 1
  · have hTaylor := Real.abs_exp_sub_one_sub_id_le (x := -v) (by simpa only [abs_neg, abs_of_nonneg hv])
    have he : Real.exp (-v) - 1 - -v = expNegSubOne v + v := by unfold expNegSubOne; ring
    rwa [he, abs_of_nonneg h₀, neg_sq] at hTaylor
  · exact h₁.trans (by nlinarith [le_of_not_ge h])

private theorem integrableOn_origin_rpow_low {s u : ℝ} (hs : -1 < s) (hu : 0 ≤ u) :
    IntegrableOn (fun v : ℝ => v ^ s) (Ioc 0 u) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp (intervalIntegral.intervalIntegrable_rpow' hs)

private theorem rpow_mul_self_shift {v s : ℝ} (hv : 0 < v) : v ^ s * v = v ^ (s + 1) := by
  rw [Real.rpow_add_one hv.ne']

private theorem integrableOn_compensatedMellin {p : ℝ} (hp : -1 < p) (hp₀ : p < 0) :
    IntegrableOn (fun v : ℝ => v ^ (p - 1) * expNegSubOne v) (Ioi 0) := by
  let W (v : ℝ) := v ^ (p - 1) * expNegSubOne v
  have hM : Measurable W := by
    exact (measurable_id.pow_const (p - 1)).mul ((Real.continuous_exp.measurable.comp measurable_id.neg).sub_const 1)
  have hLow : IntegrableOn W (Ioc 0 1) := by
    apply (integrableOn_origin_rpow_low hp zero_le_one).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    rw [show ‖W v‖ = v ^ (p - 1) * |expNegSubOne v| by
      dsimp only [W]
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hv.1.le _), Real.norm_eq_abs]]
    exact (mul_le_mul_of_nonneg_left (abs_expNegSubOne_le hv.1.le).1 (Real.rpow_nonneg hv.1.le _)).trans_eq
      (by rw [rpow_mul_self_shift hv.1, sub_add_cancel])
  have hHigh : IntegrableOn W (Ioi 1) := by
    apply (integrableOn_Ioi_rpow_of_lt (by linarith : p - 1 < -1) zero_lt_one).mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv₀ : 0 < v := zero_lt_one.trans hv
    rw [show ‖W v‖ = v ^ (p - 1) * |expNegSubOne v| by
      dsimp only [W]
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hv₀.le _), Real.norm_eq_abs]]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hv₀.le _) (abs_expNegSubOne_le hv₀.le).2
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hLow.union hHigh

/-- The compensated Mellin integral that supplies both the fractional and
linear terms of the origin moment. Its integrability holds at both endpoints. -/
theorem integral_compensatedMellin_eq_Gamma_div {p : ℝ} (hp : -1 < p) (hp₀ : p < 0) :
    (∫ v : ℝ in Ioi 0, v ^ (p - 1) * (Real.exp (-v) - 1)) = Real.Gamma (p + 1) / p := by
  let W (v : ℝ) := v ^ (p - 1) * expNegSubOne v
  let U (v : ℝ) := v ^ p * Real.exp (-v)
  let F (v : ℝ) := v ^ p * expNegSubOne v
  have hF₀ : F 0 = 0 := by simp [F, expNegSubOne]
  have hAtZero : ContinuousWithinAt F (Ici 0) 0 := by
    rw [ContinuousWithinAt, hF₀]
    have hPow : Tendsto (fun v : ℝ => v ^ (p + 1)) (𝓝[≥] 0) (𝓝 0) := by
      have hp' : 0 < p + 1 := by linarith
      simpa only [Real.zero_rpow hp'.ne'] using
        ((Real.continuousAt_rpow_const 0 (p + 1) (Or.inr hp'.le)).tendsto.mono_left nhdsWithin_le_nhds)
    apply squeeze_zero_norm' _ hPow
    filter_upwards [self_mem_nhdsWithin (s := Ici (0 : ℝ))] with v hv
    rcases (show 0 ≤ v from hv).eq_or_lt with rfl | hv'
    · simp [hF₀, Real.zero_rpow (by linarith : p + 1 ≠ 0)]
    · rw [show ‖F v‖ = v ^ p * |expNegSubOne v| by
        dsimp only [F]
        rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hv'.le _), Real.norm_eq_abs]]
      exact (mul_le_mul_of_nonneg_left (abs_expNegSubOne_le hv'.le).1 (Real.rpow_nonneg hv'.le _)).trans_eq
        (rpow_mul_self_shift hv')
  have hAtInfinity : Tendsto F atTop (𝓝 0) := by
    have hPow : Tendsto (fun v : ℝ => v ^ p) atTop (𝓝 0) := by
      simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hp₀)
    apply squeeze_zero_norm' _ hPow
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    rw [show ‖F v‖ = v ^ p * |expNegSubOne v| by
      dsimp only [F]
      rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hv _), Real.norm_eq_abs]]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hv _) (abs_expNegSubOne_le hv).2
  have hDeriv (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : HasDerivAt F (p * W v - U v) v := by
    have hE := ((hasDerivAt_id v).neg.exp).sub_const 1
    have hPow := Real.hasDerivAt_rpow_const (x := v) (p := p) (Or.inl (ne_of_gt hv))
    convert hPow.mul hE using 1
    · rfl
    · simp only [W, U, expNegSubOne, Pi.neg_apply, id_eq]
      ring
  have hW : IntegrableOn W (Ioi 0) := integrableOn_compensatedMellin hp hp₀
  have hU : IntegrableOn U (Ioi 0) := integrableOn_rpow_mul_exp hp
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hAtZero hDeriv ((hW.const_mul p).sub hU) hAtInfinity
  rw [hF₀, sub_zero, integral_sub (hW.const_mul p) hU, integral_const_mul, sub_eq_zero] at h
  have hGamma : (∫ v : ℝ in Ioi 0, U v) = Real.Gamma (p + 1) := by
    rw [Real.Gamma_eq_integral (s := p + 1) (by linarith)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v _
    simp only [U, add_sub_cancel_right, mul_comm]
  rw [hGamma] at h
  exact (eq_div_iff hp₀.ne).2 ((mul_comm _ p).trans h)

/-- The reciprocal substitution computes the noninteger power term with its
exact scale. The compensated integral converges despite either term alone
having an infinite tail integral. -/
theorem integral_inverse_compensatedMellin_eq_Gamma {a t : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    (ht : 0 < t) :
    IntegrableOn (fun v : ℝ => v ^ a * (Real.exp (-(t / v)) - 1)) (Ioi 0) ∧
      (∫ v : ℝ in Ioi 0, v ^ a * (Real.exp (-(t / v)) - 1)) =
        t ^ (a + 1) * Real.Gamma (-a - 1) := by
  let P (v : ℝ) := v ^ a * expNegSubOne (t / v)
  let Q (v : ℝ) := v ^ (-a - 2) * expNegSubOne v
  have hImage : (fun v : ℝ => t / v) '' Ioi 0 = Ioi 0 := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact div_pos ht hu
    · intro hv
      exact ⟨t / v, div_pos ht hv, div_div_cancel₀ ht.ne'⟩
  have hd : ∀ v ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun v : ℝ => t / v) (-t / v ^ 2) (Ioi 0) v := by
    intro v hv
    simpa only [div_eq_mul_inv, mul_neg, neg_mul] using
      ((hasDerivAt_inv (ne_of_gt hv)).const_mul t).hasDerivWithinAt
  have hi : InjOn (fun v : ℝ => t / v) (Ioi 0) := by
    intro u _ v _ he
    simpa only [div_div_cancel₀ ht.ne'] using congrArg (fun y : ℝ => t / y) he
  have heq (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : |-t / v ^ 2| • P (t / v) = t ^ (a + 1) * Q v := by
    have hv₀ : 0 < v := hv
    have hPow : (v ^ a) ≠ 0 := (Real.rpow_pos_of_pos hv₀ _).ne'
    have hExp : -a - 2 = -(a + 2) := by ring
    simp only [P, Q, smul_eq_mul]
    rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg ht.le (sq_nonneg _)), div_div_cancel₀ ht.ne',
      Real.div_rpow ht.le hv₀.le, Real.rpow_add_one ht.ne', hExp, Real.rpow_neg hv₀.le,
      Real.rpow_add hv₀ a 2, Real.rpow_ofNat]
    field_simp [hv₀.ne', hPow]
  have hQ : IntegrableOn Q (Ioi 0) := by
    simpa only [Q, show -a - 1 - 1 = -a - 2 by ring] using
      integrableOn_compensatedMellin (p := -a - 1) (by linarith) (by linarith)
  have hGamma : (∫ v : ℝ in Ioi 0, Q v) = Real.Gamma (-a - 1) := by
    have hp : -a - 1 ≠ 0 := by linarith
    simpa only [Q, expNegSubOne, show -a - 1 - 1 = -a - 2 by ring,
      Real.Gamma_add_one hp, mul_div_cancel_left₀ _ hp] using
      integral_compensatedMellin_eq_Gamma_div (p := -a - 1) (by linarith) (by linarith)
  change IntegrableOn P (Ioi 0) ∧ (∫ v : ℝ in Ioi 0, P v) = _
  constructor
  · rw [← hImage, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hi]
    have hQI : IntegrableOn (fun v => t ^ (a + 1) * Q v) (Ioi 0) := hQ.const_mul _
    exact hQI.congr_fun (fun v hv => (heq v hv).symm) measurableSet_Ioi
  · rw [← hGamma, ← integral_const_mul]
    nth_rw 1 [← hImage]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
    exact setIntegral_congr_fun measurableSet_Ioi heq

private def originMomentRemainderIntegrand (a t v : ℝ) : ℝ :=
  v ^ a * expNegSubOne v * (expNegSubOne (t / v) + t / v)

private theorem originMomentRemainderIntegrand_bounds (a : ℝ) {t v : ℝ}
    (ht : 0 < t) (hv : 0 < v) :
    |originMomentRemainderIntegrand a t v| ≤ t * v ^ a ∧
      |originMomentRemainderIntegrand a t v| ≤ t ^ 2 * v ^ (a - 1) := by
  have hq := expNegSubOne_add_bounds (div_nonneg ht.le hv.le)
  have hE := (abs_expNegSubOne_le hv.le).1
  have hvp := Real.rpow_nonneg hv.le a
  rw [originMomentRemainderIntegrand, abs_mul, abs_mul,
    abs_of_nonneg hvp, abs_of_nonneg hq.1]
  have hV : v ^ a * |expNegSubOne v| ≤ v ^ a * v := mul_le_mul_of_nonneg_left hE hvp
  have hN : 0 ≤ v ^ a * v := mul_nonneg hvp hv.le
  constructor
  · calc
      _ ≤ (v ^ a * v) * (t / v) := mul_le_mul hV hq.2.1 hq.1 hN
      _ = t * v ^ a := by field_simp [hv.ne']
  · calc
      _ ≤ (v ^ a * v) * (t / v) ^ 2 := mul_le_mul hV hq.2.2 hq.1 hN
      _ = t ^ 2 * v ^ (a - 1) := by
        rw [Real.rpow_sub hv a 1, Real.rpow_one]
        field_simp [hv.ne']

private theorem integral_originMomentRemainder_bound {a t : ℝ} (ha : -1 < a) (ha₀ : a < 0)
    (ht : 0 < t) :
    IntegrableOn (originMomentRemainderIntegrand a t) (Ioi 0) ∧
      |∫ v : ℝ in Ioi 0, originMomentRemainderIntegrand a t v| ≤
        (1 / (a + 1) + 1 / (-a)) * t ^ (a + 2) := by
  let R := originMomentRemainderIntegrand a t
  have hM : Measurable R := by
    change Measurable (fun v : ℝ => v ^ a * (Real.exp (-v) - 1) * (Real.exp (-(t / v)) - 1 + t / v))
    exact ((measurable_id.pow_const a).mul ((Real.continuous_exp.measurable.comp measurable_id.neg).sub_const 1)).mul
      (((Real.continuous_exp.measurable.comp ((measurable_const (a := t)).div measurable_id).neg).sub_const 1).add
        ((measurable_const (a := t)).div measurable_id))
  have hPL : IntegrableOn (fun v : ℝ => t * v ^ a) (Ioc 0 t) :=
    (integrableOn_origin_rpow_low ha ht.le).const_mul _
  have hPH : IntegrableOn (fun v : ℝ => t ^ 2 * v ^ (a - 1)) (Ioi t) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - 1 < -1) ht).const_mul _
  have hLo : IntegrableOn R (Ioc 0 t) := by
    apply hPL.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    exact (originMomentRemainderIntegrand_bounds a ht hv.1).1
  have hHi : IntegrableOn R (Ioi t) := by
    apply hPH.mono' hM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact (originMomentRemainderIntegrand_bounds a ht (ht.trans hv)).2
  have hUnion : IntegrableOn R (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi ht.le]
    exact hLo.union hHi
  refine ⟨hUnion, ?_⟩
  have hSplit : (∫ v : ℝ in Ioi 0, ‖R v‖) =
      (∫ v : ℝ in Ioc 0 t, ‖R v‖) + ∫ v : ℝ in Ioi t, ‖R v‖ := by
    rw [← Ioc_union_Ioi_eq_Ioi ht.le]
    exact setIntegral_union (disjoint_left.mpr fun _ hl hh => (lt_irrefl t) (hh.trans_le hl.2))
      measurableSet_Ioi hLo.norm hHi.norm
  have hLoVal : (∫ v : ℝ in Ioc 0 t, t * v ^ a) = (1 / (a + 1)) * t ^ (a + 2) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le ht.le, integral_rpow (Or.inl ha),
      Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]
    have hPow : t ^ (a + 2) = t ^ (a + 1) * t := by
      rw [show a + 2 = (a + 1) + 1 by ring, Real.rpow_add_one ht.ne']
    rw [hPow]
    ring
  have hHiVal : (∫ v : ℝ in Ioi t, t ^ 2 * v ^ (a - 1)) = (1 / (-a)) * t ^ (a + 2) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : a - 1 < -1) ht, sub_add_cancel,
      Real.rpow_add ht a 2, Real.rpow_ofNat]
    ring
  calc
    |∫ v : ℝ in Ioi 0, R v| ≤ ∫ v : ℝ in Ioi 0, ‖R v‖ := by
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := volume.restrict (Ioi 0)) R)
    _ = _ := hSplit
    _ ≤ (∫ v : ℝ in Ioc 0 t, t * v ^ a) + ∫ v : ℝ in Ioi t, t ^ 2 * v ^ (a - 1) :=
      add_le_add (setIntegral_mono_on hLo.norm hPL measurableSet_Ioc fun v hv =>
        (originMomentRemainderIntegrand_bounds a ht hv.1).1)
        (setIntegral_mono_on hHi.norm hPH measurableSet_Ioi fun v hv =>
          (originMomentRemainderIntegrand_bounds a ht (ht.trans hv)).2)
    _ = _ := by rw [hLoVal, hHiVal, add_mul]

/-- The exact negative-shape expansion of the origin mass that enters (52).
The remainder is bounded by an explicit multiple of `(2*x)^(a+2)` for
every positive `x`. -/
theorem abs_rhOriginMass_sub_negativeShapeLeading_le {a x : ℝ}
    (ha : -1 < a) (ha₀ : a < 0) (hx : 0 < x) :
    |(∫ v : ℝ in Ioi 0, rhOriginPositiveDensity a x v) -
      (Real.Gamma (a + 1) + (2 * x) ^ (a + 1) * Real.Gamma (-a - 1) -
        (2 * x) * (Real.Gamma (a + 1) / a))| ≤
      (1 / (a + 1) + 1 / (-a)) * (2 * x) ^ (a + 2) := by
  let t := 2 * x
  have ht : 0 < t := by dsimp [t]; positivity
  let B (v : ℝ) := v ^ a * Real.exp (-v)
  let P (v : ℝ) := v ^ a * expNegSubOne (t / v)
  let W (v : ℝ) := v ^ (a - 1) * expNegSubOne v
  let R := originMomentRemainderIntegrand a t
  have hIB : IntegrableOn B (Ioi 0) := integrableOn_rpow_mul_exp ha
  have hIW : IntegrableOn W (Ioi 0) := integrableOn_compensatedMellin ha ha₀
  obtain ⟨hIP, hP⟩ := integral_inverse_compensatedMellin_eq_Gamma ha ha₀ ht
  have hP' : (∫ v : ℝ in Ioi 0, P v) = t ^ (a + 1) * Real.Gamma (-a - 1) := hP
  have hIP' : IntegrableOn P (Ioi 0) := hIP
  obtain ⟨hIR, hR⟩ := integral_originMomentRemainder_bound ha ha₀ ht
  have hW : (∫ v : ℝ in Ioi 0, W v) = Real.Gamma (a + 1) / a :=
    integral_compensatedMellin_eq_Gamma_div ha ha₀
  have hB : (∫ v : ℝ in Ioi 0, B v) = Real.Gamma (a + 1) := by
    rw [Real.Gamma_eq_integral (s := a + 1) (by linarith)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v _
    simp only [B, add_sub_cancel_right, mul_comm]
  have hPoint (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) :
      rhOriginPositiveDensity a x v = ((B v + P v) - t * W v) + R v := by
    dsimp only [B, P, W, R, originMomentRemainderIntegrand, rhOriginPositiveDensity, expNegSubOne, t]
    rw [Real.exp_sub, div_eq_mul_inv (Real.exp (-v)), ← Real.exp_neg,
      Real.rpow_sub (show 0 < v from hv) a 1, Real.rpow_one]
    ring
  have hInt : (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity a x v) =
      ((Real.Gamma (a + 1) + t ^ (a + 1) * Real.Gamma (-a - 1)) -
        t * (Real.Gamma (a + 1) / a)) + ∫ v : ℝ in Ioi 0, R v := by
    have hIBP : IntegrableOn (fun v => B v + P v) (Ioi 0) := hIB.add hIP'
    have hItW : IntegrableOn (fun v => t * W v) (Ioi 0) := hIW.const_mul t
    have hIBPW : IntegrableOn (fun v => B v + P v - t * W v) (Ioi 0) := hIBP.sub hItW
    have hIR' : IntegrableOn R (Ioi 0) := hIR
    rw [setIntegral_congr_fun measurableSet_Ioi hPoint,
      integral_add hIBPW hIR', integral_sub hIBP hItW, integral_add hIB hIP', integral_const_mul,
      hB, hP', hW]
  change |(∫ v : ℝ in Ioi 0, rhOriginPositiveDensity a x v) -
      (Real.Gamma (a + 1) + t ^ (a + 1) * Real.Gamma (-a - 1) -
        t * (Real.Gamma (a + 1) / a))| ≤ _
  rw [hInt, add_sub_cancel_left]
  exact hR

/-- The negative-shape origin mass expansion in asymptotic notation. -/
theorem rhOriginMass_negativeShapeLeading_isBigO {a : ℝ} (ha : -1 < a) (ha₀ : a < 0) :
    (fun x : ℝ => (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity a x v) -
      (Real.Gamma (a + 1) + (2 * x) ^ (a + 1) * Real.Gamma (-a - 1) -
        (2 * x) * (Real.Gamma (a + 1) / a))) =O[𝓝[>] 0] fun x => x ^ (a + 2) := by
  apply Asymptotics.IsBigO.of_bound ((1 / (a + 1) + 1 / (-a)) * (2 : ℝ) ^ (a + 2))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
  have hx' : 0 < x := hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hx'.le _)]
  apply (abs_rhOriginMass_sub_negativeShapeLeading_le ha ha₀ hx').trans_eq
  rw [Real.mul_rpow zero_le_two hx'.le, mul_assoc]

end PainleveOrthogonalSymplectic
