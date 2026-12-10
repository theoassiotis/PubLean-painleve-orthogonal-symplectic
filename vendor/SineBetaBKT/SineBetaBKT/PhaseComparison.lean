module

public import SineBetaBKT.PhaseIto
public import SineBetaBKT.VariationalMomentProduction
public import SineBetaBKT.ItoParameterDifferentiation

/-! A comparison principle for scalar canonical equations with bounded
coefficients. A bounded C² test that detects negative values avoids
stopping-time regularity and initial moment assumptions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators ContDiff
open LaguerreGeneral.Internal
open SineBetaBKT.ItoParameterDifferentiation
open SineBetaBKT.VariationalEvenMomentCutoff SineBetaBKT.VariationalMomentProduction

namespace SineBetaBKT.PhaseComparison

def negativeSide (f : ℝ → ℝ) (x : ℝ) : ℝ := if x < 0 then f x else 0

theorem hasDerivAt_negativeSide (f f' : ℝ → ℝ) (h : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (h'0 : f' 0 = 0) (x : ℝ) :
    HasDerivAt (negativeSide f) (negativeSide f' x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [negativeSide, ite_eq_left hx]
    apply (h x).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with z hz
    simp [negativeSide, hz]
  · simp only [negativeSide, lt_self_iff_false, ↓reduceIte]
    have hl : HasDerivWithinAt (negativeSide f) 0 (Iic 0) 0 := by
      have hl' := (h 0).hasDerivWithinAt (s := Iic (0 : ℝ))
      rw [h'0] at hl'
      apply hl'.congr_of_mem _ le_rfl
      intro y hy
      rcases lt_or_eq_of_le hy with hy | rfl
      · simp [negativeSide, hy]
      · simp [negativeSide, h0]
    have hr : HasDerivWithinAt (negativeSide f) 0 (Ici 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ le_rfl
      intro y hy
      exact ite_eq_right (not_lt.mpr hy)
    apply (hl.union hr).hasDerivAt
    rw [Iic_union_Ici]
    exact univ_mem
  · rw [negativeSide, ite_eq_right (not_lt.mpr hx.le)]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hx] with z hz
    exact ite_eq_right (not_lt.mpr hz.le)

abbrev negativeTest : ℝ → ℝ := negativeSide (powerCutoff 4 1)
abbrev negativeTestDeriv : ℝ → ℝ := negativeSide (powerCutoffDeriv 4 1)
abbrev negativeTestSecond : ℝ → ℝ := negativeSide (powerCutoffSecond 4 1)

theorem negativeTest_hasDerivAt (x : ℝ) : HasDerivAt negativeTest (negativeTestDeriv x) x := by
  apply hasDerivAt_negativeSide
  · exact fun y => powerCutoff_hasDerivAt 2 1 y zero_le_one
  · norm_num [powerCutoff]
  · norm_num [powerCutoffDeriv]

theorem negativeTestDeriv_hasDerivAt (x : ℝ) : HasDerivAt negativeTestDeriv (negativeTestSecond x) x := by
  apply hasDerivAt_negativeSide
  · exact fun y => powerCutoffDeriv_hasDerivAt 2 (by decide) 1 y zero_le_one
  · norm_num [powerCutoffDeriv]
  · norm_num [powerCutoffSecond]

theorem negativeTestSecond_continuous : Continuous negativeTestSecond := by
  have hc := powerCutoffSecond_continuous 2 1 zero_le_one
  have hh : Continuous (fun x : ℝ => powerCutoffSecond 4 1 (min x 0)) :=
    hc.comp (continuous_id.min continuous_const)
  convert hh using 1
  funext x
  by_cases hx : x < 0
  · simp [negativeSide, hx, min_eq_left hx.le]
  · simp [negativeSide, hx, min_eq_right (not_lt.mp hx), powerCutoffSecond]

theorem negativeTest_contDiff : ContDiff ℝ 2 negativeTest := by
  rw [show (2 : ℕ∞ω) = 1+1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x => (negativeTest_hasDerivAt x).differentiableAt, by simp, ?_⟩
  rw [show deriv negativeTest = negativeTestDeriv from funext fun x => (negativeTest_hasDerivAt x).deriv,
    contDiff_one_iff_deriv,
    show deriv negativeTestDeriv = negativeTestSecond from funext fun x => (negativeTestDeriv_hasDerivAt x).deriv]
  exact ⟨fun x => (negativeTestDeriv_hasDerivAt x).differentiableAt, negativeTestSecond_continuous⟩

theorem negativeTest_nonneg (x : ℝ) : 0 ≤ negativeTest x := by
  by_cases hx : x < 0
  · simpa only [negativeSide, ite_eq_left hx] using powerCutoff_nonneg 2 1 x zero_le_one
  · simp [negativeSide, hx]

theorem negativeTest_eq_zero_iff (x : ℝ) : negativeTest x = 0 ↔ 0 ≤ x := by
  by_cases hx : x < 0
  · have h4 : 0 < x^4 := (even_power_nonneg 2 x).lt_of_ne (pow_ne_zero 4 hx.ne).symm
    have hp : 0 < powerCutoff 4 1 x := div_pos h4 (cutoff_denominator_pos 2 1 x zero_le_one)
    simp [negativeSide, hx, not_le.mpr hx, hp.ne']
  · simp [negativeSide, hx, not_lt.mp hx]

theorem negativeTest_bound (x : ℝ) : ‖negativeTest x‖ ≤ (1 : ℝ) := by
  rw [Real.norm_of_nonneg (negativeTest_nonneg x)]
  by_cases hx : x < 0
  · simpa only [negativeSide, ite_eq_left hx, inv_one] using powerCutoff_le_inv 2 1 x zero_lt_one
  · simp [negativeSide, hx]

theorem negativeTestDeriv_bound (x : ℝ) : ‖negativeTestDeriv x‖ ≤ (8 : ℝ) := by
  by_cases hx : x < 0
  · simp only [negativeSide, ite_eq_left hx]
    norm_num at *
    have h := norm_powerCutoffDeriv_bound 2 1 x zero_lt_one
    norm_num at h
    exact h
  · simp [negativeSide, hx]

theorem negativeTestSecond_bound (x : ℝ) : ‖negativeTestSecond x‖ ≤ (96 : ℝ) := by
  by_cases hx : x < 0
  · simp only [negativeSide, ite_eq_left hx]
    have h := norm_powerCutoffSecond_bound 2 (by decide) 1 x zero_lt_one
    norm_num at h
    exact h
  · simp [negativeSide, hx]


/-- The cutoff generator is controlled by the cutoff itself under the
one-sided drift estimate on the negative region. -/
theorem negativeTest_generator_le (z d M : ℝ) (K : Fin 2 → ℝ)
    (hM : 0 ≤ M) (hd : z < 0 → -M * ‖z‖ ≤ d)
    (hK : ∀ j, ‖K j‖ ≤ M * ‖z‖) :
    negativeTestDeriv z * d + (1/2 : ℝ) * (negativeTestSecond z * ∑ j, K j * K j) ≤
      (4*M + 48*M^2) * negativeTest z := by
  by_cases hz : z < 0
  · have hderiv : negativeTestDeriv z ≤ 0 := by
      simp only [negativeTestDeriv, negativeSide, ite_eq_left hz]
      unfold powerCutoffDeriv
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have h3 : z^3 ≤ 0 := by
        have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg z) hz.le
        nlinarith only [h]
      norm_num only [Nat.cast_ofNat]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) h3
    have hD : ‖negativeTestDeriv z‖ * ‖z‖ ≤ 4 * negativeTest z := by
      simp only [negativeSide, ite_eq_left hz]
      have h := norm_mul_powerCutoffDeriv_le 2 (by decide) 1 z zero_le_one
      rw [norm_mul, mul_comm ‖z‖] at h
      norm_num at h
      exact h
    have hD' : negativeTestDeriv z * d ≤ 4*M * negativeTest z := by
      calc
        _ ≤ negativeTestDeriv z * (-M * ‖z‖) := mul_le_mul_of_nonpos_left (hd hz) hderiv
        _ = M * (‖negativeTestDeriv z‖ * ‖z‖) := by rw [Real.norm_of_nonpos hderiv]; ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hD hM]
    have hQ : ‖negativeTestSecond z‖ * z^2 ≤ 48 * negativeTest z := by
      simp only [negativeSide, ite_eq_left hz]
      have h := norm_sq_mul_powerCutoffSecond_le 2 (by decide) 1 z zero_le_one
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg z), mul_comm (z^2)] at h
      norm_num at h
      exact h
    have hK₂ j : K j * K j ≤ M^2 * z^2 := by
      have h := pow_le_pow_left₀ (norm_nonneg (K j)) (hK j) 2
      simpa only [Real.norm_eq_abs, mul_pow, sq_abs, ← pow_two] using h
    have hQ' j : negativeTestSecond z * (K j * K j) ≤ 48*M^2 * negativeTest z := by
      calc
        _ ≤ ‖negativeTestSecond z‖ * (K j * K j) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (mul_self_nonneg _)
        _ ≤ ‖negativeTestSecond z‖ * (M^2 * z^2) :=
          mul_le_mul_of_nonneg_left (hK₂ j) (norm_nonneg _)
        _ = M^2 * (‖negativeTestSecond z‖ * z^2) := by ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hQ (sq_nonneg M)]
    rw [Finset.mul_sum, Fin.sum_univ_two]
    linarith only [hD', hQ' 0, hQ' 1]
  · simp [negativeSide, hz]


section Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {ℱ : Filtration ℝ≥0 mΩ}
variable (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun w => B j t w - B j s w) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun w => B i t w - B i s w) (fun w => B j t w - B j s w) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun w => (B i t w - B i s w, B j t w - B j s w)) inferInstance) (ℱ s) P)

include hcross hjoint in
set_option maxHeartbeats 1800000 in
/-- Comparison with zero for a bounded-coefficient canonical scalar
residual. The initial coordinate can have an arbitrary nonnegative law. -/
theorem nonnegative_of_one_sided_drift_and_vanishing_noise
    (Z : ScalarData P ℱ)
    (hEq : Z.SatisfiesEquation B hB hBa hind)
    (hInit : ∀ᵐ w ∂P, 0 ≤ Z.state 0 w)
    (Ca : ℝ≥0) (hCa : ∀ᵐ w ∂P, ∀ t, ‖Z.drift t w‖ ≤ (Ca : ℝ))
    (Ck : Fin 2 → ℝ≥0) (hCk : ∀ j, ∀ᵐ w ∂P, ∀ t, ‖Z.noise j t w‖ ≤ (Ck j : ℝ))
    (M : ℝ) (hM : 0 ≤ M)
    (hD : ∀ᵐ w ∂P, ∀ t, Z.state t w < 0 → -M * ‖Z.state t w‖ ≤ Z.drift t w)
    (hK : ∀ j, ∀ᵐ w ∂P, ∀ t, ‖Z.noise j t w‖ ≤ M * ‖Z.state t w‖) :
    ∀ᵐ w ∂P, ∀ t, 0 ≤ Z.state t w := by
  let G t w := negativeTest (Z.state t w)
  let H t w := negativeTestDeriv (Z.state t w) * Z.drift t w
  let Q t w := negativeTestSecond (Z.state t w) * ∑ j, Z.noise j t w * Z.noise j t w
  let CH : ℝ≥0 := 8 * Ca
  let CQ : ℝ≥0 := 96 * (Ck 0 * Ck 0 + Ck 1 * Ck 1)
  let rate := 4*M+48*M^2
  have hcDeriv : Continuous negativeTestDeriv :=
    continuous_iff_continuousAt.mpr fun x => (negativeTestDeriv_hasDerivAt x).continuousAt
  have hmG t : AEStronglyMeasurable (G t) P :=
    (negativeTest_contDiff.continuous.comp_stronglyMeasurable ((Z.state_adapted t).mono (ℱ.le t))).aestronglyMeasurable
  have hmH t : AEStronglyMeasurable (H t) P :=
    ((hcDeriv.comp_stronglyMeasurable ((Z.state_adapted t).mono (ℱ.le t))).mul
      ((Z.drift_adapted t).mono (ℱ.le t))).aestronglyMeasurable
  have hmQ t : AEStronglyMeasurable (Q t) P := by
    have hsum : StronglyMeasurable (fun w => ∑ j, Z.noise j t w * Z.noise j t w) :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        ((Z.noise_adapted j t).mono (ℱ.le t)).mul ((Z.noise_adapted j t).mono (ℱ.le t))
    exact ((negativeTestSecond_continuous.comp_stronglyMeasurable
      ((Z.state_adapted t).mono (ℱ.le t))).mul hsum).aestronglyMeasurable
  have hGc : ∀ᵐ w ∂P, Continuous (fun t => G t w) :=
    Z.state_continuous.mono fun _ hw => negativeTest_contDiff.continuous.comp hw
  have hHc : ∀ᵐ w ∂P, Continuous (fun t => H t w) := by
    filter_upwards [Z.state_continuous, Z.drift_continuous] with w hw hd
    exact (hcDeriv.comp hw).mul hd
  have hQc : ∀ᵐ w ∂P, Continuous (fun t => Q t w) := by
    filter_upwards [Z.state_continuous, ae_all_iff.mpr Z.noise_continuous] with w hw hk
    exact (negativeTestSecond_continuous.comp hw).mul
      (continuous_finsetSum _ fun j _ => (hk j).mul (hk j))
  have hGb : ∀ᵐ w ∂P, ∀ t, ‖G t w‖ ≤ (1 : ℝ) :=
    Eventually.of_forall fun w t => negativeTest_bound (Z.state t w)
  have hHb : ∀ᵐ w ∂P, ∀ t, ‖H t w‖ ≤ (CH : ℝ) := by
    filter_upwards [hCa] with w hw t
    simp only [H, CH, norm_mul, NNReal.coe_mul, NNReal.coe_ofNat]
    exact mul_le_mul (negativeTestDeriv_bound _) (hw t) (norm_nonneg _) (by positivity)
  have hQb : ∀ᵐ w ∂P, ∀ t, ‖Q t w‖ ≤ (CQ : ℝ) := by
    filter_upwards [ae_all_iff.mpr hCk] with w hw t
    simp only [Q, CQ, norm_mul, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat, Fin.sum_univ_two]
    apply mul_le_mul (negativeTestSecond_bound _) _ (norm_nonneg _) (by norm_num)
    apply (norm_add_le _ _).trans
    simp only [norm_mul]
    exact add_le_add
      (mul_le_mul (hw 0 t) (hw 0 t) (norm_nonneg _) (by positivity))
      (mul_le_mul (hw 1 t) (hw 1 t) (norm_nonneg _) (by positivity))
  have hCG := bounded_process_expectation_continuous G hmG hGc (1 : ℝ≥0) hGb
  have hCH := bounded_process_expectation_continuous H hmH hHc CH hHb
  have hCQ := bounded_process_expectation_continuous Q hmQ hQc CQ hQb
  have hGint t : Integrable (G t) P := (integrable_const (1 : ℝ)).mono' (hmG t)
    (hGb.mono fun _ hb => hb t)
  have hHint t : Integrable (H t) P := (integrable_const (CH : ℝ)).mono' (hmH t)
    (hHb.mono fun _ hb => hb t)
  have hQint t : Integrable (Q t) P := (integrable_const (CQ : ℝ)).mono' (hmQ t)
    (hQb.mono fun _ hb => hb t)
  have hg0 t : (0 : ℝ) ≤ ∫ w, G t w ∂P := integral_nonneg fun w => negativeTest_nonneg (Z.state t w)
  have hcap t : (∫ w, G t w ∂P) ≤ 1 := by
    have he : ∀ᵐ w ∂P, G t w ≤ (1 : ℝ) := (hGb.mono fun w hb =>
      (le_abs_self (G t w)).trans (by simpa only [Real.norm_eq_abs] using hb t))
    exact (integral_mono_ae (hGint t) (integrable_const _) he).trans (by simp)
  have hG₀ : (∫ w, G 0 w ∂P) = 0 := by
    rw [integral_congr_ae (hInit.mono fun w hw => (negativeTest_eq_zero_iff _).mpr hw), integral_zero]
  have heq t := PhaseIto.scalar_ito_expectation_of_bounded_coefficients B hB ℱ hBa hind hcross hjoint
    Z.state Z.drift Z.state_adapted Z.state_continuous Z.drift_adapted Z.drift_continuous Ca hCa
    Z.noise Z.noise_adapted Z.noise_continuous Ck hCk (fun t => hEq.mono fun _ hw => hw t)
    negativeTest negativeTestDeriv negativeTestSecond negativeTest_contDiff
    negativeTest_hasDerivAt negativeTestDeriv_hasDerivAt 1 8 96 negativeTest_bound
    negativeTestDeriv_bound negativeTestSecond_bound t
  have hid t : (∫ w, G t w ∂P) = (∫ w, G 0 w ∂P) +
      (∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ w, H r.toNNReal w ∂P) +
      (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (t : ℝ), ∫ w, Q r.toNNReal w ∂P) := by
    have h := heq t
    change (∫ w, G t w ∂P) - (∫ w, G 0 w ∂P) = _ at h
    linarith only [h]
  have hmean t : (∫ w, H t w ∂P) + (1/2 : ℝ)*(∫ w, Q t w ∂P) ≤ rate*(∫ w, G t w ∂P) := by
    rw [← integral_const_mul, ← integral_add (hHint t) ((hQint t).const_mul (1/2 : ℝ)), ← integral_const_mul]
    apply integral_mono_ae ((hHint t).add ((hQint t).const_mul (1/2 : ℝ))) ((hGint t).const_mul rate)
    filter_upwards [hD, ae_all_iff.mpr hK] with w hd hk
    exact negativeTest_generator_le (Z.state t w) (Z.drift t w) M (fun j => Z.noise j t w)
      hM (hd t) (fun j => hk j t)
  have heach (t : ℝ≥0) : ∀ᵐ w ∂P, 0 ≤ Z.state t w := by
    have hi (f : ℝ≥0 → ℝ) (h : Continuous f) (u : ℝ≥0) :
        IntegrableOn (fun r : ℝ => f r.toNNReal) (Ioc 0 (u : ℝ)) :=
      (h.comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hgr := bounded_profile_gronwall G H Q t 1 0 rate 0 zero_le_one le_rfl (by dsimp [rate]; positivity)
      le_rfl (fun u _ => hg0 u) (fun u _ => hcap u) (fun u _ => hi _ hCG u)
      (fun u _ => hi _ hCH u) (fun u _ => hi _ hCQ u) hG₀.le (fun u _ => hid u)
      (fun u _ => by simpa only [add_zero] using hmean u) t le_rfl
    have hzero : (∫ w, G t w ∂P) = 0 := le_antisymm (by simpa using hgr) (hg0 t)
    have hz := (integral_eq_zero_iff_of_nonneg (fun w => negativeTest_nonneg (Z.state t w))
      (hGint t)).mp hzero
    filter_upwards [hz] with w hw
    exact (negativeTest_eq_zero_iff _).mp hw
  have he := continuous_process_indistinguishable Z.state (fun t w => max (Z.state t w) 0)
    Z.state_continuous (Z.state_continuous.mono fun _ hw => hw.max continuous_const)
    (fun t => (heach t).mono fun _ hw => (max_eq_left hw).symm)
  exact he.mono fun w hw t => (hw t).ge.trans' (le_max_right _ _)

end Stochastic

end SineBetaBKT.PhaseComparison
