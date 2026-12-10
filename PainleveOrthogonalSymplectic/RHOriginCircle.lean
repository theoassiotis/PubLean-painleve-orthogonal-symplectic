module

public import PainleveOrthogonalSymplectic.RHOriginParameter
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Fixed-circle bounds for the origin Cauchy transform through the negative cut. -/

open Filter MeasureTheory Set
open scoped Classical Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem shiftedResolvent_integral {p q : ℝ} (hpq : p ≤ q) {ξ : ℂ} (hξ : ξ.im ≠ 0) :
    (∫ v : ℝ in Ioc p q, ((v : ℂ) + ξ)⁻¹) = Complex.log ((q : ℂ) + ξ) - Complex.log ((p : ℂ) + ξ) := by
  have hslit (v : ℝ) : (v : ℂ) + ξ ∈ Complex.slitPlane := Or.inr (by simpa using hξ)
  have hD (v : ℝ) : HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + ξ)) ((v : ℂ) + ξ)⁻¹ v :=
    ((Complex.hasDerivAt_log (hslit v)).comp_add_const (v : ℂ) ξ).comp_ofReal
  have hI : IntervalIntegrable (fun v : ℝ => ((v : ℂ) + ξ)⁻¹) volume p q :=
    ((Complex.continuous_ofReal.add continuous_const).inv₀ fun v =>
      Complex.slitPlane_ne_zero (hslit v)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le hpq]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
    (fun v _ => (hD v).continuousAt.continuousWithinAt) (fun v _ => hD v) hI

private theorem norm_shiftedResolvent_integral_symmetric {ξ : ℂ} (hξ : ξ.im ≠ 0)
    {r d : ℝ} (hr : r = -ξ.re) (hd : 0 < d) :
    ‖∫ v : ℝ in Ioc (r - d) (r + d), ((v : ℂ) + ξ)⁻¹‖ ≤ 2 * Real.pi := by
  let P := ((r - d : ℝ) : ℂ) + ξ
  let Q := ((r + d : ℝ) : ℂ) + ξ
  have hn : ‖Q‖ = ‖P‖ := by
    rw [Complex.norm_def, Complex.norm_def]
    congr 1
    simp only [P, Q, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_add, hr]
    ring
  rw [shiftedResolvent_integral (by linarith : r - d ≤ r + d) hξ]
  change ‖Complex.log Q - Complex.log P‖ ≤ _
  have he : Complex.log Q - Complex.log P = ((Q.arg - P.arg : ℝ) : ℂ) * Complex.I := by
    rw [Complex.log, Complex.log, hn, Complex.ofReal_sub]
    ring
  rw [he, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [Complex.neg_pi_lt_arg Q, Complex.arg_le_pi P],
    by linarith [Complex.arg_le_pi Q, Complex.neg_pi_lt_arg P]⟩

private def weightResolvent (W : ℝ → ℝ) (ξ : ℂ) (v : ℝ) : ℂ := (W v : ℂ) / ((v : ℂ) + ξ)

private theorem integrableOn_weightResolvent {W : ℝ → ℝ} (hW : IntegrableOn W (Ioi 0))
    {ξ : ℂ} (hξ : ξ.im ≠ 0) : IntegrableOn (weightResolvent W ξ) (Ioi 0) := by
  have hi : 0 < |ξ.im| := abs_pos.mpr hξ
  have hm : AEStronglyMeasurable (weightResolvent W ξ) (volume.restrict (Ioi 0)) :=
    hW.ofReal.1.aemeasurable.div (Complex.continuous_ofReal.measurable.add_const ξ).aemeasurable
      |>.aestronglyMeasurable
  refine (hW.norm.div_const |ξ.im|).mono' hm ?_
  filter_upwards with v
  have hv := Complex.abs_im_le_norm ((v : ℂ) + ξ)
  rw [weightResolvent, norm_div, Complex.norm_real]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hi (by simpa using hv)

private theorem integrableOn_weightPositiveAxis {W : ℝ → ℝ} (hW : IntegrableOn W (Ioi 0)) :
    IntegrableOn (fun v : ℝ => W v / (v + 1)) (Ioi 0) := by
  have hm := (hW.1.aemeasurable.div (measurable_id.add_const (1 : ℝ)).aemeasurable).aestronglyMeasurable
  refine hW.norm.mono' hm ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  rw [norm_div, Real.norm_of_nonneg (by linarith [show 0 < v from hv] : 0 ≤ v + 1)]
  simpa only [div_one] using div_le_div_of_nonneg_left (norm_nonneg (W v)) zero_lt_one
    (by linarith [show 0 < v from hv] : 1 ≤ v + 1)

private theorem norm_weightResolvent_integral_middle_le {W : ℝ → ℝ} (hW : IntegrableOn W (Ioi 0))
    {ξ : ℂ} (hξ : ξ.im ≠ 0) {r d L B : ℝ} (hr : r = -ξ.re) (hd : 0 < d) (hp : 0 ≤ r - d)
    (hL : ∀ v ∈ Ioc (r - d) (r + d), |W v - W r| ≤ L * |v - r|) (hB : |W r| ≤ B) :
    ‖∫ v : ℝ in Ioc (r - d) (r + d), weightResolvent W ξ v‖ ≤ 2 * d * L + (2 * Real.pi) * B := by
  let S := Ioc (r - d) (r + d)
  let F := weightResolvent W ξ
  let V (v : ℝ) := ((v : ℂ) + ξ)⁻¹
  let A (v : ℝ) := (W v - W r : ℝ) / ((v : ℂ) + ξ)
  have hF : IntegrableOn F S := (integrableOn_weightResolvent hW hξ).mono_set fun v hv => hp.trans_lt hv.1
  have hV : IntegrableOn V S := by
    have hc : Continuous V := (Complex.continuous_ofReal.add continuous_const).inv₀ fun v =>
      Complex.slitPlane_ne_zero (Or.inr (by simpa using hξ))
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he (v : ℝ) : A v = F v - (W r : ℂ) * V v := by
    simp only [A, F, V, weightResolvent, Complex.ofReal_sub, div_eq_mul_inv, sub_mul]
  have hA : IntegrableOn A S :=
    (hF.sub (hV.const_mul _)).congr_fun (fun v _ => (he v).symm) measurableSet_Ioc
  have hSplit : (∫ v in S, F v) = (∫ v in S, A v) + (W r : ℂ) * ∫ v in S, V v := by
    rw [← integral_const_mul, ← integral_add hA (hV.const_mul _)]
    exact setIntegral_congr_fun measurableSet_Ioc fun v _ => by rw [he, sub_add_cancel]
  have hAL : ‖∫ v in S, A v‖ ≤ 2 * d * L := by
    have hfinite : volume S ≠ ⊤ := by dsimp only [S]; rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hpoint : ∀ v ∈ S, ‖A v‖ ≤ L := by
      intro v hv
      have hsep := Complex.abs_re_le_norm ((v : ℂ) + ξ)
      have hre : v + ξ.re = v - r := by rw [hr]; ring
      rw [Complex.add_re, Complex.ofReal_re, hre] at hsep
      have hIm : |ξ.im| ≤ ‖(v : ℂ) + ξ‖ := by simpa using Complex.abs_im_le_norm ((v : ℂ) + ξ)
      have hpos := (abs_pos.mpr hξ).trans_le hIm
      have hL0 : 0 ≤ L := by
        have hE : r + d ∈ S := ⟨by linarith, le_rfl⟩
        have hn := (abs_nonneg _).trans (hL _ hE)
        rw [add_sub_cancel_left, abs_of_pos hd] at hn
        exact nonneg_of_mul_nonneg_left hn hd
      dsimp only [A]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ hpos]
      exact (hL v hv).trans (mul_le_mul_of_nonneg_left hsep hL0)
    calc
      _ ≤ ∫ v in S, ‖A v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _v : ℝ in S, L := setIntegral_mono_on hA.norm (integrableOn_const hfinite) measurableSet_Ioc hpoint
      _ = _ := by
        rw [setIntegral_const]
        change volume.real (Ioc (r - d) (r + d)) • L = _
        rw [Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith : 0 ≤ r + d - (r - d)), smul_eq_mul]
        ring
  have hVL := norm_shiftedResolvent_integral_symmetric hξ hr hd
  change ‖∫ v in S, F v‖ ≤ _
  rw [hSplit]
  refine (norm_add_le _ _).trans (add_le_add hAL ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (2 * Real.pi) B]
  exact mul_le_mul hB hVL (norm_nonneg _) ((abs_nonneg _).trans hB)

private theorem norm_weightResolvent_integral_outside_le {W : ℝ → ℝ} (hW : IntegrableOn W (Ioi 0))
    (hW₀ : ∀ v > (0 : ℝ), 0 ≤ W v) {ξ : ℂ} (hξ : ξ.im ≠ 0) {r d R : ℝ}
    (hr : r = -ξ.re) (hd : 0 < d) (hR : ‖ξ‖ ≤ R) :
    ‖∫ v : ℝ in Ioi 0 \ Ioc (r - d) (r + d), weightResolvent W ξ v‖ ≤
      (1 + (1 + R) / d) * ∫ v : ℝ in Ioi 0, W v / (v + 1) := by
  let S := Ioi 0 \ Ioc (r - d) (r + d)
  let M := 1 + (1 + R) / d
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans hR
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hF : IntegrableOn (weightResolvent W ξ) S := (integrableOn_weightResolvent hW hξ).mono_set sdiff_subset
  have hG := integrableOn_weightPositiveAxis hW
  have hG' : IntegrableOn (fun v : ℝ => M * (W v / (v + 1))) S := (hG.mono_set sdiff_subset).const_mul M
  have hn (v : ℝ) (hv : v ∈ S) : ‖weightResolvent W ξ v‖ ≤ M * (W v / (v + 1)) := by
    have hv₀ : 0 < v := hv.1
    have hWv := hW₀ v hv₀
    have hV : 0 < v + 1 := by linarith
    have hm : d ≤ |v - r| := by
      rcases not_and_or.mp hv.2 with hlow | hhigh
      · exact le_abs.mpr (Or.inr (by linarith [le_of_not_gt hlow]))
      · exact le_abs.mpr (Or.inl (by linarith [lt_of_not_ge hhigh]))
    have hRe := Complex.abs_re_le_norm ((v : ℂ) + ξ)
    have hre : v + ξ.re = v - r := by rw [hr]; ring
    rw [Complex.add_re, Complex.ofReal_re, hre] at hRe
    have hd' := hm.trans hRe
    have hn₀ := hd.trans_le hd'
    have ht : v + 1 ≤ ‖(v : ℂ) + ξ‖ + (1 + R) := by
      calc
        v + 1 = ‖((v + 1 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hV.le]
        _ = ‖((v : ℂ) + ξ) + (1 - ξ)‖ := by push_cast; congr 1; ring
        _ ≤ ‖(v : ℂ) + ξ‖ + ‖(1 : ℂ) - ξ‖ := norm_add_le _ _
        _ ≤ _ := add_le_add le_rfl ((norm_sub_le (1 : ℂ) ξ).trans (by simpa using hR))
    have hratio : (v + 1) / ‖(v : ℂ) + ξ‖ ≤ M := by
      apply (div_le_iff₀ hn₀).mpr
      refine ht.trans ?_
      have hmul := mul_le_mul_of_nonneg_left hd' (div_nonneg (by positivity : 0 ≤ 1 + R) hd.le)
      rw [div_mul_cancel₀ _ hd.ne'] at hmul
      dsimp only [M]
      linarith
    rw [weightResolvent, norm_div, Complex.norm_real, Real.norm_of_nonneg hWv]
    calc
      _ = (W v / (v + 1)) * ((v + 1) / ‖(v : ℂ) + ξ‖) := by field_simp [hV.ne']
      _ ≤ _ := by
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left hratio (div_nonneg hWv hV.le)
  calc
    _ ≤ ∫ v in S, ‖weightResolvent W ξ v‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ v in S, M * (W v / (v + 1)) :=
      setIntegral_mono_on hF.norm hG' (measurableSet_Ioi.diff measurableSet_Ioc) hn
    _ = M * ∫ v in S, W v / (v + 1) := integral_const_mul _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hM
      apply setIntegral_mono_set hG
      · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
        have hv' : 0 < v := hv
        exact div_nonneg (hW₀ v hv') (by linarith)
      · exact Eventually.of_forall fun _ hv => hv.1

private theorem norm_weightResolvent_integral_near_le {W : ℝ → ℝ} (hW : IntegrableOn W (Ioi 0))
    (hW₀ : ∀ v > (0 : ℝ), 0 ≤ W v) {ξ : ℂ} (hξ : ξ.im ≠ 0) {r d R L B : ℝ}
    (hr : r = -ξ.re) (hd : 0 < d) (hp : 0 ≤ r - d) (hR : ‖ξ‖ ≤ R)
    (hL : ∀ v ∈ Ioc (r - d) (r + d), |W v - W r| ≤ L * |v - r|) (hB : |W r| ≤ B) :
    ‖∫ v : ℝ in Ioi 0, weightResolvent W ξ v‖ ≤
      (1 + (1 + R) / d) * (∫ v : ℝ in Ioi 0, W v / (v + 1)) + (2 * d * L + (2 * Real.pi) * B) := by
  let S := Ioc (r - d) (r + d)
  let F := weightResolvent W ξ
  have hS : S ⊆ Ioi 0 := fun _ hv => hp.trans_lt hv.1
  have hF : IntegrableOn F (Ioi 0) := integrableOn_weightResolvent hW hξ
  have he : (∫ v in Ioi 0, F v) = (∫ v in Ioi 0 \ S, F v) + ∫ v in S, F v := by
    calc
      _ = ∫ v in (Ioi 0 \ S) ∪ S, F v := by rw [sdiff_union_of_subset hS]
      _ = _ := setIntegral_union disjoint_sdiff_left measurableSet_Ioc
        (hF.mono_set sdiff_subset) (hF.mono_set hS)
  change ‖∫ v in Ioi 0, F v‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_weightResolvent_integral_outside_le hW hW₀ hξ hr hd hR)
    (norm_weightResolvent_integral_middle_le hW hξ hr hd hp hL hB))

private theorem norm_weightResolvent_integral_near_on_circle {R : ℝ} (hR : 0 < R) {ξ : ℂ}
    (hξ : ξ ∈ Metric.sphere 0 R) (hslit : ξ ∈ Complex.slitPlane) (hre : ξ.re < -(3 * R / 4))
    {W : ℝ → ℝ} (hW : IntegrableOn W (Ioi 0)) (hW₀ : ∀ v > (0 : ℝ), 0 ≤ W v) {L B : ℝ}
    (hL : ∀ v ∈ Icc (R / 2) (3 * R / 2), ∀ w ∈ Icc (R / 2) (3 * R / 2),
      |W v - W w| ≤ L * |v - w|) (hB : ∀ v ∈ Icc (R / 2) (3 * R / 2), |W v| ≤ B) :
    ‖∫ v : ℝ in Ioi 0, weightResolvent W ξ v‖ ≤
      (1 + (1 + R) / (R / 4)) * (∫ v : ℝ in Ioi 0, W v / (v + 1)) +
        (2 * (R / 4) * L + (2 * Real.pi) * B) := by
  have hnorm : ‖ξ‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hξ
  have him : ξ.im ≠ 0 := (Complex.mem_slitPlane_iff.mp hslit).resolve_left (by linarith)
  let r := -ξ.re
  have hr₀ : 3 * R / 4 ≤ r := by dsimp only [r]; linarith
  have hr₁ : r ≤ R := (neg_le_abs ξ.re).trans ((Complex.abs_re_le_norm ξ).trans hnorm.le)
  have hp : 0 ≤ r - R / 4 := by linarith
  have hrI : r ∈ Icc (R / 2) (3 * R / 2) := ⟨by linarith, by linarith⟩
  have hSI : Ioc (r - R / 4) (r + R / 4) ⊆ Icc (R / 2) (3 * R / 2) := by
    intro v hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  exact norm_weightResolvent_integral_near_le hW hW₀ him (r := r) (d := R / 4) (R := R)
    rfl (by positivity) hp hnorm.le (fun v hv => hL v (hSI hv) r hrI) (hB r hrI)

private def originCircleDensityDifference (a x v : ℝ) : ℝ :=
  rhOriginPositiveDensity a 0 v - rhOriginPositiveDensity a x v

private theorem originCircleDensityDifference_eq (a x v : ℝ) :
    originCircleDensityDifference a x v = (v ^ a * Real.exp (-v)) * (1 - Real.exp (-(2 * x / v))) := by
  unfold originCircleDensityDifference rhOriginPositiveDensity
  rw [mul_zero, zero_div, sub_zero, sub_eq_add_neg (-v), Real.exp_add]
  ring

private theorem originCircleDensityDifference_nonneg (a : ℝ) {x v : ℝ} (hx : 0 ≤ x) (hv : 0 < v) :
    0 ≤ originCircleDensityDifference a x v := by
  rw [originCircleDensityDifference_eq]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _))
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg zero_le_two hx) hv.le))))

private def originCircleBaseDensity (a v : ℝ) : ℝ := v ^ a * Real.exp (-v)

private def originCircleBaseDensityDeriv (a v : ℝ) : ℝ := (a * v ^ (a - 1) - v ^ a) * Real.exp (-v)

private theorem hasDerivAt_originCircleBaseDensity (a : ℝ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (originCircleBaseDensity a) (originCircleBaseDensityDeriv a v) v := by
  have hE := (hasDerivAt_neg' v).exp
  have hP := Real.hasDerivAt_rpow_const (p := a) (Or.inl hv.ne')
  convert hP.fun_mul hE using 1
  · rfl
  · unfold originCircleBaseDensityDeriv
    ring

private theorem exists_originCircleBaseDensity_local_bounds (a : ℝ) {b c : ℝ} (hb : 0 < b) :
    ∃ M > (0 : ℝ), (∀ v ∈ Icc b c, |originCircleBaseDensity a v| ≤ M) ∧
      ∀ v ∈ Icc b c, |originCircleBaseDensityDeriv a v| ≤ M := by
  have hPow (s : ℝ) : ContinuousOn (fun v : ℝ => v ^ s) (Icc b c) :=
    fun v hv => (Real.continuousAt_rpow_const v s (Or.inl (hb.trans_le hv.1).ne')).continuousWithinAt
  have hExp : ContinuousOn (fun v : ℝ => Real.exp (-v)) (Icc b c) := continuous_neg.rexp.continuousOn
  have hG : ContinuousOn (originCircleBaseDensity a) (Icc b c) := (hPow a).mul hExp
  have hG' : ContinuousOn (originCircleBaseDensityDeriv a) (Icc b c) :=
    (((hPow (a - 1)).const_mul a).sub (hPow a)).mul hExp
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hG).isBounded.exists_norm_le
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn hG').isBounded.exists_norm_le
  let M := max (max M₀ M₁) 1
  refine ⟨M, zero_lt_one.trans_le (le_max_right _ _), ?_, ?_⟩
  · intro v hv
    rw [← Real.norm_eq_abs]
    exact (hM₀ _ ⟨v, hv, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  · intro v hv
    rw [← Real.norm_eq_abs]
    exact (hM₁ _ ⟨v, hv, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))

private theorem exists_originCircleDensityDifference_local_bounds (a : ℝ) {b c : ℝ} (hb : 0 < b) :
    ∃ C > (0 : ℝ), ∀ x ≥ 0, (∀ v ∈ Icc b c, |originCircleDensityDifference a x v| ≤ C * x) ∧
      ∀ v ∈ Icc b c, ∀ w ∈ Icc b c, |originCircleDensityDifference a x v - originCircleDensityDifference a x w| ≤
        C * x * |v - w| := by
  let G := originCircleBaseDensity a
  let G' := originCircleBaseDensityDeriv a
  obtain ⟨M, hM, hGbd, hG'bd⟩ := exists_originCircleBaseDensity_local_bounds a (c := c) hb
  have hDG (v : ℝ) (hv : v ∈ Icc b c) : HasDerivAt G (G' v) v :=
    hasDerivAt_originCircleBaseDensity a (hb.trans_le hv.1)
  let C := M * (2 / b + 2 / b ^ 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun x hx => ?_⟩
  let J (v : ℝ) := 1 - Real.exp (-(2 * x / v))
  let J' (v : ℝ) := -(Real.exp (-(2 * x / v)) * (2 * x / v ^ 2))
  have hJnonneg (v : ℝ) (hv : v ∈ Icc b c) : 0 ≤ J v := by
    have hv₀ := hb.trans_le hv.1
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (div_nonneg (mul_nonneg zero_le_two hx) hv₀.le)))
  have hJ (v : ℝ) (hv : v ∈ Icc b c) : |J v| ≤ (2 / b) * x := by
    rw [abs_of_nonneg (hJnonneg v hv)]
    have hv₀ := hb.trans_le hv.1
    change 1 - Real.exp (-(2 * x / v)) ≤ _
    have h₀ : 1 - Real.exp (-(2 * x / v)) ≤ 2 * x / v := by
      linarith [Real.add_one_le_exp (-(2 * x / v))]
    refine h₀.trans ((div_le_div_of_nonneg_left (mul_nonneg zero_le_two hx) hb hv.1).trans_eq ?_)
    ring
  have hJ' (v : ℝ) (hv : v ∈ Icc b c) : |J' v| ≤ (2 / b ^ 2) * x := by
    have hv₀ := hb.trans_le hv.1
    have h0 : 0 ≤ 2 * x / v ^ 2 := by positivity
    have h1 : Real.exp (-(2 * x / v)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (mul_nonneg zero_le_two hx) hv₀.le))
    dsimp only [J']
    rw [abs_neg, abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg h0]
    refine (mul_le_of_le_one_left h0 h1).trans
      ((div_le_div_of_nonneg_left (mul_nonneg zero_le_two hx) (sq_pos_of_pos hb)
        (pow_le_pow_left₀ hb.le hv.1 2)).trans_eq ?_)
    ring
  have hDJ (v : ℝ) (hv : v ∈ Icc b c) : HasDerivAt J (J' v) v := by
    have hv₀ := hb.trans_le hv.1
    have ht : HasDerivAt (fun y : ℝ => -(2 * x / y)) (2 * x / v ^ 2) v := by
      have hh : HasDerivAt (fun y : ℝ => -(2 * x) * y⁻¹) (-(2 * x) * -(v ^ 2)⁻¹) v :=
        (hasDerivAt_inv hv₀.ne').const_mul (-(2 * x))
      have hf : (fun y : ℝ => -(2 * x) * y⁻¹) = fun y => -(2 * x / y) := by
        funext y
        rw [div_eq_mul_inv, neg_mul]
      have hd : -(2 * x) * -(v ^ 2)⁻¹ = 2 * x / v ^ 2 := by rw [div_eq_mul_inv, neg_mul_neg]
      rw [hf, hd] at hh
      exact hh
    exact ht.exp.const_sub 1
  have hD (v : ℝ) (hv : v ∈ Icc b c) : HasDerivWithinAt (originCircleDensityDifference a x)
      (G' v * J v + G v * J' v) (Icc b c) v := by
    have hf : originCircleDensityDifference a x = fun w => G w * J w :=
      funext (originCircleDensityDifference_eq a x)
    rw [hf]
    exact ((hDG v hv).fun_mul (hDJ v hv)).hasDerivWithinAt
  have hBd (v : ℝ) (hv : v ∈ Icc b c) : ‖G' v * J v + G v * J' v‖ ≤ C * x := by
    rw [Real.norm_eq_abs]
    calc
      _ ≤ |G' v * J v| + |G v * J' v| := abs_add_le _ _
      _ = |G' v| * |J v| + |G v| * |J' v| := by simp only [abs_mul]
      _ ≤ M * ((2 / b) * x) + M * ((2 / b ^ 2) * x) :=
        add_le_add (mul_le_mul (hG'bd v hv) (hJ v hv) (abs_nonneg _) hM.le)
          (mul_le_mul (hGbd v hv) (hJ' v hv) (abs_nonneg _) hM.le)
      _ = _ := by dsimp only [C]; ring
  constructor
  · intro v hv
    rw [originCircleDensityDifference_eq, abs_mul]
    change |G v| * |J v| ≤ _
    refine (mul_le_mul (hGbd v hv) (hJ v hv) (abs_nonneg _) hM.le).trans ?_
    have hnonneg : 0 ≤ M * ((2 / b ^ 2) * x) := by positivity
    dsimp only [C]
    nlinarith
  · intro v hv w hw
    simpa only [Real.norm_eq_abs] using
      (convex_Icc b c).norm_image_sub_le_of_norm_hasDerivWithin_le hD hBd hw hv

private def originCirclePrefactor (ξ : ℂ) : ℂ := -(Complex.exp (-ξ) / (2 * (Real.pi : ℂ) * Complex.I))

private theorem originCauchy_sub_zero_eq_weightResolvent {a x : ℝ} (ha : -1 < a) (hx : 0 ≤ x)
    {ξ : ℂ} (hξ : ξ ∈ Complex.slitPlane) :
    rhOriginCauchy a 0 ξ - rhOriginCauchy a x ξ =
      originCirclePrefactor ξ * ∫ v : ℝ in Ioi 0, weightResolvent (originCircleDensityDifference a x) ξ v := by
  rw [rhOriginCauchy_eq_positiveIntegral a 0 ξ, rhOriginCauchy_eq_positiveIntegral a x ξ, ← mul_sub]
  change originCirclePrefactor ξ * _ = _
  congr 1
  unfold rhOriginPositiveIntegral
  rw [← integral_sub (integrableOn_rhOriginPositiveCauchy ha le_rfl hξ)
    (integrableOn_rhOriginPositiveCauchy ha hx hξ)]
  apply integral_congr_ae
  exact Eventually.of_forall fun _ => by
    simp only [weightResolvent, originCircleDensityDifference, Complex.ofReal_sub, sub_div]

private def originCircleRate (a x : ℝ) : ℝ :=
  if a = 0 then x * (1 + |Real.log x|) else x ^ (min 1 (a + 1) : ℝ)

private theorem le_originCircleRate (a : ℝ) {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) : x ≤ originCircleRate a x := by
  unfold originCircleRate
  split_ifs
  · calc
      x = x * 1 := (mul_one x).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _)) hx.le
  · calc
      x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hx hx₁ (min_le_left _ _)

private theorem originCircleRate_nonneg (a : ℝ) {x : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) :
    0 ≤ originCircleRate a x := hx.le.trans (le_originCircleRate a hx hx₁)

private theorem exists_originCircleDensityDifference_positiveAxis_bound {a : ℝ} (ha : -1 < a) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc (0 : ℝ) 1,
      (∫ v : ℝ in Ioi 0, originCircleDensityDifference a x v / (v + 1)) ≤ C * originCircleRate a x := by
  have hOne : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have hSub : ({(1 : ℂ)} : Set ℂ) ⊆ Complex.slitPlane := Set.singleton_subset_iff.mpr hOne
  obtain ⟨C, hC, hbound⟩ := exists_norm_rhOriginCauchy_sub_at_zero_le_rate ha isCompact_singleton hSub
  have hM : 0 < ‖originCirclePrefactor (1 : ℂ)‖ := by
    apply norm_pos_iff.mpr
    exact neg_ne_zero.mpr (div_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero))
  refine ⟨C / ‖originCirclePrefactor (1 : ℂ)‖, div_pos hC hM, fun x hx => ?_⟩
  let W := originCircleDensityDifference a x
  have hIntegral : (∫ v : ℝ in Ioi 0, weightResolvent W 1 v) =
      Complex.ofReal (∫ v : ℝ in Ioi 0, W v / (v + 1)) := by
    calc
      _ = ∫ v : ℝ in Ioi 0, ((W v / (v + 1) : ℝ) : ℂ) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun _ => by simp only [weightResolvent, Complex.ofReal_div,
          Complex.ofReal_add, Complex.ofReal_one]
      _ = _ := integral_complex_ofReal
  have hn : 0 ≤ ∫ v : ℝ in Ioi 0, W v / (v + 1) :=
    setIntegral_nonneg measurableSet_Ioi fun v hv =>
      div_nonneg (originCircleDensityDifference_nonneg a hx.1.le hv) (by linarith [show 0 < v from hv])
  have h := hbound (1 : ℂ) (mem_singleton _) x hx
  rw [norm_sub_rev, originCauchy_sub_zero_eq_weightResolvent ha hx.1.le hOne, hIntegral, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hn] at h
  change ‖originCirclePrefactor (1 : ℂ)‖ * (∫ v : ℝ in Ioi 0, W v / (v + 1)) ≤
    C * originCircleRate a x at h
  calc
    _ ≤ (C * originCircleRate a x) / ‖originCirclePrefactor (1 : ℂ)‖ := by
      apply (le_div_iff₀ hM).mpr
      simpa only [mul_comm _ ‖originCirclePrefactor (1 : ℂ)‖] using h
    _ = _ := by ring

private theorem sphere_far_subset_slit {R : ℝ} (hR : 0 < R) :
    Metric.sphere (0 : ℂ) R ∩ {z : ℂ | -(3 * R / 4) ≤ z.re} ⊆ Complex.slitPlane := by
  intro ξ hξ
  by_cases hre : 0 < ξ.re
  · exact Or.inl hre
  · apply Or.inr
    intro him
    have he : (ξ.re : ℂ) = ξ := by apply Complex.ext <;> simp [him]
    have hn : ‖ξ‖ = |ξ.re| := by conv_lhs => rw [← he, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (le_of_not_gt hre)] at hn
    have hnorm : ‖ξ‖ = R := by simpa only [Metric.mem_sphere, dist_zero_right] using hξ.1
    have hξ' : -(3 * R / 4) ≤ ξ.re := hξ.2
    linarith

/-- Uniform scalar small-time correction on a fixed circle, including arbitrarily close
approaches to the negative cut from either side. -/
theorem exists_norm_rhOriginCauchy_sub_at_zero_le_rate_on_circle {a R : ℝ} (ha : -1 < a) (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane → ∀ x ∈ Ioc (0 : ℝ) 1,
      ‖rhOriginCauchy a x ξ - rhOriginCauchy a 0 ξ‖ ≤
        C * (if a = 0 then x * (1 + |Real.log x|) else x ^ (min 1 (a + 1) : ℝ)) := by
  let K := Metric.sphere (0 : ℂ) R ∩ {z : ℂ | -(3 * R / 4) ≤ z.re}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨F, hF, hfar⟩ := exists_norm_rhOriginCauchy_sub_at_zero_le_rate ha hK (sphere_far_subset_slit hR)
  obtain ⟨B, hB, hmass⟩ := exists_originCircleDensityDifference_positiveAxis_bound ha
  obtain ⟨L, hL, hlocal⟩ := exists_originCircleDensityDifference_local_bounds a
    (b := R / 2) (c := 3 * R / 2) (half_pos hR)
  have hP : Continuous originCirclePrefactor := by unfold originCirclePrefactor; fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) R).image hP).isBounded.exists_norm_le
  let A := max M 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  let d := R / 4
  have hd : 0 < d := by dsimp only [d]; positivity
  let J := 1 + (1 + R) / d
  have hJ : 0 < J := by dsimp only [J]; positivity
  let N := A * (J * B + (2 * d + 2 * Real.pi) * L)
  have hN : 0 < N := by dsimp only [N]; positivity [Real.pi_pos]
  refine ⟨F + N, add_pos hF hN, fun ξ hξ hslit x hx => ?_⟩
  change ‖rhOriginCauchy a x ξ - rhOriginCauchy a 0 ξ‖ ≤ (F + N) * originCircleRate a x
  have hρ := originCircleRate_nonneg a hx.1 hx.2
  by_cases hfar' : -(3 * R / 4) ≤ ξ.re
  · exact (hfar ξ ⟨hξ, hfar'⟩ x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN.le) hρ)
  have hre : ξ.re < -(3 * R / 4) := lt_of_not_ge hfar'
  let W := originCircleDensityDifference a x
  have hW : IntegrableOn W (Ioi 0) :=
    (integrableOn_rhOriginPositiveDensity ha le_rfl).sub (integrableOn_rhOriginPositiveDensity ha hx.1.le)
  obtain ⟨hval, hlip⟩ := hlocal x hx.1.le
  have hI := norm_weightResolvent_integral_near_on_circle hR hξ hslit hre hW
    (fun _ hv => originCircleDensityDifference_nonneg a hx.1.le hv) hlip hval
  have hPbd : ‖originCirclePrefactor ξ‖ ≤ A := (hM _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  have hxρ := le_originCircleRate a hx.1 hx.2
  rw [norm_sub_rev, originCauchy_sub_zero_eq_weightResolvent ha hx.1.le hslit, norm_mul]
  calc
    _ ≤ A * (J * (∫ v : ℝ in Ioi 0, W v / (v + 1)) + (2 * d * (L * x) + (2 * Real.pi) * (L * x))) :=
      mul_le_mul hPbd hI (norm_nonneg _) hA.le
    _ ≤ A * (J * (B * originCircleRate a x) +
        (2 * d * (L * originCircleRate a x) + (2 * Real.pi) * (L * originCircleRate a x))) := by
      have hm := mul_le_mul_of_nonneg_left hxρ hL.le
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (hmass x hx) hJ.le)
          (add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
            (mul_le_mul_of_nonneg_left hm (by positivity [Real.pi_pos])))) hA.le
    _ = N * originCircleRate a x := by dsimp only [N]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hF.le) hρ

private def originCircleApproach (R : ℝ) (upper : Bool) (t : ℝ) : ℂ :=
  -(R : ℂ) * Complex.exp ((((if upper then -t else t) : ℝ) : ℂ) * Complex.I)

private def cutHalfPlane (upper : Bool) : Set ℂ :=
  {z : ℂ | if upper then 0 < z.im else z.im < 0}

private theorem originCircleApproach_mem_sphere {R : ℝ} (hR : 0 < R) (upper : Bool) (t : ℝ) :
    originCircleApproach R upper t ∈ Metric.sphere 0 R := by
  rw [Metric.mem_sphere, dist_zero_right, originCircleApproach, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hR.le, Complex.norm_exp]
  simp [Complex.mul_re]

private theorem eventually_originCircleApproach_mem_halfPlane {R : ℝ} (hR : 0 < R) (upper : Bool) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, originCircleApproach R upper t ∈ cutHalfPlane upper := by
  have ht₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t < Real.pi := Iio_mem_nhds Real.pi_pos
  have ht₂ := ht.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  filter_upwards [ht₁, ht₂] with t ht htp
  have hs := Real.sin_pos_of_pos_of_lt_pi ht htp
  rcases upper with _ | _
  · change (originCircleApproach R false t).im < 0
    have he : (originCircleApproach R false t).im = -R * Real.sin t := by
      simp only [originCircleApproach, Bool.false_eq_true, ite_false, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
    rw [he]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hR) hs
  · change 0 < (originCircleApproach R true t).im
    have he : (originCircleApproach R true t).im = R * Real.sin t := by
      simp only [originCircleApproach, ite_true, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, neg_zero, Complex.exp_ofReal_mul_I_im,
        zero_mul, add_zero, Real.sin_neg, neg_mul_neg]
    rw [he]
    exact mul_pos hR hs

private theorem tendsto_originCircleApproach {R : ℝ} (hR : 0 < R) (upper : Bool) :
    Tendsto (originCircleApproach R upper) (𝓝[>] (0 : ℝ)) (𝓝[cutHalfPlane upper] (-(R : ℂ))) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, eventually_originCircleApproach_mem_halfPlane hR upper⟩
  have hc : Continuous (originCircleApproach R upper) := by
    unfold originCircleApproach
    cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
  have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have h0 : originCircleApproach R upper 0 = -(R : ℂ) := by cases upper <;> simp [originCircleApproach]
  rwa [h0] at h

private theorem norm_atCut_trace_difference_le {R C : ℝ} (hR : 0 < R) (upper : Bool)
    {f g : ℂ → ℂ} {F G : ℂ}
    (hf : Tendsto f (𝓝[cutHalfPlane upper] (-(R : ℂ))) (𝓝 F))
    (hg : Tendsto g (𝓝[cutHalfPlane upper] (-(R : ℂ))) (𝓝 G))
    (hB : ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane → ‖f ξ - g ξ‖ ≤ C) :
    ‖F - G‖ ≤ C := by
  have ht := tendsto_originCircleApproach hR upper
  apply le_of_tendsto (((hf.comp ht).sub (hg.comp ht)).norm)
  filter_upwards [eventually_originCircleApproach_mem_halfPlane hR upper] with t ht'
  apply hB _ (originCircleApproach_mem_sphere hR upper t)
  apply Or.inr
  cases upper
  · exact (show (originCircleApproach R false t).im < 0 from ht').ne
  · exact (show 0 < (originCircleApproach R true t).im from ht').ne'

/-- Both full one-sided trace values at the cut point of a fixed circle obey the same
small-time estimate as the off-cut scalar Cauchy factor. -/
theorem exists_rhOriginCauchy_traces_sub_at_zero_le_rate {a R : ℝ} (ha : -1 < a) (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∃ U₀ L₀ : ℂ,
      Tendsto (rhOriginCauchy a 0) (𝓝[{z : ℂ | 0 < z.im}] (-(R : ℂ))) (𝓝 U₀) ∧
      Tendsto (rhOriginCauchy a 0) (𝓝[{z : ℂ | z.im < 0}] (-(R : ℂ))) (𝓝 L₀) ∧
      ∀ x ∈ Ioc (0 : ℝ) 1, ∃ U L : ℂ,
        Tendsto (rhOriginCauchy a x) (𝓝[{z : ℂ | 0 < z.im}] (-(R : ℂ))) (𝓝 U) ∧
        Tendsto (rhOriginCauchy a x) (𝓝[{z : ℂ | z.im < 0}] (-(R : ℂ))) (𝓝 L) ∧
        ‖U - U₀‖ ≤ C * (if a = 0 then x * (1 + |Real.log x|) else x ^ (min 1 (a + 1) : ℝ)) ∧
        ‖L - L₀‖ ≤ C * (if a = 0 then x * (1 + |Real.log x|) else x ^ (min 1 (a + 1) : ℝ)) := by
  obtain ⟨C, hC, hB⟩ := exists_norm_rhOriginCauchy_sub_at_zero_le_rate_on_circle ha hR
  obtain ⟨U₀, L₀, hU₀, hL₀, _⟩ := rhOriginCauchy_trace_jump ha le_rfl hR
  refine ⟨C, hC, U₀, L₀, hU₀, hL₀, fun x hx => ?_⟩
  obtain ⟨U, L, hU, hL, _⟩ := rhOriginCauchy_trace_jump ha hx.1.le hR
  refine ⟨U, L, hU, hL, ?_, ?_⟩
  · exact norm_atCut_trace_difference_le hR true hU hU₀ (fun ξ hξ hs => hB ξ hξ hs x hx)
  · exact norm_atCut_trace_difference_le hR false hL hL₀ (fun ξ hξ hs => hB ξ hξ hs x hx)

private theorem exists_rhOriginPositiveDensity_circle_local_bounds (s : ℝ) {b c : ℝ} (hb : 0 < b) :
    ∃ C > (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1, (∀ v ∈ Icc b c, |rhOriginPositiveDensity s x v| ≤ C) ∧
      ∀ v ∈ Icc b c, ∀ w ∈ Icc b c,
        |rhOriginPositiveDensity s x v - rhOriginPositiveDensity s x w| ≤ C * |v - w| := by
  obtain ⟨M, hM, hG, hG'⟩ := exists_originCircleBaseDensity_local_bounds s (c := c) hb
  obtain ⟨L, hL, hD⟩ := exists_originCircleDensityDifference_local_bounds s (c := c) hb
  refine ⟨M + L, add_pos hM hL, fun x hx => ?_⟩
  obtain ⟨hD₀, hD₁⟩ := hD x hx.1
  have hEq (v : ℝ) :
      rhOriginPositiveDensity s x v = originCircleBaseDensity s v - originCircleDensityDifference s x v := by
    have h0 : originCircleBaseDensity s v = rhOriginPositiveDensity s 0 v := by
      simp [originCircleBaseDensity, rhOriginPositiveDensity]
    rw [h0, originCircleDensityDifference, sub_sub_cancel]
  have hGderiv (v : ℝ) (hv : v ∈ Icc b c) : HasDerivWithinAt (originCircleBaseDensity s)
      (originCircleBaseDensityDeriv s v) (Icc b c) v :=
    (hasDerivAt_originCircleBaseDensity s (hb.trans_le hv.1)).hasDerivWithinAt
  have hGderivBd (v : ℝ) (hv : v ∈ Icc b c) : ‖originCircleBaseDensityDeriv s v‖ ≤ M := by
    rw [Real.norm_eq_abs]
    exact hG' v hv
  have hLx : L * x ≤ L := mul_le_of_le_one_right hL.le hx.2
  constructor
  · intro v hv
    rw [hEq]
    exact (abs_sub _ _).trans (add_le_add (hG v hv) ((hD₀ v hv).trans hLx))
  · intro v hv w hw
    have hdiff : |originCircleBaseDensity s v - originCircleBaseDensity s w| ≤ M * |v - w| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc b c).norm_image_sub_le_of_norm_hasDerivWithin_le hGderiv hGderivBd hw hv
    rw [hEq v, hEq w, sub_sub_sub_comm]
    calc
      _ ≤ |originCircleBaseDensity s v - originCircleBaseDensity s w| +
          |originCircleDensityDifference s x v - originCircleDensityDifference s x w| := abs_sub _ _
      _ ≤ M * |v - w| + L * |v - w| :=
        add_le_add hdiff ((hD₁ v hv w hw).trans (mul_le_mul_of_nonneg_right hLx (abs_nonneg _)))
      _ = _ := by rw [add_mul]

private theorem axis_weightedMass_le_mass {W : ℝ → ℝ} (hW : IntegrableOn W (Ioi 0))
    (hW₀ : ∀ v > (0 : ℝ), 0 ≤ W v) :
    (∫ v : ℝ in Ioi 0, W v / (v + 1)) ≤ ∫ v : ℝ in Ioi 0, W v := by
  apply setIntegral_mono_on (integrableOn_weightPositiveAxis hW) hW measurableSet_Ioi
  intro v hv
  have hv₀ : 0 < v := hv
  simpa only [div_one] using div_le_div_of_nonneg_left (hW₀ v hv₀) zero_lt_one
    (by linarith : 1 ≤ v + 1)

/-- Every positive-time jet is uniformly bounded on the off-cut points of a fixed circle
by the paper's `rho`, including points arbitrarily close to the negative cut. -/
theorem exists_norm_iteratedDeriv_rhOriginCauchy_le_rho_on_circle {a R : ℝ} (ha : -1 < a)
    (hR : 0 < R) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane →
      ∀ x ∈ Ioc (0 : ℝ) (Real.exp (-1)), ‖iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ) x‖ ≤
        C * rho a k x := by
  let K := Metric.sphere (0 : ℂ) R ∩ {z : ℂ | -(3 * R / 4) ≤ z.re}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨F, hF, hfar⟩ := exists_norm_iteratedDeriv_rhOriginCauchy_le_rho ha k hK (sphere_far_subset_slit hR)
  obtain ⟨B, hB, hmass⟩ := exists_integral_rhOriginPositiveDensity_le_rho ha k
  obtain ⟨L, hL, hlocal⟩ := exists_rhOriginPositiveDensity_circle_local_bounds (a - k)
    (b := R / 2) (c := 3 * R / 2) (half_pos hR)
  have hP : Continuous originCirclePrefactor := by unfold originCirclePrefactor; fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) R).image hP).isBounded.exists_norm_le
  let A := max M 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  let d := R / 4
  have hd : 0 < d := by dsimp only [d]; positivity
  let J := 1 + (1 + R) / d
  have hJ : 0 < J := by dsimp only [J]; positivity
  let N := A * (2 : ℝ) ^ k * (J * B + (2 * d + 2 * Real.pi) * L)
  have hN : 0 < N := by dsimp only [N]; positivity [Real.pi_pos]
  refine ⟨F + N, add_pos hF hN, fun ξ hξ hslit x hx => ?_⟩
  have hρ := rho_nonneg a k hx.1.le
  by_cases hfar' : -(3 * R / 4) ≤ ξ.re
  · exact (hfar ξ ⟨hξ, hfar'⟩ x hx).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hN.le) hρ)
  have hre : ξ.re < -(3 * R / 4) := lt_of_not_ge hfar'
  let W := rhOriginPositiveDensity (a - k) x
  have hW : IntegrableOn W (Ioi 0) := integrableOn_rhOriginPositiveDensity_of_pos (a - k) hx.1
  have hW₀ (v : ℝ) (hv : 0 < v) : 0 ≤ W v :=
    mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _)
  have hx₁ : x ≤ 1 := hx.2.trans (Real.exp_le_one_iff.mpr (by norm_num))
  obtain ⟨hval, hlip⟩ := hlocal x ⟨hx.1.le, hx₁⟩
  have hI := norm_weightResolvent_integral_near_on_circle hR hξ hslit hre hW hW₀ hlip hval
  have hPbd : ‖originCirclePrefactor ξ‖ ≤ A := (hM _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  rw [iteratedDeriv_rhOriginCauchy_eq_timeJet a k hslit hx.1]
  calc
    _ = ‖originCirclePrefactor ξ‖ * (2 : ℝ) ^ k * ‖∫ v : ℝ in Ioi 0, weightResolvent W ξ v‖ := by
      simp [rhOriginCauchyTimeJet, originCirclePrefactor, W, rhOriginPositiveIntegral, weightResolvent, norm_pow]
    _ ≤ A * (2 : ℝ) ^ k * (J * (∫ v : ℝ in Ioi 0, W v / (v + 1)) + (2 * d * L + (2 * Real.pi) * L)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hPbd (by positivity)) hI (norm_nonneg _) (by positivity)
    _ ≤ A * (2 : ℝ) ^ k * (J * (B * rho a k x) + (2 * d + 2 * Real.pi) * L * rho a k x) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add (mul_le_mul_of_nonneg_left ((axis_weightedMass_le_mass hW hW₀).trans (hmass x hx)) hJ.le)
      rw [← add_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (rho_one_le a k hx.1.le)
        (show 0 ≤ (2 * d + 2 * Real.pi) * L by positivity [Real.pi_pos])
    _ = N * rho a k x := by dsimp only [N]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hF.le) hρ

private theorem rhOriginCauchy_lower_exponent (s : ℝ) {x : ℝ} (hx : 0 < x)
    {ξ : ℂ} (him : ξ.im ≠ 0) :
    rhOriginCauchy (s - 1) x ξ =
      (originCirclePrefactor ξ * Complex.ofReal (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (s - 1) x v) -
        rhOriginCauchy s x ξ) / ξ := by
  let V := rhOriginPositiveDensity (s - 1) x
  let W := rhOriginPositiveDensity s x
  have hV := integrableOn_rhOriginPositiveDensity_of_pos (s - 1) hx
  have hW := integrableOn_rhOriginPositiveDensity_of_pos s hx
  have hF := integrableOn_weightResolvent hW him
  have hM : (∫ v : ℝ in Ioi 0, (V v : ℂ)) = Complex.ofReal (∫ v : ℝ in Ioi 0, V v) :=
    integral_complex_ofReal
  have he : (∫ v : ℝ in Ioi 0, weightResolvent V ξ v) * ξ =
      Complex.ofReal (∫ v : ℝ in Ioi 0, V v) - ∫ v : ℝ in Ioi 0, weightResolvent W ξ v := by
    have hVc : Integrable (fun v : ℝ => (V v : ℂ)) (volume.restrict (Ioi 0)) := hV.ofReal
    have hFc : Integrable (weightResolvent W ξ) (volume.restrict (Ioi 0)) := hF
    rw [← integral_mul_const, ← hM, ← integral_sub hVc hFc]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv₀ : 0 < v := hv
    have hh : W v = v * V v := by
      dsimp only [W, V, rhOriginPositiveDensity]
      rw [Real.rpow_sub_one hv₀.ne']
      field_simp
    have hd : (v : ℂ) + ξ ≠ 0 := Complex.slitPlane_ne_zero (Or.inr (by simpa using him))
    simp only [weightResolvent, hh, Complex.ofReal_mul]
    field_simp
    ring
  have hξ₀ : ξ ≠ 0 := Complex.slitPlane_ne_zero (Or.inr him)
  rw [rhOriginCauchy_eq_positiveIntegral (s - 1) x ξ, rhOriginCauchy_eq_positiveIntegral s x ξ]
  change originCirclePrefactor ξ * (∫ v : ℝ in Ioi 0, weightResolvent V ξ v) =
    (originCirclePrefactor ξ * Complex.ofReal (∫ v : ℝ in Ioi 0, V v) -
      originCirclePrefactor ξ * (∫ v : ℝ in Ioi 0, weightResolvent W ξ v)) / ξ
  apply (eq_div_iff hξ₀).mpr
  rw [mul_assoc, he, mul_sub]

private theorem cutHalfPlane_im_ne_zero {ξ : ℂ} {upper : Bool} (h : ξ ∈ cutHalfPlane upper) : ξ.im ≠ 0 := by
  cases upper
  · exact (show ξ.im < 0 from h).ne
  · exact (show 0 < ξ.im from h).ne'

private theorem tendsto_rhOriginCauchy_lower_exponent {s x R : ℝ} (hx : 0 < x) (hR : 0 < R)
    (upper : Bool) {U : ℂ} (hU : Tendsto (rhOriginCauchy s x)
      (𝓝[cutHalfPlane upper] (-(R : ℂ))) (𝓝 U)) :
    Tendsto (rhOriginCauchy (s - 1) x) (𝓝[cutHalfPlane upper] (-(R : ℂ)))
      (𝓝 ((originCirclePrefactor (-(R : ℂ)) *
        Complex.ofReal (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (s - 1) x v) - U) / -(R : ℂ))) := by
  have hp : Continuous originCirclePrefactor := by unfold originCirclePrefactor; fun_prop
  have hId := (continuous_id.tendsto (-(R : ℂ))).mono_left
    (nhdsWithin_le_nhds : 𝓝[cutHalfPlane upper] (-(R : ℂ)) ≤ 𝓝 (-(R : ℂ)))
  have hp' := (hp.tendsto (-(R : ℂ))).mono_left
    (nhdsWithin_le_nhds : 𝓝[cutHalfPlane upper] (-(R : ℂ)) ≤ 𝓝 (-(R : ℂ)))
  have hn : -(R : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hR.ne')
  apply (((hp'.mul_const (Complex.ofReal
    (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (s - 1) x v))).sub hU).div hId hn).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (rhOriginCauchy_lower_exponent s hx (cutHalfPlane_im_ne_zero hz)).symm

private theorem rhOriginCauchy_trace_jump_sub_nat {a x R : ℝ} (ha : -1 < a) (hx : 0 < x)
    (hR : 0 < R) (k : ℕ) : ∃ U L : ℂ,
      Tendsto (rhOriginCauchy (a - k) x) (𝓝[cutHalfPlane true] (-(R : ℂ))) (𝓝 U) ∧
      Tendsto (rhOriginCauchy (a - k) x) (𝓝[cutHalfPlane false] (-(R : ℂ))) (𝓝 L) ∧
      U - L = (rhOriginCutoffDensity (a - k) x R : ℂ) := by
  induction k with
  | zero => simpa [cutHalfPlane] using rhOriginCauchy_trace_jump ha hx.le hR
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, show a - ((k : ℝ) + 1) = a - k - 1 by ring]
    obtain ⟨U, L, hU, hL, hj⟩ := ih
    refine ⟨_, _, tendsto_rhOriginCauchy_lower_exponent hx hR true hU,
      tendsto_rhOriginCauchy_lower_exponent hx hR false hL, ?_⟩
    rw [← sub_div, show
        (originCirclePrefactor (-(R : ℂ)) *
          Complex.ofReal (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (a - k - 1) x v) - U) -
        (originCirclePrefactor (-(R : ℂ)) *
          Complex.ofReal (∫ v : ℝ in Ioi 0, rhOriginPositiveDensity (a - k - 1) x v) - L) = -(U - L) by ring,
      hj, neg_div_neg_eq, rhOriginCutoffDensity, rhOriginCutoffDensity, Real.rpow_sub_one hR.ne']
    push_cast
    ring

private theorem tendsto_timeDeriv_rhOriginCauchy_of_trace {a x R : ℝ} (hx : 0 < x)
    (k : ℕ) (upper : Bool) {U : ℂ} (hU : Tendsto (rhOriginCauchy (a - k) x)
      (𝓝[cutHalfPlane upper] (-(R : ℂ))) (𝓝 U)) :
    Tendsto (fun ξ : ℂ => iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ) x)
      (𝓝[cutHalfPlane upper] (-(R : ℂ))) (𝓝 ((-2 : ℂ) ^ k * U)) := by
  apply (hU.const_mul ((-2 : ℂ) ^ k)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ∈ Complex.slitPlane := Or.inr (cutHalfPlane_im_ne_zero hz)
  rw [iteratedDeriv_rhOriginCauchy_eq_timeJet a k hz' hx, rhOriginCauchyTimeJet,
    rhOriginCauchy_eq_positiveIntegral (a - k) x z]
  ring

/-- The full one-sided traces of the time derivatives on the cut have the
same `rho` bound and the differentiated jump. -/
theorem exists_rhOriginCauchy_timeDerivative_traces_le_rho {a R : ℝ} (ha : -1 < a) (hR : 0 < R) (k : ℕ) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc (0 : ℝ) (Real.exp (-1)), ∃ U L : ℂ,
      Tendsto (fun ξ : ℂ => iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ) x)
        (𝓝[{z : ℂ | 0 < z.im}] (-(R : ℂ))) (𝓝 U) ∧
      Tendsto (fun ξ : ℂ => iteratedDeriv k (fun y : ℝ => rhOriginCauchy a y ξ) x)
        (𝓝[{z : ℂ | z.im < 0}] (-(R : ℂ))) (𝓝 L) ∧
      ‖U‖ ≤ C * rho a k x ∧ ‖L‖ ≤ C * rho a k x ∧
      U - L = (-2 : ℂ) ^ k * (rhOriginCutoffDensity (a - k) x R : ℂ) := by
  obtain ⟨C, hC, hB⟩ := exists_norm_iteratedDeriv_rhOriginCauchy_le_rho_on_circle ha hR k
  refine ⟨C, hC, fun x hx => ?_⟩
  obtain ⟨U, L, hU, hL, hj⟩ := rhOriginCauchy_trace_jump_sub_nat ha hx.1 hR k
  have hU' := tendsto_timeDeriv_rhOriginCauchy_of_trace hx.1 k true hU
  have hL' := tendsto_timeDeriv_rhOriginCauchy_of_trace hx.1 k false hL
  refine ⟨_, _, hU', hL', ?_, ?_, by rw [← mul_sub, hj]⟩
  · simpa only [sub_zero] using norm_atCut_trace_difference_le hR true hU' (tendsto_const_nhds (x := 0))
      (fun ξ hξ hs => by simpa only [sub_zero] using hB ξ hξ hs x hx)
  · simpa only [sub_zero] using norm_atCut_trace_difference_le hR false hL' (tendsto_const_nhds (x := 0))
      (fun ξ hξ hs => by simpa only [sub_zero] using hB ξ hξ hs x hx)

/-- The zero-time Cauchy factor is uniformly bounded on the off-cut portion of a fixed circle. -/
theorem exists_norm_rhOriginCauchy_zero_le_on_circle {a R : ℝ} (ha : -1 < a) (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ ξ ∈ Metric.sphere (0 : ℂ) R, ξ ∈ Complex.slitPlane → ‖rhOriginCauchy a 0 ξ‖ ≤ C := by
  let K := Metric.sphere (0 : ℂ) R ∩ {z : ℂ | -(3 * R / 4) ≤ z.re}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_re)
  have hc : ContinuousOn (rhOriginCauchy a 0) K := fun ξ hξ =>
    ((analyticOnNhd_rhOriginCauchy ha le_rfl) ξ ((sphere_far_subset_slit hR) hξ)).continuousAt.continuousWithinAt
  obtain ⟨F, hF⟩ := (hK.image_of_continuousOn hc).isBounded.exists_norm_le
  obtain ⟨L, hL, hlocal⟩ := exists_rhOriginPositiveDensity_circle_local_bounds a
    (b := R / 2) (c := 3 * R / 2) (half_pos hR)
  obtain ⟨hval, hlip⟩ := hlocal 0 ⟨le_rfl, zero_le_one⟩
  have hp : Continuous originCirclePrefactor := by unfold originCirclePrefactor; fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) R).image hp).isBounded.exists_norm_le
  let A := max M 1
  have hA : 0 ≤ A := zero_le_one.trans (le_max_right _ _)
  let W := rhOriginPositiveDensity a 0
  have hW : IntegrableOn W (Ioi 0) := integrableOn_rhOriginPositiveDensity ha le_rfl
  have hW₀ (v : ℝ) (hv : 0 < v) : 0 ≤ W v :=
    mul_nonneg (Real.rpow_nonneg hv.le _) (Real.exp_nonneg _)
  let Q := ∫ v : ℝ in Ioi 0, W v / (v + 1)
  have hQ : 0 ≤ Q := setIntegral_nonneg measurableSet_Ioi fun v hv =>
    div_nonneg (hW₀ v hv) (by linarith [show 0 < v from hv])
  let N := A * ((1 + (1 + R) / (R / 4)) * Q + (2 * (R / 4) * L + (2 * Real.pi) * L))
  have hN : 0 ≤ N := by dsimp only [N]; positivity [Real.pi_pos]
  refine ⟨max F N + 1, add_pos_of_nonneg_of_pos (hN.trans (le_max_right _ _)) zero_lt_one, fun ξ hξ hs => ?_⟩
  by_cases hfar : -(3 * R / 4) ≤ ξ.re
  · exact (hF _ ⟨ξ, ⟨hξ, hfar⟩, rfl⟩).trans
      ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hI := norm_weightResolvent_integral_near_on_circle hR hξ hs (lt_of_not_ge hfar) hW hW₀ hlip hval
  have hPbd : ‖originCirclePrefactor ξ‖ ≤ A := (hM _ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  rw [rhOriginCauchy_eq_positiveIntegral a 0 ξ]
  change ‖originCirclePrefactor ξ * (∫ v : ℝ in Ioi 0, weightResolvent W ξ v)‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul hPbd hI (norm_nonneg _) hA).trans
    ((le_max_right F N).trans (le_add_of_nonneg_right zero_le_one))

end

end PainleveOrthogonalSymplectic
