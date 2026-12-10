import PainleveOrthogonalSymplectic.JacobiFIKJump
import PainleveOrthogonalSymplectic.RHOriginFlat
import Batteries.Tactic.OpenPrivate

/-!
# Endpoint estimates of the finite Jacobi FIK matrix

At positive inverse time the origin has its actual integral limit, determinant one,
and a full-cut asymptotic expansion to every finite order. Analytic density subtraction
also gives the logarithmic right-endpoint condition when the right exponent is zero.
-/

open Filter MeasureTheory Set Polynomial Matrix SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator
open private integrable_weight_div_add cauchyDenom_separated
  from PainleveOrthogonalSymplectic.RHOriginCauchy

namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 800000

private def jacobiOriginFactor (b : ℝ) (P : ℝ[X]) (z : ℂ) : ℂ :=
  (P.map Complex.ofRealHom).eval z * (1-z) ^ (b:ℂ) * Complex.exp z

private theorem analyticAt_jacobiOriginFactor (b : ℝ) (P : ℝ[X]) {z : ℂ}
    (hz : ‖z‖ ≤ 3/4) : AnalyticAt ℂ (jacobiOriginFactor b P) z := by
  have hP : AnalyticAt ℂ (fun z : ℂ => (P.map Complex.ofRealHom).eval z) z :=
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P.map Complex.ofRealHom) z (mem_univ z)
  have hr : z.re < 1 := by linarith [(le_abs_self z.re).trans (Complex.abs_re_le_norm z)]
  exact (hP.mul ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const
    (Or.inl (by simpa using sub_pos.mpr hr)))).mul analyticAt_id.cexp

private theorem jacobiOriginFactor_density (a b t : ℝ) (P : ℝ[X]) {v : ℝ}
    (hv : v ∈ Ioo (0:ℝ) 1) :
    jacobiOriginFactor b P (v:ℂ) * (rhOriginPositiveDensity a (t/2) v : ℂ) =
      jacobiMomentDensity a b t P 0 v := by
  have he := Polynomial.eval_map_apply (p := P) Complex.ofRealHom v
  change (P.map Complex.ofRealHom).eval (v:ℂ) = ((P.eval v : ℝ):ℂ) at he
  rw [jacobiOriginFactor, he, show (1:ℂ)-(v:ℂ) = ((1-v:ℝ):ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by linarith [hv.2] : 0 ≤ 1-v)]
  simp only [jacobiMomentDensity, pow_zero, mul_one, inverseJacobiWeight, jacobiWeight,
    rhOriginPositiveDensity, Complex.ofReal_mul, Complex.ofReal_exp]
  have heE : Real.exp v * Real.exp (-v-2*(t/2)/v) = Real.exp (-t/v) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have heC := congrArg Complex.ofReal heE
  simp only [Complex.ofReal_mul, Complex.ofReal_exp] at heC
  linear_combination ((P.eval v : ℝ):ℂ) * ((v^a:ℝ):ℂ) * (((1-v)^b:ℝ):ℂ) * heC

private theorem jacobiOriginFactor_bounds (b : ℝ) (P : ℝ[X]) :
    ∃ B > (0:ℝ), ∃ L > (0:ℝ),
      (∀ z ∈ Metric.closedBall (0:ℂ) (3/4), ‖jacobiOriginFactor b P z‖ ≤ B) ∧
      ∀ z ∈ Metric.closedBall (0:ℂ) (3/4), ‖deriv (jacobiOriginFactor b P) z‖ ≤ L := by
  have hc : ContinuousOn (jacobiOriginFactor b P) (Metric.closedBall (0:ℂ) (3/4)) :=
    fun z hz => (analyticAt_jacobiOriginFactor b P (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)).continuousAt.continuousWithinAt
  have hd : ContinuousOn (deriv (jacobiOriginFactor b P)) (Metric.closedBall (0:ℂ) (3/4)) :=
    fun z hz => (analyticAt_jacobiOriginFactor b P (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)).deriv.continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℂ) (3/4)).image_of_continuousOn hc).isBounded.exists_norm_le
  obtain ⟨L,hL⟩ := ((isCompact_closedBall (0:ℂ) (3/4)).image_of_continuousOn hd).isBounded.exists_norm_le
  exact ⟨max B 1, by positivity, max L 1, by positivity,
    (fun z hz => (hB _ ⟨z,hz,rfl⟩).trans (le_max_left _ _)),
    fun z hz => (hL _ ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩

/-- Positive inverse time makes every real power at the hard endpoint integrable. -/
theorem integrableOn_jacobiMomentDensity_of_pos (a : ℝ) {b t : ℝ} (hb : -1 < b)
    (ht : 0 < t) (P : ℝ[X]) :
    IntegrableOn (jacobiMomentDensity a b t P 0) (Ioo (0:ℝ) 1) := by
  obtain ⟨B,hB,L,hL,hval,hdiff⟩ := jacobiOriginFactor_bounds b P
  have hW := (integrableOn_rhOriginPositiveDensity_of_pos a (half_pos ht)).ofReal (𝕜 := ℂ)
  have hnear : IntegrableOn (jacobiMomentDensity a b t P 0) (Ioc (0:ℝ) (1/2)) := by
    have hH : ContinuousOn (fun v : ℝ => jacobiOriginFactor b P (v:ℂ)) (Ioc (0:ℝ) (1/2)) := by
      intro v hv
      have hn : ‖(v:ℂ)‖ ≤ 3/4 := by rw [Complex.norm_real, Real.norm_of_nonneg hv.1.le]; linarith [hv.2]
      exact ((analyticAt_jacobiOriginFactor b P hn).continuousAt.comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hi := (hW.mono_set (fun v hv => hv.1 : Ioc (0:ℝ) (1/2) ⊆ Ioi 0)).mul_bdd
      (hH.aestronglyMeasurable measurableSet_Ioc)
      (show ∀ᵐ v : ℝ ∂volume.restrict (Ioc (0:ℝ) (1/2)), ‖jacobiOriginFactor b P (v:ℂ)‖ ≤ B from by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
        apply hval
        simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hv.1.le]
        linarith [hv.2])
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    rw [mul_comm]
    exact jacobiOriginFactor_density a b t P ⟨hv.1, by linarith [hv.2]⟩
  let K := fun v : ℝ => ((P.eval v * v^a * Real.exp (-t/v) : ℝ):ℂ)
  have hK : ContinuousOn K (Icc (1/2:ℝ) 1) := by
    intro v hv
    have hv0 : v ≠ 0 := ne_of_gt (by linarith [hv.1])
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((P.continuous.continuousAt.mul (Real.continuousAt_rpow_const v a (Or.inl hv0))).mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hv0)))).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hK.norm
  have hbase : IntegrableOn (fun v : ℝ => (((1-v)^b:ℝ):ℂ)) (Ioo (0:ℝ) 1) := by
    simpa [jacobiWeight] using (integrableOn_jacobiWeight_mul_polynomial (a := 0) (by norm_num) hb (1:ℝ[X])).ofReal (𝕜 := ℂ)
  have htail : IntegrableOn (jacobiMomentDensity a b t P 0) (Ioo (1/2:ℝ) 1) := by
    have hi := (hbase.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl)).mul_bdd
      ((hK.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      (show ∀ᵐ v : ℝ ∂volume.restrict (Ioo (1/2:ℝ) 1), ‖K v‖ ≤ C from by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
        exact hC ⟨v,Ioo_subset_Icc_self hv,rfl⟩)
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
    change (((1-v)^b : ℝ):ℂ) * ((P.eval v * v^a * Real.exp (-t/v) : ℝ):ℂ) = _
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    simp only [pow_zero,mul_one,inverseJacobiWeight,jacobiWeight,Real.rpow_eq_pow]
    ring
  rw [← Ioc_union_Ioo_eq_Ioo (a := (0:ℝ)) (b := 1/2) (c := 1) (by norm_num) (by norm_num)]
  exact hnear.union htail

private theorem integrableOn_jacobiResolvent_of_pos (a : ℝ) {b t : ℝ} (hb : -1 < b)
    (ht : 0 < t) (P : ℝ[X]) {z : ℂ} (hz : jacobiOffCut z) :
    IntegrableOn (fun v => jacobiMomentDensity a b t P 0 v / ((v:ℂ)-z)) (Ioo (0:ℝ) 1) := by
  have hw := integrableOn_jacobiMomentDensity_of_pos a hb ht P
  obtain ⟨d,hd,hsep⟩ := isCompact_Icc.exists_forall_le'
    ((Complex.continuous_ofReal.sub continuous_const).norm.continuousOn :
      ContinuousOn (fun v : ℝ => ‖(v:ℂ)-z‖) (Icc (0:ℝ) 1))
    (fun v hv => norm_pos_iff.mpr (sub_ne_zero.mpr (hz v hv).symm))
  have hg : Measurable (fun v : ℝ => ((v:ℂ)-z)⁻¹) :=
    (Complex.continuous_ofReal.measurable.sub measurable_const).inv
  have hi := hw.mul_bdd hg.aestronglyMeasurable
    (show ∀ᵐ v : ℝ ∂volume.restrict (Ioo (0:ℝ) 1), ‖((v:ℂ)-z)⁻¹‖ ≤ d⁻¹ from by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
      rw [norm_inv]
      exact inv_anti₀ hd (hsep v (Ioo_subset_Icc_self hv)))
  simpa only [IntegrableOn, div_eq_mul_inv] using hi

private theorem norm_cauchy_tail_le {w : ℝ → ℂ} {S T : Set ℝ} (hS : MeasurableSet S)
    (hw : IntegrableOn w T) (hsub : S ⊆ T) {z : ℂ}
    (hsep : ∀ v ∈ S, 1/4 ≤ ‖(v:ℂ)-z‖) :
    ‖∫ v : ℝ in S, w v/((v:ℂ)-z)‖ ≤ 4 * ∫ v : ℝ in T, ‖w v‖ := by
  calc
    _ ≤ ∫ v : ℝ in S, 4*‖w v‖ := by
      apply norm_integral_le_of_norm_le ((hw.mono_set hsub).norm.const_mul 4)
      filter_upwards [ae_restrict_mem (μ := volume) hS] with v hv
      rw [norm_div]
      calc
        _ ≤ ‖w v‖ / (1/4) := div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (hsep v hv)
        _ = _ := by ring
    _ = 4 * ∫ v : ℝ in S, ‖w v‖ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hw.norm (.of_forall fun _ => norm_nonneg _) (.of_forall hsub)) (by norm_num)

private theorem jacobiOffCut_neg_slit {z : ℂ} (hz : jacobiOffCut z) (hn : ‖z‖ ≤ 1/4) :
    -z ∈ Complex.slitPlane := by
  by_cases hr : z.re < 0
  · exact Or.inl (by simpa using neg_pos.mpr hr)
  · apply Or.inr
    have hi : z.im ≠ 0 := by
      intro hi
      have he : z = (z.re:ℂ) := Complex.ext (by simp) (by simpa using hi)
      exact hz z.re ⟨le_of_not_gt hr, by linarith [(le_abs_self z.re).trans (Complex.abs_re_le_norm z)]⟩ he
    simpa using hi

/-- The polynomial resolvent is uniformly bounded near zero on the full complement of the cut.
Positive time permits arbitrary real left exponent. -/
theorem exists_norm_jacobiCauchyIntegral_le_near_zero (a : ℝ) {b t : ℝ} (hb : -1 < b)
    (ht : 0 < t) (P : ℝ[X]) :
    ∃ C > (0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z‖ ≤ 1/4 →
      ‖∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity a b t P 0 v / ((v:ℂ)-z)‖ ≤ C := by
  let W := fun v : ℝ => (rhOriginPositiveDensity a (t/2) v : ℂ)
  let H := jacobiOriginFactor b P
  let w := jacobiMomentDensity a b t P 0
  let S := Ioc (0:ℝ) (1/2)
  have hW : IntegrableOn W (Ioi 0) := (integrableOn_rhOriginPositiveDensity_of_pos a (half_pos ht)).ofReal
  have hw : IntegrableOn w (Ioo (0:ℝ) 1) := integrableOn_jacobiMomentDensity_of_pos a hb ht P
  obtain ⟨B,hB,L,hL,hval,hdiff⟩ := jacobiOriginFactor_bounds b P
  obtain ⟨K,hK,hflat⟩ := exists_norm_rhOriginPositiveIntegral_le_near_zero a (half_pos ht)
  let M := ∫ v : ℝ in Ioi 0, ‖W v‖
  let J := ∫ v : ℝ in Ioo (0:ℝ) 1, ‖w v‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  refine ⟨L*M + B*(K+4*M)+4*J+1, by positivity, fun z hz hn => ?_⟩
  have hzS : z ∈ Metric.closedBall (0:ℂ) (3/4) := by simpa using hn.trans (by norm_num : (1/4:ℝ) ≤ 3/4)
  have hsep (v : ℝ) (hv : 1/2 < v) : 1/4 ≤ ‖(v:ℂ)-z‖ := by
    have h := norm_sub_norm_le (v:ℂ) z
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ v)] at h
    linarith
  have hbTail := norm_cauchy_tail_le measurableSet_Ioi hW (Ioi_subset_Ioi (by norm_num))
    (fun v hv => hsep v hv)
  have hwTail := norm_cauchy_tail_le measurableSet_Ioo hw (Ioo_subset_Ioo (by norm_num) le_rfl)
    (fun v hv => hsep v hv.1)
  have hiw := integrableOn_jacobiResolvent_of_pos a hb ht P hz
  have hiW : IntegrableOn (fun v : ℝ => W v/((v:ℂ)-z)) (Ioi 0) :=
    by
      obtain ⟨d,hd,hsep⟩ := cauchyDenom_separated (jacobiOffCut_neg_slit hz hn)
      change IntegrableOn (fun v : ℝ => W v/((v:ℂ)+(-z))) (Ioi 0)
      apply integrable_weight_div_add hW hd
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
      exact hsep v hv.le
  have hS0 : S ⊆ Ioi (0:ℝ) := fun v hv => hv.1
  have hS1 : S ⊆ Ioo (0:ℝ) 1 := fun v hv => ⟨hv.1, by linarith [hv.2]⟩
  let D := fun v : ℝ => w v/((v:ℂ)-z) - H z*(W v/((v:ℂ)-z))
  have hiD : IntegrableOn D S := (hiw.mono_set hS1).sub ((hiW.mono_set hS0).const_mul _)
  have hDpoint (v : ℝ) (hv : v ∈ S) : ‖D v‖ ≤ L*‖W v‖ := by
    have hvS : (v:ℂ) ∈ Metric.closedBall (0:ℂ) (3/4) := by
      simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hv.1.le]
      linarith [hv.2]
    have hne : (v:ℂ)-z ≠ 0 := sub_ne_zero.mpr (hz v (Ioo_subset_Icc_self (hS1 hv))).symm
    have hLip := (convex_closedBall (0:ℂ) (3/4)).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (analyticAt_jacobiOriginFactor b P (by simpa using hy)).differentiableAt)
      hdiff hzS hvS
    have he : D v = ((H (v:ℂ)-H z)/((v:ℂ)-z))*W v := by
      dsimp only [D,w,W,H]
      rw [← jacobiOriginFactor_density a b t P (hS1 hv)]
      ring
    rw [he, norm_mul, norm_div]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr hLip
  have hDnorm : ‖∫ v in S, D v‖ ≤ L*M := by
    calc
      _ ≤ ∫ v in S, L*‖W v‖ := norm_integral_le_of_norm_le ((hW.mono_set hS0).norm.const_mul L)
        ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun v hv => hDpoint v hv)
      _ = L * ∫ v in S, ‖W v‖ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hW.norm (.of_forall fun _ => norm_nonneg _) (.of_forall hS0)) hL.le
  have heW : (∫ v : ℝ in S, W v/((v:ℂ)-z)) =
      rhOriginPositiveIntegral a (t/2) (-z) - ∫ v : ℝ in Ioi (1/2:ℝ), W v/((v:ℂ)-z) := by
    have he := setIntegral_union (show Disjoint S (Ioi (1/2:ℝ)) by exact disjoint_left.mpr (fun v hv hv' => not_lt_of_ge hv.2 hv'))
      measurableSet_Ioi (hiW.mono_set hS0) (hiW.mono_set (Ioi_subset_Ioi (by norm_num)))
    rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1/2)] at he
    change _ = _ at he
    change _ = (∫ v : ℝ in Ioi 0, W v/((v:ℂ)-z)) - _
    linear_combination -he
  have hWnorm : ‖∫ v : ℝ in S, W v/((v:ℂ)-z)‖ ≤ K+4*M := by
    rw [heW]
    exact (norm_sub_le _ _).trans (add_le_add (hflat (-z) (jacobiOffCut_neg_slit hz hn)
      (by simpa using hn.trans (by norm_num : (1/4:ℝ) ≤ 1/2))) hbTail)
  have heD : (∫ v in S, w v/((v:ℂ)-z)) = (∫ v in S, D v) + H z*(∫ v in S, W v/((v:ℂ)-z)) := by
    rw [← integral_const_mul, ← integral_add hiD ((hiW.mono_set hS0).const_mul _)]
    apply integral_congr_ae
    exact .of_forall fun v => by dsimp [D]; ring
  have hew := setIntegral_union (show Disjoint S (Ioo (1/2:ℝ) 1) by
      exact disjoint_left.mpr (fun v hv hv' => not_lt_of_ge hv.2 hv'.1)) measurableSet_Ioo (hiw.mono_set hS1)
      (hiw.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl))
  rw [Ioc_union_Ioo_eq_Ioo (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)] at hew
  change ‖∫ v : ℝ in Ioo (0:ℝ) 1, w v/((v:ℂ)-z)‖ ≤ _
  rw [hew,heD]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hDnorm ?_)) hwTail).trans (le_add_of_nonneg_right zero_le_one))
  rw [norm_mul]
  exact mul_le_mul (hval z hzS) hWnorm (norm_nonneg _) hB.le

private theorem jacobiMomentDensity_eq_mul_lower (a b t : ℝ) (P : ℝ[X]) {v : ℝ}
    (hv : 0 < v) : jacobiMomentDensity a b t P 0 v =
      (v:ℂ) * jacobiMomentDensity (a-1) b t P 0 v := by
  have he : v^a = v*v^(a-1) := by
    rw [Real.rpow_sub_one hv.ne']
    field_simp
  simp only [jacobiMomentDensity,pow_zero,mul_one,inverseJacobiWeight,jacobiWeight,Real.rpow_eq_pow,he,Complex.ofReal_mul]
  ring

/-- The exact hard-endpoint resolvent identity, valid at every positive inverse time. -/
theorem inverseJacobiCauchyTransform_eq_at_zero_add (a : ℝ) {b t : ℝ} (hb : -1 < b)
    (ht : 0 < t) (P : ℝ[X]) {z : ℂ} (hz : jacobiOffCut z) :
    inverseJacobiCauchyTransform a b t P z = inverseJacobiCauchyTransform a b t P 0 +
      z * inverseJacobiCauchyTransform (a-1) b t P z := by
  have hW := integrableOn_jacobiMomentDensity_of_pos (a-1) hb ht P
  have hF := integrableOn_jacobiResolvent_of_pos (a-1) hb ht P hz
  have he0 : (∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity a b t P 0 v / ((v:ℂ)-(0:ℂ))) =
      ∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity (a-1) b t P 0 v := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    dsimp only
    rw [jacobiMomentDensity_eq_mul_lower a b t P hv.1,sub_zero,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hv.1.ne')]
  have he : (∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity a b t P 0 v / ((v:ℂ)-z)) =
      (∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity (a-1) b t P 0 v) +
      z*(∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity (a-1) b t P 0 v / ((v:ℂ)-z)) := by
    rw [← integral_const_mul, ← integral_add hW (hF.const_mul z)]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    dsimp only
    rw [jacobiMomentDensity_eq_mul_lower a b t P hv.1]
    have hd : (v:ℂ)-z ≠ 0 := sub_ne_zero.mpr (hz v (Ioo_subset_Icc_self hv)).symm
    field_simp
    ring
  have hC (c : ℝ) (ζ : ℂ) : inverseJacobiCauchyTransform c b t P ζ =
      (∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity c b t P 0 v/((v:ℂ)-ζ))/(2*(Real.pi:ℂ)*Complex.I) := by
    rw [inverseJacobiCauchyTransform_eq_integral]
    simp only [jacobiMomentDensity,pow_zero,mul_one]
  rw [hC a z,hC a 0,hC (a-1) z,he,he0]
  ring

/-- A uniform linear error bound at zero, including arbitrarily tangential approaches to the cut. -/
theorem exists_norm_inverseJacobiCauchyTransform_sub_zero_le (a : ℝ) {b t : ℝ}
    (hb : -1 < b) (ht : 0 < t) (P : ℝ[X]) :
    ∃ C > (0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z‖ ≤ 1/4 →
      ‖inverseJacobiCauchyTransform a b t P z-inverseJacobiCauchyTransform a b t P 0‖ ≤ C*‖z‖ := by
  obtain ⟨B,hB,hbound⟩ := exists_norm_jacobiCauchyIntegral_le_near_zero (a-1) hb ht P
  let K := 2*(Real.pi:ℂ)*Complex.I
  have hK : 0 < ‖K‖ := norm_pos_iff.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  refine ⟨B/‖K‖, by positivity, fun z hz hn => ?_⟩
  rw [inverseJacobiCauchyTransform_eq_at_zero_add a hb ht P hz,add_sub_cancel_left,norm_mul]
  have hC : inverseJacobiCauchyTransform (a-1) b t P z =
      (∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity (a-1) b t P 0 v/((v:ℂ)-z))/K := by
    rw [inverseJacobiCauchyTransform_eq_integral]
    simp only [jacobiMomentDensity,pow_zero,mul_one]
    rfl
  rw [hC,norm_div]
  calc
    _ ≤ ‖z‖*(B/‖K‖) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hbound z hz hn) hK.le) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- The actual Cauchy column has its actual integral value as its full-cut origin limit. -/
theorem continuousWithinAt_inverseJacobiCauchyTransform_zero (a : ℝ) {b t : ℝ}
    (hb : -1 < b) (ht : 0 < t) (P : ℝ[X]) :
    ContinuousWithinAt (inverseJacobiCauchyTransform a b t P) {z : ℂ | jacobiOffCut z} (0:ℂ) := by
  obtain ⟨C,hC,hbound⟩ := exists_norm_inverseJacobiCauchyTransform_sub_zero_le a hb ht P
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min (1/4) (ε/C), lt_min (by norm_num) (div_pos hε hC), fun z hz hd => ?_⟩
  rw [dist_zero_right] at hd
  rw [dist_eq_norm]
  exact (hbound z hz (hd.le.trans (min_le_left _ _))).trans_lt
    (by simpa only [mul_comm C] using (lt_div_iff₀ hC).mp (hd.trans_le (min_le_right _ _)))

/-- The actual finite-rank matrix has a finite limit at zero on the full complement of the cut. -/
theorem continuousWithinAt_jacobiFIKMatrix_zero {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) (n : ℕ) :
    ContinuousWithinAt (jacobiFIKMatrix ha hb ht.le n) {z : ℂ | jacobiOffCut z} (0:ℂ) := by
  apply continuousWithinAt_pi.mpr
  intro i
  apply continuousWithinAt_pi.mpr
  intro j
  have hP (k : ℕ) := (jacobiOrthogonalPolynomial ha hb ht.le k).continuous_eval₂ Complex.ofRealHom
  have hC (k : ℕ) := continuousWithinAt_inverseJacobiCauchyTransform_zero a hb ht
    (jacobiOrthogonalPolynomial ha hb ht.le k)
  fin_cases i <;> fin_cases j
  · simpa [jacobiFIKMatrix] using (hP (n+1)).continuousAt.continuousWithinAt (s := {z : ℂ | jacobiOffCut z})
  · simpa [jacobiFIKMatrix] using hC (n+1)
  · simpa [jacobiFIKMatrix] using (hP n).continuousAt.continuousWithinAt.const_mul (jacobiFIKGamma ha hb ht.le n)
  · simpa [jacobiFIKMatrix] using (hC n).const_mul (jacobiFIKGamma ha hb ht.le n)

/-- The endpoint value is the absolutely convergent inverse moment when time is positive. -/
theorem inverseJacobiCauchyTransform_at_zero_eq (a b t : ℝ) (P : ℝ[X]) :
    inverseJacobiCauchyTransform a b t P 0 =
      ((∫ v : ℝ in Ioo (0:ℝ) 1, P.eval v * inverseJacobiWeight (a-1) b t v : ℝ):ℂ) /
        (2*(Real.pi:ℂ)*Complex.I) := by
  rw [inverseJacobiCauchyTransform_eq_integral, ← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro v hv
  dsimp only
  have he := jacobiMomentDensity_eq_mul_lower a b t P hv.1
  simp only [jacobiMomentDensity,pow_zero,mul_one] at he
  rw [sub_zero,he,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hv.1.ne')]

/-- The finite endpoint matrix is invertible: its determinant remains exactly one. -/
theorem det_jacobiFIKMatrix_zero {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) (n : ℕ) : (jacobiFIKMatrix ha hb ht.le n 0).det = 1 := by
  have hf : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[<] (0:ℝ))
      (𝓝[{z : ℂ | jacobiOffCut z}] (0:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left
          (nhdsWithin_le_nhds : 𝓝[<] (0:ℝ) ≤ 𝓝 (0:ℝ))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      intro v hv he
      have her := congrArg Complex.re he
      simp only [Complex.ofReal_re] at her
      linarith [hv.1, (show r < 0 from hr)]
  have : NeBot (𝓝[{z : ℂ | jacobiOffCut z}] (0:ℂ)) := hf.neBot
  have hlim := continuous_id.matrix_det.continuousAt.tendsto.comp
    (continuousWithinAt_jacobiFIKMatrix_zero ha hb ht n).tendsto
  have he : (fun z : ℂ => (jacobiFIKMatrix ha hb ht.le n z).det) =ᶠ[
      𝓝[{z : ℂ | jacobiOffCut z}] (0:ℂ)] fun _ => 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact det_jacobiFIKMatrix_eq_one ha hb ht.le n hz
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' he.symm)

/-- Dividing by the actual endpoint matrix gives the identity limit on the full cut complement. -/
theorem jacobiFIKMatrix_mul_origin_inv_tendsto {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) (n : ℕ) :
    Tendsto (fun z : ℂ => jacobiFIKMatrix ha hb ht.le n z * (jacobiFIKMatrix ha hb ht.le n 0)⁻¹)
      (𝓝[{z : ℂ | jacobiOffCut z}] (0:ℂ)) (𝓝 1) := by
  have h := (continuousWithinAt_jacobiFIKMatrix_zero ha hb ht n).tendsto.mul_const
    (jacobiFIKMatrix ha hb ht.le n 0)⁻¹
  have hd : (jacobiFIKMatrix ha hb ht.le n 0).det ≠ 0 := by rw [det_jacobiFIKMatrix_zero ha hb ht n]; exact one_ne_zero
  simpa only [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)] using h

/-- A fixed positive-time finite FIK solution is bounded near zero through the entire slit. -/
theorem exists_norm_jacobiFIKMatrix_le_near_zero {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) (n : ℕ) :
    ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z‖ < δ →
      ‖jacobiFIKMatrix ha hb ht.le n z‖ ≤ C := by
  obtain ⟨δ,hδ,hbound⟩ := Metric.continuousWithinAt_iff.mp
    (continuousWithinAt_jacobiFIKMatrix_zero ha hb ht n) 1 zero_lt_one
  refine ⟨δ,hδ,‖jacobiFIKMatrix ha hb ht.le n 0‖+1,by positivity, fun z hz hn => ?_⟩
  have hd := hbound hz (by simpa only [dist_zero_right] using hn)
  rw [dist_eq_norm] at hd
  calc
    _ = ‖(jacobiFIKMatrix ha hb ht.le n z-jacobiFIKMatrix ha hb ht.le n 0)+jacobiFIKMatrix ha hb ht.le n 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖jacobiFIKMatrix ha hb ht.le n z-jacobiFIKMatrix ha hb ht.le n 0‖+‖jacobiFIKMatrix ha hb ht.le n 0‖ := norm_add_le _ _
    _ ≤ _ := by linarith
private theorem norm_complex_log_le (z : ℂ) : ‖Complex.log z‖ ≤ |Real.log ‖z‖|+Real.pi := by
  rw [Complex.log]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp [Complex.norm_real,Real.norm_eq_abs]
  · rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩

private theorem jacobi_one_slit {z : ℂ} (hz : jacobiOffCut z) (hn : ‖z-1‖ ≤ 1/4)
    {v : ℝ} (hv : v ∈ Icc (1/2:ℝ) 1) : z-(v:ℂ) ∈ Complex.slitPlane := by
  by_cases hi : z.im = 0
  · apply Or.inl
    have hr : 0 ≤ z.re := by
      have h := Complex.abs_re_le_norm (z-1)
      simp only [Complex.sub_re,Complex.one_re] at h
      linarith [neg_abs_le (z.re-1)]
    have hr1 : 1 < z.re := by
      by_contra! he
      exact hz z.re ⟨hr,he⟩ (Complex.ext (by simp) (by simpa using hi))
    simp only [Complex.sub_re,Complex.ofReal_re]
    linarith [hv.2]
  · exact Or.inr (by simpa using hi)

private theorem jacobi_one_inv_integral {z : ℂ} (hz : jacobiOffCut z) (hn : ‖z-1‖ ≤ 1/4) :
    (∫ v : ℝ in Ioo (1/2:ℝ) 1, ((v:ℂ)-z)⁻¹) =
      Complex.log (z-1)-Complex.log (z-(1/2:ℂ)) := by
  have hD (v : ℝ) (hv : v ∈ Icc (1/2:ℝ) 1) :
      HasDerivAt (fun y : ℝ => Complex.log (z-(y:ℂ))) (((v:ℂ)-z)⁻¹) v := by
    have hh := ((Complex.hasDerivAt_log (jacobi_one_slit hz hn hv)).comp (v:ℂ)
      ((hasDerivAt_id (v:ℂ)).const_sub z)).comp_ofReal
    have he : (z-(v:ℂ))⁻¹ * (-1) = ((v:ℂ)-z)⁻¹ := by
      rw [mul_neg_one,← inv_neg]
      congr 1
      ring
    simpa only [Function.comp_def,he] using hh
  have hI : IntervalIntegrable (fun v : ℝ => ((v:ℂ)-z)⁻¹) volume (1/2) 1 := by
    apply ContinuousOn.intervalIntegrable
    intro v hv
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at hv
    exact ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr (hz v (by constructor <;> linarith [hv.1,hv.2])).symm)).continuousWithinAt
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
  simpa only [Complex.ofReal_one,Complex.ofReal_div,Complex.ofReal_ofNat] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      (fun v hv => (hD v hv).continuousAt.continuousWithinAt) (fun v hv => hD v (Ioo_subset_Icc_self hv)) hI

private theorem analyticAt_jacobiOneFactor (a t : ℝ) (P : ℝ[X]) {z : ℂ}
    (hz : ‖z-1‖ ≤ 3/4) :
    AnalyticAt ℂ (fun ζ : ℂ => (P.map Complex.ofRealHom).eval ζ * ζ^(a:ℂ) * Complex.exp (-(t:ℂ)/ζ)) z := by
  have hr : 0 < z.re := by
    have h := Complex.abs_re_le_norm (z-1)
    simp only [Complex.sub_re,Complex.one_re] at h
    linarith [neg_abs_le (z.re-1)]
  have hP : AnalyticAt ℂ (fun ζ : ℂ => (P.map Complex.ofRealHom).eval ζ) z :=
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P.map Complex.ofRealHom) z (mem_univ z)
  exact (hP.mul (analyticAt_id.cpow analyticAt_const (Or.inl hr))).mul
    ((analyticAt_const.div analyticAt_id (Complex.slitPlane_ne_zero (Or.inl hr))).cexp)

/-- The logarithmic right-endpoint case, uniformly over the full complement of the cut. -/
theorem exists_norm_inverseJacobiCauchyTransform_le_log_one (a : ℝ) {t : ℝ}
    (ht : 0 < t) (P : ℝ[X]) :
    ∃ C > (0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z-1‖ ≤ 1/4 →
      ‖inverseJacobiCauchyTransform a 0 t P z‖ ≤ C*(1+|Real.log ‖z-1‖|) := by
  let H := fun z : ℂ => (P.map Complex.ofRealHom).eval z * z^(a:ℂ) * Complex.exp (-(t:ℂ)/z)
  let w := jacobiMomentDensity a 0 t P 0
  let S := Ioo (1/2:ℝ) 1
  have hw : IntegrableOn w (Ioo (0:ℝ) 1) := integrableOn_jacobiMomentDensity_of_pos a (by norm_num) ht P
  have hH : ContinuousOn H (Metric.closedBall (1:ℂ) (3/4)) := fun z hz =>
    (analyticAt_jacobiOneFactor a t P (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)).continuousAt.continuousWithinAt
  have hHd : ContinuousOn (deriv H) (Metric.closedBall (1:ℂ) (3/4)) := fun z hz =>
    (analyticAt_jacobiOneFactor a t P (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz)).deriv.continuousAt.continuousWithinAt
  obtain ⟨B₀,hB₀⟩ := ((isCompact_closedBall (1:ℂ) (3/4)).image_of_continuousOn hH).isBounded.exists_norm_le
  obtain ⟨L₀,hL₀⟩ := ((isCompact_closedBall (1:ℂ) (3/4)).image_of_continuousOn hHd).isBounded.exists_norm_le
  let B := max B₀ 1
  let L := max L₀ 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hval : ∀ z ∈ Metric.closedBall (1:ℂ) (3/4), ‖H z‖ ≤ B := fun z hz =>
    (hB₀ _ ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  have hderiv : ∀ z ∈ Metric.closedBall (1:ℂ) (3/4), ‖deriv H z‖ ≤ L := fun z hz =>
    (hL₀ _ ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  have hlog : ContinuousOn (fun z : ℂ => Complex.log (z-(1/2:ℂ))) (Metric.closedBall (1:ℂ) (1/4)) := by
    intro z hz
    have hn : ‖z-1‖ ≤ 1/4 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
    have hr : 0 < (z-(1/2:ℂ)).re := by
      have hh := Complex.abs_re_le_norm (z-1)
      simp only [Complex.sub_re,Complex.one_re] at hh
      simp only [Complex.sub_re,Complex.div_ofNat_re,Complex.one_re]
      linarith [neg_abs_le (z.re-1)]
    have hc : ContinuousAt (fun ζ : ℂ => ζ-(1/2:ℂ)) z := continuousAt_id.sub continuousAt_const
    have hcl : ContinuousAt Complex.log (z-(1/2:ℂ)) := continuousAt_clog (Or.inl hr)
    exact (ContinuousAt.comp (f := fun ζ : ℂ => ζ-(1/2:ℂ)) (x := z) hcl hc).continuousWithinAt
  obtain ⟨A₀,hA₀⟩ := ((isCompact_closedBall (1:ℂ) (1/4)).image_of_continuousOn hlog).isBounded.exists_norm_le
  let A := max A₀ 1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  let J := ∫ v : ℝ in Ioo (0:ℝ) 1, ‖w v‖
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  let K := 2*(Real.pi:ℂ)*Complex.I
  have hK : 0 < ‖K‖ := norm_pos_iff.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  let C := 4*J+L+B*(Real.pi+A)+B+1
  have hC : 0 < C := by dsimp [C]; positivity [Real.pi_pos]
  refine ⟨C/‖K‖,by positivity,fun z hz hn => ?_⟩
  have hzS : z ∈ Metric.closedBall (1:ℂ) (3/4) := by simpa [Metric.mem_closedBall,dist_eq_norm] using hn.trans (by norm_num : (1/4:ℝ) ≤ 3/4)
  have hS0 : S ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo (by norm_num) le_rfl
  have hi := integrableOn_jacobiResolvent_of_pos (b := 0) a (by norm_num) ht P hz
  have hvI : IntegrableOn (fun v : ℝ => ((v:ℂ)-z)⁻¹) S := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc (fun v hv => ?_) |>.mono_set Ioo_subset_Icc_self
    exact ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr (hz v (by constructor <;> linarith [hv.1,hv.2])).symm)).continuousWithinAt
  let D := fun v : ℝ => w v/((v:ℂ)-z) - H z*((v:ℂ)-z)⁻¹
  have hiD : IntegrableOn D S := (hi.mono_set hS0).sub (hvI.const_mul _)
  have hDpoint (v : ℝ) (hv : v ∈ S) : ‖D v‖ ≤ L := by
    have hvS : (v:ℂ) ∈ Metric.closedBall (1:ℂ) (3/4) := by
      rw [Metric.mem_closedBall,dist_eq_norm,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩
    have hLip := (convex_closedBall (1:ℂ) (3/4)).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (analyticAt_jacobiOneFactor a t P (by simpa [Metric.mem_closedBall,dist_eq_norm] using hy)).differentiableAt) hderiv hzS hvS
    have hden : (v:ℂ)-z ≠ 0 := sub_ne_zero.mpr (hz v (Ioo_subset_Icc_self (hS0 hv))).symm
    have hwH : H (v:ℂ) = w v := by
      simpa [jacobiComplexMomentDensity] using jacobiComplexMomentDensity_ofReal a 0 t P (hS0 hv)
    have he : D v = (H (v:ℂ)-H z)/((v:ℂ)-z) := by
      dsimp [D]
      rw [← hwH]
      ring
    rw [he,norm_div]
    exact (div_le_iff₀ (norm_pos_iff.mpr hden)).mpr hLip
  have hDnorm : ‖∫ v in S, D v‖ ≤ L := by
    calc
      _ ≤ ∫ v : ℝ in S, L := norm_integral_le_of_norm_le (integrableOn_const (by simp [S]))
        ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun v hv => hDpoint v hv)
      _ = (1/2:ℝ)*L := by
        rw [setIntegral_const]
        change volume.real (Ioo (1/2:ℝ) 1) • L = _
        rw [Measure.real,Real.volume_Ioo,ENNReal.toReal_ofReal (by norm_num),smul_eq_mul]
        ring
      _ ≤ L := by linarith
  have hconst : ‖∫ v : ℝ in S, ((v:ℂ)-z)⁻¹‖ ≤ |Real.log ‖z-1‖|+Real.pi+A := by
    rw [jacobi_one_inv_integral hz hn]
    exact (norm_sub_le _ _).trans (add_le_add (norm_complex_log_le _) ((hA₀ _ ⟨z,by simpa [Metric.mem_closedBall,dist_eq_norm] using hn,rfl⟩).trans (le_max_left _ _)))
  have hnear := norm_cauchy_tail_le measurableSet_Ioc hw
    (show Ioc (0:ℝ) (1/2) ⊆ Ioo (0:ℝ) 1 from fun v hv => ⟨hv.1,by linarith [hv.2]⟩)
    (z := z) (fun v hv => by
      have hh := Complex.abs_re_le_norm (z-1)
      have hvv := Complex.abs_re_le_norm ((v:ℂ)-z)
      simp only [Complex.sub_re,Complex.one_re] at hh
      simp only [Complex.sub_re,Complex.ofReal_re] at hvv
      linarith [neg_abs_le (z.re-1),neg_abs_le (v-z.re),hv.2])
  have heD : (∫ v in S, w v/((v:ℂ)-z)) = (∫ v in S, D v)+H z*(∫ v in S, ((v:ℂ)-z)⁻¹) := by
    rw [← integral_const_mul,← integral_add hiD (hvI.const_mul _)]
    exact integral_congr_ae (.of_forall fun v => by dsimp [D]; ring)
  have hew := setIntegral_union (show Disjoint (Ioc (0:ℝ) (1/2)) S from
      disjoint_left.mpr (fun v hv hv' => not_lt_of_ge hv.2 hv'.1)) measurableSet_Ioo
      (hi.mono_set (show Ioc (0:ℝ) (1/2) ⊆ Ioo (0:ℝ) 1 from fun v hv => ⟨hv.1,by linarith [hv.2]⟩)) (hi.mono_set hS0)
  rw [Ioc_union_Ioo_eq_Ioo (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)] at hew
  have htotal : ‖∫ v : ℝ in Ioo (0:ℝ) 1, w v/((v:ℂ)-z)‖ ≤ C*(1+|Real.log ‖z-1‖|) := by
    rw [hew,heD]
    have hprod := mul_le_mul (hval z hzS) hconst (norm_nonneg _) hB.le
    rw [← norm_mul] at hprod
    have hnorm := (norm_add_le _ _).trans (add_le_add hnear ((norm_add_le _ _).trans (add_le_add hDnorm hprod)))
    have hC0 : 4*J+L+B*(Real.pi+A) ≤ C := by dsimp [C]; linarith
    have hCB : B ≤ C := by
      have hh : 0 ≤ 4*J+L+B*(Real.pi+A)+1 := by positivity [Real.pi_pos]
      dsimp [C]
      linarith
    refine hnorm.trans ?_
    calc
      _ = (4*J+L+B*(Real.pi+A))+B*|Real.log ‖z-1‖| := by dsimp only [J]; ring
      _ ≤ C+C*|Real.log ‖z-1‖| := add_le_add hC0 (mul_le_mul_of_nonneg_right hCB (abs_nonneg _))
      _ = _ := by ring
  have heC : inverseJacobiCauchyTransform a 0 t P z = (∫ v : ℝ in Ioo (0:ℝ) 1, w v/((v:ℂ)-z))/K := by
    rw [inverseJacobiCauchyTransform_eq_integral]
    simp only [w,jacobiMomentDensity,pow_zero,mul_one]
    rfl
  rw [heC,norm_div]
  calc
    _ ≤ (C*(1+|Real.log ‖z-1‖|))/‖K‖ := div_le_div_of_nonneg_right htotal hK.le
    _ = _ := by ring


/-- The exact finite origin expansion, with its resolvent remainder retained. -/
theorem inverseJacobiCauchyTransform_origin_expansion (a : ℝ) {b t : ℝ} (hb : -1 < b)
    (ht : 0 < t) (P : ℝ[X]) (N : ℕ) {z : ℂ} (hz : jacobiOffCut z) :
    inverseJacobiCauchyTransform a b t P z =
      (∑ j ∈ Finset.range N, z^j * inverseJacobiCauchyTransform (a-(j:ℝ)) b t P 0) +
      z^N * inverseJacobiCauchyTransform (a-(N:ℝ)) b t P z := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [ih,Finset.sum_range_succ]
      rw [inverseJacobiCauchyTransform_eq_at_zero_add (a-(N:ℝ)) hb ht P hz]
      have he : a-(N:ℝ)-1 = a-((N+1:ℕ):ℝ) := by push_cast; ring
      rw [he]
      simp only [pow_succ]
      ring

/-- Every finite order of the full-cut origin expansion has a uniform power remainder. -/
theorem exists_norm_inverseJacobiCauchyTransform_origin_remainder_le (a : ℝ) {b t : ℝ}
    (hb : -1 < b) (ht : 0 < t) (P : ℝ[X]) (N : ℕ) :
    ∃ C > (0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z‖ ≤ 1/4 →
      ‖inverseJacobiCauchyTransform a b t P z -
        ∑ j ∈ Finset.range N, z^j * inverseJacobiCauchyTransform (a-(j:ℝ)) b t P 0‖ ≤ C*‖z‖^N := by
  obtain ⟨B,hB,hbound⟩ := exists_norm_jacobiCauchyIntegral_le_near_zero (a-(N:ℝ)) hb ht P
  let K := 2*(Real.pi:ℂ)*Complex.I
  have hK : 0 < ‖K‖ := norm_pos_iff.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  refine ⟨B/‖K‖,by positivity,fun z hz hn => ?_⟩
  rw [inverseJacobiCauchyTransform_origin_expansion a hb ht P N hz,add_sub_cancel_left,norm_mul,norm_pow]
  have he : inverseJacobiCauchyTransform (a-(N:ℝ)) b t P z =
      (∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity (a-(N:ℝ)) b t P 0 v/((v:ℂ)-z))/K := by
    rw [inverseJacobiCauchyTransform_eq_integral]
    simp only [jacobiMomentDensity,pow_zero,mul_one]
    rfl
  rw [he,norm_div]
  calc
    _ ≤ ‖z‖^N*(B/‖K‖) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (hbound z hz hn) hK.le) (pow_nonneg (norm_nonneg _) N)
    _ = _ := mul_comm _ _
private theorem norm_matrix_fin_two (a b c d : ℂ) :
    ‖(!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℂ)‖ = max (‖a‖+‖b‖) (‖c‖+‖d‖) := by
  simp [Matrix.linfty_opNorm_def,Finset.univ_fin2]

/-- The logarithmic right-endpoint condition for the actual finite FIK matrix when `b=0`. -/
theorem exists_norm_jacobiFIKMatrix_le_log_one {a t : ℝ} (ha : -1 < a)
    (ht : 0 < t) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z-1‖ ≤ 1/4 →
      ‖jacobiFIKMatrix ha (by norm_num : -1 < (0:ℝ)) ht.le n z‖ ≤ C*(1+|Real.log ‖z-1‖|) := by
  let hb : -1 < (0:ℝ) := by norm_num
  let P := jacobiOrthogonalPolynomial ha hb ht.le (n+1)
  let Q := jacobiOrthogonalPolynomial ha hb ht.le n
  let γ := jacobiFIKGamma ha hb ht.le n
  let G := fun z : ℂ => (!![P.eval₂ Complex.ofRealHom z,0;γ*Q.eval₂ Complex.ofRealHom z,0] : Matrix (Fin 2) (Fin 2) ℂ)
  have hG : Continuous G := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [G] <;> fun_prop
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (1:ℂ) (1/4)).image hG).isBounded.exists_norm_le
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨C₁,hC₁,hP⟩ := exists_norm_inverseJacobiCauchyTransform_le_log_one a ht P
  obtain ⟨C₂,hC₂,hQ⟩ := exists_norm_inverseJacobiCauchyTransform_le_log_one a ht Q
  let D := C₁+‖γ‖*C₂
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨B+D,by positivity,fun z hz hn => ?_⟩
  let F := (!![0,inverseJacobiCauchyTransform a 0 t P z;0,γ*inverseJacobiCauchyTransform a 0 t Q z] : Matrix (Fin 2) (Fin 2) ℂ)
  let R := 1+|Real.log ‖z-1‖|
  have hR : 0 < R := by dsimp [R]; positivity
  have hGnorm : ‖G z‖ ≤ B := (hM _ ⟨z,by simpa [Metric.mem_closedBall,dist_eq_norm] using hn,rfl⟩).trans (le_max_left _ _)
  have hFnorm : ‖F‖ ≤ D*R := by
    rw [norm_matrix_fin_two]
    simp only [norm_zero,zero_add,norm_mul]
    apply max_le
    · exact (hP z hz hn).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (norm_nonneg γ) hC₂.le)) hR.le)
    · have hh := mul_le_mul_of_nonneg_left (hQ z hz hn) (norm_nonneg γ)
      refine hh.trans ?_
      calc
        _ = (‖γ‖*C₂)*R := by dsimp [R]; ring
        _ ≤ D*R := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) hR.le
  have he : jacobiFIKMatrix ha hb ht.le n z = G z+F := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobiFIKMatrix,G,F,P,Q,γ]
  rw [he]
  calc
    _ ≤ ‖G z‖+‖F‖ := norm_add_le _ _
    _ ≤ B+D*R := add_le_add hGnorm hFnorm
    _ ≤ B*R+D*R := add_le_add (le_mul_of_one_le_right hB.le (show (1:ℝ) ≤ R from le_add_of_nonneg_right (abs_nonneg _))) le_rfl
    _ = _ := by dsimp [R]; ring


end
end PainleveOrthogonalSymplectic
