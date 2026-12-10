module

public import PainleveOrthogonalSymplectic.CircleCauchyInfinity
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Full Euclidean side traces of the Cauchy transform at regular circle points. -/

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology Interval

@[expose] public section

namespace PainleveOrthogonalSymplectic

private theorem dslope_complex_comm (H : ℂ → ℂ) (z w : ℂ) :
    dslope H z w = dslope H w z := by
  rcases eq_or_ne z w with rfl | h
  · rfl
  · rw [dslope_of_ne _ h.symm, dslope_of_ne _ h, slope_comm]

private theorem norm_dslope_complex_le {H : ℂ → ℂ} {K : Set ℂ} (hK : Convex ℝ K)
    (hD : ∀ z ∈ K, DifferentiableAt ℂ H z) {B : ℝ}
    (hB : ∀ z ∈ K, ‖deriv H z‖ ≤ B) {z w : ℂ} (hz : z ∈ K) (hw : w ∈ K) :
    ‖dslope H z w‖ ≤ B := by
  rcases eq_or_ne w z with rfl | h
  · simpa using hB w hw
  · have hLip := hK.norm_image_sub_le_of_norm_deriv_le hD hB hz hw
    rw [dslope_of_ne _ h, slope, norm_smul, vsub_eq_sub, norm_inv, ← div_eq_inv_mul]
    exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mpr hLip

private theorem circleIntegral_sub_inv_eq_zero_of_radius_lt {c z : ℂ} {R : ℝ}
    (hR : 0 ≤ R) (hz : R < ‖z - c‖) :
    (∮ w in C(c, R), (w - z)⁻¹) = 0 := by
  have hD : DifferentiableOn ℂ (fun w : ℂ => (w - z)⁻¹) (closedBall c R) := by
    intro w hw
    have hn : w ≠ z := fun he => hz.not_ge (by
      simpa [mem_closedBall, dist_eq_norm, he] using hw)
    exact ((differentiableAt_id.sub_const z).inv (sub_ne_zero.mpr hn)).differentiableWithinAt
  exact (hD.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hR

/-- The clockwise normalized Cauchy transform on an arbitrary positive-radius
circle has ordinary exterior and interior limits at every point where its
integrable density agrees locally with a holomorphic function. The exterior
limit minus the interior limit is the pointwise density. -/
theorem circleIntegral_clockwise_ordinary_traces_of_local_analytic
    {c p : ℂ} {R : ℝ} (hR : 0 < R) (hp : ‖p - c‖ = R)
    {g H : ℂ → ℂ} (hg : CircleIntegrable g c R) (hH : AnalyticAt ℂ H p)
    (hEq : g =ᶠ[𝓝[sphere c R] p] H) :
    ∃ Gout Gin : ℂ,
      Tendsto (fun z : ℂ => -(2 * π * I : ℂ)⁻¹ *
        (∮ w in C(c, R), g w / (w - z))) (𝓝[{z : ℂ | R < ‖z - c‖}] p) (𝓝 Gout) ∧
      Tendsto (fun z : ℂ => -(2 * π * I : ℂ)⁻¹ *
        (∮ w in C(c, R), g w / (w - z))) (𝓝[{z : ℂ | ‖z - c‖ < R}] p) (𝓝 Gin) ∧
      Gout - Gin = g p := by
  classical
  obtain ⟨D, hD, hDanalytic⟩ := Metric.eventually_nhds_iff.mp hH.eventually_analyticAt
  obtain ⟨U, ⟨hpU, hU⟩, hUeq⟩ := (nhdsWithin_basis_open p (sphere c R)).eventually_iff.mp hEq
  obtain ⟨e, he, heU⟩ := Metric.isOpen_iff.mp hU p hpU
  let δ := min (D / 2) e
  have hδ : 0 < δ := lt_min (half_pos hD) he
  have hK : AnalyticOnNhd ℂ H (closedBall p δ) := by
    intro z hz
    exact hDanalytic ((mem_closedBall.mp hz).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hD)))
  have hEqNear {w : ℂ} (hw : w ∈ ball p δ) (hwS : w ∈ sphere c R) : g w = H w :=
    hUeq ⟨heU ((mem_ball.mp hw).trans_le (min_le_right _ _)), hwS⟩
  have hpS : p ∈ sphere c R := mem_sphere.2 (by simpa [dist_eq_norm] using hp)
  have hgp : g p = H p := hEqNear (mem_ball_self hδ) hpS
  obtain ⟨B, hB⟩ := ((isCompact_closedBall p δ).image_of_continuousOn
    (fun z hz => ((hK z hz).deriv.continuousAt).continuousWithinAt)).isBounded.exists_norm_le
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p δ).image_of_continuousOn
    hK.continuousOn).isBounded.exists_norm_le
  have hDeriv (w : ℂ) (hw : w ∈ closedBall p δ) : ‖deriv H w‖ ≤ B := hB _ ⟨w, hw, rfl⟩
  have hValue (w : ℂ) (hw : w ∈ closedBall p δ) : ‖H w‖ ≤ M := hM _ ⟨w, hw, rfl⟩
  have hBnn : 0 ≤ B := (norm_nonneg _).trans (hDeriv p (mem_closedBall_self hδ.le))
  have hMnn : 0 ≤ M := (norm_nonneg _).trans (hValue p (mem_closedBall_self hδ.le))
  let γ := circleMap c R
  let v θ := circleMap 0 R θ * I
  let A : Set ℝ := γ ⁻¹' ball p δ
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have hγ : Continuous γ := continuous_circleMap c R
  have hv : Continuous v := (continuous_circleMap 0 R).mul continuous_const
  have hvNorm (θ : ℝ) : ‖v θ‖ = R := by simp [v, norm_circleMap_zero, hR.le]
  have hγS (θ : ℝ) : γ θ ∈ sphere c R := by
    have h := mem_range_self (f := circleMap c R) θ
    rw [range_circleMap, abs_of_pos hR] at h
    exact h
  have hA : MeasurableSet A := (isOpen_ball.preimage hγ).measurableSet
  let k (z : ℂ) (θ : ℝ) :=
    if θ ∈ A then dslope H z (γ θ) else (g (γ θ) - H z) / (γ θ - z)
  let G (z : ℂ) := ∫ θ, v θ * k z θ ∂μ
  have hgi : Integrable (g ∘ γ) μ := hg.1
  have hδhalf : 0 < δ / 2 := half_pos hδ
  have hW : ball p (δ / 2) ∈ 𝓝 p := ball_mem_nhds _ hδhalf
  have hSmall {z : ℂ} (hz : z ∈ ball p (δ / 2)) : z ∈ closedBall p δ :=
    (mem_ball.mp hz).le.trans (half_le_self hδ.le)
  have hSep {z : ℂ} (hz : z ∈ ball p (δ / 2)) {θ : ℝ} (hθ : θ ∉ A) :
      δ / 2 ≤ ‖γ θ - z‖ := by
    have hθ' : δ ≤ dist (γ θ) p := le_of_not_gt hθ
    have ht := dist_triangle (γ θ) z p
    change dist z p < δ / 2 at hz
    linarith [dist_eq_norm (γ θ) z]
  have hG : ContinuousAt G p := by
    let _ : IsFiniteMeasure μ := ⟨by
      change volume.restrict (Ioc 0 (2 * π)) univ < ⊤
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top⟩
    apply continuousAt_of_dominated (bound := fun θ => R * (B + (‖g (γ θ)‖ + M) / (δ / 2)))
    · filter_upwards [hW] with z hz
      have hzδ : z ∈ ball p δ := (mem_ball.mp hz).trans (half_lt_self hδ)
      have hNz : closedBall p δ ∈ 𝓝 z :=
        mem_of_superset (isOpen_ball.mem_nhds hzδ) ball_subset_closedBall
      have hDsc : ContinuousOn (dslope H z) (closedBall p δ) :=
        (continuousOn_dslope hNz).mpr
          ⟨hK.continuousOn, (hK z (hSmall hz)).differentiableAt⟩
      have hNear : ContinuousOn (fun θ => dslope H z (γ θ)) A :=
        hDsc.comp hγ.continuousOn (fun _ h => ball_subset_closedBall h)
      have hNearMeas : Measurable (A.piecewise (fun θ => dslope H z (γ θ)) (fun _ => 0)) :=
        hNear.measurable_piecewise continuous_zero.continuousOn hA
      have hFarMeas : AEMeasurable (fun θ => (g (γ θ) - H z) / (γ θ - z)) μ :=
        (hgi.aemeasurable.sub aemeasurable_const).div (hγ.sub continuous_const).measurable.aemeasurable
      apply hv.measurable.aestronglyMeasurable.mul
      have hMeas := AEStronglyMeasurable.piecewise hA.nullMeasurableSet
        hNearMeas.aestronglyMeasurable hFarMeas.aestronglyMeasurable.restrict
      convert hMeas using 1
      funext θ
      by_cases hθ : θ ∈ A <;> simp [k, hθ]
    · filter_upwards [hW] with z hz
      apply Eventually.of_forall
      intro θ
      rw [norm_mul, hvNorm]
      apply mul_le_mul_of_nonneg_left _ hR.le
      by_cases hθ : θ ∈ A
      · rw [show k z θ = dslope H z (γ θ) from ite_eq_left hθ]
        exact (norm_dslope_complex_le (convex_closedBall p δ)
          (fun w hw => (hK w hw).differentiableAt) hDeriv
          (hSmall hz) (ball_subset_closedBall hθ)).trans
            (le_add_of_nonneg_right (div_nonneg (add_nonneg (norm_nonneg _) hMnn) hδhalf.le))
      · rw [show k z θ = _ from ite_eq_right hθ, norm_div]
        have hh : ‖g (γ θ) - H z‖ / ‖γ θ - z‖ ≤ (‖g (γ θ)‖ + M) / (δ / 2) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hδhalf (hSep hz hθ) |>.trans
            (div_le_div_of_nonneg_right (norm_sub_le_of_le le_rfl (hValue z (hSmall hz))) hδhalf.le)
        exact hh.trans (le_add_of_nonneg_left hBnn)
    · exact ((integrable_const B).add ((hgi.norm.add (integrable_const M)).div_const (δ / 2))).const_mul R
    · apply Eventually.of_forall
      intro θ
      by_cases hθ : θ ∈ A
      · have hSlope : ContinuousAt (dslope H (γ θ)) p := by
          rcases eq_or_ne p (γ θ) with h | h
          · rw [h]
            exact continuousAt_dslope_same.mpr (hK _ (ball_subset_closedBall hθ)).differentiableAt
          · exact (continuousAt_dslope_of_ne h).mpr hH.continuousAt
        simpa only [k, ite_eq_left hθ, dslope_complex_comm H _ (γ θ)] using
          hSlope.const_mul (v θ)
      · have hn : γ θ - p ≠ 0 := by
          have hsep := hSep (mem_ball_self hδhalf) hθ
          exact norm_pos_iff.mp (hδhalf.trans_le hsep)
        have hNum : ContinuousAt (fun z => g (γ θ) - H z) p :=
          continuousAt_const.sub hH.continuousAt
        have hDen : ContinuousAt (fun z => γ θ - z) p :=
          continuousAt_const.sub continuousAt_id
        simpa only [k, ite_eq_right hθ, Pi.div_apply] using (hNum.div hDen hn).const_mul (v θ)
  let α := -(2 * π * I : ℂ)⁻¹
  have hSplit (z : ℂ) (hz : z ∉ sphere c R) :
      α * (∮ w in C(c, R), g w / (w - z)) =
        α * (G z + H z * (∮ w in C(c, R), (w - z)⁻¹)) := by
    have hzabs : z ∉ sphere c |R| := by simpa only [abs_of_pos hR] using hz
    have hgi₀ : CircleIntegrable (fun w => g w / (w - z)) c R := by
      simpa only [div_eq_inv_mul, zpow_neg_one, smul_eq_mul] using hg.sub_zpow_smul (-1) hzabs
    have hi₀ : CircleIntegrable (fun w => H z / (w - z)) c R := by
      simpa only [div_eq_inv_mul, zpow_neg_one, smul_eq_mul] using
        (circleIntegrable_const (H z) c R).sub_zpow_smul (-1) hzabs
    have hGint : G z = (∮ w in C(c, R), g w / (w - z) - H z / (w - z)) := by
      dsimp only [G]
      rw [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro θ
      change v θ * k z θ = deriv (circleMap c R) θ •
        (g (γ θ) / (γ θ - z) - H z / (γ θ - z))
      rw [deriv_circleMap, smul_eq_mul]
      congr 1
      by_cases hθ : θ ∈ A
      · have hne : γ θ ≠ z := ne_of_mem_of_not_mem (hγS θ) hz
        have heq := hEqNear hθ (hγS θ)
        rw [show k z θ = dslope H z (γ θ) from ite_eq_left hθ,
          dslope_of_ne _ hne, slope, vsub_eq_sub, smul_eq_mul, heq]
        ring
      · rw [show k z θ = (g (γ θ) - H z) / (γ θ - z) from ite_eq_right hθ]
        exact sub_div _ _ _
    rw [hGint, circleIntegral.integral_sub hgi₀ hi₀]
    simp only [div_eq_mul_inv, circleIntegral.integral_const_mul]
    ring
  have hα : α * (2 * π * I : ℂ) = -1 := by
    dsimp [α]
    rw [neg_mul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero])]
  have hExt (z : ℂ) (hz : R < ‖z - c‖) :
      α * (∮ w in C(c, R), g w / (w - z)) = α * G z := by
    have hn : z ∉ sphere c R := fun h => hz.ne' (by simpa [mem_sphere, dist_eq_norm] using h)
    rw [hSplit z hn, circleIntegral_sub_inv_eq_zero_of_radius_lt hR.le hz, mul_zero, add_zero]
  have hInt (z : ℂ) (hz : ‖z - c‖ < R) :
      α * (∮ w in C(c, R), g w / (w - z)) = α * G z - H z := by
    have hn : z ∉ sphere c R := fun h => hz.ne (by simpa [mem_sphere, dist_eq_norm] using h)
    rw [hSplit z hn, circleIntegral.integral_sub_inv_of_mem_ball (show z ∈ ball c R by
      simpa [mem_ball, dist_eq_norm] using hz), mul_add, mul_left_comm α, hα]
    ring
  refine ⟨α * G p, α * G p - H p, ?_, ?_, by rw [hgp]; ring⟩
  · apply (hG.const_mul α).continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hExt z hz).symm
  · apply ((hG.const_mul α).sub hH.continuousAt).continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hInt z hz).symm

/-- The checked clockwise-transform convention places the plus side outside. -/
theorem clockwiseCircleTransform_ordinary_traces_of_local_analytic
    {p : ℂ} {R : ℝ} (hR : 0 < R) (hp : ‖p‖ = R)
    {g H : ℂ → ℂ} (hg : CircleIntegrable g 0 R) (hH : AnalyticAt ℂ H p)
    (hEq : g =ᶠ[𝓝[sphere 0 R] p] H) :
    ∃ Gout Gin : ℂ,
      Tendsto (clockwiseCircleTransform R g) (𝓝[{z : ℂ | R < ‖z‖}] p) (𝓝 Gout) ∧
      Tendsto (clockwiseCircleTransform R g) (𝓝[{z : ℂ | ‖z‖ < R}] p) (𝓝 Gin) ∧
      Gout - Gin = g p := by
  unfold clockwiseCircleTransform
  simpa only [sub_zero] using
    circleIntegral_clockwise_ordinary_traces_of_local_analytic hR (by simpa using hp) hg hH hEq

private theorem one_sub_mem_slitPlane_of_norm_lt {w : ℂ} (h : ‖w‖ < 1) :
    1 - w ∈ slitPlane := by
  simpa only [sub_eq_add_neg] using mem_slitPlane_of_norm_lt_one (z := -w) (by simpa using h)

/-- A counterclockwise circle arc integral in the physical coordinate. -/
noncomputable def circleArcCauchyIntegral (c : ℂ) (R a b : ℝ)
    (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ θ in a..b, (circleMap 0 R θ * I) * (g (circleMap c R θ) / (circleMap c R θ - z))

private theorem circleMap_ne_of_not_mem_sphere {c z : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : z ∉ sphere c R) (θ : ℝ) :
    circleMap c R θ ≠ z := by
  intro h
  apply hz
  rw [← h, mem_sphere, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]

private theorem circleArc_const_integrand_intervalIntegrable {c z : ℂ} {R : ℝ}
    (hR : 0 < R) (hz : z ∉ sphere c R) (a b : ℝ) :
    IntervalIntegrable (fun θ => (circleMap 0 R θ * I) * (1 / (circleMap c R θ - z)))
      volume a b :=
  ((continuous_circleMap 0 R).mul continuous_const |>.mul
    (continuous_const.div ((continuous_circleMap c R).sub continuous_const)
      fun θ => sub_ne_zero.mpr (circleMap_ne_of_not_mem_sphere hR hz θ))).intervalIntegrable a b

/-- Exact arc primitive on the exterior. The argument of the principal log
stays in the right half-plane for the whole arc. -/
theorem circleArcCauchyIntegral_one_exterior {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : R < ‖z - c‖) (a b : ℝ) :
    circleArcCauchyIntegral c R a b (fun _ => 1) z =
    Complex.log (1 - circleMap 0 R b / (z - c)) -
      Complex.log (1 - circleMap 0 R a / (z - c)) := by
  have hz₀ : z - c ≠ 0 := norm_pos_iff.mp (hR.trans hz)
  have hzS : z ∉ sphere c R := fun h => hz.ne' (by simpa [mem_sphere, dist_eq_norm] using h)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ => Complex.log (1 - circleMap 0 R θ / (z - c)))
    _ (circleArc_const_integrand_intervalIntegrable hR hzS a b)
  intro θ _
  have hD := (hasDerivAt_circleMap 0 R θ).div_const (z - c) |>.const_sub (1 : ℂ)
  have hSlit : 1 - circleMap 0 R θ / (z - c) ∈ slitPlane :=
    one_sub_mem_slitPlane_of_norm_lt (by
      rw [norm_div, norm_circleMap_zero, abs_of_pos hR, div_lt_one (hR.trans hz)]
      exact hz)
  have hL := HasDerivAt.clog_real hD hSlit
  refine hL.congr_deriv ?_
  have hne := sub_ne_zero.mpr (circleMap_ne_of_not_mem_sphere hR hzS θ)
  have he : 1 - circleMap 0 R θ / (z - c) = -(circleMap c R θ - z) / (z - c) := by
    rw [← circleMap_sub_center c R θ]
    field_simp
    ring
  rw [he]
  field_simp

/-- Exact arc primitive on the interior. The extra linear term accounts for
the angular change of the coordinate relative to the center. -/
theorem circleArcCauchyIntegral_one_interior {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hz : ‖z - c‖ < R) (a b : ℝ) :
    circleArcCauchyIntegral c R a b (fun _ => 1) z =
    ((b : ℂ) * I + Complex.log (1 - (z - c) / circleMap 0 R b)) -
      ((a : ℂ) * I + Complex.log (1 - (z - c) / circleMap 0 R a)) := by
  have hzS : z ∉ sphere c R := fun h => hz.ne (by simpa [mem_sphere, dist_eq_norm] using h)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ : ℝ => (θ : ℂ) * I + Complex.log (1 - (z - c) / circleMap 0 R θ))
    _ (circleArc_const_integrand_intervalIntegrable hR hzS a b)
  intro θ _
  have hγ₀ : circleMap 0 R θ ≠ 0 :=
    by simpa using hR.ne'
  have hD :=
    ((hasDerivAt_const θ (z - c)).div (hasDerivAt_circleMap 0 R θ) hγ₀).const_sub (1 : ℂ)
  have hSlit : 1 - (z - c) / circleMap 0 R θ ∈ slitPlane :=
    one_sub_mem_slitPlane_of_norm_lt (by
      rw [norm_div, norm_circleMap_zero, abs_of_pos hR, div_lt_one hR]
      exact hz)
  have hL := HasDerivAt.clog_real hD hSlit
  have hLin : HasDerivAt (fun θ : ℝ => (θ : ℂ) * I) I θ := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
  refine (hLin.add hL).congr_deriv ?_
  have hne := sub_ne_zero.mpr (circleMap_ne_of_not_mem_sphere hR hzS θ)
  have he : 1 - (z - c) / circleMap 0 R θ = (circleMap c R θ - z) / circleMap 0 R θ := by
    apply (eq_div_iff hγ₀).2
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hγ₀, ← circleMap_sub_center c R θ]
    ring
  rw [Pi.div_apply, he]
  field_simp [hγ₀, hne]
  rw [← circleMap_sub_center c R θ]
  ring

private theorem norm_complex_log_le (z : ℂ) :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + π := by
  unfold Complex.log
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real, norm_mul, Complex.norm_real, norm_I, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr
  exact Complex.abs_arg_le_pi z

private theorem tendsto_complex_mul_log_zero :
    Tendsto (fun z : ℂ => z * Complex.log z) (𝓝 0) (𝓝 0) := by
  have hReal : Tendsto (fun z : ℂ => |‖z‖ * Real.log ‖z‖|) (𝓝 0) (𝓝 0) := by
    have h := ((Real.continuous_mul_log.comp continuous_norm).abs.continuousAt
      (x := (0 : ℂ))).tendsto
    simpa only [Function.comp_apply, norm_zero, zero_mul, abs_zero] using h
  have hLin : Tendsto (fun z : ℂ => ‖z‖ * π) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, zero_mul] using (continuous_norm.mul_const π).continuousAt.tendsto
      (f := fun z : ℂ => ‖z‖ * π) (x := (0 : ℂ))
  refine squeeze_zero_norm (fun z => ?_) (by simpa only [zero_add] using hReal.add hLin)
  calc
    ‖z * Complex.log z‖ ≤ ‖z‖ * (|Real.log ‖z‖| + π) := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_complex_log_le z) (norm_nonneg _)
    _ = |‖z‖ * Real.log ‖z‖| + ‖z‖ * π := by
      rw [abs_mul, abs_of_nonneg (norm_nonneg z), mul_add]

private theorem tendsto_sub_mul_log_of_nonzero {q : ℂ → ℂ} {p : ℂ}
    (hq : ContinuousAt q p) (hqp : q p ≠ 0) :
    Tendsto (fun z => (z - p) * Complex.log (q z)) (𝓝 p) (𝓝 0) := by
  have hmaj : ContinuousAt (fun z => |Real.log ‖q z‖| + π) p :=
    (ContinuousAt.comp' (g := Real.log) (f := fun z : ℂ => ‖q z‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hqp)) hq.norm).abs.add continuousAt_const
  have hDist : ContinuousAt (fun z : ℂ => ‖z - p‖) p :=
    (continuousAt_id.sub continuousAt_const).norm
  have hDz : Tendsto (fun z : ℂ => ‖z - p‖) (𝓝 p) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using hDist.tendsto
  have hLim : Tendsto (fun z => ‖z - p‖ * (|Real.log ‖q z‖| + π)) (𝓝 p) (𝓝 0) := by
    simpa only [zero_mul] using hDz.mul hmaj.tendsto
  apply squeeze_zero_norm _ hLim
  intro z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_complex_log_le (q z)) (norm_nonneg _)

private theorem tendsto_sub_mul_log_circle_outer {c p : ℂ} (hp : p - c ≠ 0) (w : ℂ) :
    Tendsto (fun z => (z - p) * Complex.log (1 - w / (z - c))) (𝓝 p) (𝓝 0) := by
  let q : ℂ → ℂ := fun z => 1 - w / (z - c)
  have hqp : ContinuousAt q p := by
    dsimp only [q]
    fun_prop (disch := assumption)
  by_cases hw : w = p - c
  · have hq₀ : q p = 0 := by simp [q, hw, hp]
    have hq : Tendsto q (𝓝 p) (𝓝 0) := hq₀ ▸ hqp.tendsto
    have hC : ContinuousAt (fun z : ℂ => z - c) p := continuousAt_id.sub continuousAt_const
    have hLimit := (tendsto_complex_mul_log_zero.comp hq).mul hC.tendsto
    apply (show Tendsto (fun z => q z * Complex.log (q z) * (z - c)) (𝓝 p) (𝓝 0) by
      simpa only [Function.comp_apply, zero_mul] using hLimit).congr'
    have hn : ∀ᶠ z in 𝓝 p, z - c ≠ 0 :=
      (isOpen_ne_fun (continuous_id.sub continuous_const) continuous_const).eventually_mem hp
    filter_upwards [hn] with z hz
    have hEq : q z * (z - c) = z - p := by
      dsimp only [q]
      rw [sub_mul, one_mul, div_mul_cancel₀ _ hz, hw]
      ring
    change q z * Complex.log (q z) * (z - c) = (z - p) * Complex.log (q z)
    rw [mul_right_comm, hEq]
  · apply tendsto_sub_mul_log_of_nonzero hqp
    change 1 - w / (p - c) ≠ 0
    exact sub_ne_zero.mpr (fun h => hw ((div_eq_iff hp).mp h.symm |>.trans (one_mul _)))

private theorem tendsto_sub_mul_log_circle_inner {c p w : ℂ} (hw : w ≠ 0) :
    Tendsto (fun z => (z - p) * Complex.log (1 - (z - c) / w)) (𝓝 p) (𝓝 0) := by
  let q : ℂ → ℂ := fun z => 1 - (z - c) / w
  have hqp : ContinuousAt q p := by
    dsimp only [q]
    fun_prop
  by_cases h : w = p - c
  · have hq₀ : q p = 0 := by simp [q, ← h, hw]
    have hq : Tendsto q (𝓝 p) (𝓝 0) := hq₀ ▸ hqp.tendsto
    have hLimit := (tendsto_complex_mul_log_zero.comp hq).mul
      (tendsto_const_nhds (x := -w) (f := 𝓝 p))
    apply (show Tendsto (fun z => q z * Complex.log (q z) * (-w)) (𝓝 p) (𝓝 0) by
      simpa only [Function.comp_apply, zero_mul] using hLimit).congr'
    apply Eventually.of_forall
    intro z
    have hEq : q z * (-w) = z - p := by
      dsimp only [q]
      rw [mul_neg, sub_mul, one_mul, div_mul_cancel₀ _ hw, h]
      ring
    change q z * Complex.log (q z) * (-w) = (z - p) * Complex.log (q z)
    rw [mul_right_comm, hEq]
  · apply tendsto_sub_mul_log_of_nonzero hqp
    change 1 - (p - c) / w ≠ 0
    exact sub_ne_zero.mpr (fun he => h (((div_eq_iff hw).mp he.symm).trans (one_mul _)).symm)

/-- The Cauchy integral of the constant function on a circle arc is sub-pole
at every point of the circle, uniformly in the direction of approach. -/
theorem tendsto_sub_mul_circleArcCauchyIntegral_one {c p : ℂ} {R : ℝ}
    (hR : 0 < R) (hp : ‖p - c‖ = R) (a b : ℝ) :
    Tendsto (fun z => (z - p) * circleArcCauchyIntegral c R a b (fun _ => 1) z)
      (𝓝[(sphere c R)ᶜ] p) (𝓝 0) := by
  have hp₀ : p - c ≠ 0 := norm_pos_iff.mp (hp ▸ hR)
  have hw (θ : ℝ) : circleMap 0 R θ ≠ 0 := by simpa using hR.ne'
  have hOut (θ : ℝ) := tendsto_sub_mul_log_circle_outer hp₀ (circleMap 0 R θ)
  have hIn (θ : ℝ) := tendsto_sub_mul_log_circle_inner (c := c) (p := p) (hw θ)
  have hLin (θ : ℝ) : Tendsto (fun z => (z - p) * ((θ : ℂ) * I)) (𝓝 p) (𝓝 0) := by
    have h : ContinuousAt (fun z => (z - p) * ((θ : ℂ) * I)) p := by fun_prop
    simpa only [sub_self, zero_mul] using h.tendsto
  have hSet : {z : ℂ | R < ‖z - c‖} ∪ {z : ℂ | ‖z - c‖ < R} = (sphere c R)ᶜ := by
    ext z
    change (R < ‖z - c‖ ∨ ‖z - c‖ < R) ↔ z ∉ sphere c R
    rw [mem_sphere, dist_eq_norm]
    exact or_comm.trans ne_iff_lt_or_gt.symm
  rw [← hSet, nhdsWithin_union, tendsto_sup]
  constructor
  · have h := ((hOut b).sub (hOut a)).mono_left
      (nhdsWithin_le_nhds (s := {z : ℂ | R < ‖z - c‖}) (a := p))
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [circleArcCauchyIntegral_one_exterior hR hz a b, mul_sub]
  · have h := (((hLin b).add (hIn b)).sub ((hLin a).add (hIn a))).mono_left
      (nhdsWithin_le_nhds (s := {z : ℂ | ‖z - c‖ < R}) (a := p))
    simp only [add_zero, sub_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [circleArcCauchyIntegral_one_interior hR hz a b, mul_sub, mul_add, mul_add]

/-- A circle arc with an analytically extendible density has sub-pole growth
near a point of its circle. The whole arc is assumed inside a closed ball of
analyticity, as is the case for sufficiently short arcs ending at a junction.
Density values at the two endpoints can be assigned independently. -/
theorem tendsto_sub_mul_circleArcCauchyIntegral_of_analytic_density
    {c p : ℂ} {R δ a b : ℝ} (hR : 0 < R) (hp : ‖p - c‖ = R) (hδ : 0 < δ)
    {g H : ℂ → ℂ} (hH : AnalyticOnNhd ℂ H (closedBall p δ))
    (hArc : MapsTo (circleMap c R) (uIcc a b) (closedBall p δ))
    (hDensity : ∀ᵐ θ ∂volume.restrict (uIoc a b), g (circleMap c R θ) = H (circleMap c R θ)) :
    Tendsto (fun z => (z - p) * circleArcCauchyIntegral c R a b g z)
      (𝓝[(sphere c R)ᶜ] p) (𝓝 0) := by
  let γ := circleMap c R
  let v θ := circleMap 0 R θ * I
  let J (z : ℂ) := ∫ θ in a..b, v θ * dslope H z (γ θ)
  have hv : Continuous v := (continuous_circleMap 0 R).mul continuous_const
  have hvNorm (θ : ℝ) : ‖v θ‖ = R := by simp [v, norm_circleMap_zero, hR.le]
  obtain ⟨B, hB⟩ := ((isCompact_closedBall p δ).image_of_continuousOn
    (fun z hz => ((hH z hz).deriv.continuousAt).continuousWithinAt)).isBounded.exists_norm_le
  have hDeriv (w : ℂ) (hw : w ∈ closedBall p δ) : ‖deriv H w‖ ≤ B := hB _ ⟨w, hw, rfl⟩
  have hBound (z : ℂ) (hz : z ∈ closedBall p δ) : ‖J z‖ ≤ (R * B) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ => ?_
    rw [norm_mul, hvNorm]
    exact mul_le_mul_of_nonneg_left
      (norm_dslope_complex_le (convex_closedBall p δ)
        (fun w hw => (hH w hw).differentiableAt) hDeriv hz
        (hArc (uIoc_subset_uIcc hθ))) hR.le
  have hSpl (z : ℂ) (hz : z ∈ ball p δ) (hzS : z ∉ sphere c R) :
      circleArcCauchyIntegral c R a b g z =
        H z * circleArcCauchyIntegral c R a b (fun _ => 1) z + J z := by
    have hN : closedBall p δ ∈ 𝓝 z :=
      mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
    have hC : ContinuousOn (dslope H z) (closedBall p δ) :=
      (continuousOn_dslope hN).2 ⟨hH.continuousOn, (hH z (ball_subset_closedBall hz)).differentiableAt⟩
    have hIntJ : IntervalIntegrable (fun θ => v θ * dslope H z (γ θ)) volume a b :=
      (hv.continuousOn.mul (hC.comp (continuous_circleMap c R).continuousOn hArc)).intervalIntegrable
    have hInt₁ : IntervalIntegrable (fun θ => H z * (v θ * (1 / (γ θ - z)))) volume a b :=
      (circleArc_const_integrand_intervalIntegrable hR hzS a b).const_mul _
    calc
      _ = ∫ θ in a..b, (H z * (v θ * (1 / (γ θ - z)))) + v θ * dslope H z (γ θ) := by
        unfold circleArcCauchyIntegral
        apply intervalIntegral.integral_congr_ae_restrict
        filter_upwards [hDensity] with θ hd
        change v θ * (g (γ θ) / (γ θ - z)) =
          H z * (v θ * (1 / (γ θ - z))) + v θ * dslope H z (γ θ)
        have hne := circleMap_ne_of_not_mem_sphere hR hzS θ
        rw [hd, dslope_of_ne _ hne, slope, vsub_eq_sub, smul_eq_mul]
        ring
      _ = _ := by
        rw [intervalIntegral.integral_add hInt₁ hIntJ, intervalIntegral.integral_const_mul]
        rfl
  have hN : ball p δ ∈ 𝓝[(sphere c R)ᶜ] p :=
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hδ)
  have hSmall : Tendsto (fun z => (z - p) * J z) (𝓝[(sphere c R)ᶜ] p) (𝓝 0) := by
    have ht : ContinuousAt (fun z : ℂ => ‖z - p‖) p :=
      (continuousAt_id.sub continuousAt_const).norm
    have ht₀ : Tendsto (fun z : ℂ => ‖z - p‖) (𝓝 p) (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ht.tendsto
    have hm := (ht₀.mono_left (nhdsWithin_le_nhds (s := (sphere c R)ᶜ))).mul_const
      ((R * B) * |b - a|)
    rw [zero_mul] at hm
    apply squeeze_zero_norm' _ hm
    filter_upwards [hN] with z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hBound z (ball_subset_closedBall hz)) (norm_nonneg _)
  have hC₁ := tendsto_sub_mul_circleArcCauchyIntegral_one hR hp a b
  have hHT : Tendsto H (𝓝[(sphere c R)ᶜ] p) (𝓝 (H p)) :=
    (hH p (mem_closedBall_self hδ.le)).continuousAt.continuousWithinAt.tendsto
  have hT := (hC₁.mul hHT).add hSmall
  simp only [zero_mul, zero_add] at hT
  apply hT.congr'
  filter_upwards [hN, self_mem_nhdsWithin] with z hz hzS
  change (z - p) * circleArcCauchyIntegral c R a b (fun _ => 1) z * H z +
    (z - p) * J z = (z - p) * circleArcCauchyIntegral c R a b g z
  rw [hSpl z hz hzS]
  ring

/-- A separated arc contributes a continuous function near the target point. -/
theorem continuousAt_circleArcCauchyIntegral_of_separated
    {c p : ℂ} {R a b ε : ℝ} (hR : 0 < R) (hε : 0 < ε) {g : ℂ → ℂ}
    (hg : IntervalIntegrable (g ∘ circleMap c R) volume a b)
    (hSep : ∀ θ ∈ uIcc a b, ε ≤ ‖circleMap c R θ - p‖) :
    ContinuousAt (circleArcCauchyIntegral c R a b g) p := by
  let γ := circleMap c R
  let v θ := circleMap 0 R θ * I
  have hγ : Continuous γ := continuous_circleMap c R
  have hv : Continuous v := (continuous_circleMap 0 R).mul continuous_const
  have hvNorm (θ : ℝ) : ‖v θ‖ = R := by simp [v, norm_circleMap_zero, hR.le]
  have hgi : Integrable (g ∘ γ) (volume.restrict (uIoc a b)) :=
    intervalIntegrable_iff.mp hg
  have hN : ball p (ε / 2) ∈ 𝓝 p := ball_mem_nhds p (half_pos hε)
  have hSep' {z : ℂ} (hz : z ∈ ball p (ε / 2)) {θ : ℝ} (hθ : θ ∈ uIoc a b) :
      ε / 2 ≤ ‖γ θ - z‖ := by
    have ht := dist_triangle (γ θ) z p
    have hθ' := hSep θ (uIoc_subset_uIcc hθ)
    change dist z p < ε / 2 at hz
    linarith [dist_eq_norm (γ θ) z, dist_eq_norm (γ θ) p]
  unfold circleArcCauchyIntegral
  apply intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun θ => R * (‖g (γ θ)‖ / (ε / 2)))
  · apply Eventually.of_forall
    intro z
    exact hv.measurable.aestronglyMeasurable.mul
      (hgi.aemeasurable.div (hγ.sub continuous_const).measurable.aemeasurable).aestronglyMeasurable
  · filter_upwards [hN] with z hz
    apply Eventually.of_forall
    intro θ hθ
    change ‖v θ * (g (γ θ) / (γ θ - z))‖ ≤ _
    rw [norm_mul, hvNorm, norm_div]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hε) (hSep' hz hθ)) hR.le
  · exact intervalIntegrable_iff.mpr ((hgi.norm.div_const (ε / 2)).const_mul R)
  · apply Eventually.of_forall
    intro θ hθ
    have hn : γ θ - p ≠ 0 := norm_pos_iff.mp (hε.trans_le (hSep θ (uIoc_subset_uIcc hθ)))
    change ContinuousAt (fun z => v θ * (g (γ θ) / (γ θ - z))) p
    fun_prop (disch := assumption)

/-- Splitting a circular arc at a parameter preserves its Cauchy integral. -/
theorem circleArcCauchyIntegral_add_adjacent {c z : ℂ} {R a b e : ℝ}
    (hR : 0 < R) (hz : z ∉ sphere c R) {g : ℂ → ℂ}
    (hab : IntervalIntegrable (g ∘ circleMap c R) volume a b)
    (hbe : IntervalIntegrable (g ∘ circleMap c R) volume b e) :
    circleArcCauchyIntegral c R a b g z + circleArcCauchyIntegral c R b e g z =
      circleArcCauchyIntegral c R a e g z := by
  let v θ := (circleMap 0 R θ * I) / (circleMap c R θ - z)
  have hv : Continuous v :=
    ((continuous_circleMap 0 R).mul continuous_const).div
      ((continuous_circleMap c R).sub continuous_const)
      (fun θ => sub_ne_zero.mpr (circleMap_ne_of_not_mem_sphere hR hz θ))
  have hInt {l r : ℝ} (h : IntervalIntegrable (g ∘ circleMap c R) volume l r) :
      IntervalIntegrable (fun θ => (circleMap 0 R θ * I) *
        (g (circleMap c R θ) / (circleMap c R θ - z))) volume l r := by
    have hi := h.mul_continuousOn hv.continuousOn
    convert hi using 1
    funext θ
    dsimp only [Function.comp_apply, v]
    ring
  exact intervalIntegral.integral_add_adjacent_intervals (hInt hab) (hInt hbe)

/-- The full counterclockwise circle integral is the full angular arc
integral. The clockwise Cauchy transform applies the negative normalization. -/
theorem circleIntegral_div_eq_circleArcCauchyIntegral (c : ℂ)
    (R : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    (∮ w in C(c, R), g w / (w - z)) = circleArcCauchyIntegral c R 0 (2 * π) g z := by
  simp only [circleIntegral, circleArcCauchyIntegral, deriv_circleMap, smul_eq_mul]

/-- Any angular interval of length `2π` parametrizes the same full circle integral. -/
theorem circleIntegral_div_eq_circleArcCauchyIntegral_shift (c : ℂ)
    (R s : ℝ) (g : ℂ → ℂ) (z : ℂ) :
    (∮ w in C(c, R), g w / (w - z)) = circleArcCauchyIntegral c R s (s + 2 * π) g z := by
  rw [circleIntegral_div_eq_circleArcCauchyIntegral]
  have hPer : Function.Periodic (fun θ : ℝ =>
      (circleMap 0 R θ * I) * (g (circleMap c R θ) / (circleMap c R θ - z))) (2 * π) := by
    intro θ
    dsimp only
    rw [periodic_circleMap 0 R θ, periodic_circleMap c R θ]
  symm
  simpa only [zero_add, circleArcCauchyIntegral] using hPer.intervalIntegral_add_eq s 0

/-- The full clockwise Cauchy integral has sub-pole growth at a junction
when every piece of a finite angular partition is either separated from the
junction or has an analytic density on a short arc around it. The analytic
density may differ on the two pieces adjacent to the junction. -/
theorem tendsto_sub_mul_circleIntegral_clockwise_of_shifted_partition
    {c p : ℂ} {R : ℝ} (hR : 0 < R) (hp : ‖p - c‖ = R) {g : ℂ → ℂ}
    (n : ℕ) (θ : ℕ → ℝ) (hθn : θ n = θ 0 + 2 * π)
    (hg : ∀ k < n, IntervalIntegrable (g ∘ circleMap c R) volume (θ k) (θ (k + 1)))
    (hPiece : ∀ k < n,
      (∃ ε > (0 : ℝ), ∀ t ∈ uIcc (θ k) (θ (k + 1)), ε ≤ ‖circleMap c R t - p‖) ∨
      (∃ δ > (0 : ℝ), ∃ H : ℂ → ℂ,
        AnalyticOnNhd ℂ H (closedBall p δ) ∧
        MapsTo (circleMap c R) (uIcc (θ k) (θ (k + 1))) (closedBall p δ) ∧
        ∀ᵐ t ∂volume.restrict (uIoc (θ k) (θ (k + 1))),
          g (circleMap c R t) = H (circleMap c R t))) :
    Tendsto (fun z : ℂ => (z - p) * (-(2 * π * I : ℂ)⁻¹ *
      (∮ w in C(c, R), g w / (w - z)))) (𝓝[(sphere c R)ᶜ] p) (𝓝 0) := by
  let D := (sphere c R)ᶜ
  have hShift : Tendsto (fun z : ℂ => z - p) (𝓝[D] p) (𝓝 0) := by
    have hC : ContinuousAt (fun z : ℂ => z - p) p := continuousAt_id.sub continuousAt_const
    simpa only [sub_self] using hC.continuousWithinAt.tendsto (s := D)
  have hLocal (k : ℕ) (hk : k < n) :
      Tendsto (fun z => (z - p) * circleArcCauchyIntegral c R (θ k) (θ (k + 1)) g z)
        (𝓝[D] p) (𝓝 0) := by
    rcases hPiece k hk with ⟨ε, hε, hSep⟩ | ⟨δ, hδ, H, hH, hArc, hEq⟩
    · have hC := continuousAt_circleArcCauchyIntegral_of_separated hR hε (hg k hk) hSep
      simpa only [zero_mul] using hShift.mul (hC.continuousWithinAt.tendsto (s := D))
    · exact tendsto_sub_mul_circleArcCauchyIntegral_of_analytic_density hR hp hδ hH hArc hEq
  have hPart (m : ℕ) (hm : m ≤ n) :
      IntervalIntegrable (g ∘ circleMap c R) volume (θ 0) (θ m) ∧
      Tendsto (fun z => (z - p) * circleArcCauchyIntegral c R (θ 0) (θ m) g z)
        (𝓝[D] p) (𝓝 0) := by
    induction m with
    | zero => exact ⟨IntervalIntegrable.refl, by
        simpa only [circleArcCauchyIntegral, intervalIntegral.integral_same, mul_zero]
          using (tendsto_const_nhds (x := (0 : ℂ)) (f := 𝓝[D] p))⟩
    | succ k ih =>
        have hk : k < n := Nat.lt_of_succ_le hm
        obtain ⟨hI, hT⟩ := ih hk.le
        refine ⟨hI.trans (hg k hk), ?_⟩
        have hSum := hT.add (hLocal k hk)
        rw [zero_add] at hSum
        apply hSum.congr'
        filter_upwards [self_mem_nhdsWithin] with z hz
        rw [← mul_add, circleArcCauchyIntegral_add_adjacent hR hz hI (hg k hk)]
  have h := (hPart n le_rfl).2
  rw [hθn] at h
  have hT := h.const_mul (-(2 * π * I : ℂ)⁻¹)
  rw [mul_zero] at hT
  apply hT.congr'
  apply Eventually.of_forall
  intro z
  change -(2 * π * I : ℂ)⁻¹ * ((z - p) * circleArcCauchyIntegral c R (θ 0) (θ 0 + 2 * π) g z) =
    (z - p) * (-(2 * π * I : ℂ)⁻¹ * (∮ w in C(c, R), g w / (w - z)))
  rw [circleIntegral_div_eq_circleArcCauchyIntegral_shift c R (θ 0)]
  ring

/-- The full-circle growth criterion on a partition of the standard angular interval. -/
theorem tendsto_sub_mul_circleIntegral_clockwise_of_partition
    {c p : ℂ} {R : ℝ} (hR : 0 < R) (hp : ‖p - c‖ = R) {g : ℂ → ℂ}
    (n : ℕ) (θ : ℕ → ℝ) (hθ₀ : θ 0 = 0) (hθn : θ n = 2 * π)
    (hg : ∀ k < n, IntervalIntegrable (g ∘ circleMap c R) volume (θ k) (θ (k + 1)))
    (hPiece : ∀ k < n,
      (∃ ε > (0 : ℝ), ∀ t ∈ uIcc (θ k) (θ (k + 1)), ε ≤ ‖circleMap c R t - p‖) ∨
      (∃ δ > (0 : ℝ), ∃ H : ℂ → ℂ,
        AnalyticOnNhd ℂ H (closedBall p δ) ∧
        MapsTo (circleMap c R) (uIcc (θ k) (θ (k + 1))) (closedBall p δ) ∧
        ∀ᵐ t ∂volume.restrict (uIoc (θ k) (θ (k + 1))),
          g (circleMap c R t) = H (circleMap c R t))) :
    Tendsto (fun z : ℂ => (z - p) * (-(2 * π * I : ℂ)⁻¹ *
      (∮ w in C(c, R), g w / (w - z)))) (𝓝[(sphere c R)ᶜ] p) (𝓝 0) :=
  tendsto_sub_mul_circleIntegral_clockwise_of_shifted_partition hR hp n θ
    (by rw [hθ₀, hθn, zero_add]) hg hPiece

private theorem exists_pos_le_norm_circleMap_sub {c p : ℂ} {R a b : ℝ}
    (h : ∀ t ∈ uIcc a b, circleMap c R t ≠ p) :
    ∃ ε > (0 : ℝ), ∀ t ∈ uIcc a b, ε ≤ ‖circleMap c R t - p‖ := by
  have hC : Continuous (fun t => ‖circleMap c R t - p‖) :=
    ((continuous_circleMap c R).sub continuous_const).norm
  obtain ⟨t, ht, hmin⟩ := isCompact_uIcc.exists_isMinOn ⟨a, left_mem_uIcc⟩ hC.continuousOn
  exact ⟨_, norm_pos_iff.mpr (sub_ne_zero.mpr (h t ht)), fun s hs => hmin hs⟩

/-- Two ordinary analytic angular germs of the density suffice for sub-pole
growth at their junction. The angular coordinate can be any real lift of the
point on the circle. Each germ is allowed its own value at the junction. -/
theorem tendsto_sub_mul_circleIntegral_clockwise_of_angular_germs
    {c : ℂ} {R : ℝ} (hR : 0 < R) (t₀ : ℝ)
    {g Hleft Hright : ℂ → ℂ} (hg : CircleIntegrable g c R)
    (hl : AnalyticAt ℂ Hleft (circleMap c R t₀))
    (hr : AnalyticAt ℂ Hright (circleMap c R t₀))
    {e : ℝ} (he : 0 < e)
    (hLeft : ∀ t ∈ Ioo (t₀ - e) t₀, g (circleMap c R t) = Hleft (circleMap c R t))
    (hRight : ∀ t ∈ Ioo t₀ (t₀ + e), g (circleMap c R t) = Hright (circleMap c R t)) :
    Tendsto (fun z : ℂ => (z - circleMap c R t₀) * (-(2 * π * I : ℂ)⁻¹ *
      (∮ w in C(c, R), g w / (w - z))))
      (𝓝[(sphere c R)ᶜ] (circleMap c R t₀)) (𝓝 0) := by
  let p := circleMap c R t₀
  have hp : ‖p - c‖ = R := by
    change ‖circleMap c R t₀ - c‖ = R
    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hR]
  obtain ⟨Dl, hDl, hDla⟩ := Metric.eventually_nhds_iff.mp hl.eventually_analyticAt
  obtain ⟨Dr, hDr, hDra⟩ := Metric.eventually_nhds_iff.mp hr.eventually_analyticAt
  let δ := min (Dl / 2) (Dr / 2)
  have hδ : 0 < δ := lt_min (half_pos hDl) (half_pos hDr)
  have hKl : AnalyticOnNhd ℂ Hleft (closedBall p δ) :=
    fun z hz => hDla ((mem_closedBall.mp hz).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hDl)))
  have hKr : AnalyticOnNhd ℂ Hright (closedBall p δ) :=
    fun z hz => hDra ((mem_closedBall.mp hz).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hDr)))
  have hBall : ∀ᶠ t in 𝓝 t₀, circleMap c R t ∈ ball p δ :=
    (continuous_circleMap c R).continuousAt.tendsto (ball_mem_nhds p hδ)
  obtain ⟨d, hd, hdBall⟩ := Metric.eventually_nhds_iff.mp hBall
  let q := min (d / 2) (min e (π / 2))
  have hq : 0 < q := lt_min (half_pos hd) (lt_min he (half_pos Real.pi_pos))
  have hqd : q < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hqe : q ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hqπ : q < π := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self Real.pi_pos)
  have hArc (t : ℝ) (ht : t ∈ Icc (t₀ - q) (t₀ + q)) : circleMap c R t ∈ closedBall p δ := by
    apply ball_subset_closedBall
    apply hdBall
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hSep (t : ℝ) (ht : t ∈ Icc (t₀ - π) (t₀ + π)) (hne : t ≠ t₀) :
      circleMap c R t ≠ p := by
    intro hh
    apply hne
    apply eq_of_circleMap_eq hR.ne' _ hh
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2, Real.pi_pos]
  let θ : ℕ → ℝ
    | 0 => t₀ - π
    | 1 => t₀ - q
    | 2 => t₀
    | 3 => t₀ + q
    | _ => t₀ + π
  have hθ (k : ℕ) (hk : k < 4) :
      t₀ - π ≤ θ k ∧ θ k ≤ θ (k + 1) ∧ θ (k + 1) ≤ t₀ + π := by
    interval_cases k
    · change t₀ - π ≤ t₀ - π ∧ t₀ - π ≤ t₀ - q ∧ t₀ - q ≤ t₀ + π
      exact ⟨le_rfl, by linarith, by linarith [Real.pi_pos]⟩
    · change t₀ - π ≤ t₀ - q ∧ t₀ - q ≤ t₀ ∧ t₀ ≤ t₀ + π
      exact ⟨by linarith, by linarith, by linarith [Real.pi_pos]⟩
    · change t₀ - π ≤ t₀ ∧ t₀ ≤ t₀ + q ∧ t₀ + q ≤ t₀ + π
      exact ⟨by linarith [Real.pi_pos], by linarith, by linarith⟩
    · change t₀ - π ≤ t₀ + q ∧ t₀ + q ≤ t₀ + π ∧ t₀ + π ≤ t₀ + π
      exact ⟨by linarith [Real.pi_pos], by linarith, le_rfl⟩
  have hgi : IntervalIntegrable (g ∘ circleMap c R) volume (t₀ - π) (t₀ + π) := by
    have hPer := (periodic_circleMap c R).comp g
    have h := hPer.intervalIntegrable_iff (t₁ := t₀ - π) (t₂ := 0)
    rw [zero_add, show t₀ - π + 2 * π = t₀ + π by ring] at h
    exact h.mpr hg
  apply tendsto_sub_mul_circleIntegral_clockwise_of_shifted_partition hR hp 4 θ
    (show t₀ + π = (t₀ - π) + 2 * π by ring)
  · intro k hk
    obtain ⟨h₁, h₂, h₃⟩ := hθ k hk
    exact hgi.mono_set (by
      rw [uIcc_of_le h₂, uIcc_of_le (by linarith [Real.pi_pos] : t₀ - π ≤ t₀ + π)]
      exact Icc_subset_Icc h₁ h₃)
  · intro k hk
    interval_cases k
    · left
      apply exists_pos_le_norm_circleMap_sub
      intro t ht
      change t ∈ uIcc (t₀ - π) (t₀ - q) at ht
      rw [uIcc_of_le (by linarith)] at ht
      exact hSep t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩ (by linarith [ht.2])
    · right
      refine ⟨δ, hδ, Hleft, hKl, ?_, ?_⟩
      · intro t ht
        change t ∈ uIcc (t₀ - q) t₀ at ht
        rw [uIcc_of_le (by linarith)] at ht
        exact hArc t ⟨ht.1, by linarith [ht.2]⟩
      · change ∀ᵐ t ∂volume.restrict (uIoc (t₀ - q) t₀), _
        rw [uIoc_of_le (by linarith), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
        exact hLeft t ⟨by linarith [ht.1], ht.2⟩
    · right
      refine ⟨δ, hδ, Hright, hKr, ?_, ?_⟩
      · intro t ht
        change t ∈ uIcc t₀ (t₀ + q) at ht
        rw [uIcc_of_le (by linarith)] at ht
        exact hArc t ⟨by linarith [ht.1], ht.2⟩
      · change ∀ᵐ t ∂volume.restrict (uIoc t₀ (t₀ + q)), _
        rw [uIoc_of_le (by linarith), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
        exact hRight t ⟨ht.1, by linarith [ht.2]⟩
    · left
      apply exists_pos_le_norm_circleMap_sub
      intro t ht
      change t ∈ uIcc (t₀ + q) (t₀ + π) at ht
      rw [uIcc_of_le (by linarith)] at ht
      exact hSep t ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩ (by linarith [ht.1])

end PainleveOrthogonalSymplectic
