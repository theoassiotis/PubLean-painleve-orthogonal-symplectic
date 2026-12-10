import PainleveOrthogonalSymplectic.JacobiPhysicalCauchyEvaluation

/-! Holomorphy and normalization of the literal finite-contour Cauchy
transform for arbitrary square-integrable data. -/

open Complex Filter MeasureTheory Set
open scoped Topology Matrix Matrix.Norms.Operator ENNReal

noncomputable section
namespace PainleveOrthogonalSymplectic

open private analyticAt_of_rhMatrix_entries rhMatrix_eq_sum_entries
  from PainleveOrthogonalSymplectic.RHUnitCircleError

private def chartCauchy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p ρ : X → ℂ) (z : ℂ) : ℂ :=
  ∫ t, (p t - z)⁻¹ * ρ t ∂μ

private theorem integrable_chartKernel {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p ρ : X → ℂ} (hp : Measurable p) (hρ : Integrable ρ μ) {z : ℂ} {d : ℝ}
    (hd : 0 < d) (hSep : ∀ᵐ t ∂μ, d ≤ ‖p t - z‖) :
    Integrable (fun t => (p t - z)⁻¹ * ρ t) μ := by
  apply (hρ.norm.const_mul d⁻¹).mono' ((hp.sub_const z).inv.aestronglyMeasurable.mul hρ.1)
  filter_upwards [hSep] with t ht
  change ‖(p t - z)⁻¹ * ρ t‖ ≤ d⁻¹ * ‖ρ t‖
  rw [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hd.trans_le ht) hd).mpr ht) (norm_nonneg _)

private theorem analyticOnNhd_chartCauchy {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p ρ : X → ℂ} (hp : Measurable p) (hρ : Integrable ρ μ) {K : Set ℂ}
    (hK : IsClosed K) (hSupp : ∀ᵐ t ∂μ, p t ∈ K) :
    AnalyticOnNhd ℂ (chartCauchy μ p ρ) Kᶜ := by
  apply (Complex.analyticOnNhd_iff_differentiableOn hK.isOpen_compl).mpr
  intro z hz
  obtain ⟨R,hR,hBall⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hz
  let d := R/2
  have hd : 0 < d := half_pos hR
  have hSep : ∀ᵐ t ∂μ, R ≤ ‖p t - z‖ := by
    filter_upwards [hSupp] with t ht
    exact le_of_not_gt fun h => hBall (show p t ∈ Metric.ball z R by
      simpa only [Metric.mem_ball, dist_eq_norm] using h) ht
  have hDist {t : X} (ht : R ≤ ‖p t - z‖) {w : ℂ} (hw : w ∈ Metric.ball z d) :
      d ≤ ‖p t - w‖ := by
    have hw' : ‖w-z‖ < d := by simpa only [Metric.mem_ball, dist_eq_norm] using hw
    have hTri := norm_add_le (p t - w) (w - z)
    rw [sub_add_sub_cancel] at hTri
    linarith [show d = R/2 from rfl]
  let F (w : ℂ) (t : X) := (p t - w)⁻¹ * ρ t
  let F' (w : ℂ) (t : X) := ((p t - w)^2)⁻¹ * ρ t
  have hFmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ :=
    Eventually.of_forall (fun w => (hp.sub_const w).inv.aestronglyMeasurable.mul hρ.1)
  have hF'meas : AEStronglyMeasurable (F' z) μ :=
    ((hp.sub_const z).pow_const 2).inv.aestronglyMeasurable.mul hρ.1
  have hBound : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z d, ‖F' w t‖ ≤ (d^2)⁻¹ * ‖ρ t‖ := by
    filter_upwards [hSep] with t ht
    intro w hw
    have h := hDist ht hw
    simp only [F', norm_mul, norm_inv, norm_pow]
    exact mul_le_mul_of_nonneg_right
      ((inv_le_inv₀ (pow_pos (hd.trans_le h) _) (pow_pos hd _)).mpr
        (pow_le_pow_left₀ hd.le h _)) (norm_nonneg _)
  have hDiff : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z d, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [hSep] with t ht
    intro w hw
    have hw₀ : p t-w ≠ 0 := norm_pos_iff.mp (hd.trans_le (hDist ht hw))
    simpa [F, F', div_eq_mul_inv] using
      ((((hasDerivAt_const w (p t)).sub (hasDerivAt_id w)).inv hw₀).mul_const (ρ t))
  have hInt : Integrable (F z) μ := integrable_chartKernel hp hρ hR hSep
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds _ hd)
    hFmeas hInt hF'meas hBound (hρ.norm.const_mul _) hDiff).2.differentiableAt.differentiableWithinAt

private theorem tendsto_chartCauchy_cocompact {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p ρ : X → ℂ} (hp : Measurable p) (hρ : Integrable ρ μ)
    {K : Set ℂ} (hK : IsCompact K) (hSupp : ∀ᵐ t ∂μ, p t ∈ K) :
    Tendsto (chartCauchy μ p ρ) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  have hT : Tendsto (fun z : ℂ => ‖z‖-B) (cocompact ℂ) atTop := by
    refine tendsto_atTop.2 fun M => ?_
    filter_upwards [tendsto_atTop.1 (tendsto_norm_cocompact_atTop (E := ℂ)) (M+B)] with z hz
    linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hZero : Tendsto (fun z : ℂ => (∫ t, ‖ρ t‖ ∂μ) / (‖z‖-B)) (cocompact ℂ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hT
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hZero
  filter_upwards [(tendsto_atTop.1 hT) 1] with z hz
  have hd : 0 < ‖z‖-B := zero_lt_one.trans_le hz
  have hSep : ∀ᵐ t ∂μ, ‖z‖-B ≤ ‖p t-z‖ := by
    filter_upwards [hSupp] with t ht
    have hTri := norm_add_le (p t) (z - p t)
    rw [add_sub_cancel, norm_sub_rev z (p t)] at hTri
    linarith [hB (p t) ht]
  apply (norm_integral_le_integral_norm _).trans
  rw [div_eq_inv_mul, ← integral_const_mul]
  refine integral_mono_ae (integrable_chartKernel hp hρ hd hSep).norm
    (hρ.norm.const_mul _) ?_
  filter_upwards [hSep] with t ht
  rw [norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_inv₀ (hd.trans_le ht) hd).mpr ht) (norm_nonneg _)

namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

private instance (L : ℝ) : IsFiniteMeasure (finiteSegmentJumpMeasure L) := by
  unfold finiteSegmentJumpMeasure
  rw [finiteSegmentMeasure_eq]
  exact isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

local notation "Chart" => AddCircle (2*Real.pi)
local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) _)

private def circleChart (r : ℝ) (j : Fin 2) (t : Chart) : ℂ :=
  center j + circleRadialPoint r t

/-- A clockwise circle integral with the specified physical center. -/
def circleValue (r : ℝ) (j : Fin 2) (f : CircleL2 (2*Real.pi)) : ℂ → ℂ :=
  chartCauchy μC (circleChart r j) (fun t => -circleRadialPoint r t * f t)

/-- The integral along one physical polygon arm, with its source orientation. -/
def segmentValue (k : Piece) (f : FiniteSegmentL2 (P.length k)) : ℂ → ℂ :=
  chartCauchy (finiteSegmentJumpMeasure (P.length k)) (P.point k)
    (fun s => ((if P.outward k then 1 else -1)*(2*(Real.pi:ℂ)*I)⁻¹*P.direction k) * f s)

private theorem circleValue_data (j : Fin 2) (f : CircleL2 (2*Real.pi)) :
    Measurable (circleChart r j) ∧
    Integrable (fun t => -circleRadialPoint r t * f t) μC ∧
    ∀ᵐ t ∂μC, circleChart r j t ∈ P.errorContour := by
  have hcont := continuous_circleRadialPoint (T := 2*Real.pi) r
  refine ⟨(continuous_const.add hcont).measurable, ?_, ae_of_all _ fun t => ?_⟩
  · have hf := (Lp.memLp f).integrable (by norm_num)
    refine (hf.norm.const_mul r).mono' (hcont.neg.aestronglyMeasurable.mul hf.1) ?_
    exact ae_of_all _ fun t => by
      rw [norm_mul, norm_neg, norm_circleRadialPoint, abs_of_pos P.upper.radius_pos]
  · have hs : circleChart r j t ∈ Metric.sphere (center j) r := by
      simp [circleChart, norm_circleRadialPoint,
        abs_of_pos P.upper.radius_pos]
    fin_cases j
    · exact Or.inl (Or.inl (by simpa [center] using hs))
    · exact Or.inl (Or.inr (by simpa [center] using hs))

private theorem segmentValue_data (k : Piece) (f : FiniteSegmentL2 (P.length k)) :
    Measurable (P.point k) ∧
    Integrable
      (fun s => ((if P.outward k then 1 else -1)*(2*(Real.pi:ℂ)*I)⁻¹*P.direction k) * f s)
      (finiteSegmentJumpMeasure (P.length k)) ∧
    ∀ᵐ s ∂finiteSegmentJumpMeasure (P.length k), P.point k s ∈ P.errorContour := by
  have hf : Integrable f (finiteSegmentJumpMeasure (P.length k)) :=
    (Lp.memLp f).integrable (by norm_num)
  refine ⟨(continuous_const.add
    (Complex.continuous_ofReal.const_mul (P.direction k))).measurable, hf.const_mul _, ?_⟩
  rw [finiteSegmentJumpMeasure, finiteSegmentMeasure_eq]
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 (P.length k)) measurableSet_Ioc]
    with s hs
  exact Or.inr (P.point_mem_full_polygon k (Ioc_subset_Icc_self hs))

theorem circleValue_eq_eval_of_norm (hr : 0 < r) {z : ℂ}
    (j : Fin 2) (hz : ‖z - center j‖ ≠ r) (f : CircleL2 (2*Real.pi)) :
    circleValue r j f z = circleCauchyEvaluationCLM (2*Real.pi) r (z - center j) f := by
  rw [circleCauchyEvaluationCLM_apply hr hz]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  have he : circleChart r j t-z = circleRadialPoint r t-(z-center j) := by
    unfold circleChart
    ring
  simp only [he, div_eq_mul_inv]
  ring

theorem segmentValue_eq_eval (z : ℂ) (k : Piece)
    (f : FiniteSegmentL2 (P.length k)) :
    P.segmentValue k f z =
      finiteSegmentCauchyIntegral (P.length k) (P.outward k) (P.direction k) f
        (z-P.attachment k) := by
  unfold segmentValue chartCauchy finiteSegmentCauchyIntegral
  have hMeasure := congrArg (fun ν : Measure ℝ => ∫ s, (P.point k s-z)⁻¹ *
    (((if P.outward k then 1 else -1)*(2*(Real.pi:ℂ)*I)⁻¹*P.direction k) *
      (f : ℝ → ℂ) s) ∂ν) (finiteSegmentMeasure_eq (P.length k))
  rw [show (∫ s, (P.point k s-z)⁻¹ *
      (((if P.outward k then 1 else -1)*(2*(Real.pi:ℂ)*I)⁻¹*P.direction k) *
        (f : ℝ → ℂ) s) ∂finiteSegmentJumpMeasure (P.length k)) = _ from hMeasure,
    ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun s => ?_
  have he : P.point k s-z = P.direction k*(s:ℂ)-(z-P.attachment k) := by
    unfold point
    ring
  simp only [he, div_eq_mul_inv]
  ring

include P in
theorem analyticAt_circleValue (j : Fin 2) (f : CircleL2 (2*Real.pi))
    {z : ℂ} (hz : ‖z-center j‖ ≠ r) : AnalyticAt ℂ (circleValue r j f) z := by
  have hSupp : ∀ᵐ t ∂μC, circleChart r j t ∈ Metric.sphere (center j) r :=
    ae_of_all _ fun t => by simp [circleChart, norm_circleRadialPoint,
      abs_of_pos P.upper.radius_pos]
  exact analyticOnNhd_chartCauchy (P.circleValue_data j f).1 (P.circleValue_data j f).2.1
    Metric.isClosed_sphere hSupp z (by simpa only [mem_compl_iff, Metric.mem_sphere, dist_eq_norm])

theorem analyticAt_segmentValue (k : Piece) (f : FiniteSegmentL2 (P.length k))
    {z : ℂ} (hz : z ∉ P.point k '' Icc 0 (P.length k)) :
    AnalyticAt ℂ (P.segmentValue k f) z := by
  have hSupp : ∀ᵐ s ∂finiteSegmentJumpMeasure (P.length k),
      P.point k s ∈ P.point k '' Icc 0 (P.length k) := by
    rw [finiteSegmentJumpMeasure, finiteSegmentMeasure_eq]
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 (P.length k)) measurableSet_Ioc]
      with s hs
    exact mem_image_of_mem _ (Ioc_subset_Icc_self hs)
  have hClosed : IsClosed (P.point k '' Icc 0 (P.length k)) :=
    (isCompact_Icc.image (continuous_const.add
      (Complex.continuous_ofReal.const_mul (P.direction k)))).isClosed
  exact analyticOnNhd_chartCauchy (P.segmentValue_data k f).1
    (P.segmentValue_data k f).2.1 hClosed hSupp z hz

/-- Literal Cauchy transform in the physical charts. On the error contour
the value is immaterial to its use as a holomorphic function. -/
def literalCauchy (f : FiniteErrorContourL2 (Fin 2) Piece P.length) (z : ℂ) : RHMatrix :=
  fun i j => circleValue r 0 (f.1.1 i j) z + circleValue r 1 (f.1.2 i j) z +
    ∑ k, P.segmentValue k (f.2 k i j) z

theorem literalCauchy_eq_evaluation (f : FiniteErrorContourL2 (Fin 2) Piece P.length)
    (z : ℂ) (hz : z ∉ P.errorContour) :
    P.literalCauchy f z = P.cauchyEvaluation z hz f := by
  ext i j
  rw [cauchyEvaluation_apply]
  change circleValue r 0 (f.1.1 i j) z + circleValue r 1 (f.1.2 i j) z +
    ∑ k, P.segmentValue k (f.2 k i j) z = _
  have hCircle (k : Fin 2) : ‖z - center k‖ ≠ r := by
    intro h
    have hs : z ∈ Metric.sphere (center k) r := by simpa only [Metric.mem_sphere, dist_eq_norm]
    apply hz
    fin_cases k
    · exact Or.inl (Or.inl (by simpa [center] using hs))
    · exact Or.inl (Or.inr (by simpa [center] using hs))
  rw [circleValue_eq_eval_of_norm P.upper.radius_pos 0 (hCircle 0),
    circleValue_eq_eval_of_norm P.upper.radius_pos 1 (hCircle 1)]
  simp [center, P.segmentValue_eq_eval]

theorem analyticOnNhd_literalCauchy (f : FiniteErrorContourL2 (Fin 2) Piece P.length) :
    AnalyticOnNhd ℂ (P.literalCauchy f) P.errorContourᶜ := by
  intro z hz
  apply analyticAt_of_rhMatrix_entries
  intro i j
  have hCircle (q : Fin 2) (g : CircleL2 (2*Real.pi)) :
      AnalyticAt ℂ (circleValue r q g) z :=
    (analyticOnNhd_chartCauchy (P.circleValue_data q g).1 (P.circleValue_data q g).2.1
      P.isCompact_errorContour.isClosed (P.circleValue_data q g).2.2) z hz
  have hSegment (k : Piece) (g : FiniteSegmentL2 (P.length k)) :
      AnalyticAt ℂ (P.segmentValue k g) z :=
    (analyticOnNhd_chartCauchy (P.segmentValue_data k g).1 (P.segmentValue_data k g).2.1
      P.isCompact_errorContour.isClosed (P.segmentValue_data k g).2.2) z hz
  exact ((hCircle 0 (f.1.1 i j)).add (hCircle 1 (f.1.2 i j))).add
    (Finset.analyticAt_fun_sum _ fun k _ => hSegment k (f.2 k i j))

theorem tendsto_literalCauchy_cocompact (f : FiniteErrorContourL2 (Fin 2) Piece P.length) :
    Tendsto (P.literalCauchy f) (cocompact ℂ) (𝓝 0) := by
  have hCircle (q : Fin 2) (g : CircleL2 (2*Real.pi)) :
      Tendsto (circleValue r q g) (cocompact ℂ) (𝓝 0) :=
    tendsto_chartCauchy_cocompact (P.circleValue_data q g).1 (P.circleValue_data q g).2.1
      P.isCompact_errorContour (P.circleValue_data q g).2.2
  have hSegment (k : Piece) (g : FiniteSegmentL2 (P.length k)) :
      Tendsto (P.segmentValue k g) (cocompact ℂ) (𝓝 0) :=
    tendsto_chartCauchy_cocompact (P.segmentValue_data k g).1 (P.segmentValue_data k g).2.1
      P.isCompact_errorContour (P.segmentValue_data k g).2.2
  have hEntry (i j : Fin 2) : Tendsto (fun z => P.literalCauchy f z i j) (cocompact ℂ) (𝓝 0) := by
    unfold literalCauchy
    simpa using ((hCircle 0 (f.1.1 i j)).add (hCircle 1 (f.1.2 i j))).add
      (tendsto_finsetSum Finset.univ (fun k _ => hSegment k (f.2 k i j)))
  have hTerm (i j : Fin 2) : Tendsto
      (fun z => P.literalCauchy f z i j • Matrix.single i j (1 : ℂ)) (cocompact ℂ) (𝓝 0) := by
    simpa using (hEntry i j).smul (tendsto_const_nhds (x := Matrix.single i j (1 : ℂ)))
  have hEq : P.literalCauchy f = fun z =>
      ∑ i : Fin 2, ∑ j : Fin 2, P.literalCauchy f z i j • Matrix.single i j (1 : ℂ) :=
    funext fun z => rhMatrix_eq_sum_entries (P.literalCauchy f z)
  rw [hEq]
  simpa using tendsto_finsetSum Finset.univ
    (fun i _ => tendsto_finsetSum Finset.univ (fun j _ => hTerm i j))

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
