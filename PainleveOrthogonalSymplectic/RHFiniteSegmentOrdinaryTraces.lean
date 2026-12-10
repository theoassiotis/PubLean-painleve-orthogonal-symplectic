import PainleveOrthogonalSymplectic.RHFiniteSegmentInteractions
import PainleveOrthogonalSymplectic.JacobiFIKJump
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! Ordinary full-side boundary values of finite straight Cauchy integrals.
The operator/L² height traces are not used as a substitute for ordinary traces. -/

open Complex Filter MeasureTheory Set
open scoped Topology
namespace PainleveOrthogonalSymplectic
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Scalar finite real-segment Cauchy transform, oriented from `a` to `b`. -/
def realSegmentCauchy (a b : ℝ) (f : ℝ → ℂ) (z : ℂ) : ℂ :=
  (∫ s : ℝ in Ioc a b, f s/((s:ℂ)-z))/(2*(Real.pi:ℂ)*I)

/-- A local analytic density has genuine full upper and lower traces on the
unit segment. The exact Plemelj jump equals the density at the cut point. -/
theorem realSegmentCauchy_unit_ordinary_traces
    {f : ℝ → ℂ} {H : ℂ → ℂ} {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (hf : IntegrableOn f (Ioo (0:ℝ) 1))
    (hRepr : ∀ s∈Ioo (0:ℝ) 1, H (s:ℂ)=f s)
    (hH : AnalyticAt ℂ H (x:ℂ)) :
    ∃ U L : ℂ,
      Tendsto (realSegmentCauchy 0 1 f) (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝 U) ∧
      Tendsto (realSegmentCauchy 0 1 f) (𝓝[{z:ℂ | z.im<0}] (x:ℂ)) (𝓝 L) ∧
      U-L=f x := by
  obtain ⟨r,hr,hBall⟩ := Metric.eventually_nhds_iff.mp hH.eventually_analyticAt
  let d : ℝ := min (x/2) (min ((1-x)/2) (r/4))
  have hd : 0<d := lt_min (by linarith [hx.1]) (lt_min (by linarith [hx.2]) (by positivity))
  have hdx : d≤x/2 := min_le_left _ _
  have hd1 : d≤(1-x)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : d≤r/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hS : Ioc (x-d) (x+d) ⊆ Ioo (0:ℝ) 1 := by
    intro s hs
    constructor <;> linarith [hs.1,hs.2,hx.1,hx.2]
  obtain ⟨U,L,hU,hL,hJump⟩ := cauchy_trace_jump_of_local_analytic hd hS hf hRepr
    (fun z hz => hBall (by
      have hh := Metric.mem_closedBall.mp hz
      linarith))
  refine ⟨U,L,?_,?_,hJump.trans (hRepr x hx)⟩
  · apply hU.congr'
    filter_upwards [] with z
    rw [realSegmentCauchy,integral_Ioc_eq_integral_Ioo]
  · apply hL.congr'
    filter_upwards [] with z
    rw [realSegmentCauchy,integral_Ioc_eq_integral_Ioo]

/-- Divided differences agree almost everywhere with the regularized kernel,
including when the moving point lies on the integration segment. -/
theorem ae_segment_dslope_eq (H : ℂ → ℂ) (z : ℂ) (a b : ℝ) :
    (fun s:ℝ => dslope H (s:ℂ) z) =ᵐ[volume.restrict (Ioc a b)]
      (fun s:ℝ => (H (s:ℂ)-H z)/((s:ℂ)-z)) := by
  have hs : ∀ᵐ s:ℝ ∂volume, s≠z.re := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae hs] with s hs
  have hz : z≠(s:ℂ) := fun h => hs (by rw [h,Complex.ofReal_re])
  rw [dslope_of_ne _ hz,slope,vsub_eq_sub,smul_eq_mul]
  rw [show z-(s:ℂ)=-((s:ℂ)-z) by ring,inv_neg]
  ring

/-- Whole-segment analytic subtraction has a continuous regular part, even at
both endpoints. A compact convex neighborhood makes the derivative majorant
explicit and permits arbitrary full-plane approaches. -/
theorem continuousAt_segment_dslope_integral
    {a b : ℝ} {H : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hH : AnalyticOnNhd ℂ H K)
    (hSeg : ∀ s∈Icc a b, (s:ℂ)∈K) {z₀ : ℂ} (hz₀ : z₀∈interior K) :
    ContinuousAt (fun z:ℂ => ∫ s:ℝ in Ioc a b, dslope H (s:ℂ) z) z₀ := by
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn
    (fun z hz => ((hH z hz).deriv.continuousAt).continuousWithinAt)).isBounded.exists_norm_le
  have hDeriv : ∀ z∈K, ‖deriv H z‖≤B := fun z hz => hB _ ⟨z,hz,rfl⟩
  have hDiff : ∀ z∈K, DifferentiableAt ℂ H z := fun z hz => (hH z hz).differentiableAt
  have hCont : ContinuousOn (fun s:ℝ => H (s:ℂ)) (Icc a b) := by
    intro s hs
    exact ((hH _ (hSeg s hs)).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hInt : IntegrableOn (fun s:ℝ => H (s:ℂ)) (Ioc a b) :=
    hCont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hFin : IsFiniteMeasure (volume.restrict (Ioc a b)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let _ := hFin
  apply continuousAt_of_dominated (bound := fun _ => B)
  · apply Eventually.of_forall
    intro z
    exact (hInt.1.aemeasurable.sub aemeasurable_const |>.div
      ((Complex.continuous_ofReal.sub continuous_const).measurable.aemeasurable)).aestronglyMeasurable.congr
        (ae_segment_dslope_eq H z a b).symm
  · filter_upwards [mem_interior_iff_mem_nhds.mp hz₀] with z hzK
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have hsK : (s:ℂ)∈K := hSeg s (Ioc_subset_Icc_self hs)
    by_cases h : z=(s:ℂ)
    · rw [h,dslope_same]
      exact hDeriv _ hsK
    · have hb := hConv.norm_image_sub_le_of_norm_deriv_le hDiff hDeriv hsK hzK
      rw [dslope_of_ne _ h,slope,norm_smul,vsub_eq_sub,norm_inv,← div_eq_inv_mul]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mpr hb
  · exact integrable_const B
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have hsK : (s:ℂ)∈K := hSeg s (Ioc_subset_Icc_self hs)
    have hzK : z₀∈K := interior_subset hz₀
    by_cases h : z₀=(s:ℂ)
    · rw [h]
      exact continuousAt_dslope_same.mpr (hDiff _ hsK)
    · exact (continuousAt_dslope_of_ne h).mpr (hDiff _ hzK).continuousAt

/-- A uniform norm bound for the regular divided-difference part. -/
theorem norm_segment_dslope_integral_le
    {a b M : ℝ} (hab : a≤b) {H : ℂ → ℂ} {K : Set ℂ}
    (hConv : Convex ℝ K) (hDiff : ∀ z∈K, DifferentiableAt ℂ H z)
    (hDeriv : ∀ z∈K, ‖deriv H z‖≤M)
    (hSeg : ∀ s∈Icc a b, (s:ℂ)∈K) {z : ℂ} (hz : z∈K) :
    ‖∫ s:ℝ in Ioc a b, dslope H (s:ℂ) z‖ ≤ (b-a)*M := by
  have hBound : ∀ s∈Ioc a b, ‖dslope H (s:ℂ) z‖≤M := by
    intro s hs
    have hsK := hSeg s (Ioc_subset_Icc_self hs)
    by_cases h : z=(s:ℂ)
    · rw [h,dslope_same]; exact hDeriv _ hsK
    · have hb := hConv.norm_image_sub_le_of_norm_deriv_le hDiff hDeriv hsK hz
      rw [dslope_of_ne _ h,slope,norm_smul,vsub_eq_sub,norm_inv,← div_eq_inv_mul]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mpr hb
  calc
    _ ≤ ∫ s:ℝ in Ioc a b, ‖dslope H (s:ℂ) z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _s:ℝ in Ioc a b, M := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const M)
      exact (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (fun s hs => hBound s hs)
    _ = (b-a)*M := by simp [sub_nonneg.mpr hab,smul_eq_mul,mul_comm]

/-- The elementary finite-segment kernel is an exact logarithm difference. -/
theorem integral_segment_inv_sub_eq_log {a b : ℝ} (hab : a≤b) {z : ℂ}
    (hz : z.im≠0) :
    (∫ s:ℝ in Ioc a b, ((s:ℂ)-z)⁻¹)=Complex.log ((b:ℂ)-z)-Complex.log ((a:ℂ)-z) := by
  have hs (s:ℝ) : (s:ℂ)-z∈Complex.slitPlane := Or.inr (by simpa using neg_ne_zero.mpr hz)
  have hD (s:ℝ) : HasDerivAt (fun y:ℝ => Complex.log ((y:ℂ)-z)) ((s:ℂ)-z)⁻¹ s := by
    simpa only [sub_eq_add_neg] using
      ((Complex.hasDerivAt_log (hs s)).comp_add_const (s:ℂ) (-z)).comp_ofReal
  have hI : IntervalIntegrable (fun s:ℝ => ((s:ℂ)-z)⁻¹) volume a b :=
    ((Complex.continuous_ofReal.sub continuous_const).inv₀ (fun s => Complex.slitPlane_ne_zero (hs s))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun s _ => (hD s).continuousAt.continuousWithinAt) (fun s _ => hD s) hI

/-- Exact analytic subtraction over the whole finite segment. -/
theorem realSegmentCauchy_eq_dslope_add_log
    {a b : ℝ} (hab : a≤b) {H : ℂ → ℂ}
    (hH : ContinuousOn (fun s:ℝ => H (s:ℂ)) (Icc a b)) {z : ℂ} (hz : z.im≠0) :
    realSegmentCauchy a b (fun s => H (s:ℂ)) z =
      ((∫ s:ℝ in Ioc a b, dslope H (s:ℂ) z) +
        H z*(Complex.log ((b:ℂ)-z)-Complex.log ((a:ℂ)-z)))/(2*(Real.pi:ℂ)*I) := by
  have hInv : Continuous (fun s:ℝ => ((s:ℂ)-z)⁻¹) :=
    (Complex.continuous_ofReal.sub continuous_const).inv₀ (fun s => by
      intro hs
      change (s:ℂ)-z=0 at hs
      have hi := congrArg Complex.im hs
      simp only [Complex.sub_im,Complex.ofReal_im,Complex.zero_im,zero_sub] at hi
      exact hz (neg_eq_zero.mp hi))
  have hV : IntegrableOn (fun s:ℝ => ((s:ℂ)-z)⁻¹) (Ioc a b) :=
    hInv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hW : IntegrableOn (fun s:ℝ => H (s:ℂ)/((s:ℂ)-z)) (Ioc a b) :=
    (hH.mul hInv.continuousOn).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hD : IntegrableOn (fun s:ℝ => dslope H (s:ℂ) z) (Ioc a b) := by
    apply Integrable.congr (hW.sub (hV.const_mul (H z)))
    filter_upwards [ae_segment_dslope_eq H z a b] with s hs
    change H (s:ℂ)/((s:ℂ)-z)-H z*((s:ℂ)-z)⁻¹=dslope H (s:ℂ) z
    rw [hs]
    ring
  unfold realSegmentCauchy
  congr 1
  rw [← integral_segment_inv_sub_eq_log hab hz,← integral_const_mul,← integral_add hD (hV.const_mul (H z))]
  apply integral_congr_ae
  filter_upwards [ae_segment_dslope_eq H z a b] with s hs
  change H (s:ℂ)/((s:ℂ)-z)=dslope H (s:ℂ) z+H z*((s:ℂ)-z)⁻¹
  rw [hs]
  ring

/-- A global elementary bound for the principal complex logarithm. -/
theorem norm_segment_complex_log_le (z:ℂ) : ‖Complex.log z‖≤|Real.log ‖z‖|+Real.pi := by
  rw [Complex.log]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp [Complex.norm_real,Real.norm_eq_abs]
  · rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩

private theorem integral_segment_inv_sub_eq_log_of_slit
    {a b : ℝ} (hab : a≤b) {z : ℂ}
    (hSlit : ∀ s∈Icc a b, (s:ℂ)-z∈Complex.slitPlane) :
    (∫ s:ℝ in Ioc a b, ((s:ℂ)-z)⁻¹)=Complex.log ((b:ℂ)-z)-Complex.log ((a:ℂ)-z) := by
  have hD (s:ℝ) (hs:s∈Icc a b) :
      HasDerivAt (fun y:ℝ => Complex.log ((y:ℂ)-z)) ((s:ℂ)-z)⁻¹ s := by
    simpa only [sub_eq_add_neg] using
      ((Complex.hasDerivAt_log (hSlit s hs)).comp_add_const (s:ℂ) (-z)).comp_ofReal
  have hI : IntervalIntegrable (fun s:ℝ => ((s:ℂ)-z)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).inv₀
      (Complex.slitPlane_ne_zero (hSlit s hs))).continuousWithinAt
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    (fun s hs => hD s (Ioo_subset_Icc_self hs)) hI

private theorem integral_segment_inv_sub_eq_reverse_log_of_slit
    {a b : ℝ} (hab : a≤b) {z : ℂ}
    (hSlit : ∀ s∈Icc a b, z-(s:ℂ)∈Complex.slitPlane) :
    (∫ s:ℝ in Ioc a b, ((s:ℂ)-z)⁻¹)=Complex.log (z-(b:ℂ))-Complex.log (z-(a:ℂ)) := by
  have hD (s:ℝ) (hs:s∈Icc a b) :
      HasDerivAt (fun y:ℝ => Complex.log (z-(y:ℂ))) ((s:ℂ)-z)⁻¹ s := by
    have hh := ((Complex.hasDerivAt_log (hSlit s hs)).comp (s:ℂ)
      ((hasDerivAt_id (s:ℂ)).const_sub z)).comp_ofReal
    have he : (z-(s:ℂ))⁻¹*(-1)=((s:ℂ)-z)⁻¹ := by
      rw [mul_neg_one,← inv_neg]
      congr 1
      ring
    simpa only [Function.comp_def,he] using hh
  have hI : IntervalIntegrable (fun s:ℝ => ((s:ℂ)-z)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro s hs
    rw [uIcc_of_le hab] at hs
    have hn : (s:ℂ)-z≠0 := sub_ne_zero.mpr (sub_ne_zero.mp (Complex.slitPlane_ne_zero (hSlit s hs))).symm
    exact ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).inv₀ hn).continuousWithinAt
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    (fun s hs => hD s (Ioo_subset_Icc_self hs)) hI

/-- Off-segment kernel bound valid for every approach, including real approaches
outside the two endpoints. No angle or transverse-distance condition is used. -/
theorem norm_integral_segment_inv_sub_le_logs
    {a b : ℝ} (hab : a≤b) {z : ℂ}
    (hz : ∀ s∈Icc a b, z≠(s:ℂ)) :
    ‖∫ s:ℝ in Ioc a b, ((s:ℂ)-z)⁻¹‖ ≤
      |Real.log ‖(b:ℂ)-z‖|+|Real.log ‖(a:ℂ)-z‖|+2*Real.pi := by
  by_cases hi : z.im≠0
  · rw [integral_segment_inv_sub_eq_log hab hi]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_segment_complex_log_le _) (norm_segment_complex_log_le _)).trans_eq (by ring))
  · have hi0 : z.im=0 := not_ne_iff.mp hi
    have hreal : z=(z.re:ℂ) := Complex.ext (by simp) (by simp [hi0])
    have hOut : z.re<a ∨ b<z.re := by
      by_contra h
      push Not at h
      exact hz z.re ⟨h.1,h.2⟩ hreal
    rcases hOut with hleft | hright
    · have hs : ∀ s∈Icc a b, (s:ℂ)-z∈Complex.slitPlane := by
        intro s hs
        apply Or.inl
        simp only [Complex.sub_re,Complex.ofReal_re]
        linarith [hs.1]
      rw [integral_segment_inv_sub_eq_log_of_slit hab hs]
      exact (norm_sub_le _ _).trans ((add_le_add (norm_segment_complex_log_le _) (norm_segment_complex_log_le _)).trans_eq (by ring))
    · have hs : ∀ s∈Icc a b, z-(s:ℂ)∈Complex.slitPlane := by
        intro s hs
        apply Or.inl
        simp only [Complex.sub_re,Complex.ofReal_re]
        linarith [hs.2]
      rw [integral_segment_inv_sub_eq_reverse_log_of_slit hab hs]
      have hb := norm_segment_complex_log_le (z-(b:ℂ))
      have ha := norm_segment_complex_log_le (z-(a:ℂ))
      rw [norm_sub_rev] at hb ha
      exact (norm_sub_le _ _).trans ((add_le_add hb ha).trans_eq (by ring))

/-- The exact whole-segment regularization holds everywhere off the segment. -/
theorem realSegmentCauchy_eq_dslope_add_kernel
    {a b : ℝ} {H : ℂ → ℂ}
    (hH : ContinuousOn (fun s:ℝ => H (s:ℂ)) (Icc a b)) {z : ℂ}
    (hz : ∀ s∈Icc a b, z≠(s:ℂ)) :
    realSegmentCauchy a b (fun s => H (s:ℂ)) z =
      ((∫ s:ℝ in Ioc a b, dslope H (s:ℂ) z) +
        H z*(∫ s:ℝ in Ioc a b, ((s:ℂ)-z)⁻¹))/(2*(Real.pi:ℂ)*I) := by
  have hInv : ContinuousOn (fun s:ℝ => ((s:ℂ)-z)⁻¹) (Icc a b) := by
    intro s hs
    exact ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).inv₀
      (sub_ne_zero.mpr (hz s hs).symm)).continuousWithinAt
  have hV : IntegrableOn (fun s:ℝ => ((s:ℂ)-z)⁻¹) (Ioc a b) :=
    hInv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hW : IntegrableOn (fun s:ℝ => H (s:ℂ)/((s:ℂ)-z)) (Ioc a b) :=
    (hH.mul hInv).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hD : IntegrableOn (fun s:ℝ => dslope H (s:ℂ) z) (Ioc a b) := by
    apply Integrable.congr (hW.sub (hV.const_mul (H z)))
    filter_upwards [ae_segment_dslope_eq H z a b] with s hs
    change H (s:ℂ)/((s:ℂ)-z)-H z*((s:ℂ)-z)⁻¹=dslope H (s:ℂ) z
    rw [hs]
    ring
  unfold realSegmentCauchy
  congr 1
  rw [← integral_const_mul,← integral_add hD (hV.const_mul (H z))]
  apply integral_congr_ae
  filter_upwards [ae_segment_dslope_eq H z a b] with s hs
  change H (s:ℂ)/((s:ℂ)-z)=dslope H (s:ℂ) z+H z*((s:ℂ)-z)⁻¹
  rw [hs]
  ring

/-- Quantitative logarithmic endpoint growth for an analytic density on a
compact convex neighborhood of a closed finite segment. -/
theorem norm_realSegmentCauchy_le_endpoint_logs
    {a b M B : ℝ} (hab : a≤b) (hB : 0≤B) {H : ℂ → ℂ} {K : Set ℂ}
    (hConv : Convex ℝ K) (hDiff : ∀ z∈K, DifferentiableAt ℂ H z)
    (hDeriv : ∀ z∈K, ‖deriv H z‖≤M) (hBound : ∀ z∈K, ‖H z‖≤B)
    (hSeg : ∀ s∈Icc a b, (s:ℂ)∈K) {z : ℂ} (hzK : z∈K)
    (hz : ∀ s∈Icc a b, z≠(s:ℂ)) :
    ‖realSegmentCauchy a b (fun s => H (s:ℂ)) z‖ ≤
      ((b-a)*M+B*(|Real.log ‖(b:ℂ)-z‖|+|Real.log ‖(a:ℂ)-z‖|+2*Real.pi))/(2*Real.pi) := by
  have hCont : ContinuousOn (fun s:ℝ => H (s:ℂ)) (Icc a b) := by
    intro s hs
    exact ((hDiff _ (hSeg s hs)).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  rw [realSegmentCauchy_eq_dslope_add_kernel hCont hz,norm_div]
  have hDen : ‖(2:ℂ)*(Real.pi:ℂ)*I‖=2*Real.pi := by simp
  rw [hDen]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ‖∫ s:ℝ in Ioc a b, dslope H (s:ℂ) z‖+
        ‖H z*(∫ s:ℝ in Ioc a b, ((s:ℂ)-z)⁻¹)‖ := norm_add_le _ _
    _ ≤ (b-a)*M+B*(|Real.log ‖(b:ℂ)-z‖|+|Real.log ‖(a:ℂ)-z‖|+2*Real.pi) := by
      apply add_le_add (norm_segment_dslope_integral_le hab hConv hDiff hDeriv hSeg hzK)
      rw [norm_mul]
      exact mul_le_mul (hBound z hzK) (norm_integral_segment_inv_sub_le_logs hab hz) (norm_nonneg _) hB

/-- Logarithmic growth at a finite set of endpoints is weaker than a simple
pole, for full approaches in any set avoiding the chosen endpoint. -/
theorem isLittleO_inv_sub_of_endpoint_log_bound
    {F : ℂ → ℂ} {S : Set ℂ} {p q : ℂ} (hpq : p≠q)
    (hS : ∀ z∈S, z≠p) {A B : ℝ}
    (hBound : ∀ᶠ z in 𝓝[S] p,
      ‖F z‖≤A+B*(|Real.log ‖z-p‖|+|Real.log ‖z-q‖|)) :
    F =o[𝓝[S] p] (fun z => (z-p)⁻¹) := by
  let r (z:ℂ) : ℝ := ‖z-p‖
  have hr : Tendsto r (𝓝[S] p) (𝓝 (0:ℝ)) := by
    have hc : ContinuousAt (fun z:ℂ => ‖z-p‖) p := by fun_prop
    simpa only [r,sub_self,norm_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hrpos : Tendsto r (𝓝[S] p) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hr,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hS z hz))
  have hSelf : Tendsto (fun z => r z*|Real.log (r z)|) (𝓝[S] p) (𝓝 (0:ℝ)) := by
    have h := ((tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp hrpos).abs
    simpa only [Function.comp_apply,Real.rpow_one,abs_mul,abs_norm,mul_comm,r,abs_zero] using h
  have hOther : Tendsto (fun z => |Real.log ‖z-q‖|) (𝓝[S] p) (𝓝 |Real.log ‖p-q‖|) :=
    ((((continuous_id.sub continuous_const).norm.continuousAt).log
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hpq))).abs).tendsto.mono_left nhdsWithin_le_nhds
  have hUpper : Tendsto (fun z => A*r z+B*(r z*|Real.log (r z)|+r z*|Real.log ‖z-q‖|))
      (𝓝[S] p) (𝓝 (0:ℝ)) := by
    simpa only [mul_zero,zero_mul,add_zero] using (hr.const_mul A).add
      ((hSelf.add (hr.mul hOther)).const_mul B)
  have hNorm : Tendsto (fun z => r z*‖F z‖) (𝓝[S] p) (𝓝 (0:ℝ)) := by
    apply squeeze_zero' (Eventually.of_forall (fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))) _ hUpper
    filter_upwards [hBound] with z hz
    exact (mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans_eq (by dsimp [r]; ring)
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    convert hNorm using 1
    ext z
    simp only [div_inv_eq_mul,norm_mul,r,mul_comm]
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact fun h => False.elim ((inv_ne_zero (sub_ne_zero.mpr (hS z hz))) h)

/-- Whole-segment analyticity gives the endpoint growth needed for finite
vertex removability: the Cauchy transform is `o(1/dist)` at both endpoints. -/
theorem realSegmentCauchy_isLittleO_endpoints
    {a b : ℝ} (hab : a<b) {H : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hH : AnalyticOnNhd ℂ H K)
    (hSeg : ∀ s∈Icc a b, (s:ℂ)∈interior K) :
    (realSegmentCauchy a b (fun s => H (s:ℂ)) =o[𝓝[{z:ℂ | ∀ s∈Icc a b, z≠(s:ℂ)}] (a:ℂ)]
      (fun z => (z-(a:ℂ))⁻¹)) ∧
    (realSegmentCauchy a b (fun s => H (s:ℂ)) =o[𝓝[{z:ℂ | ∀ s∈Icc a b, z≠(s:ℂ)}] (b:ℂ)]
      (fun z => (z-(b:ℂ))⁻¹)) := by
  obtain ⟨B,hB⟩ := (hK.image_of_continuousOn (fun z hz => (hH z hz).continuousAt.continuousWithinAt)).isBounded.exists_norm_le
  obtain ⟨M,hM⟩ := (hK.image_of_continuousOn (fun z hz => (hH z hz).deriv.continuousAt.continuousWithinAt)).isBounded.exists_norm_le
  let B' := |B|+1
  have hB' : 0≤B' := by dsimp [B']; positivity
  have hBound : ∀ z∈K, ‖H z‖≤B' := fun z hz =>
    (hB _ ⟨z,hz,rfl⟩).trans (by dsimp [B']; linarith [le_abs_self B])
  have hDeriv : ∀ z∈K, ‖deriv H z‖≤M := fun z hz => hM _ ⟨z,hz,rfl⟩
  have hS : ∀ s∈Icc a b, (s:ℂ)∈K := fun s hs => interior_subset (hSeg s hs)
  have habC : (a:ℂ)≠(b:ℂ) := by
    intro h
    exact hab.ne (by exact_mod_cast h)
  have hEndpoints : (a:ℂ)∈interior K ∧ (b:ℂ)∈interior K :=
    ⟨hSeg a ⟨le_rfl,hab.le⟩,hSeg b ⟨hab.le,le_rfl⟩⟩
  have hEst {p:ℂ} (hp:p∈interior K) : ∀ᶠ z in 𝓝[{z:ℂ | ∀ s∈Icc a b, z≠(s:ℂ)}] p,
      ‖realSegmentCauchy a b (fun s => H (s:ℂ)) z‖ ≤
        (((b-a)*M+2*Real.pi*B')/(2*Real.pi)) +
          (B'/(2*Real.pi))*(|Real.log ‖z-(a:ℂ)‖|+|Real.log ‖z-(b:ℂ)‖|) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hp)] with z hz hzK
    exact (norm_realSegmentCauchy_le_endpoint_logs hab.le hB' hConv
      (fun z hz => (hH z hz).differentiableAt) hDeriv hBound hS hzK hz).trans_eq
        (by rw [norm_sub_rev (b:ℂ) z,norm_sub_rev (a:ℂ) z]; ring)
  constructor
  · apply isLittleO_inv_sub_of_endpoint_log_bound
      (S := {z:ℂ | ∀ s∈Icc a b, z≠(s:ℂ)}) habC
      (fun z hz => hz a ⟨le_rfl,hab.le⟩)
    exact hEst hEndpoints.1
  · apply isLittleO_inv_sub_of_endpoint_log_bound
      (S := {z:ℂ | ∀ s∈Icc a b, z≠(s:ℂ)}) habC.symm
      (fun z hz => hz b ⟨hab.le,le_rfl⟩)
    simpa only [add_comm] using hEst hEndpoints.2

/-- Full one-sided logarithmic kernel limits at every interior segment point. -/
theorem realSegment_log_difference_ordinary_traces
    {a b x : ℝ} (hax : a<x) (hxb : x<b) :
    let F := fun z:ℂ => Complex.log ((b:ℂ)-z)-Complex.log ((a:ℂ)-z)
    let l : ℂ := ((Real.log (b-x)-Real.log (x-a):ℝ):ℂ)
    Tendsto F (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝 (l+(Real.pi:ℂ)*I)) ∧
    Tendsto F (𝓝[{z:ℂ | z.im<0}] (x:ℂ)) (𝓝 (l-(Real.pi:ℂ)*I)) := by
  dsimp only
  let p : ℂ := (a:ℂ)-(x:ℂ)
  have hpRe : p.re<0 := by change a-x<0; linarith
  have hpIm : p.im=0 := by simp [p]
  have hpNorm : ‖p‖=x-a := by
    dsimp only [p]
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hax)]
    ring
  have hPlus : ContinuousAt (fun z:ℂ => Complex.log ((b:ℂ)-z)) (x:ℂ) := by
    apply (continuousAt_clog (Or.inl (by simp only [Complex.sub_re,Complex.ofReal_re]; linarith : 0<((b:ℂ)-(x:ℂ)).re))).comp
    exact (continuous_const.sub continuous_id).continuousAt
  have hPlusVal : Complex.log ((b:ℂ)-(x:ℂ))=(Real.log (b-x):ℂ) := by
    rw [← Complex.ofReal_sub,← Complex.ofReal_log (sub_pos.mpr hxb).le]
  have hShiftU : Tendsto (fun z:ℂ => (a:ℂ)-z)
      (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝[{z:ℂ | z.im<0}] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub] using neg_neg_of_pos hz
  have hShiftL : Tendsto (fun z:ℂ => (a:ℂ)-z)
      (𝓝[{z:ℂ | z.im<0}] (x:ℂ)) (𝓝[{z:ℂ | 0≤z.im}] p) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.sub continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa only [Complex.sub_im,Complex.ofReal_im,zero_sub] using (neg_pos.mpr hz).le
  have hMinusU := (Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero hpRe hpIm).comp hShiftU
  have hMinusL := (Complex.tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero hpRe hpIm).comp hShiftL
  rw [hpNorm] at hMinusU hMinusL
  have hPlusT := hPlus.tendsto
  rw [hPlusVal] at hPlusT
  have hu : ((Real.log (b-x)-Real.log (x-a):ℝ):ℂ)+(Real.pi:ℂ)*I =
      (Real.log (b-x):ℂ)-((Real.log (x-a):ℂ)-(Real.pi:ℂ)*I) := by push_cast; ring
  have hl : ((Real.log (b-x)-Real.log (x-a):ℝ):ℂ)-(Real.pi:ℂ)*I =
      (Real.log (b-x):ℂ)-((Real.log (x-a):ℂ)+(Real.pi:ℂ)*I) := by push_cast; ring
  constructor
  · rw [hu]
    simpa only [Function.comp_apply] using (hPlusT.mono_left nhdsWithin_le_nhds).sub hMinusU
  · rw [hl]
    simpa only [Function.comp_apply] using (hPlusT.mono_left nhdsWithin_le_nhds).sub hMinusL

/-- Ordinary full-side Plemelj traces for an arbitrary finite real segment,
with an analytic density across a compact convex neighborhood of the piece. -/
theorem realSegmentCauchy_ordinary_traces
    {a b x : ℝ} (hx : x∈Ioo a b) {H : ℂ → ℂ} {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K) (hH : AnalyticOnNhd ℂ H K)
    (hSeg : ∀ s∈Icc a b, (s:ℂ)∈K) (hxK : (x:ℂ)∈interior K) :
    ∃ U L : ℂ,
      Tendsto (realSegmentCauchy a b (fun s => H (s:ℂ))) (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝 U) ∧
      Tendsto (realSegmentCauchy a b (fun s => H (s:ℂ))) (𝓝[{z:ℂ | z.im<0}] (x:ℂ)) (𝓝 L) ∧
      U-L=H (x:ℂ) := by
  let D (z:ℂ) := ∫ s:ℝ in Ioc a b, dslope H (s:ℂ) z
  let l : ℂ := ((Real.log (b-x)-Real.log (x-a):ℝ):ℂ)
  let c : ℂ := 2*(Real.pi:ℂ)*I
  have hc : c≠0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hD : ContinuousAt D (x:ℂ) := continuousAt_segment_dslope_integral hK hConv hH hSeg hxK
  have hHc := (hH _ (interior_subset hxK)).continuousAt
  have hCont : ContinuousOn (fun s:ℝ => H (s:ℂ)) (Icc a b) := by
    intro s hs
    exact ((hH _ (hSeg s hs)).continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨hLogU,hLogL⟩ := realSegment_log_difference_ordinary_traces hx.1 hx.2
  let U := (D (x:ℂ)+H (x:ℂ)*(l+(Real.pi:ℂ)*I))/c
  let L := (D (x:ℂ)+H (x:ℂ)*(l-(Real.pi:ℂ)*I))/c
  refine ⟨U,L,?_,?_,?_⟩
  · apply (((hD.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hHc.tendsto.mono_left nhdsWithin_le_nhds).mul hLogU)).div_const c).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (realSegmentCauchy_eq_dslope_add_log (hx.1.le.trans hx.2.le) hCont (ne_of_gt hz)).symm
  · apply (((hD.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hHc.tendsto.mono_left nhdsWithin_le_nhds).mul hLogL)).div_const c).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (realSegmentCauchy_eq_dslope_add_log (hx.1.le.trans hx.2.le) hCont (ne_of_lt hz)).symm
  · dsimp [U,L,c]
    field_simp
    ring

/-- Physical Cauchy integral on a complex affine straight segment, including
its tangent factor. The real parameter is oriented from `a` to `b`. -/
def affineSegmentCauchy (p d:ℂ) (a b:ℝ) (f:ℝ → ℂ) (z:ℂ) : ℂ :=
  (∫ s:ℝ in Ioc a b, d*f s/(p+d*(s:ℂ)-z))/(2*(Real.pi:ℂ)*I)

/-- Exact cancellation of the tangent under the affine coordinate change. -/
theorem affineSegmentCauchy_eq_realSegmentCauchy
    (p:ℂ) {d:ℂ} (hd:d≠0) (a b:ℝ) (f:ℝ → ℂ) (z:ℂ) :
    affineSegmentCauchy p d a b f z=realSegmentCauchy a b f ((z-p)/d) := by
  unfold affineSegmentCauchy realSegmentCauchy
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun s => by
    have he : p+d*(s:ℂ)-z=d*((s:ℂ)-(z-p)/d) := by field_simp; ring
    dsimp only
    rw [he]
    exact mul_div_mul_left (f s) ((s:ℂ)-(z-p)/d) hd)

/-- Strict left and right sides in the oriented affine segment coordinate. -/
def affineSegmentSide (p d:ℂ) (upper:Bool) : Set ℂ :=
  if upper then {z | 0<((z-p)/d).im} else {z | ((z-p)/d).im<0}

/-- Full affine-side approaches map to full real-side approaches. -/
theorem tendsto_affineSegmentCoordinate_side (p:ℂ) {d:ℂ} (hd:d≠0) (x:ℝ) (upper:Bool) :
    Tendsto (fun z:ℂ => (z-p)/d) (𝓝[affineSegmentSide p d upper] (p+d*(x:ℂ)))
      (𝓝[if upper then {z:ℂ | 0<z.im} else {z:ℂ | z.im<0}] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun z:ℂ => (z-p)/d) := by fun_prop
    have h := hc.continuousAt.tendsto (x := p+d*(x:ℂ))
    have he : (p+d*(x:ℂ)-p)/d=(x:ℂ) := by field_simp; ring
    rw [he] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    cases upper <;> exact hz

/-- Ordinary full-side Plemelj traces on any nondegenerate complex affine
segment. The tangent factor in the actual integral is included exactly. -/
theorem affineSegmentCauchy_ordinary_traces
    (p:ℂ) {d:ℂ} (hd:d≠0) {a b x:ℝ} (hx:x∈Ioo a b)
    {H:ℂ → ℂ} {K:Set ℂ} (hK:IsCompact K) (hConv:Convex ℝ K)
    (hH:AnalyticOnNhd ℂ H K) (hSeg:∀ s∈Icc a b,(s:ℂ)∈K)
    (hxK:(x:ℂ)∈interior K) :
    ∃ U L:ℂ,
      Tendsto (affineSegmentCauchy p d a b (fun s => H (s:ℂ)))
        (𝓝[affineSegmentSide p d true] (p+d*(x:ℂ))) (𝓝 U) ∧
      Tendsto (affineSegmentCauchy p d a b (fun s => H (s:ℂ)))
        (𝓝[affineSegmentSide p d false] (p+d*(x:ℂ))) (𝓝 L) ∧ U-L=H (x:ℂ) := by
  obtain ⟨U,L,hU,hL,hJ⟩ := realSegmentCauchy_ordinary_traces hx hK hConv hH hSeg hxK
  refine ⟨U,L,?_,?_,hJ⟩
  · apply (hU.comp (tendsto_affineSegmentCoordinate_side p hd x true)).congr'
    exact Eventually.of_forall (fun z => (affineSegmentCauchy_eq_realSegmentCauchy p hd a b _ z).symm)
  · apply (hL.comp (tendsto_affineSegmentCoordinate_side p hd x false)).congr'
    exact Eventually.of_forall (fun z => (affineSegmentCauchy_eq_realSegmentCauchy p hd a b _ z).symm)

/-- The complement of a closed affine segment. -/
def affineSegmentDomain (p d:ℂ) (a b:ℝ) : Set ℂ :=
  {z | ∀ s∈Icc a b,z≠p+d*(s:ℂ)}

private theorem affine_coordinate_eq_iff (p:ℂ) {d:ℂ} (hd:d≠0) (z:ℂ) (s:ℝ) :
    (z-p)/d=(s:ℂ) ↔ z=p+d*(s:ℂ) := by
  rw [div_eq_iff hd]
  constructor <;> intro h <;> linear_combination h

/-- Full off-segment endpoint approaches transport through the affine map. -/
theorem tendsto_affineSegmentCoordinate_domain (p:ℂ) {d:ℂ} (hd:d≠0) (a b x:ℝ) :
    Tendsto (fun z:ℂ => (z-p)/d) (𝓝[affineSegmentDomain p d a b] (p+d*(x:ℂ)))
      (𝓝[{z:ℂ | ∀ s∈Icc a b,z≠(s:ℂ)}] (x:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc : Continuous (fun z:ℂ => (z-p)/d) := by fun_prop
    have h := hc.continuousAt.tendsto (x := p+d*(x:ℂ))
    have he : (p+d*(x:ℂ)-p)/d=(x:ℂ) := by field_simp; ring
    rw [he] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    intro s hs he
    exact hz s hs ((affine_coordinate_eq_iff p hd z s).mp he)

/-- Both physical affine endpoints have growth weaker than a simple pole,
with full approaches throughout the complement of the closed segment. -/
theorem affineSegmentCauchy_isLittleO_endpoints
    (p:ℂ) {d:ℂ} (hd:d≠0) {a b:ℝ} (hab:a<b) {H:ℂ → ℂ} {K:Set ℂ}
    (hK:IsCompact K) (hConv:Convex ℝ K) (hH:AnalyticOnNhd ℂ H K)
    (hSeg:∀ s∈Icc a b,(s:ℂ)∈interior K) :
    (affineSegmentCauchy p d a b (fun s => H (s:ℂ)) =o[𝓝[affineSegmentDomain p d a b] (p+d*(a:ℂ))]
      (fun z => (z-(p+d*(a:ℂ)))⁻¹)) ∧
    (affineSegmentCauchy p d a b (fun s => H (s:ℂ)) =o[𝓝[affineSegmentDomain p d a b] (p+d*(b:ℂ))]
      (fun z => (z-(p+d*(b:ℂ)))⁻¹)) := by
  obtain ⟨hA,hB⟩ := realSegmentCauchy_isLittleO_endpoints hab hK hConv hH hSeg
  have hTransport (x:ℝ)
      (h:realSegmentCauchy a b (fun s => H (s:ℂ)) =o[𝓝[{z:ℂ | ∀ s∈Icc a b,z≠(s:ℂ)}] (x:ℂ)]
        (fun z => (z-(x:ℂ))⁻¹)) :
      affineSegmentCauchy p d a b (fun s => H (s:ℂ)) =o[𝓝[affineSegmentDomain p d a b] (p+d*(x:ℂ))]
        (fun z => (z-(p+d*(x:ℂ)))⁻¹) := by
    have ht := h.comp_tendsto (tendsto_affineSegmentCoordinate_domain p hd a b x)
    have he (z:ℂ) : ((z-p)/d-(x:ℂ))⁻¹=d*(z-(p+d*(x:ℂ)))⁻¹ := by
      have he' : (z-p)/d-(x:ℂ)=(z-(p+d*(x:ℂ)))/d := by field_simp; ring
      rw [he',inv_div]
      rfl
    have ht' : affineSegmentCauchy p d a b (fun s => H (s:ℂ)) =o[𝓝[affineSegmentDomain p d a b] (p+d*(x:ℂ))]
        (fun z => d*(z-(p+d*(x:ℂ)))⁻¹) := by
      exact (ht.congr_left (fun z => (affineSegmentCauchy_eq_realSegmentCauchy p hd a b _ z).symm)).congr_right he
    exact ht'.trans_isBigO ((Asymptotics.isBigO_refl (fun z:ℂ => (z-(p+d*(x:ℂ)))⁻¹) _).const_mul_left d)
  exact ⟨hTransport a hA,hTransport b hB⟩

/-- A norm limit in `Lp` agrees almost everywhere with any ordinary almost-
everywhere pointwise limit of the same evaluation family along the same
countably generated nontrivial filter. The ordinary target need not be
measurable. Representatives are compared only along a countable subsequence. -/
theorem ae_eq_of_Lp_tendsto_and_ordinary_tendsto
    {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ENNReal} [Fact (1≤p)] {l : Filter ι}
    [NeBot l] [IsCountablyGenerated l]
    {f : ι → Lp E p μ} {F : ι → α → E} {u : Lp E p μ} {g : α → E}
    (hLp : Tendsto f l (𝓝 u))
    (hRep : ∀ i, F i =ᵐ[μ] (f i : α → E))
    (hOrdinary : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (g x))) :
    g =ᵐ[μ] (u : α → E) := by
  obtain ⟨s,hs,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae'
  have hRepSeq : ∀ᵐ x ∂μ, ∀ n:ℕ, F (s n) x=(f (s n):α → E) x :=
    ae_all_iff.mpr (fun n => hRep (s n))
  filter_upwards [hOrdinary,hAe,hRepSeq] with x hOrd hLimit hRep
  exact tendsto_nhds_unique (hOrd.comp hs)
    (hLimit.congr' (Eventually.of_forall (fun n => (hRep n).symm)))

/-- Analyticity at every point of a closed real segment automatically supplies
the compact convex neighborhood used in the quantitative subtraction proofs. -/
theorem exists_convex_analytic_neighborhood_realSegment
    {a b:ℝ} {H:ℂ → ℂ}
    (hH:∀ s∈Icc a b, AnalyticAt ℂ H (s:ℂ)) :
    ∃ K:Set ℂ, IsCompact K ∧ Convex ℝ K ∧ AnalyticOnNhd ℂ H K ∧
      ∀ s∈Icc a b, (s:ℂ)∈interior K := by
  let S:Set ℂ := Complex.ofReal '' Icc a b
  have hS:IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hConv:Convex ℝ S := by
    have h := (convex_Icc a b).linear_image Complex.ofRealCLM.toLinearMap
    simpa only [ContinuousLinearMap.coe_coe,Complex.ofRealCLM_apply] using h
  have hSub:S⊆{z:ℂ | AnalyticAt ℂ H z} := by
    rintro z ⟨s,hs,rfl⟩
    exact hH s hs
  obtain ⟨δ,hδ,hThick⟩ := hS.exists_cthickening_subset_open (isOpen_analyticAt ℂ H) hSub
  refine ⟨Metric.cthickening δ S,hS.cthickening,hConv.cthickening δ,fun z hz => hThick hz,?_⟩
  intro s hs
  exact Metric.thickening_subset_interior_cthickening δ S
    (Metric.self_subset_thickening hδ S ⟨s,hs,rfl⟩)

/-- Ordinary Plemelj traces under the natural hypothesis of analyticity at
every point of the closed piece; no convex neighborhood is an extra input. -/
theorem realSegmentCauchy_ordinary_traces_of_analytic_closedSegment
    {a b x:ℝ} (hx:x∈Ioo a b) {H:ℂ → ℂ}
    (hH:∀ s∈Icc a b, AnalyticAt ℂ H (s:ℂ)) :
    ∃ U L:ℂ,
      Tendsto (realSegmentCauchy a b (fun s => H (s:ℂ))) (𝓝[{z:ℂ | 0<z.im}] (x:ℂ)) (𝓝 U) ∧
      Tendsto (realSegmentCauchy a b (fun s => H (s:ℂ))) (𝓝[{z:ℂ | z.im<0}] (x:ℂ)) (𝓝 L) ∧ U-L=H (x:ℂ) := by
  obtain ⟨K,hK,hConv,hHK,hSeg⟩ := exists_convex_analytic_neighborhood_realSegment (H := H) hH
  exact realSegmentCauchy_ordinary_traces hx hK hConv hHK
    (fun s hs => interior_subset (hSeg s hs)) (hSeg x (Ioo_subset_Icc_self hx))

/-- Both endpoint removability estimates from analyticity along the closed piece. -/
theorem realSegmentCauchy_isLittleO_endpoints_of_analytic_closedSegment
    {a b:ℝ} (hab:a<b) {H:ℂ → ℂ}
    (hH:∀ s∈Icc a b, AnalyticAt ℂ H (s:ℂ)) :
    (realSegmentCauchy a b (fun s => H (s:ℂ)) =o[𝓝[{z:ℂ | ∀ s∈Icc a b,z≠(s:ℂ)}] (a:ℂ)]
      (fun z => (z-(a:ℂ))⁻¹)) ∧
    (realSegmentCauchy a b (fun s => H (s:ℂ)) =o[𝓝[{z:ℂ | ∀ s∈Icc a b,z≠(s:ℂ)}] (b:ℂ)]
      (fun z => (z-(b:ℂ))⁻¹)) := by
  obtain ⟨K,hK,hConv,hHK,hSeg⟩ := exists_convex_analytic_neighborhood_realSegment (H := H) hH
  exact realSegmentCauchy_isLittleO_endpoints hab hK hConv hHK hSeg

/-- Full physical affine-side traces for a density analytic along the physical
closed segment, with the exact density jump and tangent normalization. -/
theorem affineSegmentCauchy_ordinary_traces_of_analytic_density
    (p:ℂ) {d:ℂ} (hd:d≠0) {a b x:ℝ} (hx:x∈Ioo a b) {G:ℂ → ℂ}
    (hG:∀ s∈Icc a b, AnalyticAt ℂ G (p+d*(s:ℂ))) :
    ∃ U L:ℂ,
      Tendsto (affineSegmentCauchy p d a b (fun s => G (p+d*(s:ℂ))))
        (𝓝[affineSegmentSide p d true] (p+d*(x:ℂ))) (𝓝 U) ∧
      Tendsto (affineSegmentCauchy p d a b (fun s => G (p+d*(s:ℂ))))
        (𝓝[affineSegmentSide p d false] (p+d*(x:ℂ))) (𝓝 L) ∧ U-L=G (p+d*(x:ℂ)) := by
  let H:ℂ → ℂ := fun z => G (p+d*z)
  have hH:∀ s∈Icc a b, AnalyticAt ℂ H (s:ℂ) := by
    intro s hs
    have hAffine:AnalyticAt ℂ (fun z:ℂ => p+d*z) (s:ℂ) := by fun_prop
    exact AnalyticAt.comp (g := G) (f := fun z:ℂ => p+d*z) (x := (s:ℂ)) (hG s hs) hAffine
  obtain ⟨K,hK,hConv,hHK,hSeg⟩ := exists_convex_analytic_neighborhood_realSegment (H := H) hH
  exact affineSegmentCauchy_ordinary_traces (H := H) (K := K) p hd hx hK hConv hHK
    (fun s hs => interior_subset (hSeg s hs)) (hSeg x (Ioo_subset_Icc_self hx))

/-- Full off-segment `o(1/dist)` at both physical endpoints for an analytic
physical density. This is sufficient for finite-vertex removability. -/
theorem affineSegmentCauchy_isLittleO_endpoints_of_analytic_density
    (p:ℂ) {d:ℂ} (hd:d≠0) {a b:ℝ} (hab:a<b) {G:ℂ → ℂ}
    (hG:∀ s∈Icc a b, AnalyticAt ℂ G (p+d*(s:ℂ))) :
    (affineSegmentCauchy p d a b (fun s => G (p+d*(s:ℂ))) =o[𝓝[affineSegmentDomain p d a b] (p+d*(a:ℂ))]
      (fun z => (z-(p+d*(a:ℂ)))⁻¹)) ∧
    (affineSegmentCauchy p d a b (fun s => G (p+d*(s:ℂ))) =o[𝓝[affineSegmentDomain p d a b] (p+d*(b:ℂ))]
      (fun z => (z-(p+d*(b:ℂ)))⁻¹)) := by
  let H:ℂ → ℂ := fun z => G (p+d*z)
  have hH:∀ s∈Icc a b, AnalyticAt ℂ H (s:ℂ) := by
    intro s hs
    have hAffine:AnalyticAt ℂ (fun z:ℂ => p+d*z) (s:ℂ) := by fun_prop
    exact AnalyticAt.comp (g := G) (f := fun z:ℂ => p+d*z) (x := (s:ℂ)) (hG s hs) hAffine
  obtain ⟨K,hK,hConv,hHK,hSeg⟩ := exists_convex_analytic_neighborhood_realSegment (H := H) hH
  exact affineSegmentCauchy_isLittleO_endpoints (H := H) (K := K) p hd hab hK hConv hHK hSeg

/-- The representative relation is needed only eventually along the filter.
This form applies directly to Cauchy evaluations defined away from height zero. -/
theorem ae_eq_of_Lp_tendsto_and_ordinary_tendsto_eventually
    {α E ι : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {p : ENNReal} [Fact (1≤p)] {l : Filter ι}
    [NeBot l] [IsCountablyGenerated l]
    {f : ι → Lp E p μ} {F : ι → α → E} {u : Lp E p μ} {g : α → E}
    (hLp : Tendsto f l (𝓝 u))
    (hRep : ∀ᶠ i in l, F i =ᵐ[μ] (f i : α → E))
    (hOrdinary : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (g x))) :
    g =ᵐ[μ] (u : α → E) := by
  obtain ⟨s,hs,hAe⟩ := (tendstoInMeasure_of_tendsto_Lp hLp).exists_seq_tendsto_ae'
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually hRep)
  have hRepSeq : ∀ᵐ x ∂μ, ∀ n:ℕ, N≤n → F (s n) x=(f (s n):α → E) x := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn:N≤n
    · exact (hN n hn).mono (fun x hx _ => hx)
    · exact Eventually.of_forall (fun x hx => (hn hx).elim)
  filter_upwards [hOrdinary,hAe,hRepSeq] with x hOrd hLimit hRep
  exact tendsto_nhds_unique (hOrd.comp hs)
    (hLimit.congr' (eventually_atTop.mpr ⟨N,fun n hn => (hRep n hn).symm⟩))

/-- Exact compatibility of the existing `L²` finite-segment integral with the
physical affine integral, when its density has the given almost-everywhere
representative. No regularity is needed for this identity. -/
theorem finiteSegmentCauchyIntegral_eq_affine_of_ae
    (L:ℝ) (d:ℂ) (f:FiniteSegmentL2 L) {g:ℝ → ℂ}
    (hfg : (f:ℝ → ℂ) =ᵐ[volume.restrict (Ioc 0 L)] g) (z:ℂ) :
    finiteSegmentCauchyIntegral L true d f z=affineSegmentCauchy 0 d 0 L g z := by
  unfold finiteSegmentCauchyIntegral affineSegmentCauchy
  simp only [ite_true,one_mul,zero_add]
  rw [div_eq_mul_inv,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [hfg] with s hs
  rw [hs]
  ring

/-- The finite-segment `L²` positive Cauchy operator is the ordinary full upper
trace almost everywhere, whenever the latter exists. No measurability of the
ordinary trace function is required. -/
theorem finiteSegmentCauchyPlus_ae_eq_ordinary_upper_trace
    (L:ℝ) {d:ℂ} (hd:d≠0) (f:FiniteSegmentL2 L) {g:ℝ → ℂ}
    (hOrdinary : ∀ r∈Ioo (0:ℝ) L,
      Tendsto (finiteSegmentCauchyIntegral L true d f)
        (𝓝[affineSegmentSide 0 d true] (d*(r:ℂ))) (𝓝 (g r))) :
    g =ᵐ[(volume.restrict (Ioi (0:ℝ))).restrict (Iic L)]
      (finiteSegmentCauchyPlus L true f:ℝ → ℂ) := by
  apply ae_eq_of_Lp_tendsto_and_ordinary_tendsto_eventually
    (tendsto_finiteSegmentCauchyAtHeight_plus L true f)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (coeFn_finiteSegmentCauchyAtHeight_eq_integral L true hd (ne_of_gt hy) f).symm
  · rw [finiteSegmentMeasure_eq]
    have hNe : ∀ᵐ r:ℝ ∂volume, r≠L := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,ae_restrict_of_ae hNe] with r hr hrL
    have hrI : r∈Ioo (0:ℝ) L := ⟨hr.1,lt_of_le_of_ne hr.2 hrL⟩
    have hPath : Tendsto (fun y:ℝ => d*((r:ℂ)+(y:ℂ)*I)) (𝓝[>] (0:ℝ))
        (𝓝[affineSegmentSide 0 d true] (d*(r:ℂ))) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hc : Continuous (fun y:ℝ => d*((r:ℂ)+(y:ℂ)*I)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        change 0<((d*((r:ℂ)+(y:ℂ)*I)-0)/d).im
        rw [sub_zero,mul_div_cancel_left₀ _ hd]
        simpa using hy
    have h := (hOrdinary r hrI).comp hPath
    change Tendsto (fun y:ℝ => finiteSegmentCauchyIntegral L true d f (d*((r:ℂ)+(y:ℂ)*I)))
      (𝓝[>] (0:ℝ)) (𝓝 (g r)) at h
    simpa only [rayCauchyTransverseHeight,ite_true] using h

/-- The finite-segment `L²` negative Cauchy operator is the ordinary full lower
trace almost everywhere, whenever the latter exists. No measurability of the
ordinary trace function is required. -/
theorem finiteSegmentCauchyMinus_ae_eq_ordinary_lower_trace
    (L:ℝ) {d:ℂ} (hd:d≠0) (f:FiniteSegmentL2 L) {g:ℝ → ℂ}
    (hOrdinary : ∀ r∈Ioo (0:ℝ) L,
      Tendsto (finiteSegmentCauchyIntegral L true d f)
        (𝓝[affineSegmentSide 0 d false] (d*(r:ℂ))) (𝓝 (g r))) :
    g =ᵐ[(volume.restrict (Ioi (0:ℝ))).restrict (Iic L)]
      (finiteSegmentCauchyMinus L true f:ℝ → ℂ) := by
  apply ae_eq_of_Lp_tendsto_and_ordinary_tendsto_eventually
    (tendsto_finiteSegmentCauchyAtHeight_minus L true f)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (coeFn_finiteSegmentCauchyAtHeight_eq_integral L true hd (ne_of_lt hy) f).symm
  · rw [finiteSegmentMeasure_eq]
    have hNe : ∀ᵐ r:ℝ ∂volume, r≠L := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,ae_restrict_of_ae hNe] with r hr hrL
    have hrI : r∈Ioo (0:ℝ) L := ⟨hr.1,lt_of_le_of_ne hr.2 hrL⟩
    have hPath : Tendsto (fun y:ℝ => d*((r:ℂ)+(y:ℂ)*I)) (𝓝[<] (0:ℝ))
        (𝓝[affineSegmentSide 0 d false] (d*(r:ℂ))) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hc : Continuous (fun y:ℝ => d*((r:ℂ)+(y:ℂ)*I)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        change ((d*((r:ℂ)+(y:ℂ)*I)-0)/d).im<0
        rw [sub_zero,mul_div_cancel_left₀ _ hd]
        simpa using hy
    have h := (hOrdinary r hrI).comp hPath
    change Tendsto (fun y:ℝ => finiteSegmentCauchyIntegral L true d f (d*((r:ℂ)+(y:ℂ)*I)))
      (𝓝[<] (0:ℝ)) (𝓝 (g r)) at h
    simpa only [rayCauchyTransverseHeight,ite_true] using h

/-- Positive `L²` self traces for either selected segment orientation. The
positive geometric side reverses when the orientation is inward. -/
theorem finiteSegmentCauchyPlus_ae_eq_ordinary_trace
    (L:ℝ) (outward:Bool) {d:ℂ} (hd:d≠0) (f:FiniteSegmentL2 L) {g:ℝ → ℂ}
    (hOrdinary : ∀ r∈Ioo (0:ℝ) L,
      Tendsto (finiteSegmentCauchyIntegral L outward d f)
        (𝓝[affineSegmentSide 0 d outward] (d*(r:ℂ))) (𝓝 (g r))) :
    g =ᵐ[(volume.restrict (Ioi (0:ℝ))).restrict (Iic L)]
      (finiteSegmentCauchyPlus L outward f:ℝ → ℂ) := by
  apply ae_eq_of_Lp_tendsto_and_ordinary_tendsto_eventually
    (tendsto_finiteSegmentCauchyAtHeight_plus L outward f)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (coeFn_finiteSegmentCauchyAtHeight_eq_integral L outward hd (ne_of_gt hy) f).symm
  · rw [finiteSegmentMeasure_eq]
    have hNe : ∀ᵐ r:ℝ ∂volume, r≠L := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,ae_restrict_of_ae hNe] with r hr hrL
    have hrI : r∈Ioo (0:ℝ) L := ⟨hr.1,lt_of_le_of_ne hr.2 hrL⟩
    have hPath : Tendsto (fun y:ℝ => d*((r:ℂ)+(rayCauchyTransverseHeight outward y:ℂ)*I))
        (𝓝[>] (0:ℝ)) (𝓝[affineSegmentSide 0 d outward] (d*(r:ℂ))) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hc : Continuous (fun y:ℝ => d*((r:ℂ)+(rayCauchyTransverseHeight outward y:ℂ)*I)) := by
          cases outward <;> simp [rayCauchyTransverseHeight]
          all_goals fun_prop
        have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
        simpa only [rayCauchyTransverseHeight,ite_true,ite_false,ite_self,neg_zero,Complex.ofReal_zero,zero_mul,add_zero] using hh
      · filter_upwards [self_mem_nhdsWithin] with y hy
        change 0<y at hy
        cases outward
        · change ((d*((r:ℂ)+((-y:ℝ):ℂ)*I)-0)/d).im<0
          rw [sub_zero,mul_div_cancel_left₀ _ hd]
          simpa using neg_neg_of_pos hy
        · change 0<((d*((r:ℂ)+(y:ℂ)*I)-0)/d).im
          rw [sub_zero,mul_div_cancel_left₀ _ hd]
          simpa using hy
    exact (hOrdinary r hrI).comp hPath

/-- Negative `L²` self traces for either selected segment orientation. -/
theorem finiteSegmentCauchyMinus_ae_eq_ordinary_trace
    (L:ℝ) (outward:Bool) {d:ℂ} (hd:d≠0) (f:FiniteSegmentL2 L) {g:ℝ → ℂ}
    (hOrdinary : ∀ r∈Ioo (0:ℝ) L,
      Tendsto (finiteSegmentCauchyIntegral L outward d f)
        (𝓝[affineSegmentSide 0 d (!outward)] (d*(r:ℂ))) (𝓝 (g r))) :
    g =ᵐ[(volume.restrict (Ioi (0:ℝ))).restrict (Iic L)]
      (finiteSegmentCauchyMinus L outward f:ℝ → ℂ) := by
  apply ae_eq_of_Lp_tendsto_and_ordinary_tendsto_eventually
    (tendsto_finiteSegmentCauchyAtHeight_minus L outward f)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (coeFn_finiteSegmentCauchyAtHeight_eq_integral L outward hd (ne_of_lt hy) f).symm
  · rw [finiteSegmentMeasure_eq]
    have hNe : ∀ᵐ r:ℝ ∂volume, r≠L := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,ae_restrict_of_ae hNe] with r hr hrL
    have hrI : r∈Ioo (0:ℝ) L := ⟨hr.1,lt_of_le_of_ne hr.2 hrL⟩
    have hPath : Tendsto (fun y:ℝ => d*((r:ℂ)+(rayCauchyTransverseHeight outward y:ℂ)*I))
        (𝓝[<] (0:ℝ)) (𝓝[affineSegmentSide 0 d (!outward)] (d*(r:ℂ))) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · have hc : Continuous (fun y:ℝ => d*((r:ℂ)+(rayCauchyTransverseHeight outward y:ℂ)*I)) := by
          cases outward <;> simp [rayCauchyTransverseHeight]
          all_goals fun_prop
        have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Iio (0:ℝ)))
        simpa only [rayCauchyTransverseHeight,ite_true,ite_false,ite_self,neg_zero,Complex.ofReal_zero,zero_mul,add_zero] using hh
      · filter_upwards [self_mem_nhdsWithin] with y hy
        change y<0 at hy
        cases outward
        · change 0<((d*((r:ℂ)+((-y:ℝ):ℂ)*I)-0)/d).im
          rw [sub_zero,mul_div_cancel_left₀ _ hd]
          simpa using neg_pos.mpr hy
        · change ((d*((r:ℂ)+(y:ℂ)*I)-0)/d).im<0
          rw [sub_zero,mul_div_cancel_left₀ _ hd]
          simpa using hy
    exact (hOrdinary r hrI).comp hPath

end
end PainleveOrthogonalSymplectic
