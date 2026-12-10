module

public import PainleveOrthogonalSymplectic.RHAdjacentCircleSegmentRepresentatives
import all PainleveOrthogonalSymplectic.RHFiniteCircleSegmentSplice
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Integral operators between a separated straight segment and a circle.
The positive angular charts use the same cutoffs and orientations as the
adjacent circle–segment operators. -/

open Complex Filter MeasureTheory Set
open scoped ENNReal Real
open private signedHalfCircleExtension_congr from PainleveOrthogonalSymplectic.RHFiniteCircleSegmentSplice

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

private def rectangleKernel (L M : ℝ) (K : ℝ → ℝ → ℂ) (s t : ℝ) : ℂ :=
  if s ≤ L ∧ t ≤ M then K s t else 0

private theorem measurable_rectangleKernel {K : ℝ → ℝ → ℂ} (hK : Measurable (Function.uncurry K))
    (L M : ℝ) : Measurable (Function.uncurry (rectangleKernel L M K)) := by
  change Measurable (fun p : ℝ × ℝ => if p.1 ≤ L ∧ p.2 ≤ M then K p.1 p.2 else 0)
  exact Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_const)) hK measurable_const

private theorem norm_rectangleKernel_le {L M C : ℝ} {K : ℝ → ℝ → ℂ}
    (hLM : 0 ≤ L+M) (hC : 0 ≤ C)
    (hK : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, ‖K s t‖ ≤ C)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ‖rectangleKernel L M K s t‖ ≤ C*(L+M)/(s+t) := by
  unfold rectangleKernel
  split
  · next h =>
    apply (hK s ⟨hs,h.1⟩ t ⟨ht,h.2⟩).trans
    exact (le_div_iff₀ (add_pos hs ht)).mpr
      (mul_le_mul_of_nonneg_left (add_le_add h.1 h.2) hC)
  · exact norm_zero.trans_le (div_nonneg (mul_nonneg hC hLM) (add_pos hs ht).le)

private def rectangleKernelOperator {L M C : ℝ} {K : ℝ → ℝ → ℂ}
    (hLM : 0 ≤ L+M) (hC : 0 ≤ C) (hMeas : Measurable (Function.uncurry K))
    (hK : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, ‖K s t‖ ≤ C) :
    FiniteCircleChartL2 →L[ℂ] FiniteCircleChartL2 :=
  circleSegmentKernelOperator (measurable_rectangleKernel hMeas L M)
    (D := C*(L+M)) (mul_nonneg hC hLM)
    (fun _ hs _ ht => norm_rectangleKernel_le hLM hC hK hs ht)

private theorem coeFn_rectangleKernelOperator {L M C : ℝ} {K : ℝ → ℝ → ℂ}
    (hLM : 0 ≤ L+M) (hC : 0 ≤ C) (hMeas : Measurable (Function.uncurry K))
    (hK : ∀ s ∈ Ioc 0 L, ∀ t ∈ Ioc 0 M, ‖K s t‖ ≤ C) (f : FiniteCircleChartL2) :
    rectangleKernelOperator hLM hC hMeas hK f =ᵐ[rhPositiveRayMeasure]
      fun s => ∫ t, rectangleKernel L M K s t * f t ∂rhPositiveRayMeasure :=
  coeFn_circleSegmentKernelOperator _ _ _ _

/-- The clockwise circle source in one signed half-chart, where the segment
coordinates are relative to the circle center. -/
def separatedCircleToSegmentChartKernel (R σ : ℝ) (p u : ℂ) (s θ : ℝ) : ℂ :=
  let z := circleSegmentArc R 1 σ θ
  (-z) / ((2 * (Real.pi : ℂ)) * (z - (p + u*(s:ℂ))))

/-- The forward-oriented segment source evaluated on a signed half-circle. -/
def separatedSegmentToCircleChartKernel (R σ : ℝ) (p u : ℂ) (θ s : ℝ) : ℂ :=
  let z := circleSegmentArc R 1 σ θ
  u / ((2 * (Real.pi : ℂ) * I) * (p + u*(s:ℂ) - z))

private theorem norm_circleSegmentArc_one {R : ℝ} (hR : 0 ≤ R) (σ θ : ℝ) :
    ‖circleSegmentArc R 1 σ θ‖ = R := by
  rw [circleSegmentArc, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR,
    Complex.norm_exp_I_mul_ofReal, mul_one]

private theorem norm_separatedCircleToSegmentChartKernel_le {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) (σ : ℝ) (p u : ℂ) (s θ : ℝ)
    (hSep : δ ≤ ‖p + u*(s:ℂ) - circleSegmentArc R 1 σ θ‖) :
    ‖separatedCircleToSegmentChartKernel R σ p u s θ‖ ≤ R / (2*Real.pi*δ) := by
  unfold separatedCircleToSegmentChartKernel
  simp only [norm_div, norm_neg, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_circleSegmentArc_one hR]
  rw [norm_sub_rev]
  exact div_le_div_of_nonneg_left hR (by positivity) (mul_le_mul_of_nonneg_left hSep (by positivity))

private theorem norm_separatedSegmentToCircleChartKernel_le {R δ : ℝ}
    (hδ : 0 < δ) (σ : ℝ) (p : ℂ) {u : ℂ} (hu : ‖u‖ = 1) (s θ : ℝ)
    (hSep : δ ≤ ‖p + u*(s:ℂ) - circleSegmentArc R 1 σ θ‖) :
    ‖separatedSegmentToCircleChartKernel R σ p u θ s‖ ≤ 1 / (2*Real.pi*δ) := by
  unfold separatedSegmentToCircleChartKernel
  simp only [norm_div, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one, hu]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left hSep (by positivity))

private theorem measurable_separatedCircleToSegmentChartKernel (R σ : ℝ) (p u : ℂ) :
    Measurable (Function.uncurry (separatedCircleToSegmentChartKernel R σ p u)) := by
  unfold Function.uncurry separatedCircleToSegmentChartKernel circleSegmentArc
  fun_prop

private theorem measurable_separatedSegmentToCircleChartKernel (R σ : ℝ) (p u : ℂ) :
    Measurable (Function.uncurry (separatedSegmentToCircleChartKernel R σ p u)) := by
  unfold Function.uncurry separatedSegmentToCircleChartKernel circleSegmentArc
  fun_prop

private def separatedCircleToSegmentChart {R L δ : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hδ : 0 < δ)
    (σ : ℝ) (p u : ℂ) (hSep : ∀ s ∈ Ioc 0 L, ∀ z, ‖z‖ = R → δ ≤ ‖p+u*(s:ℂ)-z‖) :
    FiniteCircleChartL2 →L[ℂ] FiniteCircleChartL2 :=
  rectangleKernelOperator (L := L) (M := Real.pi) (C := R/(2*Real.pi*δ))
    (add_nonneg hL Real.pi_pos.le) (by positivity)
    (measurable_separatedCircleToSegmentChartKernel R σ p u)
    (fun s hs θ _ => norm_separatedCircleToSegmentChartKernel_le hR hδ σ p u s θ
      (hSep s hs _ (norm_circleSegmentArc_one hR σ θ)))

private def separatedSegmentToCircleChart {R L δ : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hδ : 0 < δ)
    (σ : ℝ) (p : ℂ) {u : ℂ} (hu : ‖u‖ = 1)
    (hSep : ∀ s ∈ Ioc 0 L, ∀ z, ‖z‖ = R → δ ≤ ‖p+u*(s:ℂ)-z‖) :
    FiniteCircleChartL2 →L[ℂ] FiniteCircleChartL2 :=
  rectangleKernelOperator (L := Real.pi) (M := L) (C := 1/(2*Real.pi*δ))
    (add_nonneg Real.pi_pos.le hL) (by positivity)
    (measurable_separatedSegmentToCircleChartKernel R σ p u)
    (fun θ _ s hs => norm_separatedSegmentToCircleChartKernel_le hδ σ p hu s θ
      (hSep s hs _ (norm_circleSegmentArc_one hR σ θ)))

/-- The separated clockwise circle source, decomposed in its two actual
angular half-charts and restricted to the finite segment. -/
@[no_expose] def separatedCircleToFiniteSegment {R L δ : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hδ : 0 < δ)
    (p u : ℂ) (hSep : ∀ s ∈ Ioc 0 L, ∀ z, ‖z‖ = R → δ ≤ ‖p+u*(s:ℂ)-z‖) :
    FiniteCircleL2 →L[ℂ] FiniteSegmentL2 L :=
  (restrictFiniteSegment L).comp
    ((separatedCircleToSegmentChart hR hL hδ 1 p u hSep).comp
        (signedHalfCircleRestrictionCLM (σ := 1) (by norm_num)) +
     (separatedCircleToSegmentChart hR hL hδ (-1) p u hSep).comp
        (signedHalfCircleRestrictionCLM (σ := -1) (by norm_num)))

/-- The separated finite segment source, evaluated on the two angular
half-charts and spliced to normalized Haar coordinates. -/
@[no_expose] def separatedFiniteSegmentToCircle {R L δ : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L) (hδ : 0 < δ)
    (p : ℂ) {u : ℂ} (hu : ‖u‖ = 1)
    (hSep : ∀ s ∈ Ioc 0 L, ∀ z, ‖z‖ = R → δ ≤ ‖p+u*(s:ℂ)-z‖) :
    FiniteSegmentL2 L →L[ℂ] FiniteCircleL2 :=
  ((signedHalfCircleSpliceCLM (σ := 1) (by norm_num)).comp
      (separatedSegmentToCircleChart hR hL hδ 1 p hu hSep) +
   (signedHalfCircleSpliceCLM (σ := -1) (by norm_num)).comp
      (separatedSegmentToCircleChart hR hL hδ (-1) p hu hSep)).comp
    (zeroExtendFiniteSegment L).toContinuousLinearMap

local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) rhFiniteCircle_period_pos)
local notation "μR" => (Measure.restrict (volume : Measure ℝ) (Ioi (0 : ℝ)))

private theorem arc_one_eq_radial (R σ θ : ℝ) :
    circleSegmentArc R 1 σ θ=circleRadialPoint R (((σ*θ:ℝ):AddCircle (2*Real.pi))) := by
  simpa only [add_zero] using circleSegmentArc_eq_radialPoint (R := R) (n := 1) 0
    (by simp [circleRadialPoint,fourier_apply]) σ θ

private theorem signed_chart_integral {σ : ℝ} (hσ : |σ|=1) (f : FiniteCircleL2) (k : ℝ → ℂ) :
    (∫ θ, k θ*signedHalfCircleRestrictionCLM hσ f θ ∂μR) =
      ∫ θ in Ioo 0 Real.pi, k θ*f (((σ*θ:ℝ):AddCircle (2*Real.pi))) := by
  calc
    _ = ∫ θ, (Ioo (0:ℝ) Real.pi).indicator
        (fun θ => k θ*f (((σ*θ:ℝ):AddCircle (2*Real.pi)))) θ ∂μR := by
      apply integral_congr_ae
      filter_upwards [coeFn_signedHalfCircleRestrictionCLM hσ f] with θ hθ
      rw [hθ]
      by_cases hm : θ∈Ioo (0:ℝ) Real.pi
      · simp only [signedHalfCirclePullback,indicator_of_mem hm]
      · simp only [signedHalfCirclePullback,indicator_of_notMem hm,mul_zero]
    _ = ∫ θ, k θ*f (((σ*θ:ℝ):AddCircle (2*Real.pi)))
        ∂(μR).restrict (Ioo (0:ℝ) Real.pi) := integral_indicator measurableSet_Ioo
    _ = _ := by
      rw [Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Ioi_self]

private theorem coeFn_separatedCircleToSegmentChart {R L δ : ℝ}
    (hR : 0≤R) (hL : 0≤L) (hδ : 0<δ) (σ : ℝ) (p u : ℂ)
    (hSep : ∀ s∈Ioc 0 L, ∀ z, ‖z‖=R → δ≤‖p+u*(s:ℂ)-z‖) (f : FiniteCircleChartL2) :
    separatedCircleToSegmentChart hR hL hδ σ p u hSep f =ᵐ[μR]
      fun s => ∫ θ, rectangleKernel L Real.pi
        (separatedCircleToSegmentChartKernel R σ p u) s θ*f θ ∂μR := by
  unfold separatedCircleToSegmentChart
  exact coeFn_rectangleKernelOperator _ _ _ _ _

/-- Exact global normalized-Haar representative of the separated clockwise
circle-source block on its finite target segment. -/
theorem coeFn_separatedCircleToFiniteSegment {R L δ : ℝ}
    (hR : 0≤R) (hL : 0≤L) (hδ : 0<δ) (p u : ℂ)
    (hSep : ∀ s∈Ioc 0 L, ∀ z, ‖z‖=R → δ≤‖p+u*(s:ℂ)-z‖) (f : FiniteCircleL2) :
    separatedCircleToFiniteSegment hR hL hδ p u hSep f =ᵐ[(μR).restrict (Iic L)]
      fun s => ∫ x : AddCircle (2*Real.pi),
        (-circleRadialPoint R x/(circleRadialPoint R x-(p+u*(s:ℂ))))*f x ∂μC := by
  let hp : |(1:ℝ)|=1 := by norm_num
  let hm : |(-1:ℝ)|=1 := by norm_num
  let fp := signedHalfCircleRestrictionCLM hp f
  let fm := signedHalfCircleRestrictionCLM hm f
  let Ap := separatedCircleToSegmentChart hR hL hδ 1 p u hSep fp
  let Am := separatedCircleToSegmentChart hR hL hδ (-1) p u hSep fm
  have hAp := coeFn_separatedCircleToSegmentChart hR hL hδ 1 p u hSep fp
  have hAm := coeFn_separatedCircleToSegmentChart hR hL hδ (-1) p u hSep fm
  have hMem : ∀ᵐ s ∂(μR).restrict (Iic L), s∈Ioc 0 L := by
    rw [finiteSegmentMeasure_eq]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [coeFn_restrictFiniteSegment L (Ap+Am),ae_restrict_of_ae hAp,
    ae_restrict_of_ae hAm,ae_restrict_of_ae (Lp.coeFn_add Ap Am),hMem]
    with s hRest hAp hAm hAdd hs
  change restrictFiniteSegment L (Ap+Am) s=_
  trans Ap s+Am s
  · exact hRest.trans hAdd
  rw [hAp,hAm]
  dsimp only [fp,fm]
  rw [signed_chart_integral hp f,signed_chart_integral hm f]
  let F : AddCircle (2*Real.pi) → ℂ := fun x =>
    (-circleRadialPoint R x/(circleRadialPoint R x-(p+u*(s:ℂ))))*f x
  have hTerm (σ : ℝ) :
      (∫ θ in Ioo 0 Real.pi, rectangleKernel L Real.pi
          (separatedCircleToSegmentChartKernel R σ p u) s θ*
        f (((σ*θ:ℝ):AddCircle (2*Real.pi)))) =
      (2*(Real.pi:ℂ))⁻¹*∫ θ in Ioo 0 Real.pi, F (((σ*θ:ℝ):AddCircle (2*Real.pi))) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [rectangleKernel,ite_eq_left (show s≤L ∧ θ≤Real.pi from ⟨hs.2,hθ.2.le⟩)]
    simp only [separatedCircleToSegmentChartKernel,arc_one_eq_radial,F,div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hTerm 1,hTerm (-1),← mul_add]
  have hF : Integrable F μC := by
    apply ((Lp.memLp f).integrable (by norm_num)).bdd_mul (c := R/δ)
    · exact ((continuous_circleRadialPoint R).measurable.neg.div
        ((continuous_circleRadialPoint R).measurable.sub measurable_const)).aestronglyMeasurable
    · apply ae_of_all
      intro x
      rw [norm_div,norm_neg,norm_circleRadialPoint,abs_of_nonneg hR]
      apply div_le_div_of_nonneg_left hR hδ
      rw [norm_sub_rev]
      exact hSep s hs _ (by rw [norm_circleRadialPoint,abs_of_nonneg hR])
  simpa only [one_mul,neg_one_mul,add_zero,F] using
    (integral_haar_eq_signed_halfCircle_sum F hF 0).symm

private theorem coeFn_separatedSegmentToCircleChart {R L δ : ℝ}
    (hR : 0≤R) (hL : 0≤L) (hδ : 0<δ) (σ : ℝ) (p : ℂ) {u : ℂ} (hu : ‖u‖=1)
    (hSep : ∀ s∈Ioc 0 L, ∀ z, ‖z‖=R → δ≤‖p+u*(s:ℂ)-z‖) (f : FiniteCircleChartL2) :
    separatedSegmentToCircleChart hR hL hδ σ p hu hSep f =ᵐ[μR]
      fun θ => ∫ s, rectangleKernel Real.pi L
        (separatedSegmentToCircleChartKernel R σ p u) θ s*f s ∂μR := by
  unfold separatedSegmentToCircleChart
  exact coeFn_rectangleKernelOperator _ _ _ _ _

private theorem separated_extension_indicator (σ : ℝ) (g : ℝ → ℂ) :
    signedHalfCircleExtension σ ((Ioo (0:ℝ) Real.pi).indicator g) =
      signedHalfCircleExtension σ g := by
  have hfun : (fun θ : ℝ => (Ioo (0:ℝ) Real.pi).indicator
        ((Ioo (0:ℝ) Real.pi).indicator g) (σ*θ)) =
      (fun θ : ℝ => (Ioo (0:ℝ) Real.pi).indicator g (σ*θ)) := by
    funext θ
    by_cases hm : σ*θ∈Ioo (0:ℝ) Real.pi
    · simp only [indicator_of_mem hm]
    · simp only [indicator_of_notMem hm]
  exact congrArg (AddCircle.liftIoc (2*Real.pi) (-Real.pi)) hfun

/-- Exact global Haar representative of the separated finite segment source. -/
theorem coeFn_separatedFiniteSegmentToCircle {R L δ : ℝ}
    (hR : 0≤R) (hL : 0≤L) (hδ : 0<δ) (p : ℂ) {u : ℂ} (hu : ‖u‖=1)
    (hSep : ∀ s∈Ioc 0 L, ∀ z, ‖z‖=R → δ≤‖p+u*(s:ℂ)-z‖) (f : FiniteSegmentL2 L) :
    separatedFiniteSegmentToCircle hR hL hδ p hu hSep f =ᵐ[μC]
      fun x => ∫ s in Ioc 0 L,
        (u/((2*(Real.pi:ℂ)*I)*(p+u*(s:ℂ)-circleRadialPoint R x)))*f s := by
  let G : AddCircle (2*Real.pi) → ℂ := fun x => ∫ s in Ioc 0 L,
    (u/((2*(Real.pi:ℂ)*I)*(p+u*(s:ℂ)-circleRadialPoint R x)))*f s
  let zf := zeroExtendFiniteSegment L f
  have hChart (σ : ℝ) (hσ : |σ|=1) :
      separatedSegmentToCircleChart hR hL hδ σ p hu hSep zf =ᵐ[μR]
        (Ioo (0:ℝ) Real.pi).indicator
          (fun θ => G (((σ*θ:ℝ):AddCircle (2*Real.pi)))) := by
    filter_upwards [coeFn_separatedSegmentToCircleChart hR hL hδ σ p hu hSep zf,
      ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae ((volume:Measure ℝ).ae_ne Real.pi)] with θ hθ hPos hNe
    by_cases hHalf : θ<Real.pi
    · have hMem : θ∈Ioo (0:ℝ) Real.pi := ⟨hPos,hHalf⟩
      rw [indicator_of_mem hMem,hθ]
      change (∫ s, rectangleKernel Real.pi L (separatedSegmentToCircleChartKernel R σ p u) θ s*
        zeroExtendFiniteSegment L f s ∂μR)=_
      rw [integral_zeroExtendFiniteSegment]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hCut : θ≤Real.pi ∧ s≤L := ⟨hHalf.le,hs.2⟩
      simp only [rectangleKernel,hCut,and_self,ite_true,
        separatedSegmentToCircleChartKernel,arc_one_eq_radial]
    · have hNot : θ∉Ioo (0:ℝ) Real.pi := by intro hh; exact hHalf hh.2
      rw [indicator_of_notMem hNot,hθ]
      have hGt : Real.pi<θ := lt_of_le_of_ne (le_of_not_gt hHalf) (Ne.symm hNe)
      simp only [rectangleKernel,not_le.mpr hGt,false_and,ite_false,zero_mul,integral_zero]
  have hSplice (σ : ℝ) (hσ : |σ|=1) :
      signedHalfCircleSpliceCLM hσ (separatedSegmentToCircleChart hR hL hδ σ p hu hSep zf) =ᵐ[μC]
        signedHalfCircleExtension σ (fun θ => G (((σ*θ:ℝ):AddCircle (2*Real.pi)))) := by
    have hExt := signedHalfCircleExtension_congr hσ (hChart σ hσ)
    rw [separated_extension_indicator] at hExt
    exact (coeFn_signedHalfCircleSpliceCLM hσ _).trans hExt
  let hp : |(1:ℝ)|=1 := by norm_num
  let hm : |(-1:ℝ)|=1 := by norm_num
  have hAdd := Lp.coeFn_add
    (signedHalfCircleSpliceCLM hp (separatedSegmentToCircleChart hR hL hδ 1 p hu hSep zf))
    (signedHalfCircleSpliceCLM hm (separatedSegmentToCircleChart hR hL hδ (-1) p hu hSep zf))
  filter_upwards [hSplice 1 hp,hSplice (-1) hm,hAdd,signedHalfCircleExtension_global_add G 0]
    with x hP hM hAdd hG
  change (signedHalfCircleSpliceCLM hp (separatedSegmentToCircleChart hR hL hδ 1 p hu hSep zf) +
    signedHalfCircleSpliceCLM hm (separatedSegmentToCircleChart hR hL hδ (-1) p hu hSep zf)) x=G x
  rw [hAdd,Pi.add_apply,hP,hM]
  simpa only [one_mul,neg_one_mul,add_zero,sub_zero] using hG

end PainleveOrthogonalSymplectic
