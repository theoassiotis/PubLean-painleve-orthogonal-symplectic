module

public import PainleveOrthogonalSymplectic.RHFiniteCircleSegmentSplice
public import PainleveOrthogonalSymplectic.RHFiniteCircleInteractions
public import PainleveOrthogonalSymplectic.RHCauchySameRay
import all PainleveOrthogonalSymplectic.RHCauchySameRay
import all PainleveOrthogonalSymplectic.RHCauchyCrossRay
import all PainleveOrthogonalSymplectic.RHFiniteCircleSegment
import Mathlib.Tactic

/-! Bounded finite-segment Cauchy operators and finite-contour Plemelj algebra. -/
open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

local notation "μR" => (Measure.restrict (volume : Measure ℝ) (Ioi (0 : ℝ)))

/-- Arc-length `L²` on the finite unit-speed segment parameter `(0,L]`. -/
abbrev FiniteSegmentL2 (L : ℝ) := Lp ℂ 2 ((μR).restrict (Iic L))

/-- The finite-segment measure is exactly restricted Lebesgue arc length. -/
theorem finiteSegmentMeasure_eq (L : ℝ) :
    (μR).restrict (Iic L) = volume.restrict (Ioc 0 L) := by
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext s
  simp only [mem_inter_iff, mem_Iic, mem_Ioi, mem_Ioc]
  tauto

private theorem memLp_zeroExtendFiniteSegment (L : ℝ) (f : FiniteSegmentL2 L) :
    MemLp ((Iic L).indicator (f : ℝ → ℂ)) 2 μR :=
  (memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet).2 (Lp.memLp f)

/-- Actual isometric zero extension of a finite segment to its supporting ray. -/
@[no_expose] def zeroExtendFiniteSegment (L : ℝ) : FiniteSegmentL2 L →ₗᵢ[ℂ] PositiveRayL2 where
  toFun f := (memLp_zeroExtendFiniteSegment L f).toLp _
  map_add' f g := by
    apply Lp.ext
    have hAdd := (ae_restrict_iff' measurableSet_Iic).mp (Lp.coeFn_add f g)
    filter_upwards [hAdd, (memLp_zeroExtendFiniteSegment L (f+g)).coeFn_toLp,
      (memLp_zeroExtendFiniteSegment L f).coeFn_toLp, (memLp_zeroExtendFiniteSegment L g).coeFn_toLp,
      Lp.coeFn_add ((memLp_zeroExtendFiniteSegment L f).toLp _) ((memLp_zeroExtendFiniteSegment L g).toLp _)]
      with s hA hFG hF hG hS
    rw [hFG, hS, Pi.add_apply, hF, hG]
    by_cases hs : s ∈ Iic L
    · simpa only [indicator_of_mem hs, Pi.add_apply] using hA hs
    · simp only [indicator_of_notMem hs, add_zero]
  map_smul' c f := by
    apply Lp.ext
    have hSmul := (ae_restrict_iff' measurableSet_Iic).mp (Lp.coeFn_smul c f)
    filter_upwards [hSmul, (memLp_zeroExtendFiniteSegment L (c • f)).coeFn_toLp,
      (memLp_zeroExtendFiniteSegment L f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_zeroExtendFiniteSegment L f).toLp _)] with s hSM hCF hF hS
    rw [hCF]
    simp only [RingHom.id_apply, hS, Pi.smul_apply, hF]
    by_cases hs : s ∈ Iic L
    · simp only [indicator_of_mem hs, hSM hs, Pi.smul_apply]
    · simp only [indicator_of_notMem hs, smul_zero]
  norm_map' f := by
    change ‖(memLp_zeroExtendFiniteSegment L f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iic.nullMeasurableSet, Lp.norm_def]

theorem coeFn_zeroExtendFiniteSegment (L : ℝ) (f : FiniteSegmentL2 L) :
    zeroExtendFiniteSegment L f =ᵐ[μR] (Iic L).indicator (f : ℝ → ℂ) := by
  unfold zeroExtendFiniteSegment
  exact (memLp_zeroExtendFiniteSegment L f).coeFn_toLp

/-- Contractive restriction of ray data to a finite segment. -/
def restrictFiniteSegment (L : ℝ) : PositiveRayL2 →L[ℂ] FiniteSegmentL2 L :=
  LpToLpRestrictCLM ℝ ℂ ℂ μR 2 (Iic L)

theorem coeFn_restrictFiniteSegment (L : ℝ) (f : PositiveRayL2) :
    restrictFiniteSegment L f =ᵐ[(μR).restrict (Iic L)] f :=
  LpToLpRestrictCLM_coeFn ℂ (Iic L) f

theorem norm_restrictFiniteSegment_le (L : ℝ) : ‖restrictFiniteSegment L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictFiniteSegment L f)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)

theorem restrict_zeroExtendFiniteSegment (L : ℝ) (f : FiniteSegmentL2 L) :
    restrictFiniteSegment L (zeroExtendFiniteSegment L f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_restrictFiniteSegment L (zeroExtendFiniteSegment L f),
    ae_restrict_of_ae (coeFn_zeroExtendFiniteSegment L f), ae_restrict_mem measurableSet_Iic]
    with s hR hE hs
  rw [hR, hE, indicator_of_mem hs]

/-- Compression of any actual ray operator to finite source and target segments. -/
def finiteSegmentCompression (L M : ℝ) (A : PositiveRayL2 →L[ℂ] PositiveRayL2) :
    FiniteSegmentL2 L →L[ℂ] FiniteSegmentL2 M :=
  (restrictFiniteSegment M).comp (A.comp (zeroExtendFiniteSegment L).toContinuousLinearMap)

theorem norm_finiteSegmentCompression_le (L M : ℝ) (A : PositiveRayL2 →L[ℂ] PositiveRayL2) :
    ‖finiteSegmentCompression L M A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖restrictFiniteSegment M (A (zeroExtendFiniteSegment L f))‖ ≤ _
  calc
    _ ≤ ‖restrictFiniteSegment M‖ * ‖A (zeroExtendFiniteSegment L f)‖ := (restrictFiniteSegment M).le_opNorm _
    _ ≤ 1 * ‖A (zeroExtendFiniteSegment L f)‖ := mul_le_mul_of_nonneg_right (norm_restrictFiniteSegment_le M) (norm_nonneg _)
    _ ≤ ‖A‖ * ‖f‖ := by simpa only [one_mul, LinearIsometry.norm_map] using A.le_opNorm (zeroExtendFiniteSegment L f)

/-- Finite-segment positive trace for either selected orientation. -/
def finiteSegmentCauchyPlus (L : ℝ) (outward : Bool) := finiteSegmentCompression L L (positiveRayCauchyPlus outward)
/-- Finite-segment negative trace for either selected orientation. -/
def finiteSegmentCauchyMinus (L : ℝ) (outward : Bool) := finiteSegmentCompression L L (positiveRayCauchyMinus outward)
/-- Actual transverse Cauchy transform compressed to the finite target interval. -/
def finiteSegmentCauchyAtHeight (L : ℝ) (outward : Bool) (y : ℝ) :=
  finiteSegmentCompression L L (positiveRayCauchyAtHeight outward y)

theorem norm_finiteSegmentCauchyPlus_le (L : ℝ) (outward : Bool) : ‖finiteSegmentCauchyPlus L outward‖ ≤ 1 :=
  (norm_finiteSegmentCompression_le L L _).trans (norm_positiveRayCauchyPlus_le outward)
theorem norm_finiteSegmentCauchyMinus_le (L : ℝ) (outward : Bool) : ‖finiteSegmentCauchyMinus L outward‖ ≤ 1 :=
  (norm_finiteSegmentCompression_le L L _).trans (norm_positiveRayCauchyMinus_le outward)

/-- Exact Plemelj identity on the finite segment, with orientation already
included in the selected positive and negative trace operators. -/
theorem finiteSegmentCauchyPlus_sub_minus (L : ℝ) (outward : Bool) :
    finiteSegmentCauchyPlus L outward - finiteSegmentCauchyMinus L outward =
      ContinuousLinearMap.id ℂ (FiniteSegmentL2 L) := by
  apply ContinuousLinearMap.ext
  intro f
  have h := DFunLike.congr_fun (positiveRayCauchyPlus_sub_positiveRayCauchyMinus outward) (zeroExtendFiniteSegment L f)
  change positiveRayCauchyPlus outward (zeroExtendFiniteSegment L f) -
    positiveRayCauchyMinus outward (zeroExtendFiniteSegment L f) = zeroExtendFiniteSegment L f at h
  change restrictFiniteSegment L (positiveRayCauchyPlus outward (zeroExtendFiniteSegment L f)) -
    restrictFiniteSegment L (positiveRayCauchyMinus outward (zeroExtendFiniteSegment L f)) = f
  rw [← map_sub, h, restrict_zeroExtendFiniteSegment]

theorem tendsto_finiteSegmentCauchyAtHeight_plus (L : ℝ) (outward : Bool) (f : FiniteSegmentL2 L) :
    Tendsto (fun y => finiteSegmentCauchyAtHeight L outward y f) (𝓝[>] (0:ℝ))
      (𝓝 (finiteSegmentCauchyPlus L outward f)) :=
  (restrictFiniteSegment L).continuous.continuousAt.tendsto.comp
    (tendsto_positiveRayCauchyAtHeight_plus outward (zeroExtendFiniteSegment L f))

theorem tendsto_finiteSegmentCauchyAtHeight_minus (L : ℝ) (outward : Bool) (f : FiniteSegmentL2 L) :
    Tendsto (fun y => finiteSegmentCauchyAtHeight L outward y f) (𝓝[<] (0:ℝ))
      (𝓝 (finiteSegmentCauchyMinus L outward f)) :=
  (restrictFiniteSegment L).continuous.continuousAt.tendsto.comp
    (tendsto_positiveRayCauchyAtHeight_minus outward (zeroExtendFiniteSegment L f))

/-- Integrating zero-extended finite-segment data is exactly integrating
against Lebesgue measure on the finite interval. -/
theorem integral_zeroExtendFiniteSegment (L : ℝ) (f : FiniteSegmentL2 L) (k : ℝ → ℂ) :
    (∫ s, k s * zeroExtendFiniteSegment L f s ∂μR) =
      ∫ s in Ioc 0 L, k s * f s := by
  calc
    _ = ∫ s, (Iic L).indicator (fun s => k s * f s) s ∂μR := by
      apply integral_congr_ae
      filter_upwards [coeFn_zeroExtendFiniteSegment L f] with s hs
      rw [hs]
      by_cases hm : s ∈ Iic L
      · simp only [indicator_of_mem hm]
      · simp only [indicator_of_notMem hm, mul_zero]
    _ = ∫ s, k s * f s ∂(μR).restrict (Iic L) := integral_indicator measurableSet_Iic
    _ = _ := congrArg (fun ν : Measure ℝ => ∫ s, k s * (f : ℝ → ℂ) s ∂ν) (finiteSegmentMeasure_eq L)

/-- Literal finite oriented straight-segment Cauchy integral in unit-speed coordinates. -/
def finiteSegmentCauchyIntegral (L : ℝ) (outward : Bool) (direction : ℂ)
    (f : FiniteSegmentL2 L) (z : ℂ) : ℂ :=
  (if outward then 1 else -1) * ∫ s in Ioc 0 L,
    (((2*(Real.pi:ℂ)*I)⁻¹ * direction)/(direction*(s:ℂ)-z)) * f s

theorem finiteSegmentCauchyIntegral_eq_ray (L : ℝ) (outward : Bool) (direction : ℂ)
    (f : FiniteSegmentL2 L) (z : ℂ) :
    finiteSegmentCauchyIntegral L outward direction f z =
      positiveRayCauchyIntegral outward direction (zeroExtendFiniteSegment L f) z := by
  unfold finiteSegmentCauchyIntegral positiveRayCauchyIntegral
  rw [integral_zeroExtendFiniteSegment]

/-- The compressed operator is the actual finite source contour integral
at every nonzero transverse height. -/
theorem coeFn_finiteSegmentCauchyAtHeight_eq_integral (L : ℝ) (outward : Bool) {direction : ℂ}
    (hd : direction ≠ 0) {y : ℝ} (hy : y ≠ 0) (f : FiniteSegmentL2 L) :
    finiteSegmentCauchyAtHeight L outward y f =ᵐ[(μR).restrict (Iic L)] fun r =>
      finiteSegmentCauchyIntegral L outward direction f
        (direction*((r:ℂ)+(rayCauchyTransverseHeight outward y:ℂ)*I)) := by
  filter_upwards [coeFn_restrictFiniteSegment L
      (positiveRayCauchyAtHeight outward y (zeroExtendFiniteSegment L f)),
    ae_restrict_of_ae (s := Iic L)
      (coeFn_positiveRayCauchyAtHeight_eq_integral outward hd hy (zeroExtendFiniteSegment L f))]
    with r hR hC
  exact hR.trans (hC.trans (finiteSegmentCauchyIntegral_eq_ray L outward direction f _).symm)

/-- Compression of a genuine kernel operator is the literal finite source
integral, almost everywhere on the finite target segment. -/
theorem coeFn_finiteSegmentKernelCompression (L M : ℝ) {K : ℝ → ℝ → ℂ}
    (hK : Measurable (Function.uncurry K)) {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ r > 0, ∀ s > 0, ‖K r s‖ ≤ D/(r+s)) (f : FiniteSegmentL2 L) :
    finiteSegmentCompression L M (circleSegmentKernelOperator hK hD hBound) f =ᵐ[(μR).restrict (Iic M)]
      fun r => ∫ s in Ioc 0 L, K r s * f s := by
  filter_upwards [coeFn_restrictFiniteSegment M
      (circleSegmentKernelOperator hK hD hBound (zeroExtendFiniteSegment L f)),
    ae_restrict_of_ae (s := Iic M)
      (coeFn_circleSegmentKernelOperator hK hD hBound (zeroExtendFiniteSegment L f))] with r hR hC
  exact hR.trans (hC.trans (integral_zeroExtendFiniteSegment L f (K r)))

/-- Actual shared-endpoint kernel for arbitrary distinct unit directions;
source orientation is selected by the same Boolean as the diagonal operator. -/
def finiteSharedEndpointKernel (outward : Bool) (u v : ℂ) (r s : ℝ) : ℂ :=
  (if outward then 1 else -1) * (((2*(Real.pi:ℂ)*I)⁻¹*u)/(u*(s:ℂ)-v*(r:ℂ)))

theorem measurable_finiteSharedEndpointKernel (outward : Bool) (u v : ℂ) :
    Measurable (Function.uncurry (finiteSharedEndpointKernel outward u v)) := by
  unfold finiteSharedEndpointKernel
  fun_prop

/-- Shared endpoint interactions have a Carleman bound for every nonzero
angle between the two unit directions. -/
theorem norm_finiteSharedEndpointKernel_le (outward : Bool) {u v : ℂ}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : u ≠ v) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ‖finiteSharedEndpointKernel outward u v r s‖ ≤
      (1/(2*Real.pi*(‖u-v‖/2))) / (r+s) := by
  have hc : 0 < ‖u-v‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv))
  have hSep := radial_separation_of_norm_one hu hv hs.le hr.le
  have hSep' : (‖u-v‖/2)*(r+s) ≤ ‖u*(s:ℂ)-v*(r:ℂ)‖ := by
    simpa only [add_comm s r, mul_comm (s:ℂ) u, mul_comm (r:ℂ) v] using hSep
  have hSign : ‖(if outward then 1 else -1 : ℂ)‖ = 1 := by cases outward <;> norm_num
  have htwo : ‖(2*(Real.pi:ℂ)*I)‖ = 2*Real.pi := by simp
  rw [finiteSharedEndpointKernel, norm_mul, hSign, one_mul, norm_div, norm_mul, norm_inv, htwo, hu, mul_one]
  calc
    _ ≤ (2*Real.pi)⁻¹ / ((‖u-v‖/2)*(r+s)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hSep'
    _ = _ := by field_simp <;> ring

/-- Shared-endpoint interaction between two actual finite segments. -/
@[no_expose] def finiteSegmentSharedEndpointOperator (L M : ℝ) (outward : Bool) {u v : ℂ}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : u ≠ v) : FiniteSegmentL2 L →L[ℂ] FiniteSegmentL2 M :=
  finiteSegmentCompression L M (circleSegmentKernelOperator
    (measurable_finiteSharedEndpointKernel outward u v)
    (D := 1/(2*Real.pi*(‖u-v‖/2)))
    (by have hc : 0 < ‖u-v‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr huv)); positivity)
    (fun r hr s hs => norm_finiteSharedEndpointKernel_le outward hu hv huv hr hs))

theorem norm_finiteSegmentSharedEndpointOperator_le (L M : ℝ) (outward : Bool) {u v : ℂ}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : u ≠ v) :
    ‖finiteSegmentSharedEndpointOperator L M outward hu hv huv‖ ≤ 4*(1/(2*Real.pi*(‖u-v‖/2))) := by
  unfold finiteSegmentSharedEndpointOperator
  exact (norm_finiteSegmentCompression_le L M _).trans (norm_circleSegmentKernelOperator_le _ _ _)

/-- Actual finite shared-endpoint source integral on the finite target. -/
theorem coeFn_finiteSegmentSharedEndpointOperator (L M : ℝ) (outward : Bool) {u v : ℂ}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : u ≠ v) (f : FiniteSegmentL2 L) :
    finiteSegmentSharedEndpointOperator L M outward hu hv huv f =ᵐ[(μR).restrict (Iic M)]
      fun r => ∫ s in Ioc 0 L, finiteSharedEndpointKernel outward u v r s * f s := by
  unfold finiteSegmentSharedEndpointOperator
  exact coeFn_finiteSegmentKernelCompression L M _ _ _ f

/-- Actual Cauchy kernel between finite positively separated straight pieces. -/
def finiteSeparatedSegmentKernel (L M : ℝ) (outward : Bool) (p q u v : ℂ) (r s : ℝ) : ℂ :=
  if r ≤ M ∧ s ≤ L then
    (if outward then 1 else -1) * (((2*(Real.pi:ℂ)*I)⁻¹*u)/((p+u*(s:ℂ))-(q+v*(r:ℂ))))
  else 0

theorem measurable_finiteSeparatedSegmentKernel (L M : ℝ) (outward : Bool) (p q u v : ℂ) :
    Measurable (Function.uncurry (finiteSeparatedSegmentKernel L M outward p q u v)) := by
  unfold finiteSeparatedSegmentKernel
  apply Measurable.ite ((measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_le measurable_snd measurable_const))
  · fun_prop
  · exact measurable_const

/-- Positive distance between two compact pieces gives a finite Carleman
constant, so the same checked Schur operator applies. -/
theorem norm_finiteSeparatedSegmentKernel_le {L M δ : ℝ} (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ)
    (outward : Bool) (p q : ℂ) {u v : ℂ} (hu : ‖u‖=1)
    (hSep : ∀ r ∈ Ioc 0 M, ∀ s ∈ Ioc 0 L, δ ≤ ‖(p+u*(s:ℂ))-(q+v*(r:ℂ))‖)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ‖finiteSeparatedSegmentKernel L M outward p q u v r s‖ ≤
      ((L+M)/(2*Real.pi*δ))/(r+s) := by
  have hSign : ‖(if outward then 1 else -1 : ℂ)‖ = 1 := by cases outward <;> norm_num
  have htwo : ‖(2*(Real.pi:ℂ)*I)‖ = 2*Real.pi := by simp
  unfold finiteSeparatedSegmentKernel
  by_cases h : r ≤ M ∧ s ≤ L
  · rw [if_pos h, norm_mul, hSign, one_mul, norm_div, norm_mul, norm_inv, htwo, hu, mul_one]
    calc
      _ ≤ (2*Real.pi)⁻¹ / δ := div_le_div_of_nonneg_left (by positivity) hδ
        (hSep r ⟨hr,h.1⟩ s ⟨hs,h.2⟩)
      _ ≤ ((L+M)/(2*Real.pi*δ))/(r+s) := by
        have hSum : r+s ≤ L+M := by linarith [h.1,h.2]
        have hD : 0 ≤ (2*Real.pi)⁻¹/δ := by positivity
        apply (le_div_iff₀ (add_pos hr hs)).mpr
        calc
          _ ≤ ((2*Real.pi)⁻¹/δ)*(L+M) := mul_le_mul_of_nonneg_left hSum hD
          _ = _ := by field_simp <;> ring
  · rw [if_neg h, norm_zero]
    positivity

/-- Actual bounded finite interaction for arbitrary positively separated segments. -/
@[no_expose] def finiteSegmentSeparatedOperator {L M δ : ℝ} (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ)
    (outward : Bool) (p q : ℂ) {u v : ℂ} (hu : ‖u‖=1)
    (hSep : ∀ r ∈ Ioc 0 M, ∀ s ∈ Ioc 0 L, δ ≤ ‖(p+u*(s:ℂ))-(q+v*(r:ℂ))‖) :
    FiniteSegmentL2 L →L[ℂ] FiniteSegmentL2 M :=
  finiteSegmentCompression L M (circleSegmentKernelOperator
    (measurable_finiteSeparatedSegmentKernel L M outward p q u v)
    (D := (L+M)/(2*Real.pi*δ)) (by positivity)
    (fun r hr s hs => norm_finiteSeparatedSegmentKernel_le hL hM hδ outward p q hu hSep hr hs))

theorem norm_finiteSegmentSeparatedOperator_le {L M δ : ℝ} (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ)
    (outward : Bool) (p q : ℂ) {u v : ℂ} (hu : ‖u‖=1)
    (hSep : ∀ r ∈ Ioc 0 M, ∀ s ∈ Ioc 0 L, δ ≤ ‖(p+u*(s:ℂ))-(q+v*(r:ℂ))‖) :
    ‖finiteSegmentSeparatedOperator hL hM hδ outward p q hu hSep‖ ≤ 4*((L+M)/(2*Real.pi*δ)) := by
  unfold finiteSegmentSeparatedOperator
  exact (norm_finiteSegmentCompression_le L M _).trans (norm_circleSegmentKernelOperator_le _ _ _)

/-- Actual finite source integral for positively separated pieces. -/
theorem coeFn_finiteSegmentSeparatedOperator {L M δ : ℝ} (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ)
    (outward : Bool) (p q : ℂ) {u v : ℂ} (hu : ‖u‖=1)
    (hSep : ∀ r ∈ Ioc 0 M, ∀ s ∈ Ioc 0 L, δ ≤ ‖(p+u*(s:ℂ))-(q+v*(r:ℂ))‖)
    (f : FiniteSegmentL2 L) :
    finiteSegmentSeparatedOperator hL hM hδ outward p q hu hSep f =ᵐ[(μR).restrict (Iic M)]
      fun r => ∫ s in Ioc 0 L, finiteSeparatedSegmentKernel L M outward p q u v r s * f s := by
  unfold finiteSegmentSeparatedOperator
  exact coeFn_finiteSegmentKernelCompression L M _ _ _ f

/-- Circle-to-finite-segment interaction in the actual finite arc-length space. -/
def circleToFiniteSegmentOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (starRingEnd ℂ n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α = n) (L : ℝ) :
    FiniteCircleL2 →L[ℂ] FiniteSegmentL2 L :=
  (restrictFiniteSegment L).comp (circleToSegmentHaarOperator hR hn hu ha α hα L)

/-- Finite-segment-to-circle interaction, with actual zero extension of the source. -/
def finiteSegmentToCircleOperator {R : ℝ} (hR : 0 < R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0 < (starRingEnd ℂ n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α = n) (L : ℝ) :
    FiniteSegmentL2 L →L[ℂ] FiniteCircleL2 :=
  (segmentToCircleHaarOperator hR hn hu ha α hα L).comp (zeroExtendFiniteSegment L).toContinuousLinearMap

section Matrix
variable {ι : Type*} [Fintype ι]

abbrev MatrixFiniteSegmentL2 (ι : Type*) (L : ℝ) := ι → ι → FiniteSegmentL2 L

def matrixFiniteSegmentCauchyPlus (ι : Type*) [Fintype ι] (L : ℝ) (outward : Bool) :
    MatrixFiniteSegmentL2 ι L →L[ℂ] MatrixFiniteSegmentL2 ι L :=
  finiteContourMatrixTransfer (finiteSegmentCauchyPlus L outward)
def matrixFiniteSegmentCauchyMinus (ι : Type*) [Fintype ι] (L : ℝ) (outward : Bool) :
    MatrixFiniteSegmentL2 ι L →L[ℂ] MatrixFiniteSegmentL2 ι L :=
  finiteContourMatrixTransfer (finiteSegmentCauchyMinus L outward)

theorem matrixFiniteSegmentCauchyPlus_sub_minus (L : ℝ) (outward : Bool) :
    matrixFiniteSegmentCauchyPlus ι L outward - matrixFiniteSegmentCauchyMinus ι L outward =
      ContinuousLinearMap.id ℂ (MatrixFiniteSegmentL2 ι L) := by
  apply ContinuousLinearMap.ext
  intro f
  funext i j
  exact DFunLike.congr_fun (finiteSegmentCauchyPlus_sub_minus L outward) (f i j)

theorem norm_matrixFiniteSegmentCauchyPlus_le (L : ℝ) (outward : Bool) :
    ‖matrixFiniteSegmentCauchyPlus ι L outward‖ ≤ 1 :=
  (norm_finiteContourMatrixTransfer_le _).trans (norm_finiteSegmentCauchyPlus_le L outward)
theorem norm_matrixFiniteSegmentCauchyMinus_le (L : ℝ) (outward : Bool) :
    ‖matrixFiniteSegmentCauchyMinus ι L outward‖ ≤ 1 :=
  (norm_finiteContourMatrixTransfer_le _).trans (norm_finiteSegmentCauchyMinus_le L outward)

/-- Matrix shared-endpoint interaction with the exact scalar contour kernel. -/
def matrixFiniteSegmentSharedEndpointOperator (ι : Type*) [Fintype ι] (L M : ℝ) (outward : Bool) {u v : ℂ}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : u ≠ v) :
    MatrixFiniteSegmentL2 ι L →L[ℂ] MatrixFiniteSegmentL2 ι M :=
  finiteContourMatrixTransfer (finiteSegmentSharedEndpointOperator L M outward hu hv huv)

/-- Matrix interaction between positively separated actual finite pieces. -/
def matrixFiniteSegmentSeparatedOperator (ι : Type*) [Fintype ι] {L M δ : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hδ : 0 < δ) (outward : Bool) (p q : ℂ) {u v : ℂ} (hu : ‖u‖=1)
    (hSep : ∀ r ∈ Ioc 0 M, ∀ s ∈ Ioc 0 L, δ ≤ ‖(p+u*(s:ℂ))-(q+v*(r:ℂ))‖) :
    MatrixFiniteSegmentL2 ι L →L[ℂ] MatrixFiniteSegmentL2 ι M :=
  finiteContourMatrixTransfer (finiteSegmentSeparatedOperator hL hM hδ outward p q hu hSep)

/-- The two matching circles and finitely many actual finite segment spaces. -/
abbrev FiniteErrorContourL2 (ι κ : Type*) (L : κ → ℝ) :=
  TwoCircleL2 ι (2*Real.pi) × ((j : κ) → MatrixFiniteSegmentL2 ι (L j))

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The diagonal plus operator includes the already checked mutual circle
interactions, and the oriented finite-segment diagonal blocks. -/
def finiteErrorContourDiagonalPlus (r : ℝ) (L : κ → ℝ) (outward : κ → Bool) :
    FiniteErrorContourL2 ι κ L →L[ℂ] FiniteErrorContourL2 ι κ L :=
  let fst := ContinuousLinearMap.fst ℂ (TwoCircleL2 ι (2*Real.pi)) ((j:κ) → MatrixFiniteSegmentL2 ι (L j))
  let snd := ContinuousLinearMap.snd ℂ (TwoCircleL2 ι (2*Real.pi)) ((j:κ) → MatrixFiniteSegmentL2 ι (L j))
  ((twoCircleCauchyPlus ι (2*Real.pi) r).comp fst).prod
    (ContinuousLinearMap.pi fun j => (matrixFiniteSegmentCauchyPlus ι (L j) (outward j)).comp
      ((ContinuousLinearMap.proj j).comp snd))

def finiteErrorContourDiagonalMinus (r : ℝ) (L : κ → ℝ) (outward : κ → Bool) :
    FiniteErrorContourL2 ι κ L →L[ℂ] FiniteErrorContourL2 ι κ L :=
  let fst := ContinuousLinearMap.fst ℂ (TwoCircleL2 ι (2*Real.pi)) ((j:κ) → MatrixFiniteSegmentL2 ι (L j))
  let snd := ContinuousLinearMap.snd ℂ (TwoCircleL2 ι (2*Real.pi)) ((j:κ) → MatrixFiniteSegmentL2 ι (L j))
  ((twoCircleCauchyMinus ι (2*Real.pi) r).comp fst).prod
    (ContinuousLinearMap.pi fun j => (matrixFiniteSegmentCauchyMinus ι (L j) (outward j)).comp
      ((ContinuousLinearMap.proj j).comp snd))

/-- Actual bounded off-diagonal blocks assemble without any junction-trace
premise. `A` and `B` are circle–segment blocks; `S` supplies distinct-segment blocks. -/
def finiteErrorContourOffDiagonal (L : κ → ℝ)
    (A : ∀ j, TwoCircleL2 ι (2*Real.pi) →L[ℂ] MatrixFiniteSegmentL2 ι (L j))
    (B : ∀ i, MatrixFiniteSegmentL2 ι (L i) →L[ℂ] TwoCircleL2 ι (2*Real.pi))
    (S : ∀ i j, MatrixFiniteSegmentL2 ι (L i) →L[ℂ] MatrixFiniteSegmentL2 ι (L j)) :
    FiniteErrorContourL2 ι κ L →L[ℂ] FiniteErrorContourL2 ι κ L :=
  let fst := ContinuousLinearMap.fst ℂ (TwoCircleL2 ι (2*Real.pi)) ((j:κ) → MatrixFiniteSegmentL2 ι (L j))
  let snd := ContinuousLinearMap.snd ℂ (TwoCircleL2 ι (2*Real.pi)) ((j:κ) → MatrixFiniteSegmentL2 ι (L j))
  (∑ i, (B i).comp ((ContinuousLinearMap.proj i).comp snd)).prod
    (ContinuousLinearMap.pi fun j => (A j).comp fst +
      ∑ i ∈ Finset.univ.erase j, (S i j).comp ((ContinuousLinearMap.proj i).comp snd))

/-- Positive operator on the finite contour for a common actual off-diagonal block. -/
def finiteErrorContourCauchyPlus (r : ℝ) (L : κ → ℝ) (outward : κ → Bool)
    (U : FiniteErrorContourL2 ι κ L →L[ℂ] FiniteErrorContourL2 ι κ L) :=
  finiteErrorContourDiagonalPlus (ι := ι) r L outward + U
/-- Negative operator on the same finite contour. -/
def finiteErrorContourCauchyMinus (r : ℝ) (L : κ → ℝ) (outward : κ → Bool)
    (U : FiniteErrorContourL2 ι κ L →L[ℂ] FiniteErrorContourL2 ι κ L) :=
  finiteErrorContourDiagonalMinus (ι := ι) r L outward + U

/-- The assembled finite-contour Plemelj identity, with all orientations
and circle signs inherited from the exact component operators. -/
theorem finiteErrorContourCauchyPlus_sub_minus (r : ℝ) (L : κ → ℝ) (outward : κ → Bool)
    (U : FiniteErrorContourL2 ι κ L →L[ℂ] FiniteErrorContourL2 ι κ L) :
    finiteErrorContourCauchyPlus r L outward U - finiteErrorContourCauchyMinus r L outward U =
      ContinuousLinearMap.id ℂ (FiniteErrorContourL2 ι κ L) := by
  rw [finiteErrorContourCauchyPlus, finiteErrorContourCauchyMinus, add_sub_add_right_eq_sub]
  apply ContinuousLinearMap.ext
  intro f
  apply Prod.ext
  · exact DFunLike.congr_fun (twoCircleCauchyPlus_sub_twoCircleCauchyMinus (ι := ι) (T := 2*Real.pi) r) f.1
  · funext j
    exact DFunLike.congr_fun (matrixFiniteSegmentCauchyPlus_sub_minus (ι := ι) (L j) (outward j)) (f.2 j)

private theorem norm_finiteErrorContourDiagonal_le (r : ℝ) (L : κ → ℝ) (outward : κ → Bool)
    (plus : Bool) :
    ‖if plus then finiteErrorContourDiagonalPlus (ι := ι) r L outward
      else finiteErrorContourDiagonalMinus (ι := ι) r L outward‖ ≤
      max ‖if plus then twoCircleCauchyPlus ι (2*Real.pi) r else twoCircleCauchyMinus ι (2*Real.pi) r‖ 1 := by
  let C := if plus then twoCircleCauchyPlus ι (2*Real.pi) r else twoCircleCauchyMinus ι (2*Real.pi) r
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_right _ _))
  intro f
  apply (show ‖_‖ ≤ _ from ?_)
  rw [Prod.norm_def]
  apply max_le
  · have hEq : ((if plus then finiteErrorContourDiagonalPlus (ι := ι) r L outward
        else finiteErrorContourDiagonalMinus (ι := ι) r L outward) f).1 = C f.1 := by cases plus <;> rfl
    rw [hEq]
    exact (C.le_opNorm f.1).trans (mul_le_mul (le_max_left _ _) (norm_fst_le f) (norm_nonneg _) (by positivity))
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    have hNorm : ‖(if plus then matrixFiniteSegmentCauchyPlus ι (L j) (outward j)
        else matrixFiniteSegmentCauchyMinus ι (L j) (outward j))‖ ≤ 1 := by
      cases plus
      · exact norm_matrixFiniteSegmentCauchyMinus_le _ _
      · exact norm_matrixFiniteSegmentCauchyPlus_le _ _
    have hEntry : ‖f.2 j‖ ≤ ‖f‖ := (norm_le_pi_norm f.2 j).trans (norm_snd_le f)
    cases plus
    · change ‖matrixFiniteSegmentCauchyMinus ι (L j) (outward j) (f.2 j)‖ ≤ _
      exact ((matrixFiniteSegmentCauchyMinus ι (L j) (outward j)).le_opNorm _).trans
        (mul_le_mul (hNorm.trans (le_max_right _ _)) hEntry (norm_nonneg _) (by positivity))
    · change ‖matrixFiniteSegmentCauchyPlus ι (L j) (outward j) (f.2 j)‖ ≤ _
      exact ((matrixFiniteSegmentCauchyPlus ι (L j) (outward j)).le_opNorm _).trans
        (mul_le_mul (hNorm.trans (le_max_right _ _)) hEntry (norm_nonneg _) (by positivity))

/-- An explicit finite operator norm bound on the assembled plus operator. -/
theorem norm_finiteErrorContourCauchyPlus_le (r : ℝ) (L : κ → ℝ) (outward : κ → Bool)
    (U : FiniteErrorContourL2 ι κ L →L[ℂ] FiniteErrorContourL2 ι κ L) :
    ‖finiteErrorContourCauchyPlus r L outward U‖ ≤ max ‖twoCircleCauchyPlus ι (2*Real.pi) r‖ 1 + ‖U‖ :=
  (norm_add_le _ _).trans (add_le_add (by simpa using
    (norm_finiteErrorContourDiagonal_le (ι := ι) r L outward true)) le_rfl)

/-- The corresponding finite bound on the assembled minus operator. -/
theorem norm_finiteErrorContourCauchyMinus_le (r : ℝ) (L : κ → ℝ) (outward : κ → Bool)
    (U : FiniteErrorContourL2 ι κ L →L[ℂ] FiniteErrorContourL2 ι κ L) :
    ‖finiteErrorContourCauchyMinus r L outward U‖ ≤ max ‖twoCircleCauchyMinus ι (2*Real.pi) r‖ 1 + ‖U‖ :=
  (norm_add_le _ _).trans (add_le_add (by simpa using
    (norm_finiteErrorContourDiagonal_le (ι := ι) r L outward false)) le_rfl)

end Matrix

end PainleveOrthogonalSymplectic
