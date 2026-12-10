module

public import PainleveOrthogonalSymplectic.RHFiniteSegmentInteractions
public import PainleveOrthogonalSymplectic.RHCircleSpectralEvaluation
import all PainleveOrthogonalSymplectic.RHFiniteCircleSegment
import all PainleveOrthogonalSymplectic.RHFiniteCircleSegmentSplice
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! Global Haar representatives of the actual adjacent circle/segment blocks. -/
open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal ComplexConjugate
open private signedHalfCircleExtension_congr measurePreserving_circlePrincipalAngle
  haarCircle_le_volume from PainleveOrthogonalSymplectic.RHFiniteCircleSegmentSplice
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) rhFiniteCircle_period_pos)
local notation "μR" => (Measure.restrict (volume : Measure ℝ) (Ioi (0 : ℝ)))

/-- Normalized Haar integration is the sum of the two Lebesgue half-charts,
with the exact factor `1/(2π)`, at any attachment angle. -/
theorem integral_haar_eq_signed_halfCircle_sum (F : AddCircle (2*Real.pi) → ℂ)
    (hF : Integrable F μC) (α : AddCircle (2*Real.pi)) :
    (∫ x, F x ∂μC) = (2*(Real.pi:ℂ))⁻¹ *
      ((∫ θ in Ioo 0 Real.pi, F ((θ : AddCircle (2*Real.pi))+α)) +
       (∫ θ in Ioo 0 Real.pi, F (((-θ:ℝ) : AddCircle (2*Real.pi))+α))) := by
  let G : AddCircle (2*Real.pi) → ℂ := fun x => F (x+α)
  have hG := (measurePreserving_add_right μC α).integrable_comp_of_integrable hF
  have hGvol : Integrable G (volume : Measure (AddCircle (2*Real.pi))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact hG.smul_measure ENNReal.ofReal_ne_top
  have hCover := AddCircle.measurePreserving_mk (2*Real.pi) (-Real.pi)
  have hEnd : -Real.pi+2*Real.pi=Real.pi := by ring
  rw [hEnd] at hCover
  have hInt : IntegrableOn (fun θ : ℝ => G (θ : AddCircle (2*Real.pi)))
      (Ioc (-Real.pi) Real.pi) := hCover.integrable_comp_of_integrable hGvol
  have hUnion : Ioc (-Real.pi) Real.pi = Ioc (-Real.pi) 0 ∪ Ioc 0 Real.pi := by
    ext x
    simp only [mem_Ioc,mem_union]
    constructor
    · intro hx; by_cases h : x ≤ 0
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨lt_of_not_ge h,hx.2⟩
    · rintro (hx|hx)
      · exact ⟨hx.1,hx.2.trans Real.pi_pos.le⟩
      · exact ⟨(neg_neg_of_pos Real.pi_pos).trans hx.1,hx.2⟩
  have hDis : Disjoint (Ioc (-Real.pi) (0:ℝ)) (Ioc 0 Real.pi) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy.1
  have hNeg : MeasurePreserving (fun θ : ℝ => -θ)
      (volume.restrict (Ioo 0 Real.pi)) (volume.restrict (Ioo (-Real.pi) 0)) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage
      (s := Ioo (-Real.pi) 0) measurableSet_Ioo
    have he : (fun θ : ℝ => -θ) ⁻¹' Ioo (-Real.pi) 0 = Ioo 0 Real.pi := by
      ext θ
      simp only [mem_preimage,mem_Ioo]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rwa [he] at h
  have hNegInt := hNeg.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding
    (fun θ : ℝ => G (θ : AddCircle (2*Real.pi)))
  have hRot := (measurePreserving_add_right μC α).integral_comp
    (MeasurableEquiv.addRight α).measurableEmbedding F
  rw [← hRot,AddCircle.integral_haarAddCircle,
    ← AddCircle.integral_preimage (2*Real.pi) (-Real.pi),hEnd,hUnion,
    setIntegral_union hDis measurableSet_Ioc
      (hInt.mono_set (by intro x hx; exact ⟨hx.1,hx.2.trans Real.pi_pos.le⟩))
      (hInt.mono_set (by intro x hx; exact ⟨(neg_neg_of_pos Real.pi_pos).trans hx.1,hx.2⟩))]
  rw [← restrict_Ioo_eq_restrict_Ioc,← restrict_Ioo_eq_restrict_Ioc,← hNegInt]
  simp only [G,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

/-- Physical circle positions agree exactly with the rotated signed chart. -/
theorem circleSegmentArc_eq_radialPoint {R : ℝ} {n : ℂ}
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α=n) (σ θ : ℝ) :
    circleSegmentArc R n σ θ =
      circleRadialPoint R (((σ*θ:ℝ):AddCircle (2*Real.pi))+α) := by
  have h := unit_circleRadialPoint_add_angularShift α (σ*θ)
  have hp : 2*Real.pi≠0 := Real.two_pi_pos.ne'
  simp only [circleAngularShift,div_self hp,one_mul,hα] at h
  rw [add_comm α] at h
  have hScale (x : AddCircle (2*Real.pi)) :
      circleRadialPoint R x=(R:ℂ)*circleRadialPoint 1 x := by
    simp only [circleRadialPoint,Complex.ofReal_one,one_mul]
  rw [hScale,h]
  simp only [circleSegmentArc,mul_assoc]

private theorem halfCircle_chart_integral (α : AddCircle (2*Real.pi)) {σ : ℝ} (hσ : |σ|=1)
    (f : FiniteCircleL2) (k : ℝ → ℂ) :
    (∫ θ, k θ * rotatedHalfCircleRestrictionCLM α hσ f θ ∂μR) =
      ∫ θ in Ioo 0 Real.pi, k θ*f (((σ*θ:ℝ):AddCircle (2*Real.pi))+α) := by
  calc
    _ = ∫ θ, (Ioo (0:ℝ) Real.pi).indicator
        (fun θ => k θ*f (((σ*θ:ℝ):AddCircle (2*Real.pi))+α)) θ ∂μR := by
      apply integral_congr_ae
      filter_upwards [coeFn_rotatedHalfCircleRestrictionCLM α hσ f] with θ hθ
      rw [hθ]
      by_cases hm : θ∈Ioo (0:ℝ) Real.pi
      · simp only [indicator_of_mem hm]
      · simp only [indicator_of_notMem hm,mul_zero]
    _ = ∫ θ, k θ*f (((σ*θ:ℝ):AddCircle (2*Real.pi))+α)
        ∂(μR).restrict (Ioo (0:ℝ) Real.pi) := integral_indicator measurableSet_Ioo
    _ = _ := by
      rw [Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr Ioo_subset_Ioi_self]

/-- The unnormalized Haar Cauchy integrand is integrable at every strictly
outgoing segment point for arbitrary circle `L²` data. -/
theorem integrable_adjacentCircleSource {R : ℝ} (hR : 0<R) {n u : ℂ}
    (hn : ‖n‖=1) (ha : 0<(conj n*u).re) {s : ℝ} (hs : 0<s) (f : FiniteCircleL2) :
    Integrable (fun x : AddCircle (2*Real.pi) =>
      (-circleRadialPoint R x/(circleRadialPoint R x-circleSegmentLine R n u s))*f x) μC := by
  have hF : Integrable (f : AddCircle (2*Real.pi) → ℂ) μC :=
    (Lp.memLp f).integrable (by norm_num)
  apply hF.bdd_mul (c := R/((conj n*u).re*s))
  · exact ((continuous_circleRadialPoint R).measurable.neg.div
      ((continuous_circleRadialPoint R).measurable.sub measurable_const)).aestronglyMeasurable
  · apply ae_of_all
    intro x
    have hSep := circleSegment_normal_separation (R := R) (s := s) (u := u) hn
      (show ‖circleRadialPoint R x‖=R by rw [norm_circleRadialPoint,abs_of_pos hR])
    rw [norm_div,norm_neg,norm_circleRadialPoint,abs_of_pos hR]
    apply div_le_div_of_nonneg_left hR.le (mul_pos ha hs)
    simpa only [circleSegmentLine,norm_sub_rev] using hSep

/-- Exact global normalized-Haar representative of the adjacent clockwise
circle-source block, restricted to the finite outgoing segment. -/
theorem coeFn_circleToFiniteSegmentOperator {R : ℝ} (hR : 0<R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0<(conj n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α=n) (L : ℝ)
    (f : FiniteCircleL2) :
    circleToFiniteSegmentOperator hR hn hu ha α hα L f =ᵐ[(μR).restrict (Iic L)]
      fun s => ∫ x : AddCircle (2*Real.pi),
        (-circleRadialPoint R x/(circleRadialPoint R x-circleSegmentLine R n u s))*f x ∂μC := by
  let hp : |(1:ℝ)|=1 := by norm_num
  let hm : |(-1:ℝ)|=1 := by norm_num
  let fp := rotatedHalfCircleRestrictionCLM α hp f
  let fm := rotatedHalfCircleRestrictionCLM α hm f
  let Ap := circleToSegmentOperator hR hn hu hp ha L fp
  let Am := circleToSegmentOperator hR hn hu hm ha L fm
  have hAp := coeFn_circleToSegmentOperator hR hn hu hp ha L fp
  have hAm := coeFn_circleToSegmentOperator hR hn hu hm ha L fm
  have hAdd := Lp.coeFn_add Ap Am
  have hMem : ∀ᵐ s ∂(μR).restrict (Iic L), s∈Ioc 0 L := by
    rw [finiteSegmentMeasure_eq]
    exact ae_restrict_mem measurableSet_Ioc
  filter_upwards [coeFn_restrictFiniteSegment L (circleToSegmentHaarOperator hR hn hu ha α hα L f),
    ae_restrict_of_ae hAp,ae_restrict_of_ae hAm,ae_restrict_of_ae hAdd,hMem]
    with s hRest hAp hAm hAdd hs
  change restrictFiniteSegment L (Ap+Am) s = _
  change restrictFiniteSegment L (Ap+Am) s = (Ap+Am) s at hRest
  rw [hRest,hAdd,Pi.add_apply,hAp,hAm]
  dsimp only [fp,fm]
  change (∫ θ, circleToSegmentKernel R n u 1 L s θ *
      rotatedHalfCircleRestrictionCLM α hp f θ ∂μR) +
    (∫ θ, circleToSegmentKernel R n u (-1) L s θ *
      rotatedHalfCircleRestrictionCLM α hm f θ ∂μR) = _
  rw [halfCircle_chart_integral α hp f,halfCircle_chart_integral α hm f]
  let F : AddCircle (2*Real.pi) → ℂ := fun x =>
    (-circleRadialPoint R x/(circleRadialPoint R x-circleSegmentLine R n u s))*f x
  have hTerm (σ : ℝ) :
      (∫ θ in Ioo 0 Real.pi, circleToSegmentKernel R n u σ L s θ*
        f (((σ*θ:ℝ):AddCircle (2*Real.pi))+α)) =
      (2*(Real.pi:ℂ))⁻¹ * ∫ θ in Ioo 0 Real.pi,
        F (((σ*θ:ℝ):AddCircle (2*Real.pi))+α) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    rw [circleToSegmentKernel,ite_eq_left (show θ≤Real.pi ∧ s≤L from ⟨hθ.2.le,hs.2⟩),
      circleSegmentArc_eq_radialPoint α hα]
    dsimp only [F]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hTerm 1,hTerm (-1),← mul_add]
  have hF := integrable_adjacentCircleSource hR hn ha hs.1 f
  simpa only [one_mul,neg_one_mul,F] using
    (integral_haar_eq_signed_halfCircle_sum F hF α).symm

private theorem signedHalfCircleExtension_indicator (σ : ℝ) (g : ℝ → ℂ) :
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

/-- The two raw signed extensions reconstruct any circle function almost everywhere. -/
theorem signedHalfCircleExtension_global_add (G : AddCircle (2*Real.pi) → ℂ)
    (α : AddCircle (2*Real.pi)) :
    (fun x => signedHalfCircleExtension 1 (fun θ => G ((θ:AddCircle (2*Real.pi))+α)) (x-α) +
      signedHalfCircleExtension (-1) (fun θ => G (((-θ:ℝ):AddCircle (2*Real.pi))+α)) (x-α)) =ᵐ[μC] G := by
  have hAvoidReal : ∀ᵐ θ ∂volume.restrict (Ioc (-Real.pi) (-Real.pi+2*Real.pi)),
      θ≠0 ∧ θ≠Real.pi :=
    (((volume:Measure ℝ).ae_ne (0:ℝ)).and ((volume:Measure ℝ).ae_ne Real.pi)).filter_mono
      (ae_mono Measure.restrict_le_self)
  have hAvoid := (measurePreserving_circlePrincipalAngle.quasiMeasurePreserving.ae hAvoidReal).filter_mono
    (ae_mono haarCircle_le_volume)
  have hAvoidRot := (measurePreserving_add_right μC (-α)).quasiMeasurePreserving.ae hAvoid
  filter_upwards [hAvoidRot] with x hx
  let θ : ℝ := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) (x-α) : ℝ)
  have hθlo : -Real.pi<θ := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) (x-α)).property.1
  have hθhi : θ≤Real.pi := by
    have hh := (AddCircle.equivIoc (2*Real.pi) (-Real.pi) (x-α)).property.2
    dsimp [θ]
    linarith
  have hx' : θ≠0 ∧ θ≠Real.pi := by
    simpa only [θ,circlePrincipalAngle,sub_eq_add_neg] using hx
  have hθhi' : θ<Real.pi := lt_of_le_of_ne hθhi hx'.2
  have hco : (θ:AddCircle (2*Real.pi))=x-α := AddCircle.coe_equivIoc
  simp only [signedHalfCircleExtension,AddCircle.liftIoc,Set.domRestrict_def,Function.comp_def,
    one_mul,neg_one_mul]
  change (Ioo (0:ℝ) Real.pi).indicator (fun θ => G ((θ:AddCircle (2*Real.pi))+α)) θ +
    (Ioo (0:ℝ) Real.pi).indicator (fun θ => G (((-θ:ℝ):AddCircle (2*Real.pi))+α)) (-θ) = G x
  by_cases hθpos : 0<θ
  · have hMem : θ∈Ioo (0:ℝ) Real.pi := ⟨hθpos,hθhi'⟩
    have hNot : -θ∉Ioo (0:ℝ) Real.pi := by intro hh; linarith [hh.1]
    simp only [indicator_of_mem hMem,indicator_of_notMem hNot,add_zero,hco,sub_add_cancel]
  · have hθneg : θ<0 := lt_of_le_of_ne (le_of_not_gt hθpos) hx'.1
    have hMem : -θ∈Ioo (0:ℝ) Real.pi := ⟨by linarith,by linarith⟩
    have hNot : θ∉Ioo (0:ℝ) Real.pi := by intro hh; linarith [hh.1]
    simp only [indicator_of_mem hMem,indicator_of_notMem hNot,zero_add,neg_neg,hco,sub_add_cancel]

/-- Exact global representative of the adjacent outgoing-segment source block. -/
theorem coeFn_finiteSegmentToCircleOperator {R : ℝ} (hR : 0<R) {n u : ℂ}
    (hn : ‖n‖=1) (hu : ‖u‖=1) (ha : 0<(conj n*u).re)
    (α : AddCircle (2*Real.pi)) (hα : circleRadialPoint 1 α=n) (L : ℝ)
    (f : FiniteSegmentL2 L) :
    finiteSegmentToCircleOperator hR hn hu ha α hα L f =ᵐ[μC]
      fun x => ∫ s in Ioc 0 L,
        (u/((2*(Real.pi:ℂ)*I)*(circleSegmentLine R n u s-circleRadialPoint R x)))*f s := by
  let G : AddCircle (2*Real.pi) → ℂ := fun x => ∫ s in Ioc 0 L,
    (u/((2*(Real.pi:ℂ)*I)*(circleSegmentLine R n u s-circleRadialPoint R x)))*f s
  let zf := zeroExtendFiniteSegment L f
  have hChart (σ : ℝ) (hσ : |σ|=1) :
      segmentToCircleOperator hR hn hu hσ ha L zf =ᵐ[μR]
        (Ioo (0:ℝ) Real.pi).indicator
          (fun θ => G (((σ*θ:ℝ):AddCircle (2*Real.pi))+α)) := by
    filter_upwards [coeFn_segmentToCircleOperator hR hn hu hσ ha L zf,
      ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae ((volume:Measure ℝ).ae_ne Real.pi)] with θ hθ hPos hNe
    by_cases hHalf : θ<Real.pi
    · have hMem : θ∈Ioo (0:ℝ) Real.pi := ⟨hPos,hHalf⟩
      rw [indicator_of_mem hMem,hθ]
      change (∫ s, segmentToCircleKernel R n u σ L θ s*zeroExtendFiniteSegment L f s ∂μR)=_
      rw [integral_zeroExtendFiniteSegment]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hCut : θ≤Real.pi ∧ s≤L := ⟨hHalf.le,hs.2⟩
      simp only [segmentToCircleKernel,hCut,and_self,ite_true,
        circleSegmentArc_eq_radialPoint α hα]
    · have hNot : θ∉Ioo (0:ℝ) Real.pi := by intro hh; exact hHalf hh.2
      rw [indicator_of_notMem hNot,hθ]
      have hGt : Real.pi<θ := lt_of_le_of_ne (le_of_not_gt hHalf) (Ne.symm hNe)
      simp only [segmentToCircleKernel,not_le.mpr hGt,false_and,ite_false,zero_mul,integral_zero]
  have hSplice (σ : ℝ) (hσ : |σ|=1) :
      rotatedHalfCircleSpliceCLM α hσ (segmentToCircleOperator hR hn hu hσ ha L zf) =ᵐ[μC]
        fun x => signedHalfCircleExtension σ
          (fun θ => G (((σ*θ:ℝ):AddCircle (2*Real.pi))+α)) (x-α) := by
    have hExt := signedHalfCircleExtension_congr hσ (hChart σ hσ)
    rw [signedHalfCircleExtension_indicator] at hExt
    have hExtRot := (measurePreserving_add_right μC (-α)).quasiMeasurePreserving.ae hExt
    filter_upwards [coeFn_rotatedHalfCircleSpliceCLM α hσ
      (segmentToCircleOperator hR hn hu hσ ha L zf),hExtRot] with x hx hE
    exact hx.trans (by simpa only [sub_eq_add_neg] using hE)
  let hp : |(1:ℝ)|=1 := by norm_num
  let hm : |(-1:ℝ)|=1 := by norm_num
  have hP := hSplice 1 hp
  have hM := hSplice (-1) hm
  have hAdd := Lp.coeFn_add
    (rotatedHalfCircleSpliceCLM α hp (segmentToCircleOperator hR hn hu hp ha L zf))
    (rotatedHalfCircleSpliceCLM α hm (segmentToCircleOperator hR hn hu hm ha L zf))
  filter_upwards [hP,hM,hAdd,signedHalfCircleExtension_global_add G α] with x hP hM hAdd hG
  change (rotatedHalfCircleSpliceCLM α hp (segmentToCircleOperator hR hn hu hp ha L zf) +
    rotatedHalfCircleSpliceCLM α hm (segmentToCircleOperator hR hn hu hm ha L zf)) x=G x
  rw [hAdd,Pi.add_apply,hP,hM]
  simpa only [one_mul,neg_one_mul] using hG

end PainleveOrthogonalSymplectic
