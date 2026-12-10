module

public import SineBetaBKT.CircularPairTestTransfer
public import SineBetaBKT.ConfigurationFactorialTests
import SineBetaBKT.ConfigurationLawUniqueness
import SineBetaBKT.CorrelationDensity

/-! Raw bulk configurations and their continuous density can be
transported to the unit-intensity statements by the same dilation. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported Topology

namespace SineBetaBKT

/-- Pull back a compactly supported test along a homeomorphism. -/
def pullbackCompactTest {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [R1Space X]
    (e : X ≃ₜ Y) (f : Y →C_c ℝ) : X →C_c ℝ := by
  refine ⟨⟨fun x => f (e x), f.continuous.comp e.continuous⟩,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image e.symm.continuous)
  intro x hx
  refine ⟨e x,subset_tsupport _ hx,e.symm_apply_apply x⟩

/-- Apply a line homeomorphism to the points of a locally finite configuration. -/
def mapConfiguration (e : ℝ ≃ₜ ℝ) (C : Configuration) : Configuration := by
  refine ⟨e '' C.val,fun K hK => ?_⟩
  have h := (C.property _ (hK.image e.symm.continuous)).image e
  apply h.subset
  rintro _ ⟨⟨x,hx,rfl⟩,hy⟩
  exact ⟨x,⟨hx,e x,hy,e.symm_apply_apply x⟩,rfl⟩

theorem pointSum_mapConfiguration (e : ℝ ≃ₜ ℝ) (C : Configuration) (f : ℝ →C_c ℝ) :
    pointSum f (mapConfiguration e C) = pointSum (pullbackCompactTest e f) C := by
  let E := e.toEquiv.image C.val
  unfold pointSum
  exact (E.tsum_eq (fun p => f (p:ℝ))).symm

theorem pairSum_mapConfiguration (e : ℝ ≃ₜ ℝ) (C : Configuration) (f : (ℝ × ℝ) →C_c ℝ) :
    pairSum f (mapConfiguration e C) = pairSum (pullbackCompactTest (e.prodCongr e) f) C := by
  let E := e.toEquiv.image C.val
  let D : {p : C.val × C.val // p.1 ≠ p.2} ≃
      {p : (mapConfiguration e C).val × (mapConfiguration e C).val // p.1 ≠ p.2} :=
    (E.prodCongr E).subtypeEquiv (fun p => not_congr E.injective.eq_iff.symm)
  unfold pairSum
  exact (D.tsum_eq (fun p => f ((p.val.1:ℝ),(p.val.2:ℝ)))).symm

theorem continuous_mapConfiguration (e : ℝ ≃ₜ ℝ) : Continuous (mapConfiguration e) := by
  change @Continuous Configuration Configuration _ (⨅ f : ℝ →C_c ℝ,
    TopologicalSpace.induced (pointSum f) inferInstance) (mapConfiguration e)
  rw [continuous_iInf_rng]
  intro f
  apply continuous_induced_rng.mpr
  rw [show pointSum f ∘ mapConfiguration e = pointSum (pullbackCompactTest e f) from
    funext (fun C => pointSum_mapConfiguration e C f)]
  exact continuous_pointSum (pullbackCompactTest e f)

private theorem mapConfiguration_inverse (e : ℝ ≃ₜ ℝ) (C : Configuration) :
    mapConfiguration e.symm (mapConfiguration e C) = C := by
  apply Subtype.ext
  change e.symm '' (e '' C.val) = C.val
  rw [image_image]
  simp only [e.symm_apply_apply,image_id']


 
def rawCircularConfiguration (N : ℕ) (θ : Fin N → ℝ) : Configuration :=
  mapConfiguration (Homeomorph.mulLeft₀ (2*Real.pi) Real.two_pi_pos.ne') (circularConfiguration N θ)

theorem rawCircularConfiguration_val (N : ℕ) (θ : Fin N → ℝ) :
    (rawCircularConfiguration N θ).val = range (fun j : Fin N => (N:ℝ)*θ j) := by
  change (fun x : ℝ => (2*Real.pi)*x) '' range (fun j : Fin N => (N:ℝ)*θ j/(2*Real.pi)) = _
  rw [← range_comp]
  congr 1
  funext j
  change (2*Real.pi)*((N:ℝ)*θ j/(2*Real.pi)) = (N:ℝ)*θ j
  field_simp [Real.two_pi_pos.ne']


 
theorem isSineBeta_of_raw_vague_limit {β : ℝ} (hβ : 0 < β) (P : Measure Configuration)
    [IsProbabilityMeasure P]
    (lim : ∀ F : Configuration →ᵇ ℝ,
      Tendsto (fun N => ∫ θ, F (rawCircularConfiguration N θ) ∂circularAngleMeasure N β)
        atTop (𝓝 (∫ C, F C ∂P))) :
    IsSineBeta β (P.map (mapConfiguration (Homeomorph.mulLeft₀ (2*Real.pi) Real.two_pi_pos.ne').symm)) := by
  let e := Homeomorph.mulLeft₀ (2*Real.pi) Real.two_pi_pos.ne'
  have hc := continuous_mapConfiguration e.symm
  let _ : IsProbabilityMeasure (P.map (mapConfiguration e.symm)) := ⟨by
    rw [Measure.map_apply hc.measurable MeasurableSet.univ,preimage_univ,measure_univ]⟩
  refine ⟨inferInstance,fun F => ⟨fun N => integrable_boundedContinuous_circularConfiguration N hβ F, ?_⟩⟩
  let G := F.compContinuous ⟨_,hc⟩
  have hIntegral : (∫ C, F C ∂P.map (mapConfiguration e.symm)) = ∫ C, G C ∂P :=
    integral_map hc.measurable.aemeasurable F.continuous.aestronglyMeasurable
  rw [hIntegral]
  apply (lim G).congr
  intro N
  apply integral_congr_ae
  apply ae_of_all
  intro θ
  change F (mapConfiguration e.symm (mapConfiguration e (circularConfiguration N θ))) =
    F (circularConfiguration N θ)
  rw [mapConfiguration_inverse]

/-- Continuous raw density transport uses the same configuration
pushforward and the two-coordinate Lebesgue Jacobian. -/
theorem isContinuousFactorialTwoPoint_of_raw {c : ℝ} (hc : 0 < c)
    {P : Measure Configuration} {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint P ρ) :
    IsContinuousFactorialTwoPoint
      (P.map (mapConfiguration (Homeomorph.mulLeft₀ c hc.ne')))
      (rawPairDensity c ρ) := by
  refine ⟨continuous_rawPairDensity c hρ.1,fun f hf => ?_⟩
  let e := Homeomorph.mulLeft₀ c hc.ne'
  let T := mapConfiguration e
  let g := pullbackCompactTest (e.prodCongr e) f
  obtain ⟨hi,he⟩ := hρ.2 g (fun p => hf (c • p))
  have hm := (continuous_mapConfiguration e).measurable
  have hp (C : Configuration) : pairSum f (T C) = pairSum g C :=
    pairSum_mapConfiguration e C f
  have hcomp : pairSum f ∘ T = pairSum g := funext hp
  have hFi : AEStronglyMeasurable (pairSum f) (P.map T) := (continuous_pairSum f).aestronglyMeasurable
  have hF : Integrable (pairSum f) (P.map T) :=
    (integrable_map_measure hFi hm.aemeasurable).2 (by rwa [hcomp])
  refine ⟨hF,?_⟩
  change (∫ C, pairSum f C ∂P.map T) = ∫ z, f z*rawPairDensity c ρ z ∂pairVolume
  calc
    _ = ∫ C, pairSum g C ∂P := (integral_map hm.aemeasurable hFi).trans (integral_congr_ae (ae_of_all _ hp))
    _ = _ := he.trans (integral_rawPairDensity hc (fun z => f z) ρ).symm

/-- Explicit specialization to the unit-intensity convention used in Theorem 1.1. -/
theorem isContinuousFactorialTwoPoint_unit_of_raw
    {P : Measure Configuration} {ρ : ℝ × ℝ → ℝ} (hρ : IsContinuousFactorialTwoPoint P ρ) :
    IsContinuousFactorialTwoPoint
      (P.map (mapConfiguration (Homeomorph.mulLeft₀ (2*Real.pi) Real.two_pi_pos.ne').symm))
      (fun z => (2*Real.pi)^2 * ρ ((2*Real.pi) • z)) := by
  let L := 2*Real.pi
  have hL : 0 < L := Real.two_pi_pos
  have hI : 0 < L⁻¹ := inv_pos.mpr hL
  have hT : mapConfiguration (Homeomorph.mulLeft₀ L hL.ne').symm =
      mapConfiguration (Homeomorph.mulLeft₀ L⁻¹ hI.ne') := by
    funext C
    apply Subtype.ext
    rfl
  have hD : rawPairDensity L⁻¹ ρ = (fun z => L^2 * ρ (L • z)) := by
    funext z
    rw [rawPairDensity,inv_pow,inv_inv,inv_inv]
  change IsContinuousFactorialTwoPoint (P.map (mapConfiguration (Homeomorph.mulLeft₀ L hL.ne').symm))
    (fun z => L^2 * ρ (L • z))
  rw [hT,← hD]
  exact isContinuousFactorialTwoPoint_of_raw hI hρ


 
theorem continuousFactorialTwoPointStatement_of_raw_vague_limit
    (hSource : ∀ β : ℝ, 0 < β → ∃ Q : Measure Configuration,
      IsProbabilityMeasure Q ∧
      (∀ F : Configuration →ᵇ ℝ,
        Tendsto (fun N => ∫ θ, F (rawCircularConfiguration N θ) ∂circularAngleMeasure N β)
          atTop (𝓝 (∫ C, F C ∂Q))) ∧
      ∃ ρ, IsContinuousFactorialTwoPoint Q ρ) :
    continuousFactorialTwoPointStatement := by
  intro β hβ P hP
  obtain ⟨Q,hQ,hLim,ρ,hρ⟩ := hSource β hβ
  let _ := hQ
  have hEq := isSineBeta_unique (isSineBeta_of_raw_vague_limit hβ Q hLim) hP
  have hUnit : IsContinuousFactorialTwoPoint P (fun z => (2*Real.pi)^2 * ρ ((2*Real.pi) • z)) :=
    hEq ▸ isContinuousFactorialTwoPoint_unit_of_raw hρ
  exact ⟨_,hUnit,fun _ h => h.unique hUnit⟩


 
theorem hasUnitIntensity_of_raw {P : Measure Configuration}
    (h : ∀ f : ℝ →C_c ℝ, (∀ x, 0 ≤ f x) →
      Integrable (pointSum f) P ∧
        (∫ C, pointSum f C ∂P) = (2*Real.pi)⁻¹*(∫ x, f x)) :
    HasUnitIntensity (P.map (mapConfiguration (Homeomorph.mulLeft₀ (2*Real.pi) Real.two_pi_pos.ne').symm)) := by
  intro f hf
  let L := 2*Real.pi
  have hL : 0 < L := Real.two_pi_pos
  let e := (Homeomorph.mulLeft₀ L hL.ne').symm
  let g := pullbackCompactTest e f
  let T := mapConfiguration e
  have hm := (continuous_mapConfiguration e).measurable
  obtain ⟨hi,he⟩ := h g (fun x => hf (L⁻¹*x))
  have hcomp : pointSum f ∘ T = pointSum g := funext fun C => pointSum_mapConfiguration e C f
  have hFi : AEStronglyMeasurable (pointSum f) (P.map T) := (continuous_pointSum f).aestronglyMeasurable
  refine ⟨(integrable_map_measure hFi hm.aemeasurable).2 (by rwa [hcomp]),?_⟩
  have hG : (∫ x, g x) = L*(∫ x, f x) := by
    change (∫ x, f (L⁻¹*x)) = _
    rw [Measure.integral_comp_mul_left,inv_inv,abs_of_pos hL,smul_eq_mul]
  change (∫ C, pointSum f C ∂P.map T) = _
  calc
    _ = ∫ C, pointSum g C ∂P := (integral_map hm.aemeasurable hFi).trans (by
      change (∫ C, (pointSum f ∘ T) C ∂P) = _
      rw [hcomp])
    _ = _ := by rw [he,hG,← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]

end SineBetaBKT
