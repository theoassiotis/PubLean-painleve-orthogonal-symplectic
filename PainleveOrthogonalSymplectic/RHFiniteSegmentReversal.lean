module

public import PainleveOrthogonalSymplectic.RHFiniteSegmentInteractions
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic

/-! Arclength reversal and exact oriented Cauchy kernels on finite segments. -/
open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

local notation "μR" => (Measure.restrict (volume : Measure ℝ) (Ioi (0 : ℝ)))

/-- Reflection preserves the finite arclength measure, including its endpoint convention. -/
theorem measurePreserving_finiteSegmentReversal (L : ℝ) :
    MeasurePreserving (fun s : ℝ => L-s) ((μR).restrict (Iic L)) ((μR).restrict (Iic L)) := by
  rw [finiteSegmentMeasure_eq, restrict_Ioc_eq_restrict_Icc]
  have h := (volume.measurePreserving_sub_left L).restrict_preimage (s := Icc 0 L) measurableSet_Icc
  have he : (fun s : ℝ => L-s) ⁻¹' Icc 0 L = Icc 0 L := by
    ext s
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rwa [he] at h

/-- Arclength reversal on finite-segment `L²`. -/
def finiteSegmentReversal (L : ℝ) : FiniteSegmentL2 L →ₗᵢ[ℂ] FiniteSegmentL2 L :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun s : ℝ => L-s) (measurePreserving_finiteSegmentReversal L)

/-- The reversal is literally `f(L-s)` almost everywhere. -/
theorem coeFn_finiteSegmentReversal (L : ℝ) (f : FiniteSegmentL2 L) :
    finiteSegmentReversal L f =ᵐ[(μR).restrict (Iic L)] fun s => f (L-s) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_finiteSegmentReversal L)

@[simp] theorem finiteSegmentReversal_apply_twice (L : ℝ) (f : FiniteSegmentL2 L) :
    finiteSegmentReversal L (finiteSegmentReversal L f) = f := by
  apply Lp.ext
  have h := (measurePreserving_finiteSegmentReversal L).quasiMeasurePreserving.ae
    (coeFn_finiteSegmentReversal L f)
  filter_upwards [coeFn_finiteSegmentReversal L (finiteSegmentReversal L f), h] with s h₁ h₂
  rw [h₁,h₂]
  congr 1
  ring

@[simp] theorem norm_finiteSegmentReversal_apply (L : ℝ) (f : FiniteSegmentL2 L) :
    ‖finiteSegmentReversal L f‖ = ‖f‖ := (finiteSegmentReversal L).norm_map f

/-- Exact Lebesgue substitution for arclength reversal, without an integrability premise. -/
theorem integral_finiteSegment_reverse (L : ℝ) (g : ℝ → ℂ) :
    (∫ s in Ioc 0 L, g (L-s)) = ∫ s in Ioc 0 L, g s := by
  have h := (measurePreserving_finiteSegmentReversal L).integral_comp
    (MeasurableEquiv.subLeft L).measurableEmbedding g
  simpa only [finiteSegmentMeasure_eq] using h

/-- Reversing the density reverses the integration kernel, with no orientation sign. -/
theorem integral_finiteSegmentReversal_density (L : ℝ) (f : FiniteSegmentL2 L) (k : ℝ → ℂ) :
    (∫ s in Ioc 0 L, k s * finiteSegmentReversal L f s) =
      ∫ s in Ioc 0 L, k (L-s) * f s := by
  calc
    _ = ∫ s in Ioc 0 L, k s * f (L-s) := by
      apply integral_congr_ae
      have h : (fun s : ℝ => finiteSegmentReversal L f s) =ᵐ[volume.restrict (Ioc 0 L)]
          fun s => f (L-s) := by
        simpa only [finiteSegmentMeasure_eq] using coeFn_finiteSegmentReversal L f
      filter_upwards [h] with s hs
      rw [hs]
    _ = ∫ s in Ioc 0 L, k (L-s) * f s := by
      simpa only [sub_sub_cancel] using integral_finiteSegment_reverse L (fun s => k (L-s)*f s)

/-- Attachment-coordinate Cauchy kernel for two segments meeting at their far endpoint. -/
def finiteBridgeSegmentKernel (outward : Bool) (p q u v : ℂ) (r s : ℝ) : ℂ :=
  (if outward then 1 else -1) * (((2*(Real.pi:ℂ)*I)⁻¹*u)/((p+u*(s:ℂ))-(q+v*(r:ℂ))))

/-- Exact sign conversion at a common far endpoint: both radial directions reverse,
while only the source orientation Boolean toggles. -/
theorem finiteSharedEndpointKernel_reverse_eq (L M : ℝ) (outward : Bool)
    (p q u v : ℂ) (hBridge : p+u*(L:ℂ)=q+v*(M:ℂ)) (r s : ℝ) :
    finiteSharedEndpointKernel (!outward) (-u) (-v) (M-r) (L-s) =
      finiteBridgeSegmentKernel outward p q u v r s := by
  have hDen : (-u)*((L-s:ℝ):ℂ)-(-v)*((M-r:ℝ):ℂ) =
      (p+u*(s:ℂ))-(q+v*(r:ℂ)) := by
    push_cast
    linear_combination -hBridge
  rw [finiteSharedEndpointKernel, finiteBridgeSegmentKernel, hDen]
  cases outward <;> norm_num only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- The exact bounded interaction in attachment-to-bridge coordinates. -/
def finiteSegmentBridgeOperator (L M : ℝ) (outward : Bool) {u v : ℂ}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : u ≠ v) :
    FiniteSegmentL2 L →L[ℂ] FiniteSegmentL2 M :=
  (finiteSegmentReversal M).toContinuousLinearMap.comp
    ((finiteSegmentSharedEndpointOperator L M (!outward) (u := -u) (v := -v)
      (by simpa using hu) (by simpa using hv) (by simpa using huv)).comp
        (finiteSegmentReversal L).toContinuousLinearMap)

theorem norm_finiteSegmentBridgeOperator_le (L M : ℝ) (outward : Bool) {u v : ℂ}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : u ≠ v) :
    ‖finiteSegmentBridgeOperator L M outward hu hv huv‖ ≤ 4*(1/(2*Real.pi*(‖u-v‖/2))) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  change ‖finiteSegmentReversal M
    (finiteSegmentSharedEndpointOperator L M (!outward) (u := -u) (v := -v)
      (by simpa using hu) (by simpa using hv) (by simpa using huv) (finiteSegmentReversal L f))‖ ≤ _
  rw [norm_finiteSegmentReversal_apply]
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  rw [norm_finiteSegmentReversal_apply]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [neg_sub_neg, norm_sub_rev] using
    norm_finiteSegmentSharedEndpointOperator_le L M (!outward)
      (u := -u) (v := -v) (by simpa using hu) (by simpa using hv) (by simpa using huv)

/-- The conjugated shared-endpoint operator has the literal signed Cauchy kernel
in the original attachment coordinates. -/
theorem coeFn_finiteSegmentBridgeOperator (L M : ℝ) (outward : Bool) (p q : ℂ) {u v : ℂ}
    (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : u ≠ v)
    (hBridge : p+u*(L:ℂ)=q+v*(M:ℂ)) (f : FiniteSegmentL2 L) :
    finiteSegmentBridgeOperator L M outward hu hv huv f =ᵐ[(μR).restrict (Iic M)]
      fun r => ∫ s in Ioc 0 L, finiteBridgeSegmentKernel outward p q u v r s * f s := by
  have hA := coeFn_finiteSegmentSharedEndpointOperator L M (!outward)
    (u := -u) (v := -v) (by simpa using hu) (by simpa using hv) (by simpa using huv)
    (finiteSegmentReversal L f)
  have hAr := (measurePreserving_finiteSegmentReversal M).quasiMeasurePreserving.ae hA
  filter_upwards [coeFn_finiteSegmentReversal M
    (finiteSegmentSharedEndpointOperator L M (!outward) (u := -u) (v := -v)
      (by simpa using hu) (by simpa using hv) (by simpa using huv) (finiteSegmentReversal L f)),hAr]
    with r hR hK
  change finiteSegmentReversal M
    (finiteSegmentSharedEndpointOperator L M (!outward) (u := -u) (v := -v)
      (by simpa using hu) (by simpa using hv) (by simpa using huv) (finiteSegmentReversal L f)) r = _
  rw [hR,hK,integral_finiteSegmentReversal_density]
  apply integral_congr_ae
  filter_upwards [] with s
  rw [finiteSharedEndpointKernel_reverse_eq L M outward p q u v hBridge]

end PainleveOrthogonalSymplectic
