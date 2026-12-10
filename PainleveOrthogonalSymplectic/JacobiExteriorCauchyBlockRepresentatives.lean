module

public import PainleveOrthogonalSymplectic.JacobiExteriorCauchyBlocks
public import PainleveOrthogonalSymplectic.RHAdjacentCircleSegmentRepresentatives
import Mathlib.Tactic

/-! Physical contour-integral representatives of every exterior circle/segment block. -/
open Complex Filter MeasureTheory Set
open scoped Real Topology ENNReal ComplexConjugate
@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic
namespace JacobiExteriorContour

local notation "μC" => (@AddCircle.haarAddCircle (2*Real.pi) rhFiniteCircle_period_pos)
local notation "μR" => (Measure.restrict (volume : Measure ℝ) (Ioi (0 : ℝ)))
variable {r : ℝ} (P : JacobiExteriorContour r)

/-- Physical point of either matching circle, with its actual center `0` or `1`. -/
def circlePoint (_P : JacobiExteriorContour r) (j : Fin 2) (x : AddCircle (2*Real.pi)) : ℂ :=
  center j+circleRadialPoint r x

/-- The adjacent outgoing line is precisely the physical piece translated to its circle center. -/
theorem adjacent_line_eq_point_sub_center (k : Piece) (s : ℝ) :
    circleSegmentLine r (P.attachmentNormal k) (P.direction k) s = P.point k s-center k.2 := by
  rw [circleSegmentLine,P.circle_scale_attachmentNormal]
  unfold point
  ring

/-- Every actual circle-source block is the clockwise contour integral in physical coordinates. -/
theorem coeFn_circleToSegment (j : Fin 2) (k : Piece) (f : FiniteCircleL2) :
    P.circleToSegment j k f =ᵐ[(μR).restrict (Iic (P.length k))]
      fun s => ∫ x : AddCircle (2*Real.pi),
        (-circleRadialPoint r x/(P.circlePoint j x-P.point k s))*f x ∂μC := by
  unfold circleToSegment
  split_ifs with hj
  · have hA := coeFn_circleToFiniteSegmentOperator P.upper.radius_pos
      (P.norm_attachmentNormal k) (P.norm_direction k) (P.attachmentNormal_projection k)
      (P.attachmentAngle k) (P.circleRadialPoint_attachmentAngle k) (P.length k) f
    filter_upwards [hA] with s hs
    rw [hs]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    rw [P.adjacent_line_eq_point_sub_center]
    have hDen : circleRadialPoint r x-(P.point k s-center k.2) = P.circlePoint j x-P.point k s := by
      rw [hj,circlePoint]
      ring
    rw [hDen]
  · have hA := coeFn_separatedCircleToFiniteSegment P.upper.radius_pos.le (P.length_pos k).le
      (sub_pos.mpr P.upper.radius_lt_half) (P.attachment k-center j) (P.direction k)
      (fun _ hs _ hz => P.opposite_separation k j hj (Ioc_subset_Icc_self hs) hz) f
    filter_upwards [hA] with s hs
    rw [hs]
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    have hDen : circleRadialPoint r x-(P.attachment k-center j+P.direction k*(s:ℂ)) =
        P.circlePoint j x-P.point k s := by
      unfold circlePoint point
      ring
    rw [hDen]

/-- Every actual segment-source block is its physical oriented Cauchy integral;
right-hand pieces carry the reversed orientation sign. -/
theorem coeFn_segmentToCircle (k : Piece) (j : Fin 2) (f : FiniteSegmentL2 (P.length k)) :
    P.segmentToCircle k j f =ᵐ[μC]
      fun x => (if P.outward k then (1:ℂ) else -1) * ∫ s in Ioc 0 (P.length k),
        (P.direction k/((2*(Real.pi:ℂ)*I)*(P.point k s-P.circlePoint j x)))*f s := by
  let B : FiniteSegmentL2 (P.length k) →L[ℂ] FiniteCircleL2 :=
    if hj : j=k.2 then
      finiteSegmentToCircleOperator P.upper.radius_pos (P.norm_attachmentNormal k) (P.norm_direction k)
        (P.attachmentNormal_projection k) (P.attachmentAngle k) (P.circleRadialPoint_attachmentAngle k) (P.length k)
    else
      separatedFiniteSegmentToCircle P.upper.radius_pos.le (P.length_pos k).le
        (sub_pos.mpr P.upper.radius_lt_half) (P.attachment k-center j) (P.norm_direction k)
        (fun _ hs _ hz => P.opposite_separation k j hj (Ioc_subset_Icc_self hs) hz)
  have hBase : B f =ᵐ[μC] fun x => ∫ s in Ioc 0 (P.length k),
      (P.direction k/((2*(Real.pi:ℂ)*I)*(P.point k s-P.circlePoint j x)))*f s := by
    dsimp only [B]
    split_ifs with hj
    · have hA := coeFn_finiteSegmentToCircleOperator P.upper.radius_pos
        (P.norm_attachmentNormal k) (P.norm_direction k) (P.attachmentNormal_projection k)
        (P.attachmentAngle k) (P.circleRadialPoint_attachmentAngle k) (P.length k) f
      filter_upwards [hA] with x hx
      rw [hx]
      apply integral_congr_ae
      apply ae_of_all
      intro s
      dsimp only
      rw [P.adjacent_line_eq_point_sub_center]
      have hDen : P.point k s-center k.2-circleRadialPoint r x=P.point k s-P.circlePoint j x := by
        rw [hj,circlePoint]
        ring
      rw [hDen]
    · have hA := coeFn_separatedFiniteSegmentToCircle P.upper.radius_pos.le (P.length_pos k).le
        (sub_pos.mpr P.upper.radius_lt_half) (P.attachment k-center j) (P.norm_direction k)
        (fun _ hs _ hz => P.opposite_separation k j hj (Ioc_subset_Icc_self hs) hz) f
      filter_upwards [hA] with x hx
      rw [hx]
      apply integral_congr_ae
      apply ae_of_all
      intro s
      dsimp only
      have hDen : P.attachment k-center j+P.direction k*(s:ℂ)-circleRadialPoint r x =
          P.point k s-P.circlePoint j x := by
        unfold circlePoint point
        ring
      rw [hDen]
  have hOp : P.segmentToCircle k j=if P.outward k then B else -B := rfl
  rw [hOp]
  by_cases hOut : P.outward k
  · simpa only [hOut,ite_true,one_mul] using hBase
  · simp only [hOut]
    filter_upwards [Lp.coeFn_neg (B f),hBase] with x hNeg hx
    change (-(B f)) x=_
    rw [hNeg,Pi.neg_apply,hx]
    simp

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
