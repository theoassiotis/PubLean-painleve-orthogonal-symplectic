module

public import PainleveOrthogonalSymplectic.JacobiExteriorContour
public import PainleveOrthogonalSymplectic.RHSeparatedCircleSegment
public import PainleveOrthogonalSymplectic.RHFinitePolygonSegmentBlocks
import all PainleveOrthogonalSymplectic.CircleFourierRegularity
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The circle–segment blocks for the exact finite Jacobi error contour. -/

open Complex Filter MeasureTheory Set
open scoped ENNReal ComplexConjugate

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

open private exists_unit_circleRadialPoint from PainleveOrthogonalSymplectic.CircleFourierRegularity

namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

theorem opposite_separation (k : Piece) (j : Fin 2) (hj : j ≠ k.2)
    {s : ℝ} (hs : s ∈ Icc 0 (P.length k)) {z : ℂ} (hz : ‖z‖ = r) :
    1/2-r ≤ ‖(P.attachment k - center j) + P.direction k * (s : ℂ) - z‖ := by
  have hp := P.length_pos k
  have hparam : s / P.length k ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hp.le, (div_le_one₀ hp).mpr hs.2⟩
  rw [show (P.attachment k - center j) + P.direction k * (s : ℂ) - z =
      P.point k s - (center j + z) by unfold point; ring, P.point_eq_segment]
  have hOne : ‖1+z-1‖ = r := by rw [show 1+z-1=z by ring, hz]
  rcases k with ⟨b, k⟩
  cases b <;> fin_cases k <;> fin_cases j
  · exact (hj rfl).elim
  · simpa [attachment, bridge] using (P.lower.distance_opposite_circle hparam hz hOne).1
  · simpa [attachment, bridge] using (P.lower.distance_opposite_circle hparam hz hOne).2
  · exact (hj rfl).elim
  · exact (hj rfl).elim
  · simpa [attachment, bridge] using (P.upper.distance_opposite_circle hparam hz hOne).1
  · simpa [attachment, bridge] using (P.upper.distance_opposite_circle hparam hz hOne).2
  · exact (hj rfl).elim

def attachmentNormal (k : Piece) : ℂ :=
  jacobiLensUnitNormal r (P.attachment k - center k.2)

theorem norm_attachmentNormal (k : Piece) : ‖P.attachmentNormal k‖ = 1 :=
  (P.outward_projection k).1

theorem attachmentNormal_projection (k : Piece) :
    0 < (conj (P.attachmentNormal k) * P.direction k).re :=
  (P.outward_projection k).2

theorem circle_scale_attachmentNormal (k : Piece) :
    (r : ℂ)*P.attachmentNormal k = P.attachment k - center k.2 := by
  unfold attachmentNormal jacobiLensUnitNormal
  field_simp [Complex.ofReal_ne_zero.mpr P.upper.radius_pos.ne']

theorem exists_attachmentAngle (k : Piece) :
    ∃ α : AddCircle (2*Real.pi), circleRadialPoint 1 α = P.attachmentNormal k :=
  exists_unit_circleRadialPoint (P.norm_attachmentNormal k)

def attachmentAngle (k : Piece) : AddCircle (2*Real.pi) :=
  (P.exists_attachmentAngle k).choose

theorem circleRadialPoint_attachmentAngle (k : Piece) :
    circleRadialPoint 1 (P.attachmentAngle k) = P.attachmentNormal k :=
  (P.exists_attachmentAngle k).choose_spec

/-- The actual circle source uses the transverse block at its own attachment
and the separated block for the opposite circle. -/
def circleToSegment (j : Fin 2) (k : Piece) :
    FiniteCircleL2 →L[ℂ] FiniteSegmentL2 (P.length k) :=
  if h : j = k.2 then
    circleToFiniteSegmentOperator P.upper.radius_pos (P.norm_attachmentNormal k) (P.norm_direction k)
      (P.attachmentNormal_projection k) (P.attachmentAngle k) (P.circleRadialPoint_attachmentAngle k) (P.length k)
  else
    separatedCircleToFiniteSegment P.upper.radius_pos.le (P.length_pos k).le
      (sub_pos.mpr P.upper.radius_lt_half) (P.attachment k - center j) (P.direction k)
      (fun _ hs _ hz => P.opposite_separation k j h (Ioc_subset_Icc_self hs) hz)

/-- The segment source carries the sign of its physical orientation. -/
def segmentToCircle (k : Piece) (j : Fin 2) :
    FiniteSegmentL2 (P.length k) →L[ℂ] FiniteCircleL2 :=
  let B := if h : j = k.2 then
      finiteSegmentToCircleOperator P.upper.radius_pos (P.norm_attachmentNormal k) (P.norm_direction k)
        (P.attachmentNormal_projection k) (P.attachmentAngle k) (P.circleRadialPoint_attachmentAngle k) (P.length k)
    else
      separatedFiniteSegmentToCircle P.upper.radius_pos.le (P.length_pos k).le
        (sub_pos.mpr P.upper.radius_lt_half) (P.attachment k - center j) (P.norm_direction k)
        (fun _ hs _ hz => P.opposite_separation k j h (Ioc_subset_Icc_self hs) hz)
  if P.outward k then B else -B

variable (ι : Type*) [Fintype ι]

def matrixCircleToSegment (j : Fin 2) (k : Piece) :
    MatrixCircleL2 ι (2*Real.pi) →L[ℂ] MatrixFiniteSegmentL2 ι (P.length k) :=
  finiteContourMatrixTransfer (P.circleToSegment j k)

def matrixSegmentToCircle (k : Piece) (j : Fin 2) :
    MatrixFiniteSegmentL2 ι (P.length k) →L[ℂ] MatrixCircleL2 ι (2*Real.pi) :=
  finiteContourMatrixTransfer (P.segmentToCircle k j)

def circleComponent (j : Fin 2) :
    TwoCircleL2 ι (2*Real.pi) →L[ℂ] MatrixCircleL2 ι (2*Real.pi) :=
  if j = 0 then ContinuousLinearMap.fst ℂ _ _ else ContinuousLinearMap.snd ℂ _ _

/-- All interactions from the two circles to one straight segment. -/
def fromCircles (k : Piece) :
    TwoCircleL2 ι (2*Real.pi) →L[ℂ] MatrixFiniteSegmentL2 ι (P.length k) :=
  ∑ j : Fin 2, (P.matrixCircleToSegment ι j k).comp (circleComponent ι j)

/-- All interactions from one straight segment to the two circles. -/
def toCircles (k : Piece) :
    MatrixFiniteSegmentL2 ι (P.length k) →L[ℂ] TwoCircleL2 ι (2*Real.pi) :=
  (P.matrixSegmentToCircle ι k 0).prod (P.matrixSegmentToCircle ι k 1)

/-- The fixed off-diagonal Cauchy operator for the concrete six-piece contour. -/
def cauchyOffDiagonal : FiniteErrorContourL2 ι Piece P.length →L[ℂ]
    FiniteErrorContourL2 ι Piece P.length :=
  finiteErrorContourOffDiagonal P.length (P.fromCircles ι) (P.toCircles ι) (P.matrixSegmentInteraction ι)

def cauchyPlus : FiniteErrorContourL2 ι Piece P.length →L[ℂ] FiniteErrorContourL2 ι Piece P.length :=
  finiteErrorContourCauchyPlus r P.length P.outward (P.cauchyOffDiagonal ι)

def cauchyMinus : FiniteErrorContourL2 ι Piece P.length →L[ℂ] FiniteErrorContourL2 ι Piece P.length :=
  finiteErrorContourCauchyMinus r P.length P.outward (P.cauchyOffDiagonal ι)

theorem cauchyPlus_sub_minus :
    P.cauchyPlus ι - P.cauchyMinus ι =
      ContinuousLinearMap.id ℂ (FiniteErrorContourL2 ι Piece P.length) :=
  finiteErrorContourCauchyPlus_sub_minus r P.length P.outward (P.cauchyOffDiagonal ι)

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
