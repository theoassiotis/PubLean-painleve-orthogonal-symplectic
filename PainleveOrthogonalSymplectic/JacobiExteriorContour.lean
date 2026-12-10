module

public import PainleveOrthogonalSymplectic.JacobiFiniteLensAttachments
import Mathlib.Tactic

/-! The unit-speed coordinates of the four straight exterior pieces of the
finite Jacobi error contour. The upper and lower lips are oriented from zero
to one, while every piece is parametrized from its attachment to its bridge. -/

open Complex Set
open scoped ComplexConjugate

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The four matching-circle attachments for the exterior lens polygon. -/
structure JacobiExteriorContour (r : ℝ) where
  upperLeft : ℂ
  upperRight : ℂ
  lowerLeft : ℂ
  lowerRight : ℂ
  upper : JacobiLensAttachmentPair r 1 upperLeft upperRight
  lower : JacobiLensAttachmentPair r (-1) lowerLeft lowerRight

namespace JacobiExteriorContour

variable {r : ℝ} (P : JacobiExteriorContour r)

/-- True denotes the upper lip. The second index denotes its left or right piece. -/
abbrev Piece := Bool × Fin 2

def attachment (k : Piece) : ℂ :=
  if k.1 then (if k.2 = 0 then P.upperLeft else P.upperRight)
  else (if k.2 = 0 then P.lowerLeft else P.lowerRight)

def bridge (_ : JacobiExteriorContour r) (k : Piece) : ℂ :=
  jacobiLensBridge r (if k.1 then 1 else -1)

def center (j : Fin 2) : ℂ := if j = 0 then 0 else 1

def length (k : Piece) : ℝ := ‖P.bridge k - P.attachment k‖

def direction (k : Piece) : ℂ := jacobiLensUnitDirection (P.attachment k) (P.bridge k)

def point (k : Piece) (s : ℝ) : ℂ := P.attachment k + P.direction k * (s : ℂ)

def outward (_ : JacobiExteriorContour r) (k : Piece) : Bool := decide (k.2 = 0)

@[simp] theorem center_zero : center 0 = 0 := rfl

@[simp] theorem center_one : center 1 = 1 := by simp [center]

theorem attachment_ne_bridge (k : Piece) : P.attachment k ≠ P.bridge k := by
  intro h
  have hRe := congrArg Complex.re h
  rcases k with ⟨b, j⟩
  cases b <;> fin_cases j <;>
    simp [attachment, bridge, jacobiLensBridge_re] at hRe <;>
    linarith [P.upper.left_re_lt, P.upper.right_re_gt, P.upper.radius_lt_half,
      P.lower.left_re_lt, P.lower.right_re_gt, P.lower.radius_lt_half]

theorem length_pos (k : Piece) : 0 < P.length k :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (P.attachment_ne_bridge k).symm)

theorem norm_direction (k : Piece) : ‖P.direction k‖ = 1 :=
  norm_jacobiLensUnitDirection (P.attachment_ne_bridge k)

theorem attachment_radius (k : Piece) : ‖P.attachment k - center k.2‖ = r := by
  rcases k with ⟨b, j⟩
  cases b <;> fin_cases j <;>
    simp [attachment, P.upper.left_norm, P.upper.right_norm, P.lower.left_norm, P.lower.right_norm]

theorem outward_projection (k : Piece) :
    let n := jacobiLensUnitNormal r (P.attachment k - center k.2)
    ‖n‖ = 1 ∧ 0 < (conj n * P.direction k).re := by
  refine ⟨norm_jacobiLensUnitNormal P.upper.radius_pos (P.attachment_radius k), ?_⟩
  rcases k with ⟨b, j⟩
  cases b <;> fin_cases j
  · simpa [attachment, bridge, direction, center] using P.lower.normalized_outward_projection.2.2.1
  · simpa [attachment, bridge, direction, center] using P.lower.normalized_outward_projection.2.2.2
  · simpa [attachment, bridge, direction, center] using P.upper.normalized_outward_projection.2.2.1
  · simpa [attachment, bridge, direction, center] using P.upper.normalized_outward_projection.2.2.2

theorem point_eq_segment (k : Piece) (s : ℝ) :
    P.point k s = jacobiLensSegment (P.attachment k) (P.bridge k) (s / P.length k) := by
  simp only [point, direction, jacobiLensUnitDirection, length, jacobiLensSegment, Complex.ofReal_div]
  ring

theorem point_mem_polygon (k : Piece) {s : ℝ} (hs : s ∈ Icc 0 (P.length k)) :
    P.point k s ∈ if k.1 then jacobiLensPolygon r 1 P.upperLeft P.upperRight
      else jacobiLensPolygon r (-1) P.lowerLeft P.lowerRight := by
  have hp := P.length_pos k
  have hparam : s / P.length k ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hs.1 hp.le, (div_le_one₀ hp).mpr hs.2⟩
  rw [P.point_eq_segment]
  rcases k with ⟨b, j⟩
  cases b <;> fin_cases j <;>
    simp only [attachment, bridge, jacobiLensPolygon, Bool.false_eq_true, ite_false, ite_true]
  · exact Or.inl ⟨_, hparam, rfl⟩
  · exact Or.inr ⟨_, hparam, rfl⟩
  · exact Or.inl ⟨_, hparam, rfl⟩
  · exact Or.inr ⟨_, hparam, rfl⟩

theorem point_mem_outerDomain (k : Piece) {s : ℝ} (hs : s ∈ Icc 0 (P.length k)) :
    P.point k s ∈ jacobiOuterDomain := by
  have h := P.point_mem_polygon k hs
  rcases k with ⟨b, j⟩
  cases b
  · exact P.lower.polygon_subset_outerDomain h
  · exact P.upper.polygon_subset_outerDomain h

theorem exists_exteriorContour : ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
    Nonempty (JacobiExteriorContour r) := by
  obtain ⟨δ, hd, h⟩ := exists_jacobi_inverse_ray_circle_attachments
  refine ⟨δ, hd, ?_⟩
  intro r hr hr'
  obtain ⟨_, _, _, _, _, _, _, _, hu, hl, _⟩ := h r hr hr'
  exact ⟨⟨_, _, _, _, hu, hl⟩⟩

end JacobiExteriorContour
end PainleveOrthogonalSymplectic
