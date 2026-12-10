import BaileyKeating.GTBranching
import BaileyKeating.JointHaar

/-!
# Agreement with the established rectangular symplectic Schur sum
-/

noncomputable section

namespace BaileyKeating.TypeC

/-- The rectangular signature `N^m`. -/
def rectangleSignature (m N : ℕ) : RectanglePartition m N :=
  ⟨fun _ => ⟨N, Nat.lt_succ_self N⟩, fun _ _ _ => le_refl _⟩

/-- Both pattern types use exactly the same grid entries and constraints. -/
def rectangularPatternEquiv (m N : ℕ) :
    Pattern (rectangleSignature m N) ≃ {x : Grid // RectPattern m N x} where
  toFun p := ⟨p.val, p.property.toHalfPattern, fun j hj => p.property.top ⟨j, hj⟩⟩
  invFun p := ⟨p.val, p.property.toHalfPattern, fun j => p.property.top j.val j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The new general definition is the existing paper-facing sum on rectangles. -/
theorem gtSymplecticSchur_rectangle (m N : ℕ) (x : Fin m → ℂˣ) :
    gtSymplecticSchur (rectangleSignature m N) x =
      Analytic.rectangularSymplecticSchur N m x := by
  letI : Fintype {p : Grid // RectPattern m N p} := Fintype.ofFinite _
  unfold gtSymplecticSchur Analytic.rectangularSymplecticSchur
  apply Fintype.sum_equiv (rectangularPatternEquiv m N)
  intro p
  rfl

end BaileyKeating.TypeC
