module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Ring

/-! Determinant condensation for the two shifted rows and columns in Proposition 4.2. -/

open Matrix

@[expose] public section

namespace SymplecticOrthogonal

/-- Keep one row and one column from the two-by-two border and retain the entire tail block. -/
def borderedMinor {R ι : Type*} (M : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) R)
    (i j : Fin 2) : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) R :=
  M.submatrix (Sum.elim (fun _ : Fin 1 => Sum.inl i) Sum.inr)
    (Sum.elim (fun _ : Fin 1 => Sum.inl j) Sum.inr)

private theorem det_borderedMinor {R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]
    (M : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) R) [Invertible M.toBlocks₂₂] (i j : Fin 2) :
    (borderedMinor M i j).det = M.toBlocks₂₂.det *
      (M.toBlocks₁₁ - M.toBlocks₁₂ * ⅟(M.toBlocks₂₂) * M.toBlocks₂₁) i j := by
  let A : Matrix (Fin 1) (Fin 1) R := Matrix.of fun _ _ => M.toBlocks₁₁ i j
  let B : Matrix (Fin 1) ι R := Matrix.of fun _ v => M.toBlocks₁₂ i v
  let C : Matrix ι (Fin 1) R := Matrix.of fun u _ => M.toBlocks₂₁ u j
  have h :
      borderedMinor M i j = Matrix.fromBlocks A B C M.toBlocks₂₂ := by
    ext u v
    cases u <;> cases v <;> rfl
  rw [h, Matrix.det_fromBlocks₂₂, Matrix.det_fin_one]
  rfl

/-- The Desnanot–Jacobi identity when the common tail has unit determinant. -/
theorem det_mul_det_tail_eq_borderMinors {R ι : Type*} [CommRing R] [DecidableEq ι]
    [Fintype ι] (M : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) R) (h : IsUnit M.toBlocks₂₂.det) :
    M.det * M.toBlocks₂₂.det =
      (borderedMinor M 0 0).det * (borderedMinor M 1 1).det -
        (borderedMinor M 0 1).det * (borderedMinor M 1 0).det := by
  let _ := Matrix.invertibleOfIsUnitDet M.toBlocks₂₂ h
  let S := M.toBlocks₁₁ - M.toBlocks₁₂ * ⅟(M.toBlocks₂₂) * M.toBlocks₂₁
  have hM : M.det = M.toBlocks₂₂.det * S.det := by
    calc
      _ = (Matrix.fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂).det := by
        rw [Matrix.fromBlocks_toBlocks]
      _ = _ := Matrix.det_fromBlocks₂₂ _ _ _ _
  have hMinor (i j : Fin 2) : (borderedMinor M i j).det = M.toBlocks₂₂.det * S i j :=
    det_borderedMinor M i j
  rw [hM, Matrix.det_fin_two, hMinor, hMinor, hMinor, hMinor]
  ring

/-- Positive definiteness gives the needed invertibility for the Laguerre Gram matrix. -/
theorem det_mul_det_tail_eq_borderMinors_of_posDef {ι : Type*} [DecidableEq ι] [Fintype ι]
    (M : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) ℝ) (h : M.PosDef) :
    M.det * M.toBlocks₂₂.det =
      (borderedMinor M 0 0).det * (borderedMinor M 1 1).det -
        (borderedMinor M 0 1).det * (borderedMinor M 1 0).det := by
  have htail : M.toBlocks₂₂.PosDef := h.submatrix Sum.inr_injective
  exact det_mul_det_tail_eq_borderMinors M (isUnit_iff_ne_zero.mpr htail.det_pos.ne')

end SymplecticOrthogonal
