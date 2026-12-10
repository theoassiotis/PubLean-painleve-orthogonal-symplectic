import BaileyKeating.QuadraticCharacters
import BaileyKeating.QuadraticSchur

/-! # Degree-two actual representation traces equal the source GT sums -/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix BaileyKeating.TypeC
open scoped Matrix.Norms.Elementwise

local instance (N : ℕ) : NormedSpace ℂ (symmetricMatrices N) :=
  Submodule.normedSpace (symmetricMatrices N)

local instance (N : ℕ) : NormedSpace ℂ (primitiveAlternatingMatrices N) :=
  Submodule.normedSpace (primitiveAlternatingMatrices N)

theorem trace_spTorus_square {N : ℕ} (z : Fin N → Circle) :
    (spMatrix (spTorus z) * spMatrix (spTorus z)).trace =
      secondPowerSum (fun i => Circle.toUnits (z i)) := by
  simp only [spMatrix_torus, spTorusMatrix, fromBlocks_diagonal, diagonal_mul_diagonal,
    trace_diagonal, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (z j : ℂ) * (z j : ℂ) + star (z j : ℂ) * star (z j : ℂ) =
    (z j : ℂ) ^ 2 + ((z j : ℂ)⁻¹) ^ 2
  have hz : star (z j : ℂ) = (z j : ℂ)⁻¹ := (Circle.coe_inv_eq_conj (z j)).symm
  rw [hz]
  ring

theorem symmetricSquare_character_eq_gt (m : ℕ) (z : Fin (m + 1) → Circle) :
    (symmetricSquareRepresentation (m + 1)).character (spTorus z) =
      gtSymplecticSchur (rowTwoSignature m) (fun i => Circle.toUnits (z i)) := by
  rw [symmetricSquare_character_formula, gtSymplecticSchur_rowTwo,
    ← standardSp_character_eq_trace, standardSp_character_torus, trace_spTorus_square]
  rfl

theorem primitiveExteriorSquare_character_eq_gt (m : ℕ) (z : Fin (m + 2) → Circle) :
    (primitiveExteriorSquareRepresentation (m + 2)).character (spTorus z) =
      gtSymplecticSchur (columnTwoSignature m) (fun i => Circle.toUnits (z i)) := by
  rw [primitiveExteriorSquare_character_formula, gtSymplecticSchur_columnTwo,
    ← standardSp_character_eq_trace, standardSp_character_torus, trace_spTorus_square]
  rfl

theorem symmetricSquare_character_conjugate_torus (m : ℕ) (h : Sp (m + 1))
    (z : Fin (m + 1) → Circle) :
    (symmetricSquareRepresentation (m + 1)).character (h * spTorus z * h⁻¹) =
      gtSymplecticSchur (rowTwoSignature m) (fun i => Circle.toUnits (z i)) := by
  have he : (symmetricSquareRepresentation (m + 1)).character (h * spTorus z * h⁻¹) =
      (symmetricSquareRepresentation (m + 1)).character (spTorus z) := by
    unfold CompactRepresentation.character
    rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  rw [he, symmetricSquare_character_eq_gt]

theorem primitiveExteriorSquare_character_conjugate_torus (m : ℕ) (h : Sp (m + 2))
    (z : Fin (m + 2) → Circle) :
    (primitiveExteriorSquareRepresentation (m + 2)).character (h * spTorus z * h⁻¹) =
      gtSymplecticSchur (columnTwoSignature m) (fun i => Circle.toUnits (z i)) := by
  have he : (primitiveExteriorSquareRepresentation (m + 2)).character (h * spTorus z * h⁻¹) =
      (primitiveExteriorSquareRepresentation (m + 2)).character (spTorus z) := by
    unfold CompactRepresentation.character
    rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  rw [he, primitiveExteriorSquare_character_eq_gt]

end BaileyKeating.Analytic
