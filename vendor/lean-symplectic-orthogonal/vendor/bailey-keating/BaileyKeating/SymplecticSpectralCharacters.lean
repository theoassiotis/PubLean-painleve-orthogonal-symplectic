import BaileyKeating.SymplecticTorusConjugacy
import BaileyKeating.QuadraticGTCharacters

/-! # Spectral factors and low-degree GT characters for every group element -/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix BaileyKeating.TypeC
open scoped Matrix.Norms.Elementwise

local instance (N : ℕ) : NormedSpace ℂ (symmetricMatrices N) :=
  Submodule.normedSpace (symmetricMatrices N)
local instance (N : ℕ) : NormedSpace ℂ (primitiveAlternatingMatrices N) :=
  Submodule.normedSpace (primitiveAlternatingMatrices N)

theorem charDet_conjugate {N : ℕ} (h g : Sp N) (x : ℂ) :
    charDet (h * g * h⁻¹) x = charDet g x := by
  have hi : spMatrix h * spMatrix h⁻¹ = 1 := by
    change spMatrix (h * h⁻¹) = 1
    rw [mul_inv_cancel]
    rfl
  have he : 1 - x • spMatrix (h * g * h⁻¹) =
      spMatrix h * (1 - x • spMatrix g) * spMatrix h⁻¹ := by
    change 1 - x • (spMatrix h * spMatrix g * spMatrix h⁻¹) = _
    simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, hi]
  unfold charDet
  rw [he, Matrix.det_mul, Matrix.det_mul]
  calc
    _ = (1 - x • spMatrix g).det * (spMatrix h * spMatrix h⁻¹).det := by
      rw [Matrix.det_mul]
      ring
    _ = _ := by rw [hi, Matrix.det_one, mul_one]

theorem charDet_torus {N : ℕ} (z : Fin N → Circle) (x : ℂ) :
    charDet (spTorus z) x = ∏ i, (1 - x * (z i : ℂ)) * (1 - x / (z i : ℂ)) := by
  unfold charDet
  simp only [spMatrix_torus, spTorusMatrix, Matrix.fromBlocks_diagonal,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
    Matrix.det_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change (1 - x * (z i : ℂ)) * (1 - x * star (z i : ℂ)) = _
  have hz : star (z i : ℂ) = (z i : ℂ)⁻¹ := (Circle.coe_inv_eq_conj (z i)).symm
  rw [hz, div_eq_mul_inv]

/-- The determinant factors through paired unit-circle eigenvalues, in every rank. -/
theorem exists_sp_spectral_factors (N : ℕ) (g : Sp N) :
    ∃ z : Fin N → Circle, ∀ x : ℂ,
      charDet g x = ∏ i, (1 - x * (z i : ℂ)) * (1 - x / (z i : ℂ)) := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus N g
  exact ⟨z, fun x => (charDet_conjugate h (spTorus z) x).trans (charDet_torus z x)⟩

/-- Every positive-rank defining and symmetric-square character has its GT value. -/
theorem exists_sp_defining_symmetric_gt (m : ℕ) (g : Sp (m + 1)) :
    ∃ z : Fin (m + 1) → Circle,
      (standardSpRepresentation (m + 1)).character g =
        gtSymplecticSchur (firstFundamentalSignature m) (fun i => Circle.toUnits (z i)) ∧
      (symmetricSquareRepresentation (m + 1)).character g =
        gtSymplecticSchur (rowTwoSignature m) (fun i => Circle.toUnits (z i)) := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus (m + 1) g
  exact ⟨z, standardSp_character_conjugate_torus m h z,
    symmetricSquare_character_conjugate_torus m h z⟩

/-- Rank at least two also gives the primitive exterior-square GT value at the same phases. -/
theorem exists_sp_quadratic_gt (m : ℕ) (g : Sp (m + 2)) :
    ∃ z : Fin (m + 2) → Circle,
      (standardSpRepresentation (m + 2)).character g =
        gtSymplecticSchur (firstFundamentalSignature (m + 1)) (fun i => Circle.toUnits (z i)) ∧
      (symmetricSquareRepresentation (m + 2)).character g =
        gtSymplecticSchur (rowTwoSignature (m + 1)) (fun i => Circle.toUnits (z i)) ∧
      (primitiveExteriorSquareRepresentation (m + 2)).character g =
        gtSymplecticSchur (columnTwoSignature m) (fun i => Circle.toUnits (z i)) := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus (m + 2) g
  exact ⟨z, standardSp_character_conjugate_torus (m + 1) h z,
    symmetricSquare_character_conjugate_torus (m + 1) h z,
    primitiveExteriorSquare_character_conjugate_torus m h z⟩

end BaileyKeating.Analytic
