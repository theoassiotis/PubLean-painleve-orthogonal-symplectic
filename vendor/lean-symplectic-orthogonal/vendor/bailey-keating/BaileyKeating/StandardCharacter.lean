import BaileyKeating.StandardIrreducible
import BaileyKeating.FirstFundamentalSchur
import BaileyKeating.SchurNormalization

/-!
# Actual symplectic characters and the first two GT signatures

The trivial representation has the zero-signature GT character. The defining
irreducible representation has the first fundamental GT character on the
actual diagonal torus and its conjugates. No assertion that all elements are
conjugate into this torus is needed or assumed here.
-/

noncomputable section

namespace BaileyKeating.Analytic

open Matrix BaileyKeating.TypeC

theorem standardSp_character_torus {N : ℕ} (z : Fin N → Circle) :
    (standardSpRepresentation N).character (spTorus z) =
      ∑ j, spectralCoordinate (fun i => Circle.toUnits (z i)) j := by
  rw [standardSp_character_eq_trace, spMatrix_torus]
  simp only [spTorusMatrix, fromBlocks_diagonal, Matrix.trace_diagonal, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change (z j : ℂ) + star (z j : ℂ) = (z j : ℂ) + (z j : ℂ)⁻¹
  congr 1
  exact (Circle.coe_inv_eq_conj (z j)).symm

/-- The defining representation's actual torus trace is the source GT sum. -/
theorem standardSp_character_eq_firstFundamental (m : ℕ) (z : Fin (m + 1) → Circle) :
    (standardSpRepresentation (m + 1)).character (spTorus z) =
      gtSymplecticSchur (firstFundamentalSignature m) (fun i => Circle.toUnits (z i)) := by
  rw [gtSymplecticSchur_firstFundamental, standardSp_character_torus]

theorem standardSp_character_conj (N : ℕ) (h g : Sp N) :
    (standardSpRepresentation N).character (h * g * h⁻¹) =
      (standardSpRepresentation N).character g := by
  unfold CompactRepresentation.character
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]

theorem standardSp_character_conjugate_torus (m : ℕ) (h : Sp (m + 1))
    (z : Fin (m + 1) → Circle) :
    (standardSpRepresentation (m + 1)).character (h * spTorus z * h⁻¹) =
      gtSymplecticSchur (firstFundamentalSignature m) (fun i => Circle.toUnits (z i)) := by
  rw [standardSp_character_conj, standardSp_character_eq_firstFundamental]

/-- The actual trivial character agrees with the zero-shape GT sum. -/
theorem trivialSp_character_eq_zeroSignature (N B : ℕ) (g : Sp N) (x : Fin N → ℂˣ) :
    (trivialSpRepresentation N).character g = gtSymplecticSchur (zeroSignature N B) x := by
  rw [gtSymplecticSchur_zeroSignature]
  have he : (trivialSpRepresentation N).toRepresentation g = LinearMap.id := by
    rfl
  unfold CompactRepresentation.character
  rw [he, LinearMap.trace_id, Module.finrank_self, Nat.cast_one]

end BaileyKeating.Analytic

namespace BaileyKeating.TypeC

open Finset

/-- The defining GT character has its expected dimension at the identity. -/
theorem gtSymplecticSchur_firstFundamental_at_one (m : ℕ) :
    gtSymplecticSchur (firstFundamentalSignature m) (1 : Fin (m + 1) → ℂˣ) =
      2 * (m + 1 : ℂ) := by
  rw [gtSymplecticSchur_firstFundamental]
  simp [spectralCoordinate]
  ring

end BaileyKeating.TypeC
