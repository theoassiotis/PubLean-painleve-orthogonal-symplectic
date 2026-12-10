import BaileyKeating.InversePairMultiset
import BaileyKeating.SymplecticSpectralCharacters
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Roots

/-! # GT values depend only on the actual paired spectrum -/

noncomputable section
namespace BaileyKeating.TypeC

theorem gtSymplecticSchur_eq_of_pairedMultiset_eq {m N : ℕ}
    (lam : RectanglePartition m N) (x y : Fin m → ℂˣ)
    (h : pairedMultiset x = pairedMultiset y) :
    gtSymplecticSchur lam x = gtSymplecticSchur lam y := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_inverse_of_pairedMultiset_eq x y h
  let s : Fin m → Bool := fun i => decide (y i = (x (σ i))⁻¹)
  have hy : y = invertParameters s (x ∘ σ) := by
    funext i
    by_cases hi : y i = (x (σ i))⁻¹
    · simp [invertParameters, s, hi]
    · simpa [invertParameters, s, hi] using (hσ i).resolve_right hi
  rw [hy, gtSymplecticSchur_signed_permute]

end BaileyKeating.TypeC

namespace BaileyKeating.Analytic
open Matrix Polynomial Finset

theorem roots_prod_linear {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (f i))).roots = tupleMultiset f := by
  rw [Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, tupleMultiset]
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (f i))

theorem spMatrix_charpoly_conjugate {N : ℕ} (h g : Sp N) :
    (spMatrix (h * g * h⁻¹)).charpoly = (spMatrix g).charpoly := by
  have hi : spMatrix h⁻¹ * spMatrix h = 1 := by
    change spMatrix (h⁻¹ * h) = 1
    rw [inv_mul_cancel]
    rfl
  change (spMatrix h * spMatrix g * spMatrix h⁻¹).charpoly = _
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hi, one_mul]

theorem spTorus_charpoly_roots {N : ℕ} (z : Fin N → Circle) :
    (spMatrix (spTorus z)).charpoly.roots =
      (pairedMultiset (fun i => Circle.toUnits (z i))).map (fun u : ℂˣ => (u : ℂ)) := by
  simp only [spMatrix_torus, spTorusMatrix, Matrix.fromBlocks_diagonal,
    Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  rw [Polynomial.roots_mul]
  · rw [roots_prod_linear, roots_prod_linear]
    simp only [pairedMultiset, Multiset.map_add, tupleMultiset, Multiset.map_map,
      Function.comp_def, Units.val_inv_eq_inv_val]
    congr 2
    funext i
    exact (Circle.coe_inv_eq_conj (z i)).symm
  · apply mul_ne_zero <;> exact Finset.prod_ne_zero_iff.mpr
      (fun i _ => Polynomial.X_sub_C_ne_zero _)

/-- Two actual symplectic conjugate torus descriptions give the same GT value. -/
theorem gt_value_eq_of_conjugate_tori {m N : ℕ} (lam : TypeC.RectanglePartition m N)
    (z w : Fin m → Circle) (h k : Sp m)
    (he : h * spTorus z * h⁻¹ = k * spTorus w * k⁻¹) :
    TypeC.gtSymplecticSchur lam (fun i => Circle.toUnits (z i)) =
      TypeC.gtSymplecticSchur lam (fun i => Circle.toUnits (w i)) := by
  have hc := congrArg (fun g : Sp m => (spMatrix g).charpoly) he
  rw [spMatrix_charpoly_conjugate, spMatrix_charpoly_conjugate] at hc
  have hr := congrArg Polynomial.roots hc
  rw [spTorus_charpoly_roots, spTorus_charpoly_roots] at hr
  exact TypeC.gtSymplecticSchur_eq_of_pairedMultiset_eq lam _ _
    ((Multiset.map_injective Units.val_injective) hr)

end BaileyKeating.Analytic
