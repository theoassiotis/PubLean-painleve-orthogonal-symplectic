import BaileyKeating.GTClassFunctions
import BaileyKeating.GTDualCauchy
import BaileyKeating.JointHaar

/-!
# The actual determinant-product Haar average as a finite GT expansion

The coefficients are actual Haar integrals of the continuous spectral GT
functions. Their general vanishing remains a separate mathematical obligation.
-/

noncomputable section
namespace BaileyKeating.Analytic
open Matrix BaileyKeating.TypeC MeasureTheory Finset
open scoped Matrix.Norms.Elementwise

local instance (N : ℕ) : NormedSpace ℂ (symmetricMatrices N) :=
  Submodule.normedSpace (symmetricMatrices N)
local instance (N : ℕ) : NormedSpace ℂ (primitiveAlternatingMatrices N) :=
  Submodule.normedSpace (primitiveAlternatingMatrices N)

/-- The actual probability Haar average of the continuous spectral GT function. -/
def spGTHaarAverage {m N : ℕ} (lam : RectanglePartition m N) : ℂ :=
  ∫ g : Sp m, spGTClassFunction lam g ∂spHaar m

theorem spGTHaarAverage_zeroSignature (m N : ℕ) :
    spGTHaarAverage (zeroSignature m N) = 1 := by
  unfold spGTHaarAverage
  simp [spGTClassFunction_zeroSignature]

theorem spGTHaarAverage_firstFundamental (m : ℕ) :
    spGTHaarAverage (firstFundamentalSignature m) = 0 := by
  unfold spGTHaarAverage
  simp_rw [spGTClassFunction_firstFundamental]
  exact integral_standardSp_irreducible_character (m + 1)

theorem spGTHaarAverage_rowTwo (m : ℕ) :
    spGTHaarAverage (rowTwoSignature m) = 0 := by
  unfold spGTHaarAverage
  simp_rw [spGTClassFunction_rowTwo]
  exact integral_symmetricSquare_character (m + 1)

theorem spGTHaarAverage_columnTwo (m : ℕ) :
    spGTHaarAverage (columnTwoSignature m) = 0 := by
  unfold spGTHaarAverage
  simp_rw [spGTClassFunction_columnTwo]
  exact integral_primitiveExteriorSquare_character (m + 2)

/-- The full finite Cauchy identity on actual group elements, with actual spectral GT values. -/
theorem characteristicProduct_eq_gtExpansion (N M : ℕ) (x : Fin M → ℂˣ) (g : Sp N) :
    (∏ i, charDet g (-(x i : ℂ))) =
      (∏ i, (x i : ℂ)) ^ N *
        ∑ lam : RectanglePartition M N,
          gtSymplecticSchur lam x * spGTClassFunction lam.complement g := by
  obtain ⟨z, h, rfl⟩ := exists_sp_eq_conjugate_torus N g
  have hc (i : Fin M) : charDet (h * spTorus z * h⁻¹) (-(x i : ℂ)) =
      ∏ j, (1 + (x i : ℂ) * (z j : ℂ)) * (1 + (x i : ℂ) * (z j : ℂ)⁻¹) := by
    rw [charDet_conjugate, charDet_torus]
    apply Finset.prod_congr rfl
    intro j _
    simp only [neg_mul, sub_neg_eq_add, div_eq_mul_inv]
  simp only [hc, spGTClassFunction_conjugate_torus]
  exact dualCauchy_gt_characteristicFactors x (fun i => Circle.toUnits (z i))

/-- Integrating the exact finite expansion is valid for the actual probability Haar measure. -/
theorem averageCharacteristicProduct_eq_gtExpansion (N M : ℕ) (x : Fin M → ℂˣ) :
    averageCharacteristicProduct N M (fun i => -(x i : ℂ)) =
      (∏ i, (x i : ℂ)) ^ N *
        ∑ lam : RectanglePartition M N,
          gtSymplecticSchur lam x * spGTHaarAverage lam.complement := by
  unfold averageCharacteristicProduct
  simp_rw [characteristicProduct_eq_gtExpansion N M x]
  rw [integral_const_mul, integral_finset_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro lam _
    exact integral_const_mul _ _
  · intro lam _
    exact (spGTClassFunction_integrable lam.complement).const_mul _

end BaileyKeating.Analytic
