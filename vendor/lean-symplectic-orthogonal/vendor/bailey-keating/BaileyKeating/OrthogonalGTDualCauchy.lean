import BaileyKeating.OrthogonalGTWeylInvariance
import BaileyKeating.GTDualCauchy

/-! # Finite dual Cauchy identity for the literal signed orthogonal GT sums -/
noncomputable section
namespace BaileyKeating.TypeD
open Finset Matrix
open TypeC (RectanglePartition spectralCoordinate)
variable {k n : ℕ}

theorem dualCauchy_gt_regular_plus (x : Fin k → ℂˣ) (t : Fin n → ℂˣ)
    (hx : (normalizedDenominator x).det ≠ 0) (ht : (normalizedDenominator t).det ≠ 0) :
    (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        Orthogonal.gtOrthogonalSchur lam x * Orthogonal.gtOrthogonalSchur lam.complement t := by
  rw [dualCauchy_alternant_div_plus x t hx ht]
  apply sum_congr rfl
  intro lam _
  rw [Orthogonal.gtOrthogonalSchur_eq_alternant_ratio lam x hx,
    Orthogonal.gtOrthogonalSchur_eq_alternant_ratio lam.complement t ht]

/-- The GT expansion extends to every unit tuple, including collisions and endpoints. -/
theorem dualCauchy_gt_plus (x : Fin k → ℂˣ) (t : Fin n → ℂˣ) :
    (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        Orthogonal.gtOrthogonalSchur lam x * Orthogonal.gtOrthogonalSchur lam.complement t := by
  let f : (Fin k → ℂˣ) × (Fin n → ℂˣ) → ℂ :=
    fun p => ∏ i, ∏ j, (spectralCoordinate p.1 i + spectralCoordinate p.2 j)
  let g : (Fin k → ℂˣ) × (Fin n → ℂˣ) → ℂ :=
    fun p => ∑ lam : RectanglePartition k n,
      Orthogonal.gtOrthogonalSchur lam p.1 * Orthogonal.gtOrthogonalSchur lam.complement p.2
  have hf : Continuous f := by
    apply continuous_finset_prod
    intro i _
    apply continuous_finset_prod
    intro j _
    exact ((TypeC.continuous_spectralCoordinate i).comp continuous_fst).add
      ((TypeC.continuous_spectralCoordinate j).comp continuous_snd)
  have hg : Continuous g := by
    apply continuous_finset_sum
    intro lam _
    exact ((Orthogonal.continuous_gtOrthogonalSchur lam).comp continuous_fst).mul
      ((Orthogonal.continuous_gtOrthogonalSchur lam.complement).comp continuous_snd)
  have heq : f = g := by
    apply Continuous.ext_on ((TypeC.dense_weyl_regular k).prod (TypeC.dense_weyl_regular n)) hf hg
    intro p hp
    exact dualCauchy_gt_regular_plus p.1 p.2
      (Orthogonal.normalizedDenominator_ne_zero_of_typeC p.1 hp.1)
      (Orthogonal.normalizedDenominator_ne_zero_of_typeC p.2 hp.2)
  exact congrFun heq (x,t)

/-- The complete finite characteristic-factor expansion, with the source signed union. -/
theorem dualCauchy_gt_characteristicFactors (x : Fin k → ℂˣ) (t : Fin n → ℂˣ) :
    (∏ i, ∏ j, (1+(x i : ℂ)*(t j : ℂ)) * (1+(x i : ℂ)*(t j : ℂ)⁻¹)) =
      (∏ i, (x i : ℂ))^n *
        ∑ lam : RectanglePartition k n,
          Orthogonal.gtOrthogonalSchur lam x * Orthogonal.gtOrthogonalSchur lam.complement t := by
  rw [TypeC.characteristicFactors_eq_spectral,dualCauchy_gt_plus]
end BaileyKeating.TypeD
