import BaileyKeating.WeylRegularDensity

/-!
# Finite dual Cauchy identities for the actual GT weight sums

Bump–Gamburd (46) and (50) hold for every complex unit tuple, including
repeated and reciprocal parameters and `±1`. Regular-point determinant
identities extend by the proved density and continuity theorems.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Finset Matrix

variable {k n : ℕ}

section Regular

variable {K : Type*} [Field K]

theorem dualCauchy_gt_regular (x : Fin k → Kˣ) (t : Fin n → Kˣ)
    (hx : (weylDenominator x).det ≠ 0) (ht : (weylDenominator t).det ≠ 0) :
    (∏ i, ∏ j, (spectralCoordinate x i - spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        (-1 : K) ^ lam.complement.size * gtSymplecticSchur lam x *
          gtSymplecticSchur lam.complement t := by
  rw [dualCauchy_alternant_div x t hx ht]
  apply sum_congr rfl
  intro lam _
  rw [gtSymplecticSchur_eq_weyl_ratio lam x hx,
    gtSymplecticSchur_eq_weyl_ratio lam.complement t ht]

theorem dualCauchy_gt_regular_plus (x : Fin k → Kˣ) (t : Fin n → Kˣ)
    (hx : (weylDenominator x).det ≠ 0) (ht : (weylDenominator t).det ≠ 0) :
    (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        gtSymplecticSchur lam x * gtSymplecticSchur lam.complement t := by
  rw [dualCauchy_alternant_div_plus x t hx ht]
  apply sum_congr rfl
  intro lam _
  rw [gtSymplecticSchur_eq_weyl_ratio lam x hx,
    gtSymplecticSchur_eq_weyl_ratio lam.complement t ht]

end Regular

theorem continuous_spectralCoordinate {m : ℕ} (i : Fin m) :
    Continuous (fun x : Fin m → ℂˣ => spectralCoordinate x i) := by
  have hv : Continuous (fun x : Fin m → ℂˣ => (x i : ℂ)) :=
    Units.continuous_val.comp (continuous_apply i)
  exact hv.add (hv.inv₀ (fun x => Units.ne_zero (x i)))

/-- Bump–Gamburd (46), for the literal GT sums and all complex unit parameters. -/
theorem dualCauchy_gt (x : Fin k → ℂˣ) (t : Fin n → ℂˣ) :
    (∏ i, ∏ j, (spectralCoordinate x i - spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        (-1 : ℂ) ^ lam.complement.size * gtSymplecticSchur lam x *
          gtSymplecticSchur lam.complement t := by
  let f : (Fin k → ℂˣ) × (Fin n → ℂˣ) → ℂ :=
    fun p => ∏ i, ∏ j, (spectralCoordinate p.1 i - spectralCoordinate p.2 j)
  let g : (Fin k → ℂˣ) × (Fin n → ℂˣ) → ℂ :=
    fun p => ∑ lam : RectanglePartition k n,
      (-1 : ℂ) ^ lam.complement.size * gtSymplecticSchur lam p.1 *
        gtSymplecticSchur lam.complement p.2
  have hf : Continuous f := by
    apply continuous_finset_prod
    intro i _
    apply continuous_finset_prod
    intro j _
    exact ((continuous_spectralCoordinate i).comp continuous_fst).sub
      ((continuous_spectralCoordinate j).comp continuous_snd)
  have hg : Continuous g := by
    apply continuous_finset_sum
    intro lam _
    exact (continuous_const.mul ((continuous_gtSymplecticSchur lam).comp continuous_fst)).mul
      ((continuous_gtSymplecticSchur lam.complement).comp continuous_snd)
  have heq : f = g := by
    apply Continuous.ext_on ((dense_weyl_regular k).prod (dense_weyl_regular n)) hf hg
    intro p hp
    exact dualCauchy_gt_regular p.1 p.2 hp.1 hp.2
  exact congrFun heq (x, t)

/-- Bump–Gamburd (50), including singular Weyl parameters. -/
theorem dualCauchy_gt_plus (x : Fin k → ℂˣ) (t : Fin n → ℂˣ) :
    (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        gtSymplecticSchur lam x * gtSymplecticSchur lam.complement t := by
  let f : (Fin k → ℂˣ) × (Fin n → ℂˣ) → ℂ :=
    fun p => ∏ i, ∏ j, (spectralCoordinate p.1 i + spectralCoordinate p.2 j)
  let g : (Fin k → ℂˣ) × (Fin n → ℂˣ) → ℂ :=
    fun p => ∑ lam : RectanglePartition k n,
      gtSymplecticSchur lam p.1 * gtSymplecticSchur lam.complement p.2
  have hf : Continuous f := by
    apply continuous_finset_prod
    intro i _
    apply continuous_finset_prod
    intro j _
    exact ((continuous_spectralCoordinate i).comp continuous_fst).add
      ((continuous_spectralCoordinate j).comp continuous_snd)
  have hg : Continuous g := by
    apply continuous_finset_sum
    intro lam _
    exact ((continuous_gtSymplecticSchur lam).comp continuous_fst).mul
      ((continuous_gtSymplecticSchur lam.complement).comp continuous_snd)
  have heq : f = g := by
    apply Continuous.ext_on ((dense_weyl_regular k).prod (dense_weyl_regular n)) hf hg
    intro p hp
    exact dualCauchy_gt_regular_plus p.1 p.2 hp.1 hp.2
  exact congrFun heq (x, t)

/-- The complete finite characteristic-factor expansion before the Haar integral in §5.1. -/
theorem dualCauchy_gt_characteristicFactors (x : Fin k → ℂˣ) (t : Fin n → ℂˣ) :
    (∏ i, ∏ j, (1 + (x i : ℂ) * (t j : ℂ)) * (1 + (x i : ℂ) * (t j : ℂ)⁻¹)) =
      (∏ i, (x i : ℂ)) ^ n *
        ∑ lam : RectanglePartition k n,
          gtSymplecticSchur lam x * gtSymplecticSchur lam.complement t := by
  rw [characteristicFactors_eq_spectral, dualCauchy_gt_plus]

end BaileyKeating.TypeC
