import BaileyKeating.WeylGT
import BaileyKeating.SchurCompatibility

/-!
# Continuity and the rectangular Weyl/GT identity

The finite GT sum supplies values at singular Weyl parameters. Its continuity
is proved from the actual Laurent monomials, not from a totalised quotient.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset

variable {m N : ℕ}

theorem continuous_patternMonomial {lam : RectanglePartition m N} (p : Pattern lam) :
    Continuous (fun x : Fin m → ℂˣ => patternMonomial p x) := by
  unfold patternMonomial
  apply continuous_finset_prod
  intro j _
  have hv : Continuous (fun x : Fin m → ℂˣ => (x j : ℂ)) :=
    Units.continuous_val.comp (continuous_apply j)
  exact hv.zpow₀ _ (fun x => Or.inl (Units.ne_zero (x j)))

/-- The GT definition is continuous at every nonzero parameter, including collisions. -/
theorem continuous_gtSymplecticSchur (lam : RectanglePartition m N) :
    Continuous (fun x : Fin m → ℂˣ => gtSymplecticSchur lam x) := by
  unfold gtSymplecticSchur
  apply continuous_finset_sum
  intro p _
  exact continuous_patternMonomial p

/-- The paper-facing rectangular GT sum satisfies its Weyl determinant relation. -/
theorem rectangularSymplecticSchur_alternant (m N : ℕ) (x : Fin m → ℂˣ) :
    (weylDenominator x).det * Analytic.rectangularSymplecticSchur N m x =
      (characterAlternant (rectangleSignature m N) x).det := by
  rw [← gtSymplecticSchur_rectangle]
  exact gtSymplecticSchur_alternant _ _

theorem rectangularSymplecticSchur_eq_weyl_ratio (m N : ℕ) (x : Fin m → ℂˣ)
    (hx : (weylDenominator x).det ≠ 0) :
    Analytic.rectangularSymplecticSchur N m x =
      (characterAlternant (rectangleSignature m N) x).det / (weylDenominator x).det := by
  rw [← gtSymplecticSchur_rectangle]
  exact gtSymplecticSchur_eq_weyl_ratio _ _ hx

theorem continuous_rectangularSymplecticSchur (m N : ℕ) :
    Continuous (Analytic.rectangularSymplecticSchur N m) := by
  have he : Analytic.rectangularSymplecticSchur N m =
      gtSymplecticSchur (rectangleSignature m N) := by
    funext x
    exact (gtSymplecticSchur_rectangle m N x).symm
  rw [he]
  exact continuous_gtSymplecticSchur _

end BaileyKeating.TypeC
