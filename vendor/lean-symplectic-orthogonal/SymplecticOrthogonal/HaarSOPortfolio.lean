import BaileyKeating.OrthogonalHaarCharacterIdentity
import SymplecticOrthogonal.HaarAngularMoments
import SymplecticOrthogonal.HaarTorusCharacterExpansion

/-! The normalized even special orthogonal Haar characteristic-product tests.
The finite character and dual-Cauchy identities are from
the bundled `BaileyKeating` modules. -/

open MeasureTheory Finset
open scoped BigOperators

namespace SymplecticOrthogonal
open BaileyKeating
noncomputable section

private def phaseUnits {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) : ℂˣ :=
  Units.mk0 (Complex.exp (Complex.I * (θ i : ℂ))) (Complex.exp_ne_zero _)

private def phaseCoordinates {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) : ℂ :=
  2 * (Real.cos (θ i) : ℂ)

private theorem phaseCoordinates_eq {N : ℕ} (θ : Fin N → ℝ) :
    TypeC.spectralCoordinate (phaseUnits θ) = phaseCoordinates θ :=
  funext fun i => phase_add_inv_eq_two_cos (θ i)

private theorem descending_degrees {N : ℕ} (i : Fin N) :
    descendingChebyshevDegrees N i = N - 1 - i.val := by
  simp only [descendingChebyshevDegrees, Fin.revPerm_apply, Fin.val_rev]
  omega

private theorem exists_large_degrees {N k : ℕ} (lam : TypeC.RectanglePartition N k)
    (hlam : lam ≠ TypeC.zeroSignature N k) :
    ∃ i, N ≤ (lam.val i).val + N - 1 - i.val := by
  have hn : ∃ i, 0 < (lam.val i).val := by
    by_contra! hnom
    apply hlam
    apply Subtype.ext
    funext i
    apply Fin.ext
    exact (hnom i).antisymm (Nat.zero_le _)
  obtain ⟨j, hj⟩ := hn
  let i : Fin N := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have hij : i ≤ j := Nat.zero_le _
  have hj' : (lam.val j).val ≤ (lam.val i).val := lam.property hij
  refine ⟨i, ?_⟩
  change N ≤ (lam.val i).val + N - 1 - 0
  omega

private theorem continuous_phaseUnits (N : ℕ) : Continuous (@phaseUnits N) := by
  apply continuous_pi
  intro i
  apply Units.continuous_iff.mpr
  constructor
  · change Continuous (fun θ : Fin N → ℝ => Complex.exp (Complex.I * (θ i : ℂ)))
    fun_prop
  · change Continuous (fun θ : Fin N → ℝ => (Complex.exp (Complex.I * (θ i : ℂ)))⁻¹)
    simp_rw [← Complex.exp_neg]
    fun_prop

private theorem gtOrthogonalSchur_zeroSignature (N k : ℕ) (t : Fin N → ℂˣ) :
    Orthogonal.gtOrthogonalSchur (TypeC.zeroSignature N k) t = 1 := by
  have he : (fun t : Fin N → ℂˣ => Orthogonal.gtOrthogonalSchur (TypeC.zeroSignature N k) t) =
      fun _ => 1 := by
    apply TypeC.weyl_regular_ext (Orthogonal.continuous_gtOrthogonalSchur _) continuous_const
    intro t ht
    apply mul_left_cancel₀ (Orthogonal.normalizedDenominator_ne_zero_of_typeC t ht)
    rw [mul_one, Orthogonal.gtOrthogonalSchur_alternant]
    congr 1
    ext i j
    simp [TypeD.characterAlternant, TypeD.characterDegree, TypeC.zeroSignature, TypeD.normalizedDenominator]
  exact congrFun he t

private theorem orthogonalCharacter_alternant {N k : ℕ} (lam : TypeC.RectanglePartition N k)
    (θ : Fin N → ℝ) :
    cosineChebyshevAlternant (descendingChebyshevDegrees N) θ *
      Orthogonal.gtOrthogonalSchur lam (phaseUnits θ) =
        cosineChebyshevAlternant (TypeD.characterDegree lam) θ := by
  have h := Orthogonal.gtOrthogonalSchur_alternant lam (phaseUnits θ)
  rw [TypeD.normalizedDenominator_eq_spectral, TypeD.characterAlternant_eq_spectral,
    phaseCoordinates_eq] at h
  have hbase : (TypeD.spectralDenominator (phaseCoordinates θ)).det =
      cosineChebyshevAlternant (descendingChebyshevDegrees N) θ := by
    congr 1
    ext i j
    by_cases hi : N - 1 - i.val = 0 <;>
      simp [TypeD.spectralDenominator, TypeD.cosinePolynomial, phaseCoordinates, descending_degrees, hi]
  have hnum : (TypeD.spectralCharacterAlternant lam (phaseCoordinates θ)).det =
      cosineChebyshevAlternant (TypeD.characterDegree lam) θ := by
    congr 1
    ext i j
    by_cases hi : TypeD.characterDegree lam i = 0 <;>
      simp [TypeD.spectralCharacterAlternant, TypeD.cosinePolynomial, phaseCoordinates, hi]
  rwa [hbase, hnum] at h

private theorem torus_so_eq_rectangle (N k : ℕ) (x : Fin k → ℂˣ) :
    (∫ θ, ∏ i, (1 - (-(x i : ℂ)) • diagonalEigenangleMatrix θ).det
      ∂eigenangleLaw N (fun _ => 1)) =
      (∏ i, (x i : ℂ)) ^ N * Orthogonal.rectangularOrthogonalSchur N k x := by
  classical
  rw [← Orthogonal.gtOrthogonalSchur_rectangle]
  refine integral_so_torusCharacteristicProduct_of_chebyshevExpansion (fun i => (x i : ℂ))
    (TypeC.rectangleSignature k N) ((∏ i, (x i : ℂ)) ^ N)
    (fun lam => Orthogonal.gtOrthogonalSchur lam x)
    (fun lam θ => Orthogonal.gtOrthogonalSchur lam.complement (phaseUnits θ)) ?_ ?_
    (fun lam => TypeD.characterDegree lam.complement) ?_ ?_ ?_
  · exact fun lam => (Orthogonal.continuous_gtOrthogonalSchur lam.complement).comp (continuous_phaseUnits N)
  · intro θ
    rw [TypeC.rectangle_complement, gtOrthogonalSchur_zeroSignature]
  · intro lam hlam
    have hzero : lam.complement ≠ TypeC.zeroSignature N k := fun he =>
      hlam ((TypeC.complement_eq_zeroSignature_iff lam).mp he)
    exact exists_large_degrees lam.complement hzero
  · exact fun lam _ θ => orthogonalCharacter_alternant lam.complement θ
  · exact fun θ => TypeD.dualCauchy_gt_characteristicFactors x (phaseUnits θ)

private def negativeNodeUnits {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 < z i) (i : Fin k) : ℂˣ :=
  Units.mk0 (-(z i : ℂ)) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hz i).ne'))

private theorem neg_negativeNodeUnits {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 < z i) (i : Fin k) :
    -(negativeNodeUnits z hz i : ℂ) = (z i : ℂ) := by
  exact neg_neg _

/-- The actual normalized even special orthogonal Haar product integral equals its paired-torus integral. -/
theorem so_characteristicProductTests : SOCharacteristicProductTests := by
  intro N k z hz
  have h := (Analytic.averageCharacteristicProductSO_neg_eq_rectangle N k (negativeNodeUnits z hz)).trans
    (torus_so_eq_rectangle N k (negativeNodeUnits z hz)).symm
  simp_rw [neg_negativeNodeUnits] at h
  exact h


end
end SymplecticOrthogonal
