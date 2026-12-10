import BaileyKeating.SymplecticHaarCharacterIdentity
import SymplecticOrthogonal.HaarAngularMoments
import SymplecticOrthogonal.HaarTorusCharacterExpansion
import Mathlib.Topology.Algebra.MvPolynomial

/-! The normalized unitary symplectic Haar characteristic-product tests.
The finite character and dual-Cauchy identities are from
the bundled `BaileyKeating` modules. -/

open MeasureTheory Finset Polynomial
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

private theorem continuous_phaseCoordinates (N : ℕ) :
    Continuous (@phaseCoordinates N) :=
  continuous_pi fun _ => by unfold phaseCoordinates; fun_prop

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

private theorem eval_typeC_alternant {N : ℕ} (d : Fin N → ℕ) (θ : Fin N → ℝ) :
    MvPolynomial.aeval (phaseCoordinates θ)
      (TypeC.spectralChebyshevAlternant (fun i => (d i : ℤ))).det =
      sineChebyshevAlternant d θ := by
  rw [AlgHom.map_det]
  congr 1
  ext i j
  change MvPolynomial.aeval (phaseCoordinates θ)
      (TypeC.spectralUnivariate j (Polynomial.Chebyshev.S ℂ (d i : ℤ))) = _
  simp only [TypeC.spectralUnivariate, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

private def uspCharacter {N k : ℕ} (lam : TypeC.RectanglePartition N k) (θ : Fin N → ℝ) : ℂ :=
  MvPolynomial.eval (phaseCoordinates θ) (TypeC.gtSpectralPolynomial lam)

private theorem uspCharacter_eq_gt {N k : ℕ} (lam : TypeC.RectanglePartition N k) (θ : Fin N → ℝ) :
    uspCharacter lam θ = TypeC.gtSymplecticSchur lam (phaseUnits θ) := by
  rw [uspCharacter, ← phaseCoordinates_eq, TypeC.eval_gtSpectralPolynomial]

private theorem uspCharacter_alternant {N k : ℕ} (lam : TypeC.RectanglePartition N k) (θ : Fin N → ℝ) :
    sineChebyshevAlternant (descendingChebyshevDegrees N) θ * uspCharacter lam θ =
      sineChebyshevAlternant (fun i => TypeC.characterDegree lam i - 1) θ := by
  have h := congrArg (MvPolynomial.aeval (phaseCoordinates θ)) (TypeC.gtSpectralPolynomial_alternant lam)
  rw [map_mul] at h
  change MvPolynomial.aeval (phaseCoordinates θ) (TypeC.spectralWeylAlternant N).det *
    uspCharacter lam θ = MvPolynomial.aeval (phaseCoordinates θ) (TypeC.gtSpectralAlternant lam).det at h
  rw [TypeC.spectralWeylAlternant, TypeC.gtSpectralAlternant] at h
  have hdesc (i : Fin N) : N - i.val - 1 = descendingChebyshevDegrees N i := by
    rw [descending_degrees]
    omega
  simp_rw [hdesc] at h
  rw [eval_typeC_alternant (descendingChebyshevDegrees N) θ,
    eval_typeC_alternant (fun i => TypeC.characterDegree lam i - 1) θ] at h
  exact h

private theorem torus_usp_eq_rectangle (N k : ℕ) (x : Fin k → ℂˣ) :
    (∫ θ, ∏ i, (1 - (-(x i : ℂ)) • diagonalEigenangleMatrix θ).det
      ∂eigenangleLaw N (fun t => Real.sin t ^ (2 : ℕ))) =
      (∏ i, (x i : ℂ)) ^ N * Analytic.rectangularSymplecticSchur N k x := by
  classical
  rw [← TypeC.gtSymplecticSchur_rectangle]
  refine integral_usp_torusCharacteristicProduct_of_chebyshevExpansion (fun i => (x i : ℂ))
    (TypeC.rectangleSignature k N) ((∏ i, (x i : ℂ)) ^ N)
    (fun lam => TypeC.gtSymplecticSchur lam x) (fun lam => uspCharacter lam.complement) ?_ ?_
    (fun lam i => TypeC.characterDegree lam.complement i - 1) ?_ ?_ ?_
  · intro lam
    exact (MvPolynomial.continuous_eval _).comp (continuous_phaseCoordinates N)
  · intro θ
    rw [TypeC.rectangle_complement, uspCharacter_eq_gt, TypeC.gtSymplecticSchur_zeroSignature]
  · intro lam hlam
    have hzero : lam.complement ≠ TypeC.zeroSignature N k := fun he =>
      hlam ((TypeC.complement_eq_zeroSignature_iff lam).mp he)
    obtain ⟨i, hi⟩ := exists_large_degrees lam.complement hzero
    refine ⟨i, ?_⟩
    unfold TypeC.characterDegree
    omega
  · exact fun lam _ θ => uspCharacter_alternant lam.complement θ
  · intro θ
    simp_rw [uspCharacter_eq_gt]
    exact TypeC.dualCauchy_gt_characteristicFactors x (phaseUnits θ)


private def negativeNodeUnits {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 < z i) (i : Fin k) : ℂˣ :=
  Units.mk0 (-(z i : ℂ)) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hz i).ne'))

private theorem neg_negativeNodeUnits {k : ℕ} (z : Fin k → ℝ) (hz : ∀ i, 0 < z i) (i : Fin k) :
    -(negativeNodeUnits z hz i : ℂ) = (z i : ℂ) := by
  exact neg_neg _

/-- The actual normalized unitary symplectic Haar product integral equals its paired-torus integral. -/
theorem usp_characteristicProductTests : USpCharacteristicProductTests := by
  intro N k z hz
  have h := (Analytic.averageCharacteristicProduct_neg_eq_rectangle N k (negativeNodeUnits z hz)).trans
    (torus_usp_eq_rectangle N k (negativeNodeUnits z hz)).symm
  simp_rw [neg_negativeNodeUnits] at h
  exact h


end
end SymplecticOrthogonal
