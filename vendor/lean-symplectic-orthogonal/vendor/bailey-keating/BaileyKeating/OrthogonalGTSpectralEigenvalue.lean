import BaileyKeating.OrthogonalGTSpectralPolynomial
import BaileyKeating.GTSpectralRadialEigenvalue

/-! # Type-D spectral radial eigenvalue for the actual signed GT polynomial -/
noncomputable section
namespace BaileyKeating.TypeD
open Finset MvPolynomial
open TypeC (RectanglePartition)

variable {ι : Type*} [Fintype ι]

theorem spectralSeparatedOperator_mul (p q : MvPolynomial ι ℂ) :
    spectralSeparatedOperator ι (p*q) = spectralSeparatedOperator ι p * q +
      2 * (∑ i, (4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i p * MvPolynomial.pderiv i q) +
      p * spectralSeparatedOperator ι q := by
  have ht (i : ι) :
      (4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i (MvPolynomial.pderiv i (p*q)) -
        MvPolynomial.X i * MvPolynomial.pderiv i (p*q) =
      ((4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i (MvPolynomial.pderiv i p) -
        MvPolynomial.X i * MvPolynomial.pderiv i p) * q +
      2 * ((4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i p * MvPolynomial.pderiv i q) +
      p * ((4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i (MvPolynomial.pderiv i q) -
        MvPolynomial.X i * MvPolynomial.pderiv i q) := by
    rw [derivation_twice_mul, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  simp only [spectralSeparatedOperator_apply, ht, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]

/-- Multiplication by the Weyl alternant avoids division on collision loci. -/
def spectralRadialNumerator (D p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  D * spectralSeparatedOperator ι p +
    2 * ∑ i, (4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i D * MvPolynomial.pderiv i p


theorem gtSpectralPolynomial_radialNumerator {m N : ℕ} (lam : RectanglePartition m N) :
    spectralRadialNumerator (spectralDenominatorPolynomial m) (gtSpectralPolynomial lam) =
      -(casimirEigenvalue lam : ℂ) •
        (spectralDenominatorPolynomial m * gtSpectralPolynomial lam) := by
  let e : ℂ := ∑ i : Fin m, ((m-1-i.val : ℕ) : ℂ)^2
  have hshift : (∑ i, (characterDegree lam i : ℂ)^2) = e + (casimirEigenvalue lam : ℂ) := by
    have h := characterDegree_energy_difference lam
    change _ - e = _ at h
    linear_combination h
  have hA := spectralSeparatedOperator_alternant (characterDegree lam)
  have hD := spectralSeparatedOperator_alternant (fun i : Fin m => m-1-i.val)
  change spectralSeparatedOperator (Fin m) (spectralDenominatorPolynomial m) =
    -e • spectralDenominatorPolynomial m at hD
  rw [hshift] at hA
  have h := spectralSeparatedOperator_mul (spectralDenominatorPolynomial m) (gtSpectralPolynomial lam)
  rw [gtSpectralPolynomial_alternant,hA,hD,← gtSpectralPolynomial_alternant] at h
  unfold spectralRadialNumerator
  simp only [Algebra.smul_def,map_neg,map_add] at h ⊢
  linear_combination -h
end BaileyKeating.TypeD
