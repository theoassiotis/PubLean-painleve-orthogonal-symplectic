import BaileyKeating.GTSpectralDegrees

/-! # The division-free radial eigenvalue identity for every source GT spectral polynomial -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset MvPolynomial

variable {ι : Type*} [Fintype ι]

theorem spectralSeparatedOperator_mul (p q : MvPolynomial ι ℂ) :
    spectralSeparatedOperator ι (p*q) = spectralSeparatedOperator ι p * q +
      2 * (∑ i, (4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i p * MvPolynomial.pderiv i q) +
      p * spectralSeparatedOperator ι q := by
  have ht (i : ι) :
      (4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i (MvPolynomial.pderiv i (p*q)) -
        3 * MvPolynomial.X i * MvPolynomial.pderiv i (p*q) =
      ((4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i (MvPolynomial.pderiv i p) -
        3 * MvPolynomial.X i * MvPolynomial.pderiv i p) * q +
      2 * ((4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i p * MvPolynomial.pderiv i q) +
      p * ((4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i (MvPolynomial.pderiv i q) -
        3 * MvPolynomial.X i * MvPolynomial.pderiv i q) := by
    rw [derivation_twice_mul, Derivation.leibniz]
    simp only [smul_eq_mul]
    ring
  simp only [spectralSeparatedOperator_apply, ht, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]

/-- Multiplication by the Weyl alternant avoids division on collision loci. -/
def spectralRadialNumerator (D p : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  D * spectralSeparatedOperator ι p +
    2 * ∑ i, (4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i D * MvPolynomial.pderiv i p

/-- The exact shifted-degree eigenvalue, without a distinctness hypothesis. -/
theorem gtSpectralPolynomial_radialNumerator {m N : ℕ} (lam : RectanglePartition m N) :
    spectralRadialNumerator (spectralWeylAlternant m).det (gtSpectralPolynomial lam) =
      -(gtCasimirEigenvalue lam : ℂ) •
        ((spectralWeylAlternant m).det * gtSpectralPolynomial lam) := by
  let e : ℂ := ∑ i : Fin m, (((m-i.val-1 : ℕ) : ℂ) * (((m-i.val-1 : ℕ) : ℂ)+2))
  have hshift : (∑ i, (((characterDegree lam i - 1 : ℕ) : ℂ) *
      (((characterDegree lam i - 1 : ℕ) : ℂ)+2))) = e + (gtCasimirEigenvalue lam : ℂ) := by
    have h := gtSpectralDegree_energy_difference lam
    change _ - e = _ at h
    linear_combination h
  have hA := spectralSeparatedOperator_alternant
    (fun i : Fin m => ((characterDegree lam i - 1 : ℕ) : ℤ))
  have hD := spectralSeparatedOperator_alternant (fun i : Fin m => ((m-i.val-1 : ℕ) : ℤ))
  simp only [Int.cast_natCast] at hA hD
  change spectralSeparatedOperator (Fin m) (gtSpectralAlternant lam).det = _ at hA
  change spectralSeparatedOperator (Fin m) (spectralWeylAlternant m).det =
    -e • (spectralWeylAlternant m).det at hD
  rw [hshift] at hA
  change spectralSeparatedOperator (Fin m) (gtSpectralAlternant lam).det =
    -(e + (gtCasimirEigenvalue lam : ℂ)) • (gtSpectralAlternant lam).det at hA
  have h := spectralSeparatedOperator_mul (spectralWeylAlternant m).det (gtSpectralPolynomial lam)
  rw [gtSpectralPolynomial_alternant, hA, hD, ← gtSpectralPolynomial_alternant] at h
  unfold spectralRadialNumerator
  simp only [Algebra.smul_def, map_neg, map_add] at h ⊢
  linear_combination -h

end BaileyKeating.TypeC
