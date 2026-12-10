import BaileyKeating.WeightedDerivationChain
import BaileyKeating.OrthogonalSpectralTraceDrift

/-! # The exact finite Hessian chain rule for the spectral radial numerator -/

noncomputable section
namespace BaileyKeating.TypeD
open Finset MvPolynomial

variable {ι : Type*} [Fintype ι]

theorem spectralRadialNumerator_eq_weighted (D p : MvPolynomial ι ℂ) :
    spectralRadialNumerator D p = ∑ i,
      ((D * (4-MvPolynomial.X i^2)) * MvPolynomial.pderiv i (MvPolynomial.pderiv i p) +
        (-D*MvPolynomial.X i + 2*(4-MvPolynomial.X i^2)*MvPolynomial.pderiv i D) *
          MvPolynomial.pderiv i p) := by
  simp only [spectralRadialNumerator, spectralSeparatedOperator_apply, Finset.mul_sum,
    mul_sub, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    neg_mul, Finset.sum_neg_distrib]
  ring_nf

theorem spectralRadialNumerator_aeval {τ : Type*} [Fintype τ] (D : MvPolynomial ι ℂ)
    (v : τ → MvPolynomial ι ℂ) (p : MvPolynomial τ ℂ) :
    spectralRadialNumerator D (MvPolynomial.aeval v p) =
      (∑ a, spectralRadialNumerator D (v a) * MvPolynomial.aeval v (MvPolynomial.pderiv a p)) +
      ∑ a, ∑ b, (D * TypeC.spectralCovariance (v a) (v b)) *
        MvPolynomial.aeval v (MvPolynomial.pderiv b (MvPolynomial.pderiv a p)) := by
  rw [spectralRadialNumerator_eq_weighted]
  rw [weighted_derivation_aeval_twice (fun i => MvPolynomial.pderiv i)
    (fun i => D * (4-MvPolynomial.X i^2))
    (fun i => -D*MvPolynomial.X i + 2*(4-MvPolynomial.X i^2)*MvPolynomial.pderiv i D)]
  simp only [← spectralRadialNumerator_eq_weighted]
  refine congrArg₂ (· + ·) rfl ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  refine congrArg₂ (· * ·) ?_ rfl
  simp only [TypeC.spectralCovariance, Finset.mul_sum, mul_assoc]

end BaileyKeating.TypeD
