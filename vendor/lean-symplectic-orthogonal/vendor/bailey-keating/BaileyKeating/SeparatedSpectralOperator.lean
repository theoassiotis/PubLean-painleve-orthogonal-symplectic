import BaileyKeating.DerivationFiniteProduct
import BaileyKeating.ChebyshevDifferential
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # The separated spectral differential operator on coordinate polynomials -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset MvPolynomial Polynomial.Chebyshev

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A univariate polynomial inserted in one spectral coordinate. -/
def spectralUnivariate (i : ι) (p : Polynomial ℂ) : MvPolynomial ι ℂ :=
  Polynomial.aeval (MvPolynomial.X i) p

omit [Fintype ι] in
@[simp] theorem pderiv_spectralUnivariate (i j : ι) (p : Polynomial ℂ) :
    MvPolynomial.pderiv i (spectralUnivariate j p) =
      if i = j then spectralUnivariate j p.derivative else 0 := by
  simp only [spectralUnivariate, Derivation.map_aeval, MvPolynomial.pderiv_X, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij, Ne.symm hij]

/-- The independent-coordinate part of the type-C radial operator. -/
def spectralSeparatedOperator (ι : Type*) [Fintype ι] :
    MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i, (((4 - MvPolynomial.X i ^ 2) : MvPolynomial ι ℂ) •
      ((MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap) -
    (3 * MvPolynomial.X i : MvPolynomial ι ℂ) • (MvPolynomial.pderiv i).toLinearMap)

omit [DecidableEq ι] in
@[simp] theorem spectralSeparatedOperator_apply (p : MvPolynomial ι ℂ) :
    spectralSeparatedOperator ι p = ∑ i,
      ((4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i (MvPolynomial.pderiv i p) -
        3 * MvPolynomial.X i * MvPolynomial.pderiv i p) := by
  simp only [spectralSeparatedOperator, LinearMap.sum_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, Derivation.coeFn_coe, smul_eq_mul]

theorem spectralSeparatedOperator_product (f : ι → Polynomial ℂ) :
    spectralSeparatedOperator ι (∏ i, spectralUnivariate i (f i)) =
      ∑ i, spectralUnivariate i ((4 - Polynomial.X ^ 2) * (f i).derivative.derivative -
        3 * Polynomial.X * (f i).derivative) * ∏ j ∈ Finset.univ.erase i, spectralUnivariate j (f j) := by
  have h (i j : ι) (hji : j ≠ i) :
      MvPolynomial.pderiv i (spectralUnivariate j (f j)) = 0 := by
    rw [pderiv_spectralUnivariate, if_neg (Ne.symm hji)]
  rw [spectralSeparatedOperator_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivation_prod_single_twice _ _ _ i (Finset.mem_univ i) (fun j _ => h i j),
    derivation_prod_single _ _ _ i (Finset.mem_univ i) (fun j _ => h i j)]
  simp only [pderiv_spectralUnivariate, ite_true]
  simp only [spectralUnivariate, map_sub, map_mul, map_pow, map_ofNat, Polynomial.aeval_X]
  ring

theorem spectralSeparatedOperator_chebyshev_product (d : ι → ℤ) :
    spectralSeparatedOperator ι (∏ i, spectralUnivariate i (S ℂ (d i))) =
      -(∑ i, (d i : ℂ) * ((d i : ℂ)+2)) • ∏ i, spectralUnivariate i (S ℂ (d i)) := by
  rw [spectralSeparatedOperator_product]
  simp_rw [S_differential_eigenvalue]
  calc
    _ = ∑ i, (-(d i : ℂ) * ((d i : ℂ)+2)) • ∏ j, spectralUnivariate j (S ℂ (d j)) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [spectralUnivariate, map_smul, smul_mul_assoc]
      rw [Finset.mul_prod_erase _ (fun j => Polynomial.aeval (MvPolynomial.X j) (S ℂ (d j)))
        (Finset.mem_univ i)]
    _ = _ := by
      rw [← Finset.sum_smul]
      congr 1
      simp only [neg_mul, Finset.sum_neg_distrib]

end BaileyKeating.TypeC
