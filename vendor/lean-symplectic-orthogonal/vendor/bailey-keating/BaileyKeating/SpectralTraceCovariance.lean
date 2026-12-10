import BaileyKeating.ChebyshevFirstKindDifferential
import BaileyKeating.SeparatedSpectralOperator
import BaileyKeating.GTOrdinaryTracePolynomial

/-! # Spectral trace covariance in the same normalization as the actual Casimir -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset MvPolynomial Polynomial.Chebyshev

/-- The principal second-order coefficient of the separated spectral operator. -/
def spectralCovariance {ι : Type*} [Fintype ι] (p q : MvPolynomial ι ℂ) : MvPolynomial ι ℂ :=
  ∑ i, (4 - MvPolynomial.X i ^ 2) * MvPolynomial.pderiv i p * MvPolynomial.pderiv i q

@[simp] theorem pderiv_chebyshevTracePower (m k : ℕ) (i : Fin m) :
    MvPolynomial.pderiv i (chebyshevTracePower m k) =
      spectralUnivariate i (C ℂ (k : ℤ)).derivative := by
  change MvPolynomial.pderiv i (∑ j, spectralUnivariate j (C ℂ (k : ℤ))) = _
  simp only [map_sum, pderiv_spectralUnivariate]
  simp

theorem spectralCovariance_chebyshevTracePowers (m a b : ℕ) :
    spectralCovariance (chebyshevTracePower m a) (chebyshevTracePower m b) =
      ((a : ℂ) * (b : ℂ)) • (-chebyshevTracePower m (a+b) +
        chebyshevTracePower m (Int.natAbs ((a : ℤ) - b))) := by
  have he (i : Fin m) :
      (4 - MvPolynomial.X i ^ 2) * spectralUnivariate i (C ℂ (a : ℤ)).derivative *
        spectralUnivariate i (C ℂ (b : ℤ)).derivative =
      ((a : ℂ) * (b : ℂ)) • (-spectralUnivariate i (C ℂ ((a+b : ℕ) : ℤ)) +
        spectralUnivariate i (C ℂ ((Int.natAbs ((a : ℤ) - b) : ℕ) : ℤ))) := by
    have h := congrArg (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin m) ℂ)) (C_derivative_product (a : ℤ) (b : ℤ))
    rw [← C_natAbs ((a : ℤ) - b)] at h
    simp only [map_mul, map_sub, map_pow, map_ofNat, Polynomial.aeval_X,
      map_add, map_neg, Int.cast_natCast] at h
    simpa only [spectralUnivariate, Nat.cast_add, Algebra.smul_def, map_mul, map_natCast] using h
  simp only [spectralCovariance, pderiv_chebyshevTracePower, he, ← Finset.smul_sum]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, chebyshevTracePower, spectralUnivariate]

end BaileyKeating.TypeC
