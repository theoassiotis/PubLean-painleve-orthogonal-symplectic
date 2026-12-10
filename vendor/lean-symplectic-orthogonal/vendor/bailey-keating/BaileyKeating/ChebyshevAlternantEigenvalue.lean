import BaileyKeating.SeparatedSpectralOperator

/-! # The separated spectral operator on Chebyshev alternants -/

noncomputable section
namespace BaileyKeating.TypeC
open Matrix Finset Polynomial.Chebyshev

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def spectralChebyshevAlternant (d : ι → ℤ) : Matrix ι ι (MvPolynomial ι ℂ) :=
  Matrix.of (fun i j => spectralUnivariate j (S ℂ (d i)))

theorem spectralSeparatedOperator_alternant (d : ι → ℤ) :
    spectralSeparatedOperator ι (spectralChebyshevAlternant d).det =
      -(∑ i, (d i : ℂ) * ((d i : ℂ)+2)) • (spectralChebyshevAlternant d).det := by
  have he (σ : Equiv.Perm ι) :
      (∑ i, (d (σ i) : ℂ) * ((d (σ i) : ℂ)+2)) = ∑ i, (d i : ℂ) * ((d i : ℂ)+2) :=
    Equiv.sum_comp σ (fun i => (d i : ℂ) * ((d i : ℂ)+2))
  simp only [Matrix.det_apply, spectralChebyshevAlternant, Matrix.of_apply,
    map_sum, map_zsmul_unit, spectralSeparatedOperator_chebyshev_product, he,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact smul_comm _ _ _

end BaileyKeating.TypeC
