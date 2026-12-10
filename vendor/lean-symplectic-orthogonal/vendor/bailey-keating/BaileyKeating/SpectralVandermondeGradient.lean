import BaileyKeating.SpectralVandermonde
import BaileyKeating.PolynomialLogDerivative

/-! # The evaluated weighted gradient of the actual spectral Weyl alternant -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset MvPolynomial

theorem eval_spectralWeyl_weighted_gradient (m : ℕ) (y F : Fin m → ℂ)
    (hy : Function.Injective y) :
    (∑ i, F i * MvPolynomial.aeval y (MvPolynomial.pderiv i (spectralWeylAlternant m).det)) =
      MvPolynomial.aeval y (spectralWeylAlternant m).det *
        ∑ i, ∑ j ∈ Finset.Ioi i, (F i-F j)/(y i-y j) := by
  let φ : MvPolynomial (Fin m) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval y
  let D := finiteCoordinateDerivation F
  let f (i j : Fin m) : MvPolynomial (Fin m) ℂ := MvPolynomial.X i - MvPolynomial.X j
  let g (i : Fin m) := ∏ j ∈ Finset.Ioi i, f i j
  have hf (i j : Fin m) (hj : j ∈ Finset.Ioi i) : φ (f i j) ≠ 0 := by
    simp only [φ, f, map_sub, MvPolynomial.aeval_X]
    exact sub_ne_zero.mpr (fun h => (ne_of_lt (Finset.mem_Ioi.mp hj)) (hy h))
  have hg (i : Fin m) : φ (g i) ≠ 0 := by
    change φ (∏ j ∈ Finset.Ioi i, f i j) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => hf i j hj)
  have hc (i j : Fin m) : φ (D (f i j)) = F i-F j := by
    simp only [D, f, map_sub, finiteCoordinateDerivation_X, φ, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hq (i : Fin m) : φ (D (g i))/φ (g i) =
      ∑ j ∈ Finset.Ioi i, (F i-F j)/(y i-y j) := by
    have h := eval_derivation_prod φ D (Finset.Ioi i) (f i) (hf i)
    change φ (D (g i)) = φ (g i) * _ at h
    rw [h]
    have he : (∑ j ∈ Finset.Ioi i, φ (D (f i j))/φ (f i j)) =
        ∑ j ∈ Finset.Ioi i, (F i-F j)/(y i-y j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hc]
      simp only [φ, f, map_sub, MvPolynomial.aeval_X]
    rw [he]
    field_simp [hg i]
  have ht := eval_derivation_prod φ D Finset.univ g (fun i _ => hg i)
  simp_rw [hq] at ht
  rw [spectralWeylAlternant_det_eq_vandermonde]
  change (∑ i, F i * φ (MvPolynomial.pderiv i (∏ i, g i))) =
    φ (∏ i, g i) * ∑ i, ∑ j ∈ Finset.Ioi i, (F i-F j)/(y i-y j)
  rw [← ht]
  simp only [D, finiteCoordinateDerivation_apply, map_sum, map_mul, φ,
    MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

end BaileyKeating.TypeC
