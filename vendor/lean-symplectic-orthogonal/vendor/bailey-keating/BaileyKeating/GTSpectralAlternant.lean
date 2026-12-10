import BaileyKeating.ChebyshevAlternantEigenvalue
import BaileyKeating.GTSpectralPolynomial
import BaileyKeating.GTDualCauchy
import Mathlib.Topology.Algebra.MvPolynomial

/-! # The exact spectral-polynomial alternant identity for the source GT sum -/

noncomputable section
namespace BaileyKeating.TypeC
open Matrix Finset Polynomial.Chebyshev

/-- Descending second-kind Chebyshev degrees in the source numerator. -/
def gtSpectralAlternant {m N : ℕ} (lam : RectanglePartition m N) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) ℂ) :=
  spectralChebyshevAlternant (fun i => ((characterDegree lam i - 1 : ℕ) : ℤ))

def spectralWeylAlternant (m : ℕ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin m) ℂ) :=
  spectralChebyshevAlternant (fun i => ((m-i.val-1 : ℕ) : ℤ))

theorem laurentAlternant_det_spectral {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i)
    (x : Fin m → ℂˣ) :
    (Matrix.of (fun i j => (x j : ℂ) ^ a i - ((x j : ℂ)⁻¹) ^ a i)).det =
      (∏ j, ((x j : ℂ) - (x j : ℂ)⁻¹)) *
        MvPolynomial.aeval (spectralCoordinate x)
          (spectralChebyshevAlternant (fun i => ((a i - 1 : ℕ) : ℤ))).det := by
  rw [AlgHom.map_det]
  have he (i j : Fin m) : (x j : ℂ) ^ a i - ((x j : ℂ)⁻¹) ^ a i =
      ((x j : ℂ) - (x j : ℂ)⁻¹) *
        (MvPolynomial.aeval (spectralCoordinate x))
          (spectralUnivariate j (S ℂ ((a i - 1 : ℕ) : ℤ))) := by
    simp only [spectralUnivariate, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
    change _ = ((x j : ℂ) - (x j : ℂ)⁻¹) *
      (S ℂ ((a i - 1 : ℕ) : ℤ)).eval (spectralCoordinate x j)
    rw [spectralCoordinate, S_eval_laurent, Nat.sub_add_cancel (ha i)]
  have hm : Matrix.of (fun i j => (x j : ℂ) ^ a i - ((x j : ℂ)⁻¹) ^ a i) =
      Matrix.of (fun i j => ((x j : ℂ) - (x j : ℂ)⁻¹) *
        ((spectralChebyshevAlternant (fun i => ((a i - 1 : ℕ) : ℤ))).map
          (MvPolynomial.aeval (spectralCoordinate x))) i j) := by
    ext i j
    exact he i j
  rw [hm, Matrix.det_mul_row]
  rfl

theorem weylDenominator_det_spectralAlternant {m : ℕ} (x : Fin m → ℂˣ) :
    (weylDenominator x).det = (∏ j, ((x j : ℂ) - (x j : ℂ)⁻¹)) *
      MvPolynomial.aeval (spectralCoordinate x) (spectralWeylAlternant m).det := by
  exact laurentAlternant_det_spectral (fun i : Fin m => m-i.val)
    (fun i => by change 0 < m - i.val; have := i.isLt; omega) x

theorem characterAlternant_det_spectralAlternant {m N : ℕ}
    (lam : RectanglePartition m N) (x : Fin m → ℂˣ) :
    (characterAlternant lam x).det = (∏ j, ((x j : ℂ) - (x j : ℂ)⁻¹)) *
      MvPolynomial.aeval (spectralCoordinate x) (gtSpectralAlternant lam).det := by
  exact laurentAlternant_det_spectral (characterDegree lam) (characterDegree_pos lam) x

/-- A division-free identity of spectral coordinate polynomials, including all collisions. -/
theorem gtSpectralPolynomial_alternant {m N : ℕ} (lam : RectanglePartition m N) :
    (spectralWeylAlternant m).det * gtSpectralPolynomial lam = (gtSpectralAlternant lam).det := by
  have hc (p : MvPolynomial (Fin m) ℂ) :
      Continuous (fun x : Fin m → ℂˣ => MvPolynomial.aeval (spectralCoordinate x) p) := by
    change Continuous (fun x : Fin m → ℂˣ => MvPolynomial.eval (spectralCoordinate x) p)
    exact (MvPolynomial.continuous_eval p).comp (continuous_pi (fun i => continuous_spectralCoordinate i))
  have hfun : (fun x : Fin m → ℂˣ => MvPolynomial.aeval (spectralCoordinate x)
      ((spectralWeylAlternant m).det * gtSpectralPolynomial lam)) =
      (fun x => MvPolynomial.aeval (spectralCoordinate x) (gtSpectralAlternant lam).det) := by
    apply weyl_regular_ext (hc _) (hc _)
    intro x hx
    have hf : (∏ j, ((x j : ℂ) - (x j : ℂ)⁻¹)) ≠ 0 := by
      intro hzero
      apply hx
      rw [weylDenominator_det_spectralAlternant, hzero, zero_mul]
    have h := gtSymplecticSchur_alternant lam x
    rw [weylDenominator_det_spectralAlternant, characterAlternant_det_spectralAlternant] at h
    rw [map_mul]
    change _ * MvPolynomial.eval (spectralCoordinate x) (gtSpectralPolynomial lam) = _
    rw [eval_gtSpectralPolynomial]
    apply mul_left_cancel₀ hf
    simpa only [mul_assoc] using h
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := spectralCoordinate_surjective m y
  exact congrFun hfun x

end BaileyKeating.TypeC
