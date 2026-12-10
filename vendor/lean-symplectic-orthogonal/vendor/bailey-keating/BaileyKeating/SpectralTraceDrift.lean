import BaileyKeating.ChebyshevTraceDrift
import BaileyKeating.SpectralTraceCovariance
import BaileyKeating.SpectralVandermondeGradient
import BaileyKeating.GTSpectralRadialEigenvalue
import BaileyKeating.CasimirTracePolynomialAction

/-! # Identifying the spectral single-trace drift with the actual Casimir coefficient -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset MvPolynomial Polynomial Polynomial.Chebyshev

@[simp] theorem eval_chebyshevTracePower_complex (m k : ℕ) (y : Fin m → ℂ) :
    MvPolynomial.aeval y (chebyshevTracePower m k) =
      ∑ i, chebyshevValue (y i) (k : ℤ) := by
  simp only [chebyshevTracePower, map_sum, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

def spectralTraceDriftPolynomial (m k : ℕ) : MvPolynomial (Fin m) ℂ :=
  -(k : ℂ) • ∑ r ∈ Finset.range k,
    (chebyshevTracePower m r * chebyshevTracePower m (k-r) +
      chebyshevTracePower m (Int.natAbs ((r : ℤ)-((k-r : ℕ) : ℤ))))

theorem eval_spectralTraceDriftPolynomial (m k : ℕ) (y : Fin m → ℂ) :
    MvPolynomial.aeval y (spectralTraceDriftPolynomial m k) =
      BaileyKeating.Analytic.traceCasimirDrift
        (fun j => MvPolynomial.aeval y (chebyshevTracePower m j)) k := by
  simp only [spectralTraceDriftPolynomial, map_smul, map_sum, map_add, map_mul,
    smul_eq_mul, BaileyKeating.Analytic.traceCasimirDrift]

theorem eval_spectralTraceDriftPolynomial_integer (m k : ℕ) (y : Fin m → ℂ) :
    MvPolynomial.aeval y (spectralTraceDriftPolynomial m k) =
      -(k : ℂ) * ∑ r ∈ Finset.range k,
        ((∑ i, chebyshevValue (y i) (r : ℤ)) * (∑ i, chebyshevValue (y i) ((k : ℤ)-r)) +
          ∑ i, chebyshevValue (y i) ((k : ℤ)-2*r)) := by
  rw [eval_spectralTraceDriftPolynomial]
  simp only [BaileyKeating.Analytic.traceCasimirDrift, eval_chebyshevTracePower_complex]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hrk : r ≤ k := Nat.le_of_lt (Finset.mem_range.mp hr)
  rw [Nat.cast_sub hrk]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold chebyshevValue
  rw [C_natAbs]
  rw [show (r : ℤ)-((k : ℤ)-r) = -((k : ℤ)-2*r) by ring, Polynomial.Chebyshev.C_neg]

@[simp] theorem eval_pderiv_chebyshevTracePower (m k : ℕ) (y : Fin m → ℂ) (i : Fin m) :
    MvPolynomial.aeval y (MvPolynomial.pderiv i (chebyshevTracePower m k)) =
      (C ℂ (k : ℤ)).derivative.eval (y i) := by
  rw [pderiv_chebyshevTracePower]
  simp only [spectralUnivariate, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

theorem eval_separated_chebyshevTracePower (m k : ℕ) (y : Fin m → ℂ) :
    MvPolynomial.aeval y (spectralSeparatedOperator (Fin m) (chebyshevTracePower m k)) =
      ∑ i, ((4-(y i)^2)*(C ℂ (k : ℤ)).derivative.derivative.eval (y i) -
        3*y i*(C ℂ (k : ℤ)).derivative.eval (y i)) := by
  rw [spectralSeparatedOperator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sub, map_mul, map_mul, map_mul, eval_pderiv_chebyshevTracePower,
    pderiv_chebyshevTracePower, pderiv_spectralUnivariate]
  simp only [ite_true, map_sub, map_ofNat, map_pow, MvPolynomial.aeval_X,
    spectralUnivariate, ← Polynomial.aeval_algHom_apply]
  rfl

theorem eval_radialNumerator_chebyshevTracePower (m k : ℕ) (y : Fin m → ℂ)
    (hy : Function.Injective y) :
    MvPolynomial.aeval y (spectralRadialNumerator (spectralWeylAlternant m).det
      (chebyshevTracePower m k)) =
      MvPolynomial.aeval y (spectralWeylAlternant m).det *
        MvPolynomial.aeval y (spectralTraceDriftPolynomial m k) := by
  let F (i : Fin m) := (4-(y i)^2)*(C ℂ (k : ℤ)).derivative.eval (y i)
  have hW := eval_spectralWeyl_weighted_gradient m y F hy
  have hG : (∑ i, (4-(y i)^2) *
      MvPolynomial.aeval y (MvPolynomial.pderiv i (spectralWeylAlternant m).det) *
        (C ℂ (k : ℤ)).derivative.eval (y i)) =
      MvPolynomial.aeval y (spectralWeylAlternant m).det *
        ∑ i, ∑ j ∈ Finset.Ioi i, (F i-F j)/(y i-y j) := by
    rw [← hW]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [F]
    ring
  simp only [spectralRadialNumerator, map_add, map_mul, map_sum, map_ofNat,
    map_sub, map_pow, MvPolynomial.aeval_X, eval_pderiv_chebyshevTracePower,
    eval_separated_chebyshevTracePower]
  rw [hG, eval_spectralTraceDriftPolynomial_integer,
    ← chebyshev_radial_drift m k y hy]
  dsimp only [F]
  ring

/-- The single-trace radial bridge is an exact polynomial identity, including collisions. -/
theorem spectralRadialNumerator_chebyshevTracePower (m k : ℕ) :
    spectralRadialNumerator (spectralWeylAlternant m).det (chebyshevTracePower m k) =
      (spectralWeylAlternant m).det * spectralTraceDriftPolynomial m k := by
  have hc (p : MvPolynomial (Fin m) ℂ) :
      Continuous (fun x : Fin m → ℂˣ => MvPolynomial.aeval (spectralCoordinate x) p) := by
    change Continuous (fun x : Fin m → ℂˣ => MvPolynomial.eval (spectralCoordinate x) p)
    exact (MvPolynomial.continuous_eval p).comp (continuous_pi (fun i => continuous_spectralCoordinate i))
  have hfun : (fun x : Fin m → ℂˣ => MvPolynomial.aeval (spectralCoordinate x)
      (spectralRadialNumerator (spectralWeylAlternant m).det (chebyshevTracePower m k))) =
      (fun x => MvPolynomial.aeval (spectralCoordinate x)
        ((spectralWeylAlternant m).det * spectralTraceDriftPolynomial m k)) := by
    apply weyl_regular_ext (hc _) (hc _)
    intro x hx
    have hD : MvPolynomial.aeval (spectralCoordinate x) (spectralWeylAlternant m).det ≠ 0 := by
      intro hz
      apply hx
      rw [weylDenominator_det_spectralAlternant, hz, mul_zero]
    rw [map_mul]
    exact eval_radialNumerator_chebyshevTracePower m k (spectralCoordinate x)
      (injective_of_eval_spectralWeyl_det_ne_zero m _ hD)
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := spectralCoordinate_surjective m y
  exact congrFun hfun x

end BaileyKeating.TypeC
