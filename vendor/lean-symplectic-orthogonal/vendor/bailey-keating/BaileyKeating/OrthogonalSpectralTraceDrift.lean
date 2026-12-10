import BaileyKeating.OrthogonalGTSpectralEigenvalue
import BaileyKeating.OrthogonalCasimirTracePolynomial
import BaileyKeating.SpectralTraceDrift

/-! # Identifying the type-D spectral drift with the actual SO trace drift -/
noncomputable section
namespace BaileyKeating.TypeD
open Finset MvPolynomial

variable {ι : Type*} [Fintype ι]

theorem spectralSeparatedOperator_eq_typeC (p : MvPolynomial ι ℂ) :
    spectralSeparatedOperator ι p = TypeC.spectralSeparatedOperator ι p +
      2 * ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i p := by
  have ht (i : ι) :
      (4-MvPolynomial.X i^2)*MvPolynomial.pderiv i (MvPolynomial.pderiv i p) -
        MvPolynomial.X i*MvPolynomial.pderiv i p =
      ((4-MvPolynomial.X i^2)*MvPolynomial.pderiv i (MvPolynomial.pderiv i p) -
        3*MvPolynomial.X i*MvPolynomial.pderiv i p) +
      2*(MvPolynomial.X i*MvPolynomial.pderiv i p) := by ring
  simp only [spectralSeparatedOperator_apply,TypeC.spectralSeparatedOperator_apply,
    ht,Finset.sum_add_distrib,← Finset.mul_sum]

theorem spectralRadialNumerator_eq_typeC (D p : MvPolynomial ι ℂ) :
    spectralRadialNumerator D p = TypeC.spectralRadialNumerator D p +
      2 * D * ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i p := by
  rw [spectralRadialNumerator,spectralSeparatedOperator_eq_typeC,TypeC.spectralRadialNumerator]
  ring

def spectralTraceDriftPolynomial (m k : ℕ) : MvPolynomial (Fin m) ℂ :=
  (k : ℂ) • ∑ r ∈ Finset.range k,
    (TypeC.chebyshevTracePower m (Int.natAbs ((r : ℤ)-((k-r : ℕ) : ℤ))) -
      TypeC.chebyshevTracePower m r * TypeC.chebyshevTracePower m (k-r))

theorem eval_spectralTraceDriftPolynomial (m k : ℕ) (y : Fin m → ℂ) :
    MvPolynomial.aeval y (spectralTraceDriftPolynomial m k) =
      Analytic.soTraceCasimirDrift (fun j => MvPolynomial.aeval y (TypeC.chebyshevTracePower m j)) k := by
  simp only [spectralTraceDriftPolynomial,map_smul,map_sum,map_sub,map_mul,
    smul_eq_mul,Analytic.soTraceCasimirDrift]

theorem sum_X_pderiv_chebyshevTracePower (m k : ℕ) :
    (∑ i : Fin m, MvPolynomial.X i * MvPolynomial.pderiv i (TypeC.chebyshevTracePower m k)) =
      (k : ℂ) • ∑ r ∈ Finset.range k,
        TypeC.chebyshevTracePower m (Int.natAbs ((r : ℤ)-((k-r : ℕ) : ℤ))) := by
  apply MvPolynomial.funext
  intro y
  change MvPolynomial.aeval y _ = MvPolynomial.aeval y _
  simp only [map_sum,map_mul,MvPolynomial.aeval_X,TypeC.eval_pderiv_chebyshevTracePower,
    map_smul,smul_eq_mul,TypeC.eval_chebyshevTracePower_complex,
    TypeC.eval_X_mul_C_derivative_sum,← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro i _
  have hrk : r ≤ k := Nat.le_of_lt (mem_range.mp hr)
  unfold TypeC.chebyshevValue
  rw [Polynomial.Chebyshev.C_natAbs,Nat.cast_sub hrk,
    show (r : ℤ)-((k : ℤ)-r) = -((k : ℤ)-2*r) by ring,Polynomial.Chebyshev.C_neg]

theorem spectralTraceDriftPolynomial_eq_typeC (m k : ℕ) :
    spectralTraceDriftPolynomial m k = TypeC.spectralTraceDriftPolynomial m k +
      2 * ((k : ℂ) • ∑ r ∈ Finset.range k,
        TypeC.chebyshevTracePower m (Int.natAbs ((r : ℤ)-((k-r : ℕ) : ℤ)))) := by
  simp only [spectralTraceDriftPolynomial,TypeC.spectralTraceDriftPolynomial,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,smul_sub,smul_add,neg_smul]
  ring

theorem spectralRadialNumerator_chebyshevTracePower (m k : ℕ) :
    spectralRadialNumerator (spectralDenominatorPolynomial m) (TypeC.chebyshevTracePower m k) =
      spectralDenominatorPolynomial m * spectralTraceDriftPolynomial m k := by
  have hd : spectralDenominatorPolynomial m = (TypeC.spectralWeylAlternant m).det := by
    rw [spectralDenominatorPolynomial_eq_vandermonde,TypeC.spectralWeylAlternant_det_eq_vandermonde]
  rw [spectralRadialNumerator_eq_typeC,hd,TypeC.spectralRadialNumerator_chebyshevTracePower,
    sum_X_pderiv_chebyshevTracePower,spectralTraceDriftPolynomial_eq_typeC]
  ring
end BaileyKeating.TypeD
