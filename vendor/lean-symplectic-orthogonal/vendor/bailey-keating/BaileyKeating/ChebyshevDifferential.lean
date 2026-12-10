import BaileyKeating.WeylDenominator
import Mathlib.Analysis.Complex.Basic

/-! # Differential equations for the rescaled Chebyshev determinant entries -/

noncomputable section
namespace BaileyKeating.TypeC
open Polynomial Polynomial.Chebyshev

theorem U_differential_equation (n : ℤ) :
    (1 - X ^ 2) * derivative (derivative (U ℂ n)) -
      3 * X * derivative (U ℂ n) + (n : ℂ[X]) * ((n : ℂ[X])+2) * U ℂ n = 0 := by
  have h := congrArg derivative (add_one_mul_T_eq_poly_in_U (R := ℂ) n)
  simp only [derivative_mul, derivative_sub, derivative_add, derivative_intCast,
    derivative_one, derivative_X, derivative_X_pow, zero_add,
    zero_mul, one_mul, add_sub_cancel_right, T_derivative_eq_U] at h
  norm_num at h
  rw [show (Polynomial.C (2 : ℂ) : ℂ[X]) = 2 by norm_cast] at h
  linear_combination (norm := (push_cast; ring_nf)) h

theorem derivative_comp_two_X (p : ℂ[X]) :
    derivative (p.comp (2*X)) = 2 * p.derivative.comp (2*X) := by
  simp only [derivative_comp, derivative_mul, derivative_ofNat, derivative_X,
    zero_mul, zero_add]
  ring

theorem S_differential_equation (n : ℤ) :
    (4 - X ^ 2) * derivative (derivative (S ℂ n)) -
      3 * X * derivative (S ℂ n) + (n : ℂ[X]) * ((n : ℂ[X])+2) * S ℂ n = 0 := by
  have h1 : derivative (U ℂ n) = 2 * (S ℂ n).derivative.comp (2*X) := by
    rw [← S_comp_two_mul_X, derivative_comp_two_X]
  have h2 : derivative (derivative (U ℂ n)) =
      4 * (S ℂ n).derivative.derivative.comp (2*X) := by
    rw [h1, derivative_mul, derivative_ofNat, zero_mul, zero_add, derivative_comp_two_X]
    ring
  apply (Polynomial.comp_C_mul_X_eq_zero_iff (by norm_num : (2 : ℂ) ∈ nonZeroDivisors ℂ)).mp
  change ((4-X^2)*derivative (derivative (S ℂ n)) - 3*X*derivative (S ℂ n) +
    (n : ℂ[X])*((n : ℂ[X])+2)*S ℂ n).comp (2*X) = 0
  have h := U_differential_equation n
  rw [h2, h1, ← S_comp_two_mul_X] at h
  simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, intCast_comp]
  linear_combination h

theorem S_differential_eigenvalue (n : ℤ) :
    (4 - X ^ 2) * derivative (derivative (S ℂ n)) -
      3 * X * derivative (S ℂ n) = (-(n : ℂ) * ((n : ℂ)+2)) • S ℂ n := by
  rw [Algebra.smul_def]
  change _ = Polynomial.C (-(n : ℂ) * ((n : ℂ)+2)) * S ℂ n
  simp only [map_mul, map_neg, map_add, map_intCast, map_ofNat]
  linear_combination S_differential_equation n

end BaileyKeating.TypeC
