import BaileyKeating.ChebyshevDifferential

/-! # First-kind Chebyshev differential equation and derivative products -/

noncomputable section
namespace BaileyKeating.TypeC
open Polynomial Polynomial.Chebyshev

theorem T_differential_equation (n : ℤ) :
    (1-X^2)*derivative (derivative (T ℂ n)) - X*derivative (T ℂ n) +
      (n : ℂ[X])^2*T ℂ n = 0 := by
  have ht := T_derivative_eq_U (R := ℂ) n
  have hu := add_one_mul_T_eq_poly_in_U (R := ℂ) (n-1)
  have htd := congrArg derivative ht
  simp only [derivative_mul, derivative_intCast, zero_mul, zero_add] at htd
  simp only [sub_add_cancel] at hu
  linear_combination (norm := (push_cast; ring_nf))
    (1-X^2)*htd - X*ht + (n : ℂ[X])*hu

theorem C_differential_equation (n : ℤ) :
    (4-X^2)*derivative (derivative (C ℂ n)) - X*derivative (C ℂ n) +
      (n : ℂ[X])^2*C ℂ n = 0 := by
  have h1 : 2 * (C ℂ n).derivative.comp (2*X) = 2 * (T ℂ n).derivative := by
    have h := congrArg derivative (C_comp_two_mul_X ℂ n)
    rw [derivative_comp_two_X] at h
    simpa only [derivative_mul, derivative_ofNat, zero_mul, zero_add] using h
  have h2 : 4 * (C ℂ n).derivative.derivative.comp (2*X) = 2 * (T ℂ n).derivative.derivative := by
    have h := congrArg derivative h1
    simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add,
      derivative_comp_two_X] at h
    linear_combination h
  apply (Polynomial.comp_C_mul_X_eq_zero_iff (by norm_num : (2 : ℂ) ∈ nonZeroDivisors ℂ)).mp
  change ((4-X^2)*derivative (derivative (C ℂ n)) - X*derivative (C ℂ n) +
    (n : ℂ[X])^2*C ℂ n).comp (2*X) = 0
  simp only [add_comp, sub_comp, mul_comp, pow_comp, X_comp, ofNat_comp, intCast_comp]
  have h0 := C_comp_two_mul_X ℂ n
  have ht := T_differential_equation n
  linear_combination (norm := (push_cast; ring_nf))
    (1-X^2)*h2 - X*h1 + (n : ℂ[X])^2*h0 + 2*ht

theorem C_derivative_product (a b : ℤ) :
    (4-X^2)*(C ℂ a).derivative*(C ℂ b).derivative =
      (a : ℂ[X])*(b : ℂ[X])*(-C ℂ (a+b)+C ℂ (a-b)) := by
  have h0 := C_mul_C ℂ a b
  have h1 := congrArg derivative h0
  have h2 := congrArg derivative h1
  simp only [derivative_add, derivative_mul] at h1 h2
  apply mul_left_cancel₀ (show (2 : ℂ[X]) ≠ 0 by norm_num)
  linear_combination (norm := (push_cast; ring_nf))
    (4-X^2)*h2-X*h1-(C ℂ b)*C_differential_equation a-(C ℂ a)*C_differential_equation b+
      C_differential_equation (a+b)+C_differential_equation (a-b)+((a : ℂ[X])^2+(b : ℂ[X])^2)*h0


theorem C_natAbs (n : ℤ) : C ℂ ((n.natAbs : ℕ) : ℤ) = C ℂ n := by
  rw [Int.natCast_natAbs]
  rcases le_total 0 n with hn | hn
  · rw [abs_of_nonneg hn]
  · rw [abs_of_nonpos hn, C_neg]

theorem C_derivative_eq_S (n : ℤ) :
    (C ℂ n).derivative = (n : ℂ[X]) * S ℂ (n-1) := by
  apply sub_eq_zero.mp
  apply (Polynomial.comp_C_mul_X_eq_zero_iff (by norm_num : (2 : ℂ) ∈ nonZeroDivisors ℂ)).mp
  change ((C ℂ n).derivative - (n : ℂ[X]) * S ℂ (n-1)).comp (2*X) = 0
  simp only [sub_comp, mul_comp, intCast_comp, S_comp_two_mul_X]
  have h := congrArg derivative (C_comp_two_mul_X ℂ n)
  rw [derivative_comp_two_X] at h
  simp only [derivative_mul, derivative_ofNat, zero_mul, zero_add, T_derivative_eq_U] at h
  have he : (2 : ℂ[X]) * ((C ℂ n).derivative.comp (2*X) - (n : ℂ[X]) * U ℂ (n-1)) = 0 := by
    linear_combination h
  exact (mul_eq_zero.mp he).resolve_left (by norm_num)

theorem C_weighted_derivative (n : ℤ) :
    (4-X^2)*(C ℂ n).derivative = (n : ℂ[X]) * (C ℂ (n-1)-C ℂ (n+1)) := by
  have h := C_derivative_product n 1
  simp only [C_one, derivative_X, mul_one, Int.cast_one] at h
  linear_combination h

end BaileyKeating.TypeC
