import BaileyKeating.ChebyshevConvolution

/-! # Finite diagonal and pair identities for the spectral trace drift -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset Polynomial Polynomial.Chebyshev

theorem C_eq_S_sub_S (n : ℤ) : C ℂ n = S ℂ n - S ℂ (n-2) := by
  have h1 := C_eq_S_sub_X_mul_S ℂ n
  have h2 := S_sub_two ℂ n
  linear_combination h1+h2

theorem C_sum_step_two (k : ℕ) :
    (∑ r ∈ Finset.range k, C ℂ ((k : ℤ)-2*r)) = X * S ℂ ((k : ℤ)-1) := by
  let H (r : ℕ) := S ℂ ((k : ℤ)-2*r)
  have he (r : ℕ) : H (r+1)-H r = -C ℂ ((k : ℤ)-2*r) := by
    dsimp only [H]
    rw [C_eq_S_sub_S]
    rw [show (k : ℤ)-2*((r+1 : ℕ) : ℤ) = ((k : ℤ)-2*r)-2 by omega]
    ring
  have hs := Finset.sum_range_sub H k
  simp_rw [he] at hs
  rw [Finset.sum_neg_distrib] at hs
  dsimp only [H] at hs
  rw [show (k : ℤ)-2*(k : ℤ) = -(k : ℤ) by ring,
    show (k : ℤ)-2*(0 : ℕ) = (k : ℤ) by ring, S_neg] at hs
  have hr := S_sub_two ℂ (k : ℤ)
  linear_combination -hs+hr

theorem X_mul_C_derivative_sum (k : ℕ) :
    X * (C ℂ (k : ℤ)).derivative = (k : ℂ[X]) *
      (∑ r ∈ Finset.range k, C ℂ ((k : ℤ)-2*r)) := by
  rw [C_derivative_eq_S, C_sum_step_two]
  simp only [Int.cast_natCast]
  ring

theorem eval_X_mul_C_derivative_sum (k : ℕ) (x : ℂ) :
    x * (C ℂ (k : ℤ)).derivative.eval x = (k : ℂ) *
      ∑ r ∈ Finset.range k, chebyshevValue x ((k : ℤ)-2*r) := by
  have h := congrArg (Polynomial.eval x) (X_mul_C_derivative_sum k)
  simpa only [eval_mul, eval_X, eval_natCast, eval_finset_sum, chebyshevValue] using h

theorem eval_C_weighted_derivative (k : ℕ) (x : ℂ) :
    (4-x^2)*(C ℂ (k : ℤ)).derivative.eval x = (k : ℂ) *
      (chebyshevValue x ((k : ℤ)-1)-chebyshevValue x ((k : ℤ)+1)) := by
  have h := congrArg (Polynomial.eval x) (C_weighted_derivative (k : ℤ))
  simpa only [eval_mul, eval_sub, eval_ofNat, eval_pow, eval_X, eval_intCast, eval_natCast,
    Int.cast_natCast, chebyshevValue] using h

theorem weighted_C_derivative_pair (k : ℕ) (u v : ℂ) :
    2 * ((4-u^2)*(C ℂ (k : ℤ)).derivative.eval u -
      (4-v^2)*(C ℂ (k : ℤ)).derivative.eval v) =
      -(k : ℂ)*(u-v)*(chebyshevConvolution k u v + chebyshevConvolution k v u) := by
  rw [eval_C_weighted_derivative, eval_C_weighted_derivative]
  have h := chebyshevConvolution_symmetric k u v
  linear_combination (k : ℂ)*h

theorem eval_C_diagonal_drift (k : ℕ) (x : ℂ) :
    (4-x^2)*(C ℂ (k : ℤ)).derivative.derivative.eval x -
      3*x*(C ℂ (k : ℤ)).derivative.eval x =
      -(k : ℂ) * (chebyshevConvolution k x x +
        ∑ r ∈ Finset.range k, chebyshevValue x ((k : ℤ)-2*r)) := by
  have h0 := congrArg (Polynomial.eval x) (C_differential_equation (k : ℤ))
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_ofNat, eval_X,
    Int.cast_natCast, eval_natCast, eval_zero] at h0
  have hs := eval_X_mul_C_derivative_sum k x
  rw [chebyshevConvolution_diagonal]
  unfold chebyshevValue at hs ⊢
  linear_combination h0-2*hs

end BaileyKeating.TypeC
