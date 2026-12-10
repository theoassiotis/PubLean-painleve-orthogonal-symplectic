import BaileyKeating.ChebyshevFirstKindDifferential

/-! # Finite Chebyshev convolution by exact telescoping -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset Polynomial Polynomial.Chebyshev

def chebyshevValue (x : ℂ) (n : ℤ) : ℂ := (C ℂ n).eval x

@[simp] theorem chebyshevValue_zero (x : ℂ) : chebyshevValue x 0 = 2 := by
  simp [chebyshevValue]

@[simp] theorem chebyshevValue_one (x : ℂ) : chebyshevValue x 1 = x := by
  simp [chebyshevValue]

@[simp] theorem chebyshevValue_neg (x : ℂ) (n : ℤ) :
    chebyshevValue x (-n) = chebyshevValue x n := by
  simp only [chebyshevValue, C_neg]

theorem chebyshevValue_recurrence (x : ℂ) (n : ℤ) :
    x * chebyshevValue x n = chebyshevValue x (n+1) + chebyshevValue x (n-1) := by
  have h := congrArg (Polynomial.eval x) (C_add_one ℂ n)
  simp only [eval_sub, eval_mul, eval_X] at h
  change x * chebyshevValue x n = _
  unfold chebyshevValue
  linear_combination -h

def chebyshevConvolution (k : ℕ) (u v : ℂ) : ℂ :=
  ∑ r ∈ Finset.range k, chebyshevValue u (r : ℤ) * chebyshevValue v ((k : ℤ)-r)

theorem chebyshevConvolution_telescoping (k : ℕ) (u v : ℂ) :
    (u-v) * chebyshevConvolution k u v =
      v * chebyshevValue u (k : ℤ) - 2 * chebyshevValue v ((k : ℤ)+1) +
        u * chebyshevValue v (k : ℤ) - 2 * chebyshevValue u ((k : ℤ)-1) := by
  let H (r : ℕ) := chebyshevValue u (r : ℤ) * chebyshevValue v ((k : ℤ)+1-r) -
    chebyshevValue u ((r : ℤ)-1) * chebyshevValue v ((k : ℤ)-r)
  have he (r : ℕ) : H (r+1) - H r =
      (u-v) * (chebyshevValue u (r : ℤ) * chebyshevValue v ((k : ℤ)-r)) := by
    have hu := chebyshevValue_recurrence u (r : ℤ)
    have hv := chebyshevValue_recurrence v ((k : ℤ)-r)
    dsimp only [H]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (k : ℤ)+1-((r : ℤ)+1) = (k : ℤ)-r by ring,
      show (r : ℤ)+1-1 = (r : ℤ) by ring,
      show (k : ℤ)-((r : ℤ)+1) = ((k : ℤ)-r)-1 by ring,
      show (k : ℤ)+1-r = ((k : ℤ)-r)+1 by ring]
    linear_combination -chebyshevValue v ((k : ℤ)-r)*hu + chebyshevValue u (r : ℤ)*hv
  have hs : H k - H 0 = (u-v) * chebyshevConvolution k u v := by
    rw [← Finset.sum_range_sub H k]
    simp_rw [he]
    rw [← Finset.mul_sum]
    rfl
  simp only [H, sub_self, add_sub_cancel_left, Nat.cast_zero, sub_zero,
    zero_sub, chebyshevValue_zero, chebyshevValue_one, chebyshevValue_neg] at hs
  linear_combination -hs

theorem chebyshevConvolution_symmetric (k : ℕ) (u v : ℂ) :
    (u-v) * (chebyshevConvolution k u v + chebyshevConvolution k v u) =
      2 * (chebyshevValue u ((k : ℤ)+1) - chebyshevValue u ((k : ℤ)-1) -
        chebyshevValue v ((k : ℤ)+1) + chebyshevValue v ((k : ℤ)-1)) := by
  have h1 := chebyshevConvolution_telescoping k u v
  have h2 := chebyshevConvolution_telescoping k v u
  linear_combination h1-h2

theorem chebyshevValue_mul (x : ℂ) (a b : ℤ) :
    chebyshevValue x a * chebyshevValue x b =
      chebyshevValue x (a+b) + chebyshevValue x (a-b) := by
  have h := congrArg (Polynomial.eval x) (C_mul_C ℂ a b)
  simpa only [eval_mul, eval_add, chebyshevValue] using h

theorem chebyshevConvolution_diagonal (k : ℕ) (x : ℂ) :
    chebyshevConvolution k x x = (k : ℂ) * chebyshevValue x (k : ℤ) +
      ∑ r ∈ Finset.range k, chebyshevValue x ((k : ℤ)-2*r) := by
  have he (r : ℕ) : chebyshevValue x (r : ℤ) * chebyshevValue x ((k : ℤ)-r) =
      chebyshevValue x (k : ℤ) + chebyshevValue x ((k : ℤ)-2*r) := by
    rw [chebyshevValue_mul, show (r : ℤ)+((k : ℤ)-r) = (k : ℤ) by ring,
      show (r : ℤ)-((k : ℤ)-r) = -((k : ℤ)-2*r) by ring, chebyshevValue_neg]
  simp only [chebyshevConvolution, he, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

end BaileyKeating.TypeC
