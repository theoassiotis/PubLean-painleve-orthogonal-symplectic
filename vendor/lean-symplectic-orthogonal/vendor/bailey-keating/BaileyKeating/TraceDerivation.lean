import BaileyKeating.MatrixDerivation

/-! # First and second derivatives of matrix power traces -/

noncomputable section
namespace BaileyKeating
open Matrix Finset

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
  [Fintype ι] [DecidableEq ι]

theorem trace_power_derivative_term (M B : Matrix ι ι A) (k r : ℕ) (hr : r < k) :
    (M ^ r * (B * M) * M ^ (k - 1 - r)).trace = (B * M ^ k).trace := by
  calc
    _ = ((B * M) * M ^ (k - 1 - r) * M ^ r).trace :=
      (Matrix.trace_mul_cycle (B * M) (M ^ (k - 1 - r)) (M ^ r)).symm
    _ = (B * (M * (M ^ (k - 1 - r) * M ^ r))).trace := by simp only [Matrix.mul_assoc]
    _ = (B * M ^ ((k - 1 - r + r) + 1)).trace := by rw [← pow_add, ← pow_succ']
    _ = _ := by rw [show k - 1 - r + r + 1 = k by omega]

theorem derivation_trace_pow (D : Derivation R A A) (M B : Matrix ι ι A)
    (hM : M.map D = B * M) (k : ℕ) :
    D ((M ^ k).trace) = k • (B * M ^ k).trace := by
  rw [AddMonoidHom.map_trace, derivation_matrix_pow, hM, Matrix.trace_sum]
  calc
    _ = ∑ _r ∈ Finset.range k, (B * M ^ k).trace := by
      apply Finset.sum_congr rfl
      intro r hr
      exact trace_power_derivative_term M B k r (Finset.mem_range.mp hr)
    _ = _ := by rw [Finset.sum_const, Finset.card_range]

theorem derivation_trace_left_mul_pow (D : Derivation R A A) (M B X : Matrix ι ι A)
    (hM : M.map D = X * M) (hB : B.map D = 0) (k : ℕ) :
    D ((B * M ^ k).trace) =
      ∑ r ∈ Finset.range k, (B * M ^ r * X * M ^ (k - r)).trace := by
  rw [AddMonoidHom.map_trace, derivation_matrix_mul, hB, zero_mul, zero_add,
    derivation_matrix_pow, hM, Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Matrix.mul_assoc]
  rw [← pow_succ']
  rw [show k - 1 - r + 1 = k - r by have := Finset.mem_range.mp hr; omega]

theorem derivation_trace_pow_twice (D : Derivation R A A) (M X : Matrix ι ι A)
    (hM : M.map D = X * M) (hX : X.map D = 0) (k : ℕ) :
    D (D ((M ^ k).trace)) =
      k • ∑ r ∈ Finset.range k, (X * M ^ r * X * M ^ (k - r)).trace := by
  rw [derivation_trace_pow D M X hM, map_nsmul,
    derivation_trace_left_mul_pow D M X X hM hX]

end BaileyKeating
