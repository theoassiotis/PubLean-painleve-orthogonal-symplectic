import BaileyKeating.PolynomialLieDerivation

/-! # Entrywise scalar derivations on matrix products and powers -/

noncomputable section
namespace BaileyKeating
open Matrix Finset

variable {R A ι : Type*} [CommSemiring R] [CommRing A] [Algebra R A] [Fintype ι]

theorem derivation_matrix_mul (D : Derivation R A A) (M V : Matrix ι ι A) :
    (M * V).map D = M.map D * V + M * V.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, Matrix.add_apply, Finset.sum_add_distrib]
  simp only [add_comm, mul_comm]

omit [Fintype ι] in
@[simp] theorem derivation_matrix_one [DecidableEq ι] (D : Derivation R A A) :
    (1 : Matrix ι ι A).map D = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.map_apply, hij]

theorem derivation_matrix_pow [DecidableEq ι] (D : Derivation R A A)
    (M : Matrix ι ι A) (k : ℕ) :
    (M ^ k).map D = ∑ r ∈ Finset.range k, M ^ r * M.map D * M ^ (k - 1 - r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, derivation_matrix_mul, ih, Finset.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel_right, Nat.sub_self, pow_zero, mul_one]
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [Matrix.mul_assoc, ← pow_succ]
    have he : k - 1 - r + 1 = k - r := by
      have := Finset.mem_range.mp hr
      omega
    rw [he]

end BaileyKeating
