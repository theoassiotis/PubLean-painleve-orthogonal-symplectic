module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-! Finite inverse power sums and the comparison used in Section 2. -/

open scoped BigOperators

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

def finitePowerSum {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∑ j, (x j)⁻¹ ^ k

/-- For nonnegative summands, every positive power sum is bounded by the same
power of the first sum. This also applies to the omitted tail in Proposition 2.1. -/
theorem sum_pow_le_pow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ j ∈ s, 0 ≤ f j) (k : ℕ) :
    ∑ j ∈ s, f j ^ (k + 1) ≤ (∑ j ∈ s, f j) ^ (k + 1) := by
  calc
    ∑ j ∈ s, f j ^ (k + 1) = ∑ j ∈ s, f j * f j ^ k := by
      simp only [pow_succ']
    _ ≤ ∑ j ∈ s, f j * (∑ i ∈ s, f i) ^ k := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (hf j hj)
      exact pow_le_pow_left₀ (hf j hj) (Finset.single_le_sum hf hj) k
    _ = (∑ j ∈ s, f j) ^ (k + 1) := by rw [pow_succ', Finset.sum_mul]

theorem finitePowerSum_le_first_pow {N : ℕ} (x : Fin N → ℝ) (hx : ∀ j, 0 < x j)
    (k : ℕ) :
    finitePowerSum (k + 1) x ≤ finitePowerSum 1 x ^ (k + 1) := by
  simpa [finitePowerSum] using sum_pow_le_pow_sum Finset.univ (fun j => (x j)⁻¹)
    (fun j _ => inv_nonneg.mpr (hx j).le) k

def scaledJacobiPowerSum {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  finitePowerSum k (fun j => (N : ℝ) ^ 2 * x j)

theorem scaledJacobiPowerSum_eq {N : ℕ} (k : ℕ) (x : Fin N → ℝ) :
    scaledJacobiPowerSum k x = finitePowerSum k x / (N : ℝ) ^ (2 * k) := by
  simp only [scaledJacobiPowerSum, finitePowerSum, mul_inv_rev, mul_pow, ← inv_pow,
    ← pow_mul, div_eq_mul_inv, Finset.sum_mul]

end

end SymplecticOrthogonal
