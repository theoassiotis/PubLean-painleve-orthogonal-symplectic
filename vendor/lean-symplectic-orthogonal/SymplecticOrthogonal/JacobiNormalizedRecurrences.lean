module

public import SymplecticOrthogonal.JacobiMixedWardRules

/-! The Jacobi Ward recurrences in the normalization of Theorems 1.9 and 1.6. -/

open Finset
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open JacobiMixedPolynomialInduction

private theorem unscaledListMoment_div_rank {N m j : ℕ} (hN : 0 < N) (a b t : ℝ)
    (r : List ℕ) (hr : r.length = m + j) :
    jacobiUnscaledListMoment N a b (t / (N : ℝ) ^ 2) r / ((N : ℝ) ^ 2) ^ m =
      ((N : ℝ) ^ 2) ^ j * jacobiNormalizedListMoment N a b r t := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [jacobiNormalizedListMoment, hr, pow_add]
  field_simp

private theorem unscaledListMoment_div_rank_cons {N : ℕ} (hN : 0 < N) (a b t : ℝ)
    (r : ℕ) (q : List ℕ) :
    jacobiUnscaledListMoment N a b (t / (N : ℝ) ^ 2) (r :: q) / ((N : ℝ) ^ 2) ^ q.length =
      (N : ℝ) ^ 2 * jacobiNormalizedListMoment N a b (r :: q) t := by
  simpa only [pow_one] using unscaledListMoment_div_rank (j := 1) hN a b t (r :: q) rfl

private theorem unscaledListMoment_div_rank_pair {N : ℕ} (hN : 0 < N) (a b t : ℝ)
    (i j : ℕ) (q : List ℕ) :
    jacobiUnscaledListMoment N a b (t / (N : ℝ) ^ 2) (i :: j :: q) / ((N : ℝ) ^ 2) ^ q.length =
      (N : ℝ) ^ 4 * jacobiNormalizedListMoment N a b (i :: j :: q) t := by
  simpa only [(pow_mul (N : ℝ) 2 2).symm] using
    unscaledListMoment_div_rank (m := q.length) (j := 2) hN a b t (i :: j :: q) rfl

private theorem unscaledListMoment_div_rank_join {N : ℕ} (hN : 0 < N) (a b t : ℝ)
    (q : List ℕ) (j : Fin q.length) (i : ℕ) :
    jacobiUnscaledListMoment N a b (t / (N : ℝ) ^ 2) (i :: q.eraseIdx j.val) /
        ((N : ℝ) ^ 2) ^ q.length = jacobiNormalizedListMoment N a b (i :: q.eraseIdx j.val) t := by
  apply (unscaledListMoment_div_rank (j := 0) hN a b t (i :: q.eraseIdx j.val) _).trans
  · exact one_mul _
  · simpa only [List.length_cons, Nat.add_zero] using List.length_eraseIdx_add_one j.isLt

private theorem normalizedTime_mul_rank {N : ℕ} (hN : 0 < N) (t : ℝ) :
    t / (N : ℝ) ^ 2 * (N : ℝ) ^ 2 = t := by
  exact div_mul_cancel₀ t (pow_ne_zero 2 (by exact_mod_cast hN.ne'))

/-- Equation for the order-two insertion after Jacobi hard-edge time scaling. -/
theorem jacobiNormalizedListMoment_secondOrder : SecondOrderRule jacobiNormalizedListMoment := by
  intro q hq N a b t hN hb ha ht
  have hs : 0 < t / (N : ℝ) ^ 2 := div_pos ht (pow_pos (by exact_mod_cast hN) 2)
  have h := congrArg (fun x : ℝ => x / ((N : ℝ) ^ 2) ^ q.length)
    (jacobiUnscaledListMoment_secondOrder N a hN ha hb hs q hq)
  simp only [add_div, Finset.sum_div, mul_div_assoc, sub_div] at h
  simp_rw [unscaledListMoment_div_rank_join hN a b t q] at h
  rw [unscaledListMoment_div_rank_cons hN a b t 2 q,
    unscaledListMoment_div_rank_cons hN a b t 1 q] at h
  change _ = (N : ℝ) * (a + b + (N : ℝ)) * jacobiNormalizedListMoment N a b q t + _ + _ at h
  have hT := normalizedTime_mul_rank hN t
  have hTa : (t / (N : ℝ) ^ 2 - a) * (N : ℝ) ^ 2 = t - a * (N : ℝ) ^ 2 := by
    rw [sub_mul, hT]
  rw [← mul_assoc (t / (N : ℝ) ^ 2), hT, ← mul_assoc (t / (N : ℝ) ^ 2 - a), hTa] at h
  exact h

/-- Equation for higher insertions after Jacobi hard-edge time scaling. -/
theorem jacobiNormalizedListMoment_higherOrder : HigherOrderRule jacobiNormalizedListMoment := by
  intro d q hd hq N a b t hN hb ha ht
  have hs : 0 < t / (N : ℝ) ^ 2 := div_pos ht (pow_pos (by exact_mod_cast hN) 2)
  have h := congrArg (fun x : ℝ => x / ((N : ℝ) ^ 2) ^ q.length)
    (jacobiUnscaledListMoment_higherOrder N a hN ha hb hs d hd q hq)
  simp only [add_div, Finset.sum_div, mul_div_assoc, sub_div] at h
  simp_rw [unscaledListMoment_div_rank_join hN a b t q,
    unscaledListMoment_div_rank_pair hN a b t _ _ q] at h
  rw [unscaledListMoment_div_rank_cons hN a b t (d + 2) q,
    unscaledListMoment_div_rank_cons hN a b t (d + 1) q,
    unscaledListMoment_div_rank_cons hN a b t d q] at h
  have hT := normalizedTime_mul_rank hN t
  have hTa : (t / (N : ℝ) ^ 2 - a) * (N : ℝ) ^ 2 = t - a * (N : ℝ) ^ 2 := by
    rw [sub_mul, hT]
  rw [← mul_assoc (t / (N : ℝ) ^ 2), hT, ← mul_assoc (t / (N : ℝ) ^ 2 - a), hTa,
    ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub,
    ← mul_assoc (a + b), mul_comm (a + b) ((N : ℝ) ^ 2)] at h
  exact h

end SymplecticOrthogonal
