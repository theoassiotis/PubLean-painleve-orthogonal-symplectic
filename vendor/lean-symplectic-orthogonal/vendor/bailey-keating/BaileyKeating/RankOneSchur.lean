import BaileyKeating.GTBranching
import BaileyKeating.DualCauchy

/-!
# Rank-one GT sum and its Weyl alternant identity

The combinatorial sum is evaluated directly, including the singular parameters
`±1`. The determinant identity is proved without dividing by `x-x⁻¹`.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Finset

variable {N : ℕ}

/-- At rank one a branch is determined by its one odd-row entry. -/
def rankOneBranch (lam : RectanglePartition 1 N) (a : Fin ((lam.val 0).val + 1)) :
    Branch lam := by
  let mu : RectanglePartition 1 N :=
    ⟨fun _ => ⟨a.val, by have := a.isLt; have := (lam.val 0).isLt; omega⟩,
      fun _ _ _ => le_refl _⟩
  let nu : RectanglePartition 0 N := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  refine ⟨(mu, nu), ⟨?_, ?_⟩, ?_⟩
  · intro j
    have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
    subst j
    exact Nat.le_of_lt_succ a.isLt
  · intro j
    exact Fin.elim0 j
  · intro j
    exact Fin.elim0 j

def rankOneBranchEquiv (lam : RectanglePartition 1 N) :
    Branch lam ≃ Fin ((lam.val 0).val + 1) where
  toFun b := ⟨(b.mu.val 0).val, Nat.lt_succ_of_le (b.mu_le 0)⟩
  invFun := rankOneBranch lam
  left_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      subst j
      rfl
    · apply Subtype.ext
      funext j
      exact Fin.elim0 j
  right_inv _ := rfl

theorem rankOne_exponent (lam : RectanglePartition 1 N) (b : Branch lam) :
    b.exponent = ((lam.val 0).val : ℤ) - 2 * ((b.mu.val 0).val : ℤ) := by
  simp only [Branch.exponent, RectanglePartition.size, Fin.sum_univ_castSucc,
    Fin.sum_univ_zero, Fin.last_zero, zero_add, Nat.cast_zero, add_zero]

variable {K : Type*} [Field K]

/-- The full rank-one sum `x^L + x^(L-2) + ... + x^(-L)`. -/
theorem gtSymplecticSchur_rank_one (lam : RectanglePartition 1 N) (x : Fin 1 → Kˣ) :
    gtSymplecticSchur lam x =
      ∑ a : Fin ((lam.val 0).val + 1),
        (x 0 : K) ^ (((lam.val 0).val : ℤ) - 2 * (a.val : ℤ)) := by
  rw [gtSymplecticSchur_branching]
  simp only [gtSymplecticSchur_zero, one_mul, Fin.last_zero]
  apply Fintype.sum_equiv (rankOneBranchEquiv lam)
  intro b
  rw [rankOne_exponent]
  rfl

/-- Telescoping evaluation, valid even when `x = ±1`. -/
theorem laurent_rank_one_sum (L : ℕ) (x : Kˣ) :
    ((x : K) - (x : K)⁻¹) *
        (∑ a : Fin (L + 1), (x : K) ^ ((L : ℤ) - 2 * (a.val : ℤ))) =
      (x : K) ^ (L + 1) - ((x : K)⁻¹) ^ (L + 1) := by
  have hx : (x : K) ≠ 0 := Units.ne_zero x
  rw [Fin.sum_univ_eq_sum_range
    (fun a : ℕ => (x : K) ^ ((L : ℤ) - 2 * (a : ℤ))) (L + 1), mul_sum]
  have hpair (a : ℕ) :
      ((x : K) - (x : K)⁻¹) * (x : K) ^ ((L : ℤ) - 2 * (a : ℤ)) =
        (x : K) ^ ((L : ℤ) + 1 - 2 * (a : ℤ)) -
          (x : K) ^ ((L : ℤ) + 1 - 2 * ((a + 1 : ℕ) : ℤ)) := by
    have h₁ : (L : ℤ) + 1 - 2 * (a : ℤ) = ((L : ℤ) - 2 * (a : ℤ)) + 1 := by omega
    have h₂ : (L : ℤ) + 1 - 2 * ((a + 1 : ℕ) : ℤ) =
        ((L : ℤ) - 2 * (a : ℤ)) + (-1) := by omega
    rw [h₁, h₂, zpow_add₀ hx, zpow_add₀ hx, zpow_one, zpow_neg_one]
    ring
  simp_rw [hpair]
  rw [sum_range_sub']
  have hlast : (L : ℤ) + 1 - 2 * ((L + 1 : ℕ) : ℤ) = -((L + 1 : ℕ) : ℤ) := by omega
  rw [hlast]
  simp only [Nat.cast_zero, mul_zero, sub_zero, ← Nat.cast_add_one, zpow_natCast,
    zpow_neg, inv_pow]

/-- The rank-one Weyl/GT determinant relation, with no regularity hypothesis. -/
theorem gtSymplecticSchur_rank_one_alternant (lam : RectanglePartition 1 N)
    (x : Fin 1 → Kˣ) :
    (weylDenominator x).det * gtSymplecticSchur lam x = (characterAlternant lam x).det := by
  rw [gtSymplecticSchur_rank_one, Matrix.det_fin_one, Matrix.det_fin_one]
  simpa only [weylDenominator, characterAlternant, Matrix.of_apply, Fin.val_zero,
    Nat.sub_zero, pow_one] using laurent_rank_one_sum (lam.val 0).val (x 0)

/-- The value at the identity is supplied by the finite sum, not by `0/0`. -/
theorem gtSymplecticSchur_rank_one_at_one (lam : RectanglePartition 1 N) :
    gtSymplecticSchur lam (fun _ => (1 : Kˣ)) = ((lam.val 0).val + 1 : ℕ) := by
  rw [gtSymplecticSchur_rank_one]
  simp only [Units.val_one, one_zpow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

/-- The explicit finite rank-one Laurent sum. -/
def rankOneLaurent (L : ℕ) (x : Kˣ) : K :=
  ∑ a : Fin (L + 1), (x : K) ^ ((L : ℤ) - 2 * (a.val : ℤ))

theorem rankOneLaurent_succ (L : ℕ) (x : Kˣ) :
    rankOneLaurent (L + 1) x =
      (x : K) * rankOneLaurent L x + (x : K) ^ (-((L + 1 : ℕ) : ℤ)) := by
  unfold rankOneLaurent
  rw [Fin.sum_univ_castSucc, mul_sum]
  have hl : ((L + 1 : ℕ) : ℤ) - 2 * (Fin.last (L + 1)).val = -((L + 1 : ℕ) : ℤ) := by
    simp only [Fin.val_last]
    omega
  rw [hl]
  congr 1
  apply sum_congr rfl
  intro a _
  have he : ((L + 1 : ℕ) : ℤ) - 2 * (a.castSucc.val : ℤ) =
      1 + ((L : ℤ) - 2 * (a.val : ℤ)) := by simp only [Fin.coe_castSucc]; omega
  rw [he, zpow_add₀ (Units.ne_zero x), zpow_one]

/-- The rank-one GT sum is a polynomial in `x+x⁻¹`, even at `x=±1`. -/
theorem rankOneLaurent_eq_Chebyshev (L : ℕ) (x : Kˣ) :
    rankOneLaurent L x =
      (Polynomial.Chebyshev.S K (L : ℤ)).eval ((x : K) + (x : K)⁻¹) := by
  have hx : (x : K) ≠ 0 := Units.ne_zero x
  induction L using Nat.twoStepInduction with
  | zero =>
    norm_num [rankOneLaurent, Fin.sum_univ_castSucc, Polynomial.Chebyshev.S_zero]
  | one =>
    norm_num [rankOneLaurent, Fin.sum_univ_castSucc, Polynomial.Chebyshev.S_one]
  | more L h₀ h₁ =>
    rw [show ((L + 2 : ℕ) : ℤ) = (L : ℤ) + 2 by omega, Polynomial.Chebyshev.S_add_two]
    rw [show (L : ℤ) + 1 = ((L + 1 : ℕ) : ℤ) by omega]
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, ← h₀, ← h₁]
    have hpow : (x : K)⁻¹ * (x : K) ^ (-((L + 1 : ℕ) : ℤ)) =
        (x : K) ^ (-((L + 2 : ℕ) : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hx]
      congr 1
      omega
    have hsmall : (x : K)⁻¹ * rankOneLaurent (L + 1) x - rankOneLaurent L x =
        (x : K) ^ (-((L + 2 : ℕ) : ℤ)) := by
      rw [rankOneLaurent_succ, mul_add, ← mul_assoc, inv_mul_cancel₀ hx, one_mul,
        add_sub_cancel_left, hpow]
    rw [show L + 2 = (L + 1) + 1 by omega, rankOneLaurent_succ]
    rw [← hsmall]
    ring

theorem gtSymplecticSchur_rank_one_Chebyshev (lam : RectanglePartition 1 N)
    (x : Fin 1 → Kˣ) :
    gtSymplecticSchur lam x =
      (Polynomial.Chebyshev.S K ((lam.val 0).val : ℤ)).eval
        ((x 0 : K) + (x 0 : K)⁻¹) := by
  rw [gtSymplecticSchur_rank_one]
  exact rankOneLaurent_eq_Chebyshev _ _

end BaileyKeating.TypeC
