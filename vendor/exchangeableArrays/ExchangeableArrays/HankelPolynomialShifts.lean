module

public import ExchangeableArrays.VandermondeDerivation
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Normalized power-sum insertions in shifted Hankel polynomials. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open MvPolynomial

namespace ExchangeableArrays

/-- The power sum with the rank normalization used in the higher-time jets. -/
def normalizedMvPowerSum (N q : ℕ) : MvPolynomial (Fin N) ℂ :=
  C ((N : ℂ)⁻¹) * mvPowerSum N q

@[simp] theorem mvPowerSum_zero (N : ℕ) :
    mvPowerSum N 0 = C (N : ℂ) := by
  simp [mvPowerSum]

theorem C_rank_mul_normalizedMvPowerSum (N q : ℕ) (hN : 0 < N) :
    C (N : ℂ) * normalizedMvPowerSum N q = mvPowerSum N q := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [normalizedMvPowerSum, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hNc, map_one, one_mul]

@[simp] theorem normalizedMvPowerSum_zero (N : ℕ) (hN : 0 < N) :
    normalizedMvPowerSum N 0 = 1 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [normalizedMvPowerSum, mvPowerSum_zero, ← map_mul, inv_mul_cancel₀ hNc, map_one]

/-- The product of the normalized power sums with the prescribed indices. -/
def hankelMarkedPolynomial (N : ℕ) (qs : List ℕ) : MvPolynomial (Fin N) ℂ :=
  (qs.map (normalizedMvPowerSum N)).prod

@[simp] theorem hankelMarkedPolynomial_nil (N : ℕ) :
    hankelMarkedPolynomial N [] = 1 := rfl

@[simp] theorem hankelMarkedPolynomial_cons (N q : ℕ) (qs : List ℕ) :
    hankelMarkedPolynomial N (q :: qs) =
      normalizedMvPowerSum N q * hankelMarkedPolynomial N qs := rfl

theorem hankelMarkedPolynomial_perm (N : ℕ) {qs rs : List ℕ} (h : qs.Perm rs) :
    hankelMarkedPolynomial N qs = hankelMarkedPolynomial N rs :=
  (h.map (normalizedMvPowerSum N)).prod_eq

theorem hankelShiftDeriv_normalizedMvPowerSum (N a q : ℕ) :
    hankelShiftDeriv N a (normalizedMvPowerSum N q) =
      C (q : ℂ) * normalizedMvPowerSum N (q+a) := by
  unfold normalizedMvPowerSum
  rw [C_mul', Derivation.map_smul, hankelShiftDeriv_mvPowerSum, ← C_mul', mul_left_comm]

/-- The derivative shifts the marked power sum at each list position in turn. -/
theorem hankelShiftDeriv_hankelMarkedPolynomial (N a : ℕ) (qs : List ℕ) :
    hankelShiftDeriv N a (hankelMarkedPolynomial N qs) =
      ∑ j : Fin qs.length, C (qs[j.val] : ℂ) *
        hankelMarkedPolynomial N ((qs[j.val]+a) :: qs.eraseIdx j.val) := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    simp only [hankelMarkedPolynomial_cons, hankelShiftDeriv_mul,
      hankelShiftDeriv_normalizedMvPowerSum, ih, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, List.getElem_cons_zero, List.eraseIdx_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, Finset.mul_sum]
    apply congrArg₂ (· + ·)
    · rw [mul_assoc]
    · apply Finset.sum_congr rfl
      intro j _
      ring

private theorem shifted_coordinate_derivative (N a : ℕ) (i : Fin N)
    (P : MvPolynomial (Fin N) ℂ) :
    (X i^2 - X i) * pderiv i (X i^a * P) =
      C (a : ℂ) * ((X i^(a+1) - X i^a) * P) +
        (X i^(a+2) * pderiv i P - X i^(a+1) * pderiv i P) := by
  cases a with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, map_zero, zero_mul, zero_add,
      pow_one, sub_mul]
  | succ a =>
    rw [pderiv_mul, pderiv_pow, pderiv_X_self, mul_one, Nat.succ_sub_one, map_natCast]
    simp only [pow_add, pow_one]
    ring

/-- Applying the scalar recurrence after raising the marked coordinate by `a`
gives the difference of the two weighted derivatives. -/
theorem sum_weighted_pderiv_X_pow_mul (N a : ℕ) (P : MvPolynomial (Fin N) ℂ) :
    (∑ i : Fin N, (X i^2 - X i) * pderiv i (X i^a * P)) =
      C (a : ℂ) * ((mvPowerSum N (a+1) - mvPowerSum N a) * P) +
        hankelShiftDeriv N (a+1) P - hankelShiftDeriv N a P := by
  simp only [shifted_coordinate_derivative, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib,
    mvPowerSum, hankelShiftDeriv_apply]
  rw [add_sub_assoc]

end ExchangeableArrays
