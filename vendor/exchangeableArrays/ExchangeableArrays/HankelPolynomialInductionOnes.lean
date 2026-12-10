import ExchangeableArrays.HankelPolynomialInduction
import ExchangeableArrays.HankelPolynomialInductionMoments

/-! The all-ones base of the Hankel polynomial induction. -/

open Finset MvPolynomial
open scoped BigOperators

noncomputable section

namespace ExchangeableArrays

private theorem normalizedMvPowerSum_one_eq (N : ℕ) :
    normalizedMvPowerSum N 1 = C ((2 : ℂ)⁻¹) * (1 - hankelFirstTimeMultiplier N) := by
  have h : (2 : ℂ)⁻¹ * (2 / (N : ℂ)) = (N : ℂ)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc]
    norm_num
  simp only [normalizedMvPowerSum, mvPowerSum, hankelFirstTimeMultiplier, pow_one, sub_sub_cancel,
    ← mul_assoc, ← map_mul, h]

private theorem normalizedMvPowerSum_one_pow (N m : ℕ) :
    normalizedMvPowerSum N 1 ^ m =
      ∑ j : Fin (m + 1), C ((m.choose j.val : ℂ) * (-1)^j.val / (2 : ℂ)^m) *
        hankelFirstTimeMultiplier N ^ j.val := by
  rw [normalizedMvPowerSum_one_eq, mul_pow, ← map_pow, sub_eq_add_neg,
    add_comm (1 : MvPolynomial (Fin N) ℂ), add_pow,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => C ((m.choose j : ℂ) * (-1)^j / (2 : ℂ)^m) *
      hankelFirstTimeMultiplier N ^ j)]
  simp only [one_pow, mul_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : (m.choose j : ℂ) * (-1)^j / (2 : ℂ)^m =
      (2 : ℂ)⁻¹ ^ m * (-1)^j * (m.choose j : ℂ) := by
    simp only [div_eq_mul_inv, inv_pow]
    ring
  rw [h, ← neg_one_mul (hankelFirstTimeMultiplier N), mul_pow]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

/-- The all-ones moment is the binomial expansion in ordinary time derivatives. -/
theorem integerLaguerreMixedFunctional_allOnes (m N S : ℕ) (hN : 0 < N) (t : ℝ) :
    integerLaguerreMixedFunctional N S (List.replicate m 1) t =
      ∑ j : Fin (m + 1), ((m.choose j.val : ℂ) * (-1)^j.val / (2 : ℂ)^m) *
        integerLaguerreMixedJet N S j.val t := by
  have hmark : hankelMarkedPolynomial N (List.replicate m 1) = normalizedMvPowerSum N 1 ^ m := by
    simp [hankelMarkedPolynomial]
  rw [integerLaguerreMixedFunctional, hmark, normalizedMvPowerSum_one_pow, Finset.sum_mul, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul,
    integerLaguerreMixedJet_eq N S j.val hN t]

theorem integerLaguerreMixedFunctional_allOnesRule (A : ℕ → ℕ → Prop) :
    HankelPolynomialInduction.AllOnesRule A integerLaguerreMixedFunctional integerLaguerreMixedJet :=
  fun m N S hN _ t _ => integerLaguerreMixedFunctional_allOnes m N S hN t

end ExchangeableArrays
