module

public import ExchangeableArrays.IntegerLaguerreEntries
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! The higher-time Taylor coefficients of the finite Laguerre entries in (45).
The identities of (46) and (47) are coefficientwise identities of formal series. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finsupp MvPowerSeries

namespace ExchangeableArrays

/-- Higher-time expansion of a finite Laguerre entry at a fixed first time.
Variable `j : Fin l` corresponds to time `j.val + 2` in the paper. -/
def integerLaguerreJet (l N d m : ℕ) (t : ℂ) : MvPowerSeries (Fin l) ℂ :=
  fun α : Fin l →₀ ℕ =>
    integerLaguerreEntry N d (m + ∑ j : Fin l, (j.val + 2) * α j) t /
      ((N : ℂ)^(∑ j : Fin l, α j) * ∏ j : Fin l, ((α j).factorial : ℂ))

theorem coeff_integerLaguerreJet (l N d m : ℕ) (t : ℂ) (α : Fin l →₀ ℕ) :
    coeff α (integerLaguerreJet l N d m t) =
      integerLaguerreEntry N d (m + ∑ j : Fin l, (j.val + 2) * α j) t /
        ((N : ℂ)^(∑ j : Fin l, α j) * ∏ j : Fin l, ((α j).factorial : ℂ)) := rfl

@[simp] theorem constantCoeff_integerLaguerreJet (l N d m : ℕ) (t : ℂ) :
    constantCoeff (integerLaguerreJet l N d m t) = integerLaguerreEntry N d m t := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_integerLaguerreJet]
  simp [Nat.factorial_zero]

private theorem sum_weighted_add_single {l : ℕ} (w : Fin l → ℕ)
    (α : Fin l →₀ ℕ) (j : Fin l) :
    (∑ i, w i * (α + single j 1 : Fin l →₀ ℕ) i) = (∑ i, w i * α i) + w j := by
  simp only [Finsupp.add_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Finsupp.single_eq_of_ne hij]
  · simp

private theorem prod_factorial_add_single {l : ℕ} (α : Fin l →₀ ℕ) (j : Fin l) :
    (∏ i, (((α + single j 1 : Fin l →₀ ℕ) i).factorial : ℂ)) =
      ((α j : ℂ) + 1) * ∏ i, ((α i).factorial : ℂ) := by
  classical
  rw [← Finset.prod_erase_mul Finset.univ
    (fun i => (((α + single j 1 : Fin l →₀ ℕ) i).factorial : ℂ))
    (Finset.mem_univ j)]
  rw [← Finset.prod_erase_mul Finset.univ (fun i => ((α i).factorial : ℂ))
    (Finset.mem_univ j)]
  have hprod : (∏ i ∈ Finset.univ.erase j, (((α + single j 1 : Fin l →₀ ℕ) i).factorial : ℂ)) =
      ∏ i ∈ Finset.univ.erase j, ((α i).factorial : ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hprod, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast
  ring

private theorem jetDenominator_ne_zero {l N : ℕ} (hN : 0 < N) (α : Fin l →₀ ℕ) :
    (N : ℂ)^(∑ j, α j) * ∏ j, ((α j).factorial : ℂ) ≠ 0 := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  exact mul_ne_zero (pow_ne_zero _ hNc) <|
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast Nat.factorial_ne_zero (α j)

/-- Partial differentiation in a higher time raises the entry index by its time order. -/
theorem pderiv_integerLaguerreJet (l N d m : ℕ) (hN : 0 < N) (t : ℂ) (j : Fin l) :
    pderiv j (integerLaguerreJet l N d m t) =
      C ((N : ℂ)⁻¹) * integerLaguerreJet l N d (m + (j.val + 2)) t := by
  ext α
  rw [coeff_pderiv, coeff_C_mul, coeff_integerLaguerreJet, coeff_integerLaguerreJet,
    sum_weighted_add_single, prod_factorial_add_single]
  have hsum : (∑ i, (α + single j 1 : Fin l →₀ ℕ) i) = (∑ i, α i) + 1 := by
    simpa only [one_mul] using sum_weighted_add_single (fun _ => 1) α j
  rw [hsum, pow_succ, ← add_assoc m, add_right_comm m]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hj : (α j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α j)
  have hd := jetDenominator_ne_zero hN α
  field_simp

/-- The first-time derivative, taken on each coefficient of the higher-time expansion. -/
theorem hasDerivAt_coeff_integerLaguerreJet (l N d m : ℕ) (t : ℂ) (α : Fin l →₀ ℕ) :
    HasDerivAt (fun u : ℂ => coeff α (integerLaguerreJet l N d m u))
      (coeff α (C ((N : ℂ)⁻¹) *
        (integerLaguerreJet l N d m t - C 2 * integerLaguerreJet l N d (m+1) t))) t := by
  let w : ℕ := ∑ j : Fin l, (j.val + 2) * α j
  let D : ℂ := (N : ℂ)^(∑ j : Fin l, α j) * ∏ j : Fin l, ((α j).factorial : ℂ)
  simp only [map_sub, coeff_C_mul, coeff_integerLaguerreJet]
  change HasDerivAt (fun u : ℂ => integerLaguerreEntry N d (m + w) u / D)
    ((N : ℂ)⁻¹ * (integerLaguerreEntry N d (m + w) t / D -
      2 * (integerLaguerreEntry N d (m+1+w) t / D))) t
  have h := (hasDerivAt_integerLaguerreEntry N d (m+w) t).div_const D
  convert h using 1
  rw [show m+1+w = m+w+1 by omega]
  simp only [div_eq_mul_inv]
  ring

private theorem coeff_X_mul_pderiv {l : ℕ} (f : MvPowerSeries (Fin l) ℂ)
    (α : Fin l →₀ ℕ) (j : Fin l) :
    coeff α (X j * pderiv j f) = (α j : ℂ) * coeff α f := by
  rw [X_def, coeff_monomial_mul]
  by_cases h : single j 1 ≤ α
  · rw [ite_eq_left h, one_mul, coeff_pderiv, tsub_add_cancel_of_le h,
      Finsupp.tsub_apply, Finsupp.single_eq_same, ← Nat.cast_one (R := ℂ), ← Nat.cast_add,
      Nat.sub_add_cancel (Finsupp.single_le_iff.mp h), mul_comm]
  · have hz : α j = 0 := by
      have hj := Finsupp.single_le_iff.not.mp h
      omega
    simp [h, hz]

private theorem coeff_X_mul_integerLaguerreJet (l N d m : ℕ) (hN : 0 < N)
    (t : ℂ) (α : Fin l →₀ ℕ) (j : Fin l) :
    coeff α (X j * integerLaguerreJet l N d (m + (j.val + 2)) t) =
      (N : ℂ) * (α j : ℂ) * coeff α (integerLaguerreJet l N d m t) := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have heq : C (N : ℂ) * pderiv j (integerLaguerreJet l N d m t) =
      integerLaguerreJet l N d (m + (j.val + 2)) t := by
    rw [pderiv_integerLaguerreJet l N d m hN, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ hNc, map_one, one_mul]
  rw [← heq, ← mul_assoc, mul_comm (X j), mul_assoc, coeff_C_mul, coeff_X_mul_pderiv]
  ring

/-- Equation (47) with the time denominator cleared and the higher-time difference
terms collected by variable. The first variable represents the second time. -/
theorem integerLaguerreJet_contiguous (l N d m : ℕ) (hN : 0 < N) (t : ℂ) :
    let ψ := fun r => integerLaguerreJet l N d r t
    C (2*t) * ψ (m+2) =
      C ((N : ℂ) * ((d : ℂ) - (m : ℂ))) * ψ m +
      C ((N : ℂ) * ((m : ℂ) - 2*(d : ℂ)) + 2*t) * ψ (m+1) +
      ∑ j : Fin l, C ((j.val + 2 : ℕ) : ℂ) *
        (X j * (ψ ((m+1) + (j.val + 2)) - ψ (m + (j.val + 2)))) := by
  dsimp only
  ext α
  have hterm (j : Fin l) :
      coeff α (X j * (integerLaguerreJet l N d ((m+1) + (j.val + 2)) t -
          integerLaguerreJet l N d (m + (j.val + 2)) t)) =
        (N : ℂ) * (α j : ℂ) * coeff α (integerLaguerreJet l N d (m+1) t) -
          (N : ℂ) * (α j : ℂ) * coeff α (integerLaguerreJet l N d m t) := by
    rw [mul_sub, map_sub, coeff_X_mul_integerLaguerreJet l N d (m+1) hN,
      coeff_X_mul_integerLaguerreJet l N d m hN]
  simp only [(coeff α).map_add, map_sum, coeff_C_mul, hterm]
  have hsum (a b : ℂ) :
      (∑ j : Fin l, ((j.val + 2 : ℕ) : ℂ) *
        ((N : ℂ) * (α j : ℂ) * a - (N : ℂ) * (α j : ℂ) * b)) =
        (N : ℂ) * ((∑ j : Fin l, (j.val + 2) * α j : ℕ) : ℂ) * (a-b) := by
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsum]
  simp only [coeff_integerLaguerreJet]
  let w : ℕ := ∑ j : Fin l, (j.val + 2) * α j
  let D : ℂ := (N : ℂ)^(∑ j : Fin l, α j) * ∏ j : Fin l, ((α j).factorial : ℂ)
  change 2*t * (integerLaguerreEntry N d (m+2+w) t / D) =
    (N : ℂ) * ((d : ℂ) - (m : ℂ)) * (integerLaguerreEntry N d (m+w) t / D) +
    ((N : ℂ) * ((m : ℂ) - 2*(d : ℂ)) + 2*t) * (integerLaguerreEntry N d (m+1+w) t / D) +
    (N : ℂ) * (w : ℂ) *
      (integerLaguerreEntry N d (m+1+w) t / D - integerLaguerreEntry N d (m+w) t / D)
  rw [show m+2+w = m+w+2 by omega, show m+1+w = m+w+1 by omega]
  have h := integerLaguerreEntry_contiguous N d (m+w) hN t
  push_cast at h
  linear_combination h / D

end ExchangeableArrays
