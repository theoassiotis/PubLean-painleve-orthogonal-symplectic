module

public import ExchangeableArrays.HankelHookCoefficientRecurrence
public import ExchangeableArrays.HankelHookExpansions
public import ExchangeableArrays.LaguerreAnalyticCoefficientBridge
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Integer-shape hook and forcing jets for the induction in Section 4.4. -/

@[expose] public section

noncomputable section

open Finset MvPowerSeries
open scoped BigOperators

namespace ExchangeableArrays

/-- The scaled formal entries at the paper's integer parameter `S`.
The dimension `k` counts the higher times. -/
def sourceLaguerreJetEntries (k N S : ℕ) (t : ℝ) (m : ℕ) : MvPowerSeries (Fin k) ℂ :=
  integerLaguerreJet k N (N + S - 1) m (t : ℂ)

/-- A hook derivative at zero higher times, with the hook row index starting at zero. -/
def sourceHookJet (k N S : ℕ) (α : Fin k →₀ ℕ) (l : ℕ) (i : Fin l) (t : ℝ) : ℂ :=
  factorialNormalizedCoeff α (hankelHookDet (sourceLaguerreJetEntries k N S t) N l i)

/-- The hook jet divided by the rank, as in the induction. -/
def normalizedSourceHookJet (k N S : ℕ) (α : Fin k →₀ ℕ) (l : ℕ) (i : Fin l) (t : ℝ) : ℂ :=
  sourceHookJet k N S α l i t / (N : ℂ)

/-- The derivative of the empty-partition determinant with the prescribed higher-time index. -/
def sourceEmptyJet (k N S : ℕ) (α : Fin k →₀ ℕ) (t : ℝ) : ℂ :=
  factorialNormalizedCoeff α
    (shiftedHankelDet (sourceLaguerreJetEntries k N S t) N emptyHankelPartition)

/-- The real first-time derivatives of the undeformed determinant. -/
def sourceFirstTimeJet (k N S m : ℕ) (t : ℝ) : ℂ :=
  iteratedDeriv m (sourceEmptyJet k N S 0) t

/-- The factorial-normalized higher-time derivative of the forcing `Dⱼ`. -/
def sourceForcingJet (k N S : ℕ) (α : Fin k →₀ ℕ) (j : ℕ) (t : ℝ) : ℂ :=
  factorialNormalizedCoeff α (hankelTraceForcing (sourceLaguerreJetEntries k N S t)
    N emptyHankelPartition (C (S : ℂ)) (C (t : ℂ)) j)

/-- The forcing jet divided by the rank. -/
def normalizedSourceForcingJet (k N S : ℕ) (α : Fin k →₀ ℕ) (j : ℕ) (t : ℝ) : ℂ :=
  sourceForcingJet k N S α j t / (N : ℂ)

theorem sourceLaguerreShape_parameter (N S : ℕ) (hN : 0 < N) :
    ((N + S - 1 : ℕ) : ℂ) + 1 - (N : ℂ) = (S : ℂ) := by
  rw [Nat.cast_sub (show 1 ≤ N + S by omega), Nat.cast_add, Nat.cast_one]
  ring

theorem sourceEmptyJet_eq_factorial_mul_coeff (k N S : ℕ) (α : Fin k →₀ ℕ) (t : ℝ) :
    sourceEmptyJet k N S α t =
      (∏ j : Fin k, ((α j).factorial : ℂ)) * coeff α
        (shiftedHankelDet (fun m => integerLaguerreJet k N (N + S - 1) m (t : ℂ)) N
          emptyHankelPartition) := rfl

@[simp] theorem sourceFirstTimeJet_zero (k N S : ℕ) (t : ℝ) :
    sourceFirstTimeJet k N S 0 t = sourceEmptyJet k N S 0 t := by
  simp [sourceFirstTimeJet]

theorem sourceEmptyJet_zero_eq_integerLaguerreHankel (k N S : ℕ) (t : ℝ) :
    sourceEmptyJet k N S 0 t = integerLaguerreHankel N (N + S - 1) t := by
  rw [sourceEmptyJet_eq_factorial_mul_coeff]
  simp only [Finsupp.zero_apply, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one,
    one_mul, coeff_zero_eq_constantCoeff_apply, map_shiftedHankelDet,
    constantCoeff_integerLaguerreJet, integerLaguerreHankel]

theorem sourceFirstTimeJet_eq_iteratedDeriv_unmarked (k N S m : ℕ) (t : ℝ) :
    sourceFirstTimeJet k N S m t = iteratedDeriv m (integerLaguerreHankel N (N + S - 1)) t := by
  rw [sourceFirstTimeJet, funext (sourceEmptyJet_zero_eq_integerLaguerreHankel k N S)]

private theorem contDiff_integerLaguerreEntry_real (N d m : ℕ) :
    ContDiff ℝ ⊤ (fun t : ℝ => integerLaguerreEntry N d m (t : ℂ)) := by
  let q (u : ℝ) : ℂ := (u : ℂ) / (N : ℂ)
  have hq : ContDiff ℝ ⊤ q := by
    simpa only [q, Complex.ofRealCLM_apply] using Complex.ofRealCLM.contDiff.div_const (N : ℂ)
  change ContDiff ℝ ⊤ (fun u => Complex.exp (-q u) *
    (integerLaguerrePolynomial d ((d : ℂ) + 1 - (m : ℂ))).eval (q u))
  simp only [eval_integerLaguerrePolynomial]
  apply hq.neg.cexp.mul
  exact ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_const.mul hq).pow _)

theorem contDiff_sourceEmptyJet_zero (k N S : ℕ) : ContDiff ℝ ⊤ (sourceEmptyJet k N S 0) := by
  rw [funext (sourceEmptyJet_zero_eq_integerLaguerreHankel k N S)]
  change ContDiff ℝ ⊤ (fun u : ℝ => shiftedHankelDet
    (fun m => integerLaguerreEntry N (N + S - 1) m (u : ℂ)) N emptyHankelPartition)
  by_cases h : emptyHankelPartition.length ≤ N
  · simp only [shiftedHankelDet, shiftedHankelMatrix, ite_eq_left h,
      Matrix.det_apply', Matrix.of_apply, add_zero]
    exact ContDiff.sum fun σ _ => contDiff_const.mul
      (contDiff_prod fun i _ => contDiff_integerLaguerreEntry_real N (N + S - 1)
        (shiftedHankelIndex N emptyHankelPartition (σ i) i))
  · simp only [shiftedHankelDet, ite_eq_right h]
    exact contDiff_const

theorem hasDerivAt_sourceFirstTimeJet (k N S m : ℕ) (t : ℝ) :
    HasDerivAt (sourceFirstTimeJet k N S m) (sourceFirstTimeJet k N S (m + 1) t) t := by
  unfold sourceFirstTimeJet
  rw [iteratedDeriv_succ]
  exact ((contDiff_sourceEmptyJet_zero k N S).differentiable_iteratedDeriv m
    (by simp) t).hasDerivAt

/-- The first-time derivative of the empty jet is controlled by the normalized size-one hook. -/
theorem hasDerivAt_sourceEmptyJet (k N S : ℕ) (hN : 0 < N) (α : Fin k →₀ ℕ) (t : ℝ) :
    HasDerivAt (sourceEmptyJet k N S α)
      (sourceEmptyJet k N S α t - 2 * normalizedSourceHookJet k N S α 1 0 t) t := by
  have h := hasDerivAt_coeff_integerLaguerreHankelJet k N (N + S - 1) hN
    emptyHankelPartition t α
  dsimp only at h
  rw [shiftedHankelTrace_empty_one_eq_hook] at h
  refine (h.const_mul (∏ j : Fin k, ((α j).factorial : ℂ))).congr_deriv ?_
  simp only [sourceEmptyJet, normalizedSourceHookJet, sourceHookJet,
    factorialNormalizedCoeff_apply, hankelHookDet, Fin.val_zero, zero_add, div_eq_mul_inv]
  unfold sourceLaguerreJetEntries
  ring

/-- The size-one initial condition of (55), after normalizing the hook by the rank. -/
theorem normalizedSourceHookJet_size_one_initialCondition
    (k N S : ℕ) (hN : 0 < N) (α : Fin k →₀ ℕ) (t : ℝ) :
    normalizedSourceHookJet k N S α 1 0 t =
      - (1 / 2 : ℂ) * deriv (sourceEmptyJet k N S α) t + (1 / 2 : ℂ) * sourceEmptyJet k N S α t := by
  have h := (hasDerivAt_sourceEmptyJet k N S hN α t).deriv
  linear_combination h / 2

/-- The size-two initial conditions of (55), with one factor of rank removed from
each hook and the higher-time derivative written as its shifted coefficient. -/
theorem normalizedSourceHookJet_size_two_initialConditions
    (k N S : ℕ) (hN : 0 < N) (α : Fin (k + 1) →₀ ℕ) (t : ℝ) :
    let H := sourceEmptyJet (k + 1) N S α
    let G := sourceEmptyJet (k + 1) N S (α + Finsupp.single 0 1) t
    normalizedSourceHookJet (k + 1) N S α 2 0 t =
      (N : ℂ) / 8 * iteratedDeriv 2 H t - (N : ℂ) / 4 * deriv H t +
        (N : ℂ) / 8 * H t + G / 2 ∧
    normalizedSourceHookJet (k + 1) N S α 2 1 t =
      (N : ℂ) / 8 * iteratedDeriv 2 H t - (N : ℂ) / 4 * deriv H t +
        (N : ℂ) / 8 * H t - G / 2 := by
  dsimp only
  let ψ := sourceLaguerreJetEntries (k + 1) N S
  let H (u : ℝ) := coeff α (shiftedHankelDet (ψ u) N emptyHankelPartition)
  let F := shiftedHankelDet (ψ t) N emptyHankelPartition
  let G := coeff α (pderiv (0 : Fin (k + 1)) F)
  let c : ℂ := ∏ j : Fin (k + 1), ((α j).factorial : ℂ)
  have h := integerLaguerreHankelJet_size_two_initialConditions k N (N + S - 1) hN t α
  change coeff α (hankelHookDet (ψ t) N 2 0) =
    (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
      (N : ℂ)^2/8 * H t + (N : ℂ)/2 * G ∧
    coeff α (hankelHookDet (ψ t) N 2 1) =
    (N : ℂ)^2/8 * iteratedDeriv 2 H t - (N : ℂ)^2/4 * deriv H t +
      (N : ℂ)^2/8 * H t - (N : ℂ)/2 * G at h
  have hH : sourceEmptyJet (k + 1) N S α = fun u => c * H u := rfl
  have hG : sourceEmptyJet (k + 1) N S (α + Finsupp.single 0 1) t = c * G := by
    change factorialNormalizedCoeff (α + Finsupp.single 0 1) F =
      factorialNormalizedCoeff α (pderiv (0 : Fin (k + 1)) F)
    rw [factorialNormalizedCoeff_pderiv]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  constructor
  · change c * coeff α (hankelHookDet (ψ t) N 2 0) / (N : ℂ) = _
    rw [h.1, hH, hG, deriv_const_mul_field, iteratedDeriv_const_mul_field]
    field_simp [hNc]
  · change c * coeff α (hankelHookDet (ψ t) N 2 1) / (N : ℂ) = _
    rw [h.2, hH, hG, deriv_const_mul_field, iteratedDeriv_const_mul_field]
    field_simp [hNc]

/-- The derivative expression in (56), after dividing the forcing by the rank. -/
theorem normalizedSourceForcingJet_zero (k N S : ℕ) (hN : 0 < N)
    (α : Fin k →₀ ℕ) (t : ℝ) :
    normalizedSourceForcingJet k N S α 0 t =
      ((S : ℂ) * (N : ℂ) - (t : ℂ)) * deriv (sourceEmptyJet k N S α) t +
        (t : ℂ) * sourceEmptyJet k N S α t := by
  let ψ := sourceLaguerreJetEntries k N S
  let H (u : ℝ) := coeff α (shiftedHankelDet (ψ u) N emptyHankelPartition)
  let c : ℂ := ∏ j : Fin k, ((α j).factorial : ℂ)
  have h := coeff_integerLaguerreHankelJet_D_zero k N (N + S - 1) hN (S : ℂ) t α
  change coeff α (hankelTraceForcing (ψ t) N emptyHankelPartition (C (S : ℂ)) (C (t : ℂ)) 0) =
    ((S : ℂ) * (N : ℂ)^2 - (N : ℂ) * (t : ℂ)) * deriv H t + (N : ℂ) * (t : ℂ) * H t at h
  have hH : sourceEmptyJet k N S α = fun u => c * H u := rfl
  change c * coeff α
    (hankelTraceForcing (ψ t) N emptyHankelPartition (C (S : ℂ)) (C (t : ℂ)) 0) / (N : ℂ) = _
  rw [h, hH, deriv_const_mul_field]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp [hNc]

/-- The hook expression in (56), in the same rank normalization. -/
theorem normalizedSourceForcingJet_zero_eq_hook (k N S : ℕ) (hN : 0 < N)
    (α : Fin k →₀ ℕ) (t : ℝ) :
    normalizedSourceForcingJet k N S α 0 t =
      (N : ℂ) * (S : ℂ) * sourceEmptyJet k N S α t +
        (-2 * (S : ℂ) * (N : ℂ) + 2 * (t : ℂ)) * normalizedSourceHookJet k N S α 1 0 t := by
  rw [normalizedSourceForcingJet_zero k N S hN, normalizedSourceHookJet_size_one_initialCondition k N S hN]
  ring

/-- The two signed hook sums in (57), with every hook and the forcing divided by the rank. -/
theorem normalizedSourceForcingJet_succ_eq_hook_sums (k N S : ℕ) (α : Fin k →₀ ℕ)
    (j : ℕ) (hj : 0 < j) (t : ℝ) :
    normalizedSourceForcingJet k N S α j t =
      (∑ i : Fin (j + 1),
        ((2 - 2 * (S : ℂ) + (j : ℂ) - 2 * ((i.val + 1 : ℕ) : ℂ)) * (N : ℂ) + 2 * (t : ℂ)) *
          (-1 : ℂ)^i.val * normalizedSourceHookJet k N S α (j + 1) i t) +
      ∑ i : Fin j,
        ((-(N : ℂ) + (S : ℂ) + 2 * ((i.val + 1 : ℕ) : ℂ) - (j : ℂ) - 1) * (N : ℂ)) *
          (-1 : ℂ)^i.val * normalizedSourceHookJet k N S α j i t := by
  unfold normalizedSourceForcingJet sourceForcingJet
  rw [hankelD_pos_eq_hook_sums _ _ _ hj]
  simp only [map_add, map_sum, add_div, Finset.sum_div]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi :
        C (((2 - 2 * (S : ℂ) + (j : ℂ) - 2 * ((i.val + 1 : ℕ) : ℂ)) * (N : ℂ) + 2 * (t : ℂ)) *
          (-1 : ℂ)^i.val) =
        ((2 - 2 * C (S : ℂ) + (j : MvPowerSeries (Fin k) ℂ) -
          2 * ((i.val + 1 : ℕ) : MvPowerSeries (Fin k) ℂ)) * (N : MvPowerSeries (Fin k) ℂ) +
          2 * C (t : ℂ)) * (-1 : MvPowerSeries (Fin k) ℂ)^i.val := by
      simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat, map_natCast]
    rw [← hi, factorialNormalizedCoeff_C_mul]
    simp only [normalizedSourceHookJet, sourceHookJet, mul_div_assoc]
  · apply Finset.sum_congr rfl
    intro i _
    have hi :
        C (((-(N : ℂ) + (S : ℂ) + 2 * ((i.val + 1 : ℕ) : ℂ) - (j : ℂ) - 1) * (N : ℂ)) *
          (-1 : ℂ)^i.val) =
        ((-(N : MvPowerSeries (Fin k) ℂ) + C (S : ℂ) +
          2 * ((i.val + 1 : ℕ) : MvPowerSeries (Fin k) ℂ) -
          (j : MvPowerSeries (Fin k) ℂ) - 1) * (N : MvPowerSeries (Fin k) ℂ)) *
            (-1 : MvPowerSeries (Fin k) ℂ)^i.val := by
      simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_one, map_ofNat, map_natCast]
    rw [← hi, factorialNormalizedCoeff_C_mul]
    simp only [normalizedSourceHookJet, sourceHookJet, mul_div_assoc]

end ExchangeableArrays
