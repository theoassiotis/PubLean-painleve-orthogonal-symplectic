module

public import SymplecticOrthogonal.JacobiHankelDeformation
public import ExchangeableArrays.HankelHookInitialConditions

/-! The size-one and size-two Jacobi hook initial conditions of §4.2.2. -/

open MvPowerSeries ExchangeableArrays
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

local notation "hookOne" => hookHankelPartition 1 1 (by decide) (by decide)
local notation "hookTwo" => hookHankelPartition 2 1 (by decide) (by decide)
local notation "hookTwoColumn" => hookHankelPartition 2 2 (by decide) (by decide)

/-- The higher-time partial derivative of the partition-indexed determinant,
including the zero imposed on partitions with length exceeding the rank. -/
theorem pderiv_shiftedHankelDet_jacobiHankelEntrySeries (k N : ℕ) (a b t : ℝ)
    (lam : HankelPartition) (q : Fin k) :
    let E := jacobiHankelEntrySeries k N a b t
    pderiv q (shiftedHankelDet E N lam) = shiftedHankelTrace E N lam (q.val + 2) := by
  dsimp only
  by_cases hlen : lam.length ≤ N
  · rw [← jacobiHankelSeriesDet_eq_partition _ _ _ _ _ _ hlen,
      ← jacobiHankelSeriesTrace_eq_partition _ _ _ _ _ _ hlen]
    exact pderiv_jacobiHankelSeriesDet _ _ _ _ _ _ q
  · rw [shiftedHankelDet_eq_zero_of_length_lt _ _ _ (Nat.lt_of_not_ge hlen),
      shiftedHankelTrace_eq_zero_of_length_lt _ _ _ _ (Nat.lt_of_not_ge hlen), map_zero]

/-- First-time differentiation of each higher-time coefficient of a
partition-indexed determinant. -/
theorem hasDerivAt_coeff_shiftedHankelDet_jacobiHankelEntrySeries (k N : ℕ) (a : ℝ)
    {b t : ℝ} (lam : HankelPartition) (α : Fin k →₀ ℕ) (hb : -1 < b) (ht : 0 < t) :
    HasDerivAt (fun u => coeff α (shiftedHankelDet (jacobiHankelEntrySeries k N a b u) N lam))
      (-coeff α (shiftedHankelTrace (jacobiHankelEntrySeries k N a b t) N lam 1)) t := by
  by_cases hlen : lam.length ≤ N
  · simp_rw [← jacobiHankelSeriesDet_eq_partition _ _ _ _ _ _ hlen,
      ← jacobiHankelSeriesTrace_eq_partition _ _ _ _ _ _ hlen]
    exact hasDerivAt_coeff_jacobiHankelSeriesDet _ _ _ _ _ hb ht
  · simp only [shiftedHankelDet_eq_zero_of_length_lt _ _ _ (Nat.lt_of_not_ge hlen),
      shiftedHankelTrace_eq_zero_of_length_lt _ _ _ _ (Nat.lt_of_not_ge hlen), map_zero, neg_zero]
    exact hasDerivAt_const t _

/-- The second first-time derivative of the undeformed determinant's
coefficient is the sum of the two size-two hook coefficients. -/
theorem iteratedDeriv_two_coeff_shiftedHankelDet_jacobiHankelEntrySeries (k N : ℕ)
    (a : ℝ) {b t : ℝ} (α : Fin k →₀ ℕ) (hb : -1 < b) (ht : 0 < t) :
    let E := jacobiHankelEntrySeries k N a b t
    iteratedDeriv 2 (fun u => coeff α (shiftedHankelDet (jacobiHankelEntrySeries k N a b u)
      N emptyHankelPartition)) t = coeff α (shiftedHankelDet E N hookTwo) +
      coeff α (shiftedHankelDet E N hookTwoColumn) := by
  dsimp only
  have heq : deriv (fun u => coeff α (shiftedHankelDet (jacobiHankelEntrySeries k N a b u)
      N emptyHankelPartition)) =ᶠ[𝓝 t]
      fun u => -coeff α (shiftedHankelDet (jacobiHankelEntrySeries k N a b u) N hookOne) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simpa only [shiftedHankelTrace_empty_one_eq_hook] using
      (hasDerivAt_coeff_shiftedHankelDet_jacobiHankelEntrySeries k N a emptyHankelPartition
        α hb hu).deriv
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, heq.deriv_eq]
  simpa only [shiftedHankelTrace_hook_one_eq_hooks, map_add, neg_neg] using
    (hasDerivAt_coeff_shiftedHankelDet_jacobiHankelEntrySeries k N a hookOne α hb ht).fun_neg.deriv

/-- Proposition 4.7 before polynomial truncation, with unscaled times.
Reading Taylor coefficients in the truncation range makes the boundary
term of the second-time derivative vanish. -/
theorem jacobiHankel_sizeTwoHook_coeff (k N : ℕ) (a : ℝ) {b t : ℝ} (q : Fin k)
    (hq : q.val = 0) (α : Fin k →₀ ℕ) (hb : -1 < b) (ht : 0 < t) :
    let E := jacobiHankelEntrySeries k N a b t
    let D := fun u => coeff α (shiftedHankelDet (jacobiHankelEntrySeries k N a b u) N
      emptyHankelPartition)
    let P := coeff α (pderiv q (shiftedHankelDet E N emptyHankelPartition))
    coeff α (shiftedHankelDet E N hookTwo) = (iteratedDeriv 2 D t + P) / 2 ∧
    coeff α (shiftedHankelDet E N hookTwoColumn) = (iteratedDeriv 2 D t - P) / 2 := by
  dsimp only
  have hsum := iteratedDeriv_two_coeff_shiftedHankelDet_jacobiHankelEntrySeries k N a α hb ht
  dsimp only at hsum
  have hdiff := congrArg (coeff α) (pderiv_shiftedHankelDet_jacobiHankelEntrySeries k N a b t
    emptyHankelPartition q)
  rw [hq, zero_add, shiftedHankelTrace_empty_two_eq_hooks, map_sub] at hdiff
  constructor <;> linarith

end SymplecticOrthogonal
