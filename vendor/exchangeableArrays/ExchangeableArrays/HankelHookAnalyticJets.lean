module

public import ExchangeableArrays.HankelHookInductionBase

/-! Analytic interpretation and first-time continuity of the native hook jets. -/

@[expose] public section

noncomputable section

open Filter
open scoped BigOperators Topology

namespace ExchangeableArrays

/-- The native hook jet evaluates the analytic mixed partial at zero higher times. -/
theorem sourceHookJet_eq_analyticMixedPartial (k N S : ℕ) (hN : 0 < N)
    (α : Fin k →₀ ℕ) (l : ℕ) (i : Fin l) (t : ℝ) :
    sourceHookJet k N S α l i t =
      laguerreCoordinateDerivs (laguerreCoordinateMarks α)
        (integerLaguerreAnalyticHankel k N (N+S-1)
          (hookHankelPartition l (i.val+1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt))
          (t : ℂ)) 0 := by
  exact (laguerreCoordinateDerivs_integerLaguerreAnalyticHankel_multiIndex
    k N (N+S-1) hN _ (t : ℂ) α).symm

/-- The native empty-partition jet evaluates (53) at the prescribed higher-time orders. -/
theorem sourceEmptyJet_eq_analyticMixedPartial (k N S : ℕ) (hN : 0 < N)
    (α : Fin k →₀ ℕ) (t : ℝ) :
    sourceEmptyJet k N S α t =
      laguerreCoordinateDerivs (laguerreCoordinateMarks α)
        (integerLaguerreAnalyticHankel k N (N+S-1) emptyHankelPartition (t : ℂ)) 0 := by
  exact (laguerreCoordinateDerivs_integerLaguerreAnalyticHankel_multiIndex
    k N (N+S-1) hN emptyHankelPartition (t : ℂ) α).symm

theorem continuous_sourceHookJet (k N S : ℕ) (hN : 0 < N)
    (α : Fin k →₀ ℕ) (l : ℕ) (i : Fin l) : Continuous (sourceHookJet k N S α l i) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let lam := hookHankelPartition l (i.val+1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)
  exact ((hasDerivAt_coeff_integerLaguerreHankelJet k N (N+S-1) hN lam t α).const_mul
    (∏ j : Fin k, ((α j).factorial : ℂ))).continuousAt

theorem continuous_normalizedSourceHookJet (k N S : ℕ) (hN : 0 < N)
    (α : Fin k →₀ ℕ) (l : ℕ) (i : Fin l) :
    Continuous (normalizedSourceHookJet k N S α l i) :=
  (continuous_sourceHookJet k N S hN α l i).div_const (N : ℂ)

theorem continuous_sourceEmptyJet (k N S : ℕ) (hN : 0 < N) (α : Fin k →₀ ℕ) :
    Continuous (sourceEmptyJet k N S α) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_sourceEmptyJet k N S hN α t).continuousAt

theorem sourceHookJet_tendsto_right_zero (k N S : ℕ) (hN : 0 < N)
    (α : Fin k →₀ ℕ) (l : ℕ) (i : Fin l) :
    Tendsto (sourceHookJet k N S α l i) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (sourceHookJet k N S α l i 0)) :=
  (continuous_sourceHookJet k N S hN α l i).continuousAt.continuousWithinAt

theorem sourceEmptyJet_tendsto_right_zero (k N S : ℕ) (hN : 0 < N) (α : Fin k →₀ ℕ) :
    Tendsto (sourceEmptyJet k N S α) (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 (sourceEmptyJet k N S α 0)) :=
  (continuous_sourceEmptyJet k N S hN α).continuousAt.continuousWithinAt

end ExchangeableArrays
