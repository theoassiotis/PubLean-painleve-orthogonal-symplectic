module

public import SymplecticOrthogonal.JacobiEmptyTraceRecurrence

/-! Finite unrolling of the shifted empty-partition trace in §4.2 and §4.3. -/

open Finset ExchangeableArrays MvPowerSeries

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem sum_update_sub_lt {k : ℕ} (n : Fin k → ℕ) (q : Fin k) (hq : 0 < n q) :
    (∑ i, Function.update n q (n q-1) i) < ∑ i, n i := by
  classical
  rw [← sum_erase_add _ _ (mem_univ q), ← sum_erase_add _ n (mem_univ q), Function.update_self]
  have hs : (∑ i ∈ univ.erase q, Function.update n q (n q-1) i) = ∑ i ∈ univ.erase q, n i := by
    apply sum_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hs]
  omega

/-- The expansion obtained by repeatedly substituting the cleared trace
recurrence. Each recursive call removes one higher-time mark, so the
only leaf values are coefficients of the forcing term `Z`. -/
def jacobiEmptyTraceElimination (k : ℕ) (t : ℝ)
    (Z : (Fin k → ℕ) → ℕ → ℝ) (n : Fin k → ℕ) (r : ℕ) : ℝ :=
  (Z n r + ∑ q : Fin k, if _hq : 0 < n q then ((q.val+2 : ℕ) : ℝ) * (n q : ℝ) *
    (jacobiEmptyTraceElimination k t Z (Function.update n q (n q-1)) (r+1+q.val) -
      jacobiEmptyTraceElimination k t Z (Function.update n q (n q-1)) (r+q.val))
    else 0) / t
termination_by ∑ i, n i
decreasing_by
  all_goals exact sum_update_sub_lt n q _hq

/-- The finite expansion has the exact normalized trace coefficient. -/
theorem jacobiEmptyTraceFactorialCoeff_eq_elimination (k N : ℕ) (a : ℝ) {b t : ℝ}
    (n : Fin k → ℕ) (r : ℕ) (hb : -1 < b) (ht : 0 < t) :
    let E := jacobiHankelEntrySeries k N a b t
    let Z := fun β j => jacobiHankelFactorialCoeff β (jacobiEmptyTraceForcing E N (C a) (C b) (C t) j)
    jacobiHankelFactorialCoeff n (shiftedHankelTrace E N emptyHankelPartition (r+2)) =
      jacobiEmptyTraceElimination k t Z n r := by
  classical
  dsimp only
  induction hsum : (∑ i, n i) using Nat.strong_induction_on generalizing n r with
  | h s ih =>
    rw [jacobiEmptyTraceElimination, eq_div_iff ht.ne', mul_comm]
    have h := jacobiEmptyTraceFactorialCoeff_recurrence k N a r n hb ht
    dsimp only at h
    rw [h]
    congr 1
    apply sum_congr rfl
    intro q _
    by_cases hq : 0 < n q
    · have hlt : (∑ i, Function.update n q (n q-1) i) < s := hsum ▸ sum_update_sub_lt n q hq
      rw [dite_eq_left hq, show r+1+(q.val+2) = (r+1+q.val)+2 by omega,
        show r+(q.val+2) = (r+q.val)+2 by omega,
        ih _ hlt _ _ rfl, ih _ hlt _ _ rfl]
    · have hzero : n q = 0 := by omega
      simp [hzero]

/-- The empty-determinant recurrence of §4.3, with the same forcing `Z`
as in (60). The finite unrolling uses the adjacent differences of (54)
and retains every coefficient of the desired higher-time order. -/
theorem jacobiMixedHankel_addMark_eq_elimination (k N : ℕ) (a : ℝ) {b t : ℝ}
    (n : Fin k → ℕ) (q : Fin k) (hb : -1 < b) (ht : 0 < t) :
    let E := jacobiHankelEntrySeries k N a b t
    let Z := fun β j => jacobiHankelFactorialCoeff β (jacobiEmptyTraceForcing E N (C a) (C b) (C t) j)
    jacobiMixedHankel N a b t (fun i => n i + if i = q then 1 else 0) =
      jacobiEmptyTraceElimination k t Z n q.val := by
  dsimp only
  rw [jacobiMixedHankel_eq_emptyTraceFactorialCoeff,
    jacobiEmptyTraceFactorialCoeff_eq_elimination k N a n q.val hb ht]

end SymplecticOrthogonal
