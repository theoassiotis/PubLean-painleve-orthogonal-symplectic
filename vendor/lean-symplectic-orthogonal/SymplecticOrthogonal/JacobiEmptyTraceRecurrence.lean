module

public import SymplecticOrthogonal.JacobiHankelTraceRecurrence
public import SymplecticOrthogonal.JacobiHankelJetOperators
public import SymplecticOrthogonal.JacobiHankelHookInitial
public import ExchangeableArrays.HankelHookExpansions

/-! The forcing terms in (60) of §4.2, before rank rescaling. Their
empty-partition trace expansion gives the two hook sums in §4.3. -/

open Finset ExchangeableArrays MvPowerSeries

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The two lower shifts in the Jacobi empty-partition trace recurrence. -/
def jacobiEmptyTraceForcing {R : Type*} [CommRing R] (E : ℕ → R) (N : ℕ)
    (a b t : R) (r : ℕ) : R :=
  let T := shiftedHankelTrace E N emptyHankelPartition
  let W := weightedShiftedHankelTrace E N emptyHankelPartition
  (a + 2 * (N : R) + b - 1) * T r - W r + (t - a - 2 * (N : R) + 1) * T (r+1) + W (r+1)

/-- The zero-delay part of (60), with the positive-rank normalisation. -/
theorem jacobiEmptyTraceForcing_zero {R : Type*} [CommRing R] (E : ℕ → R) (N : ℕ)
    (hN : 0 < N) (a b t : R) :
    jacobiEmptyTraceForcing E N a b t 0 =
      (N : R) * ((N : R) + a + b) * shiftedHankelDet E N emptyHankelPartition +
        (t - a) * hankelHookDet E N 1 0 := by
  unfold jacobiEmptyTraceForcing
  simp only [Nat.zero_add, shiftedHankelTrace_zero, weightedShiftedHankelTrace_empty_zero,
    weightedShiftedHankelTrace_empty_one]
  rw [shiftedHankelTrace_empty_eq_hook_sum E N 1 (by decide)]
  simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one, Nat.cast_ofNat]
  ring

/-- At a positive delay the forcing consists of the signed hook sums of
sizes `r` and `r+1`, with the Jacobi parameters shown explicitly. -/
theorem jacobiEmptyTraceForcing_pos {R : Type*} [CommRing R] (E : ℕ → R) (N r : ℕ)
    (hr : 0 < r) (a b t : R) :
    jacobiEmptyTraceForcing E N a b t r =
      (∑ i : Fin (r+1), (t - a + (r : R) + 2 - 2 * ((i.val+1 : ℕ) : R)) *
        (-1 : R)^i.val * hankelHookDet E N (r+1) i) +
      ∑ i : Fin r, (a + b - 1 + 2 * ((i.val+1 : ℕ) : R) - (r : R)) *
        (-1 : R)^i.val * hankelHookDet E N r i := by
  unfold jacobiEmptyTraceForcing
  dsimp only
  rw [shiftedHankelTrace_empty_eq_hook_sum E N r hr,
    weightedShiftedHankelTrace_empty_eq_hook_sum E N r hr,
    shiftedHankelTrace_empty_eq_hook_sum E N (r+1) (by omega),
    weightedShiftedHankelTrace_empty_eq_hook_sum E N (r+1) (by omega)]
  rw [show ∀ x y z w : R, x - y + z + w = (z + w) + (x - y) by intros; ring]
  apply congrArg₂ (· + ·)
  · rw [mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  · rw [mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring

/-- A normalized coefficient recurrence equivalent to unrolling the
empty-partition trace in Lemma 4.10. Every remaining trace has one
fewer higher-time derivative. -/
theorem jacobiEmptyTraceFactorialCoeff_recurrence (k N : ℕ) (a : ℝ) {b t : ℝ} (r : ℕ)
    (n : Fin k → ℕ) (hb : -1 < b) (ht : 0 < t) :
    let E := jacobiHankelEntrySeries k N a b t
    let T := shiftedHankelTrace E N emptyHankelPartition
    let J := jacobiHankelFactorialCoeff
    t * J n (T (r+2)) = J n (jacobiEmptyTraceForcing E N (C a) (C b) (C t) r) +
      ∑ q : Fin k, ((q.val+2 : ℕ) : ℝ) * (n q : ℝ) *
        (J (Function.update n q (n q-1)) (T (r+1+(q.val+2))) -
          J (Function.update n q (n q-1)) (T (r+(q.val+2)))) := by
  dsimp only
  have h := jacobiHankelSeriesTrace_recurrence k N a emptyHankelPartition r hb ht
  dsimp only at h
  rw [show (C (a + 2 * (N : ℝ) + b - 1) : MvPowerSeries (Fin k) ℝ) =
        C a + 2 * (N : MvPowerSeries (Fin k) ℝ) + C b - 1 from by
        rw [map_sub, map_add, map_add, map_mul, map_ofNat, map_natCast, map_one],
    show (C (t - a - 2 * (N : ℝ) + 1) : MvPowerSeries (Fin k) ℝ) =
        C t - C a - 2 * (N : MvPowerSeries (Fin k) ℝ) + 1 from by
        rw [map_add, map_sub, map_sub, map_mul, map_ofNat, map_natCast, map_one]] at h
  rw [← jacobiEmptyTraceForcing] at h
  have hj := congrArg (jacobiHankelFactorialCoeffLinearMap n) h
  simp only [map_add, map_sum, jacobiHankelFactorialCoeffLinearMap_apply,
    jacobiHankelFactorialCoeff_C_mul, jacobiHankelFactorialCoeff_X_mul] at hj
  rw [hj]
  apply congrArg (fun x : ℝ => jacobiHankelFactorialCoeff n _ + x)
  apply sum_congr rfl
  intro q _
  rw [← jacobiHankelFactorialCoeffLinearMap_apply, map_sub,
    jacobiHankelFactorialCoeffLinearMap_apply, jacobiHankelFactorialCoeffLinearMap_apply]
  ring

/-- Inserting one further higher inverse power is the trace of that shift,
so the empty-partition recurrence applies to the mixed Hankel numerator. -/
theorem jacobiMixedHankel_eq_emptyTraceFactorialCoeff (k N : ℕ) (a b t : ℝ)
    (n : Fin k → ℕ) (q : Fin k) :
    jacobiMixedHankel N a b t (fun i => n i + if i = q then 1 else 0) =
      jacobiHankelFactorialCoeff n (shiftedHankelTrace (jacobiHankelEntrySeries k N a b t)
        N emptyHankelPartition (q.val+2)) := by
  have hlen : emptyHankelPartition.length ≤ N := Nat.zero_le N
  rw [← pderiv_shiftedHankelDet_jacobiHankelEntrySeries k N a b t emptyHankelPartition q,
    jacobiHankelFactorialCoeff_pderiv,
    ← jacobiHankelSeriesDet_eq_partition k N a b t emptyHankelPartition hlen]
  exact (jacobiHankelFactorialCoeff_seriesDet_unshifted a b t _).symm

end SymplecticOrthogonal
