module

public import SymplecticOrthogonal.JacobiHankelDeformation

/-! Lemma 4.5 for all formal higher times, with the time denominator cleared. -/

open Finset MvPowerSeries ExchangeableArrays

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The full unscaled entry recurrence lifts through the trace-adjugate
pairing. The variables of order at least two are collected by variable. -/
theorem jacobiHankelSeriesTrace_recurrence (k N : ℕ) (a : ℝ) {b t : ℝ}
    (lam : HankelPartition) (r : ℕ) (hb : -1 < b) (ht : 0 < t) :
    let ψ := jacobiHankelEntrySeries k N a b t
    let T := shiftedHankelTrace ψ N lam
    let W := weightedShiftedHankelTrace ψ N lam
    C t * T (r + 2) =
      C (a + 2 * (N : ℝ) + b - 1) * T r - W r +
      C (t - a - 2 * (N : ℝ) + 1) * T (r + 1) + W (r + 1) +
      ∑ q : Fin k, C ((q.val + 2 : ℕ) : ℝ) *
        (X q * (T (r + 1 + (q.val + 2)) - T (r + (q.val + 2)))) := by
  dsimp only
  let S := MvPowerSeries (Fin k) ℝ
  let ψ := jacobiHankelEntrySeries k N a b t
  let A := shiftedHankelMatrix ψ N lam
  let W := weightedShiftedHankelMatrix ψ N lam
  have hMat :
      (C t : S) • A (r + 2) =
        (C (a + 2 * (N : ℝ) + b - 1) : S) • A r - W r +
        (C (t - a - 2 * (N : ℝ) + 1) : S) • A (r + 1) + W (r + 1) +
        ∑ q : Fin k, (C ((q.val + 2 : ℕ) : ℝ) : S) •
          ((X q : S) • (A (r + 1 + (q.val + 2)) - A (r + (q.val + 2)))) := by
    by_cases hlen : lam.length ≤ N
    · apply Matrix.ext
      intro i j
      let m := shiftedHankelIndex N lam i j + r
      have h := jacobiHankelEntrySeries_recurrence k N a m hb ht
      have h₀ : (C (a + 2 * (N : ℝ) + b - 1 - m) : S) =
          C (a + 2 * (N : ℝ) + b - 1) - (m : S) := by
        rw [map_sub, map_natCast]
      have h₁ : (C (t - a - 2 * (N : ℝ) + 2 + m) : S) =
          C (t - a - 2 * (N : ℝ) + 1) + (↑(m + 1) : S) := by
        rw [← map_natCast (C (σ := Fin k) (R := ℝ)), ← map_add]
        congr 1
        push_cast
        ring
      dsimp only at h
      rw [h₀, h₁] at h
      simp only [A, W, shiftedHankelMatrix, weightedShiftedHankelMatrix, ite_eq_left hlen,
        Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.of_apply,
        smul_eq_mul, ← Nat.add_assoc, ψ]
      simp only [m, ← Nat.add_assoc] at h
      linear_combination h
    · simp [A, W, shiftedHankelMatrix, weightedShiftedHankelMatrix, hlen]
  have h := congrArg (adjugateTraceLinearMap (A 0)) hMat
  simpa only [map_add, map_sub, map_smul, map_sum, smul_eq_mul,
    adjugateTraceLinearMap_apply, shiftedHankelTrace, weightedShiftedHankelTrace, A, W] using h

/-- Isolating the second-time variable gives the cleared denominator
`t + 2 t₂` in Lemma 4.5. -/
theorem jacobiHankelSeriesTrace_recurrence_secondTime (k N : ℕ) (a : ℝ) {b t : ℝ}
    (lam : HankelPartition) (r : ℕ) (hb : -1 < b) (ht : 0 < t) :
    let ψ := jacobiHankelEntrySeries (k + 1) N a b t
    let T := shiftedHankelTrace ψ N lam
    let W := weightedShiftedHankelTrace ψ N lam
    (C t + C (2 : ℝ) * X (0 : Fin (k + 1))) * T (r + 2) =
      C (a + 2 * (N : ℝ) + b - 1) * T r - W r +
      C (t - a - 2 * (N : ℝ) + 1) * T (r + 1) + W (r + 1) +
      C (2 : ℝ) * X (0 : Fin (k + 1)) * T (r + 3) +
      ∑ q : Fin k, C ((q.val + 3 : ℕ) : ℝ) *
        (X q.succ * (T (r + 1 + (q.val + 3)) - T (r + (q.val + 3)))) := by
  dsimp only
  have h := jacobiHankelSeriesTrace_recurrence (k + 1) N a lam r hb ht
  dsimp only at h
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, zero_add, Fin.val_succ, Nat.add_assoc, Nat.cast_ofNat] at h ⊢
  linear_combination h

end SymplecticOrthogonal
