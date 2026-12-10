module

public import SymplecticOrthogonal.JacobiHankelEntry
public import ExchangeableArrays.ShiftedHankel
import Mathlib.Analysis.Complex.RealDeriv

/-! The real Jacobi adapter for the shifted determinants and trace
recurrences of §4.2. -/

@[expose] public section

namespace SymplecticOrthogonal

open ExchangeableArrays Matrix

noncomputable section

/-- Padding on the right and reversing column order matches Definition 4.3. -/
theorem jacobiShiftedHankel_eq_partition (N : ℕ) (a b t : ℝ) (lam : HankelPartition)
    (hlen : lam.length ≤ N) :
    jacobiShiftedHankel N a b t (fun j => lam.part (N - 1 - j.val)) =
      shiftedHankelDet (jacobiHankelEntry N a b · t) N lam := by
  simp only [jacobiShiftedHankel, shiftedHankelDet, shiftedHankelMatrix, ite_eq_left hlen,
    shiftedHankelIndex, add_zero]

/-- The scalar Jacobi recurrence with zero higher times, lifted to the
weighted traces in Lemma 4.5. -/
theorem jacobiShiftedHankelTrace_recurrence (N : ℕ) (a : ℝ) {b t : ℝ} (lam : HankelPartition)
    (r : ℕ) (hb : -1 < b) (ht : 0 < t) :
    let ψ := fun j : ℕ => jacobiHankelEntry N a b j t
    t * shiftedHankelTrace ψ N lam (r + 2) =
      (a + 2 * (N : ℝ) + b - 1) * shiftedHankelTrace ψ N lam r -
        weightedShiftedHankelTrace ψ N lam r +
      (t - a - 2 * (N : ℝ) + 1) * shiftedHankelTrace ψ N lam (r + 1) +
        weightedShiftedHankelTrace ψ N lam (r + 1) := by
  intro ψ
  let A := shiftedHankelMatrix ψ N lam
  let W := weightedShiftedHankelMatrix ψ N lam
  let L := adjugateTraceLinearMap (A 0)
  have hMat :
      t • A (r + 2) =
        (a + 2 * (N : ℝ) + b - 1) • A r - W r +
        (t - a - 2 * (N : ℝ) + 1) • A (r + 1) + W (r + 1) := by
    by_cases hlen : lam.length ≤ N
    · ext i j
      let k := shiftedHankelIndex N lam i j + r
      have h := jacobiHankelEntry_recurrence N a k hb ht
      simp only [A, W, shiftedHankelMatrix, weightedShiftedHankelMatrix, ite_eq_left hlen,
        Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply, smul_eq_mul,
        ← Nat.add_assoc, ψ, Nat.cast_add, Nat.cast_one]
      simp only [k, Nat.cast_add] at h
      linear_combination h
    · simp [A, W, shiftedHankelMatrix, weightedShiftedHankelMatrix, hlen]
  have h := congrArg L hMat
  simpa only [map_add, map_sub, map_smul, smul_eq_mul, L, A, W,
    adjugateTraceLinearMap_apply, shiftedHankelTrace, weightedShiftedHankelTrace] using h

end

end SymplecticOrthogonal
