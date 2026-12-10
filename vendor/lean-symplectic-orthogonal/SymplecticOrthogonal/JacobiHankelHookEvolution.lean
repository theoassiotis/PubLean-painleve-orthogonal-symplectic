import SymplecticOrthogonal.JacobiHankelAppendixProducts
import SymplecticOrthogonal.JacobiHankelHookInitial

/-! The Jacobi hook-vector identity in Proposition 4.9, expressed before
Taylor coefficients are extracted. The higher-time shifts are collected by
time variable, and the common denominator is cleared. -/

open Finset Matrix ExchangeableArrays MvPowerSeries
open ExchangeableArrays.HankelAppendix
open SymplecticOrthogonal.JacobiHankelAppendix

namespace SymplecticOrthogonal

noncomputable section

/-- The one-dimensional block of a translated hook vector that remains
besides the explicit Appendix matrix product. -/
def jacobiHankelHigherHookVector {R : Type} [CommRing R] [Algebra ℚ R]
    (E : ℕ → R) (N l d : ℕ) : Fin l → R :=
  (-1 : R)^d • (higherQAlgebra R l d).mulVec (hankelHookDet E N (l+d)) +
    (BAlgebra R l).mulVec (RStar E N l d)

set_option maxHeartbeats 1000000 in
/-- The shifted-hook recurrence of Proposition 4.9 over real formal time
series. The two lower terms retain the Appendix products from the proof. -/
theorem jacobiHankelHookVector_recurrence (k N l : ℕ) (hN : 0 < N) (hl : 3 ≤ l)
    (a : ℝ) {b t : ℝ} (hb : -1 < b) (ht : 0 < t) :
    let R := MvPowerSeries (Fin (k + 1)) ℝ
    let E := jacobiHankelEntrySeries (k + 1) N a b t
    let H := hankelHookDet E N
    let A := BAlgebra R l
    let V := jacobiHankelHigherHookVector E N l
    let s : R := C 2 * X 0
    (C t + s) • (H l + A.mulVec (paddedHookTrace E N l 0 1)) =
      (C (a + 2 * (N : ℝ) + b - 1) : R) • (hatQ2Algebra R l N).mulVec (H (l-2)) -
      (tildeQ2Algebra R l N).mulVec (H (l-2)) +
      (C (t - a - 2 * (N : ℝ) + 1) : R) • (Q1Algebra R l).mulVec (H (l-1)) +
      (tildeQ1Algebra R l N).mulVec (H (l-1)) + s • V 1 +
      ∑ q : Fin k, (C ((q.val + 3 : ℕ) : ℝ) * X q.succ) • (V (q.val+2) - V (q.val+1)) := by
  dsimp only
  have h0 := B_mulVec_hankelHookTraceTail_zero (jacobiHankelEntrySeries (k + 1) N a b t) N l
  rw [Matrix.mulVec_sub] at h0
  have h0' := sub_eq_iff_eq_add.mp h0
  have hraw := jacobiHankelHookTraceTail_recurrence k N l (by omega) a hb ht
  dsimp only at hraw
  have h := congrArg ((BAlgebra (MvPowerSeries (Fin (k + 1)) ℝ) l).mulVec) hraw
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_sum,
    Nat.add_zero, B_mulVec_hankelHookTraceTail_higher] at h
  rw [h0', B_mulVec_hankelHookTraceTail_one
      (jacobiHankelEntrySeries (k + 1) N a b t) N l (by omega),
    B_mulVec_hankelHookTraceTail_two (jacobiHankelEntrySeries (k + 1) N a b t) N l hl,
    B_mulVec_weightedHankelHookTraceTail_one (jacobiHankelEntrySeries (k + 1) N a b t)
      N l hN (by omega),
    B_mulVec_weightedHankelHookTraceTail_two (jacobiHankelEntrySeries (k + 1) N a b t) N l hN hl] at h
  unfold jacobiHankelHigherHookVector
  exact h

end
end SymplecticOrthogonal
