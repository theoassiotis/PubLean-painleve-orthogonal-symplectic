module

public import SineBetaBKT.FourierModes
public import SineBetaBKT.EntranceWeights
public import SineBetaBKT.FiniteEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The weighted moment equations and the finite entrance balance in §4. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.Fourier

open Complex

noncomputable def weightedMode (a : ℂ) (u : Modes) (n : ℤ) : ℂ :=
  entranceFourierWeight a n * u n

noncomputable def weightedLower (a : ℂ) (n : ℤ) : ℂ :=
  (n : ℂ) * ((n : ℂ) - a - 1) / a

noncomputable def weightedUpper (a : ℂ) (n : ℤ) : ℂ :=
  (n : ℂ) * ((n : ℂ) + a + 1) / a

noncomputable def weightedDiagonal (a : ℂ) (n : ℤ) : ℂ := -2 * (n : ℂ) ^ 2 / a

/-- The three entries of row n in the weighted equation (25), including the zeroth
coordinate in row 1. -/
noncomputable def weightedRow (a : ℂ) (z : Modes) (n : ℤ) : ℂ :=
  weightedDiagonal a n * z n + weightedLower a n * z (n - 1) +
    weightedUpper a n * z (n + 1)

theorem weightedLower_entrance {a : ℂ} (ha : 1 < a.re) (n : ℤ) :
    weightedLower a n * entranceFourierWeight a (n - 1) =
      ((n : ℂ) * ((n : ℂ) + a) / a) * entranceFourierWeight a n := by
  have h := entranceFourierWeight_recurrence ha (n - 1)
  rw [sub_add_cancel, Int.cast_sub, Int.cast_one] at h
  unfold weightedLower
  linear_combination -(n : ℂ) * a⁻¹ * h

theorem weightedUpper_entrance {a : ℂ} (ha : 1 < a.re) (n : ℤ) :
    weightedUpper a n * entranceFourierWeight a (n + 1) =
      ((n : ℂ) * ((n : ℂ) - a) / a) * entranceFourierWeight a n := by
  unfold weightedUpper
  linear_combination (n : ℂ) * a⁻¹ * entranceFourierWeight_recurrence ha n

theorem weightedRow_entrance {a : ℂ} (ha : 1 < a.re) (n : ℤ) :
    weightedRow a (entranceFourierWeight a) n = 0 := by
  rw [weightedRow, weightedLower_entrance ha, weightedUpper_entrance ha]
  unfold weightedDiagonal
  ring

theorem weightedMode_B {a : ℝ} (ha : 1 < a) (u : Modes) (n : ℤ) :
    weightedMode a (B a u) n = weightedRow a (weightedMode a u) n := by
  have h : 1 < (a : ℂ).re := by simpa using ha
  simp only [weightedMode, B_apply, weightedRow, mul_add, ← mul_assoc]
  rw [weightedLower_entrance h, weightedUpper_entrance h]
  have hd : -(decay a : ℂ) * (n : ℂ) ^ 2 = weightedDiagonal a n := by
    simp [decay, weightedDiagonal]
    ring
  simp only [lower, upper]
  change entranceFourierWeight (a : ℂ) n * (-(decay a : ℂ) * (n : ℂ) ^ 2 * u n) +
    _ + _ = _
  rw [hd]
  ring

/-- Multiplying the physical moment hierarchy by the angular coefficients gives (25),
even when some angular coefficients vanish. -/
theorem hasDerivAt_weightedMode {a : ℝ} (ha : 1 < a) {q : ℝ → Modes}
    (hq : HasMomentHierarchy a q) {x : ℝ} (hx : 0 < x) (n : ℤ) :
    HasDerivAt (fun y => weightedMode a (q y) n)
      (I * (n : ℂ) * weightedMode a (q x) n +
        (x : ℂ)⁻¹ * weightedRow a (weightedMode a (q x)) n) x := by
  have hB := weightedMode_B ha (q x) n
  have heq : I * (n : ℂ) * weightedMode a (q x) n +
      (x : ℂ)⁻¹ * weightedRow a (weightedMode a (q x)) n =
        entranceFourierWeight (a : ℂ) n * momentSlope a x (q x) n := by
    rw [← hB]
    change _ = entranceFourierWeight (a : ℂ) n *
      (I * ((n : ℂ) * q x n) + (x : ℂ)⁻¹ * B a (q x) n)
    unfold weightedMode
    ring
  rw [heq]
  exact (hq x hx n).const_mul (entranceFourierWeight (a : ℂ) n)

/-- Projection onto the positive modes, with coordinate k representing mode k+1. -/
def projectModes (z : Modes) (k : ℕ) : ℂ := z ((k : ℤ) + 1)

/-- The source from the zeroth weighted mode in the finite system. -/
noncomputable def entranceForcing (a : ℂ) (k : ℕ) : ℂ :=
  if k = 0 then -entranceFourierWeight a 0 else 0

/-- The finite system with the modified last row, as a correction to (25).
The right-hand source still uses the prescribed zeroth mode. -/
theorem finite_hierarchy_eq_weightedRow {a : ℂ} (ha : a ≠ 0) (N k : ℕ)
    (hk : k ≤ N) (z : Modes) (hz : z 0 = entranceFourierWeight a 0) :
    FiniteEnergy.hierarchy a N (projectModes z) k + entranceForcing a k =
      weightedRow a z ((k : ℤ) + 1) +
        if k = N then
          ((k : ℂ) + 1) * ((k : ℂ) + 1 - a) / a * projectModes z k -
            weightedUpper a ((k : ℤ) + 1) * projectModes z (k + 1)
        else 0 := by
  have hupper :
      (∑ j ∈ Finset.range N, (if k = j then
          FiniteEnergy.upper a j * projectModes z (j + 1) else 0)) =
        if k < N then FiniteEnergy.upper a k * projectModes z (k + 1) else 0 := by
    simp [Finset.mem_range]
  have hlower :
      (∑ j ∈ Finset.range N, (if k = j + 1 then
          FiniteEnergy.lower a j * projectModes z j else 0)) =
        if 0 < k then FiniteEnergy.lower a (k - 1) * projectModes z (k - 1) else 0 := by
    cases k with
    | zero => simp
    | succ l =>
        have hl : l < N := by omega
        simp [Finset.mem_range, hl]
  have hleft : (if 0 < k then FiniteEnergy.lower a (k - 1) * projectModes z (k - 1)
      else 0) + entranceForcing a k =
        weightedLower a ((k : ℤ) + 1) * z ((k : ℤ) + 1 - 1) := by
    cases k with
    | zero =>
        simp [entranceForcing, weightedLower, hz, ha]
    | succ l =>
        rw [ite_eq_left (Nat.succ_pos _), show l.succ - 1 = l by omega, FiniteEnergy.lower_source ha]
        simp only [entranceForcing, Nat.succ_ne_zero, ite_false, add_zero, projectModes,
          add_sub_cancel_right, weightedLower, Int.cast_add, Int.cast_natCast,
          Int.cast_one, Nat.cast_succ]
        ring
  rw [FiniteEnergy.hierarchy, hupper, hlower, add_assoc, hleft, weightedRow]
  have hu : FiniteEnergy.upper a k * projectModes z (k + 1) =
      weightedUpper a ((k : ℤ) + 1) * z ((k : ℤ) + 1 + 1) := by
    rw [FiniteEnergy.upper_source ha]
    simp only [weightedUpper, projectModes, Nat.cast_add, Nat.cast_one, Int.cast_add,
      Int.cast_natCast, Int.cast_one]
    ring
  by_cases heq : k = N
  · subst k
    rw [ite_eq_right (Nat.lt_irrefl N), ite_eq_left rfl, FiniteEnergy.diagonal_last]
    simp only [weightedDiagonal, projectModes, Int.cast_add, Int.cast_natCast, Int.cast_one,
      Nat.cast_add, Nat.cast_one, add_zero]
    field_simp
    ring
  · have hlt : k < N := lt_of_le_of_ne hk heq
    rw [ite_eq_left hlt, ite_eq_right heq, FiniteEnergy.diagonal_interior a N k heq, hu]
    simp only [weightedDiagonal, projectModes, Int.cast_add, Int.cast_natCast, Int.cast_one,
      add_zero]
    ring

/-- The prescribed entrance is stationary under the singular term of the finite system
(equation (28)). -/
theorem finite_entrance_balance {a : ℂ} (ha : 1 < a.re) (N k : ℕ) (hk : k ≤ N) :
    FiniteEnergy.hierarchy a N (projectModes (entranceFourierWeight a)) k +
      entranceForcing a k = 0 := by
  have hane : a ≠ 0 := by intro h; norm_num [h] at ha
  rw [finite_hierarchy_eq_weightedRow hane N k hk _ rfl, weightedRow_entrance ha, zero_add]
  have h := weightedUpper_entrance ha ((k : ℤ) + 1)
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at h
  have hb : ((k : ℂ) + 1) * ((k : ℂ) + 1 - a) / a *
      projectModes (entranceFourierWeight a) k -
        weightedUpper a ((k : ℤ) + 1) * projectModes (entranceFourierWeight a) (k + 1) = 0 := by
    simp only [projectModes, Int.natCast_add, Int.natCast_one]
    linear_combination -h
  simp [hb]

end SineBetaBKT.Fourier
