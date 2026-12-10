import BaileyKeating.FirstFundamentalSchur

/-!
# Degree-two symplectic alternants

The two signatures are `(2,0,...)` and `(1,1,0,...)`. Weighted row expansion
gives their sum and difference, without cancellation of singular denominators.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset

variable {K : Type*} [Field K]

def rowTwoSignature (m : ℕ) : RectanglePartition (m + 1) 2 :=
  ⟨fun i => if i.val = 0 then 2 else 0, by
    intro i j hij
    by_cases hj : j.val = 0
    · have hi : i.val = 0 := by have := Fin.le_iff_val_le_val.mp hij; omega
      simp [hi, hj]
    · simp only [hj, ite_false]
      exact Fin.zero_le _⟩

def columnTwoSignature (m : ℕ) : RectanglePartition (m + 2) 1 :=
  ⟨fun i => if i.val < 2 then 1 else 0, by
    intro i j hij
    by_cases hj : j.val < 2
    · have hi : i.val < 2 := by have := Fin.le_iff_val_le_val.mp hij; omega
      simp [hi, hj]
    · simp only [hj, ite_false]
      exact Fin.zero_le _⟩

def laurentRow {r : ℕ} (x : Fin r → Kˣ) (a : ℕ) : Fin r → K :=
  fun j => powerDifference a (x j)

def firstRaised {m : ℕ} (x : Fin (m + 2) → Kˣ) : Matrix (Fin (m + 2)) (Fin (m + 2)) K :=
  (weylDenominator x).updateRow 0 (laurentRow x (m + 3))

theorem firstRaised_eq {m : ℕ} (x : Fin (m + 2) → Kˣ) :
    firstRaised x = characterAlternant (firstFundamentalSignature (m + 1)) x := by
  ext i j
  by_cases hi : i = 0
  · subst i
    simp [firstRaised, characterAlternant, firstFundamentalSignature, laurentRow, powerDifference]
    rw [show 1 + (m + 1 + 1) = m + 3 by omega]
  · simp [firstRaised, characterAlternant, firstFundamentalSignature, weylDenominator, hi]

theorem rowTwo_alternant_matrix {m : ℕ} (x : Fin (m + 2) → Kˣ) :
    characterAlternant (rowTwoSignature (m + 1)) x =
      (weylDenominator x).updateRow 0 (laurentRow x (m + 4)) := by
  ext i j
  by_cases hi : i = 0
  · subst i
    simp [characterAlternant, rowTwoSignature, laurentRow, powerDifference]
    rw [show 2 + (m + 1 + 1) = m + 4 by omega]
  · simp [characterAlternant, rowTwoSignature, weylDenominator, hi]

theorem columnTwo_alternant_matrix {m : ℕ} (x : Fin (m + 2) → Kˣ) :
    characterAlternant (columnTwoSignature m) x =
      (firstRaised x).updateRow 1 (laurentRow x (m + 2)) := by
  ext i j
  by_cases h0 : i = 0
  · subst i
    simp [characterAlternant, columnTwoSignature, firstRaised, laurentRow, powerDifference]
    rw [show 1 + (m + 2) = m + 3 by omega]
  · by_cases h1 : i = 1
    · subst i
      simp [characterAlternant, columnTwoSignature, laurentRow, powerDifference]
    · have hi : ¬i.val ≤ 1 := by
        have hn0 : i.val ≠ 0 := by intro h; exact h0 (Fin.ext h)
        have hn1 : i.val ≠ 1 := by intro h; exact h1 (Fin.ext (by simpa using h))
        omega
      simp [characterAlternant, columnTwoSignature, firstRaised, weylDenominator, h0, h1, hi]

theorem firstRaised_lower_zero {m : ℕ} (x : Fin (m + 2) → Kˣ)
    (i : Fin (m + 2)) :
    ((firstRaised x).updateRow i (laurentRow x (m + 2 - i.val - 1))).det = 0 := by
  by_cases hlast : i.val + 1 < m + 2
  · let t : Fin (m + 2) := ⟨i.val + 1, hlast⟩
    have ht : t ≠ i := by intro h; have := congrArg Fin.val h; dsimp [t] at this; omega
    have ht0 : t ≠ 0 := by intro h; have := congrArg Fin.val h; dsimp [t] at this; simp at this
    have he : laurentRow x (m + 2 - i.val - 1) = firstRaised x t := by
      funext j
      simp only [firstRaised, Matrix.updateRow_ne ht0]
      change powerDifference _ (x j) = powerDifference _ (x j)
      congr 1
    rw [he]
    exact det_updateRow_eq_zero ht
  · have hn : m + 2 - i.val - 1 = 0 := by have := i.isLt; omega
    have he : laurentRow x (m + 2 - i.val - 1) = 0 := by ext j; simp [laurentRow, hn]
    rw [he]
    exact det_eq_zero_of_row_eq_zero i (by simp)

theorem firstRaised_raise_zero {m : ℕ} (x : Fin (m + 2) → Kˣ)
    (i : Fin (m + 2)) (hi : 2 ≤ i.val) :
    ((firstRaised x).updateRow i (laurentRow x (m + 2 - i.val + 1))).det = 0 := by
  let t : Fin (m + 2) := ⟨i.val - 1, by have := i.isLt; omega⟩
  have ht : t ≠ i := by intro h; have := congrArg Fin.val h; dsimp [t] at this; omega
  have ht0 : t ≠ 0 := by
    intro h
    have hz := congrArg Fin.val h
    change i.val - 1 = 0 at hz
    omega
  have he : laurentRow x (m + 2 - i.val + 1) = firstRaised x t := by
    funext j
    simp only [firstRaised, Matrix.updateRow_ne ht0]
    change powerDifference _ (x j) = powerDifference _ (x j)
    congr 1
    dsimp [t]
    have := i.isLt
    omega
  rw [he]
  exact det_updateRow_eq_zero ht

theorem quadratic_alternant_sum {m : ℕ} (x : Fin (m + 2) → Kˣ) :
    (characterAlternant (rowTwoSignature (m + 1)) x).det +
      (characterAlternant (columnTwoSignature m) x).det + (weylDenominator x).det =
        (∑ j, spectralCoordinate x j) ^ 2 * (weylDenominator x).det := by
  let A := firstRaised x
  have h0 : (A.updateRow 0 (fun j => spectralCoordinate x j * A 0 j)).det =
      (characterAlternant (rowTwoSignature (m + 1)) x).det + (weylDenominator x).det := by
    have he : (fun j => spectralCoordinate x j * A 0 j) =
        laurentRow x (m + 4) + laurentRow x (m + 2) := by
      funext j
      simpa [A, firstRaised, laurentRow, spectralCoordinate, Nat.add_assoc] using
        powerDifference_spectral (m + 2) (x j)
    rw [he, det_updateRow_add]
    congr 1
    · rw [rowTwo_alternant_matrix]
      simp [A, firstRaised]
    · have heq : A.updateRow 0 (laurentRow x (m + 2)) = weylDenominator x := by
        ext i j
        by_cases hi : i = 0
        · subst i; simp [A, firstRaised, laurentRow, weylDenominator, powerDifference]
        · simp [A, firstRaised, hi]
      rw [heq]
  have hrest (i : Fin (m + 1)) :
      (A.updateRow i.succ (fun j => spectralCoordinate x j * A i.succ j)).det =
        (A.updateRow i.succ (laurentRow x (m + 2 - i.succ.val + 1))).det := by
    have he : (fun j => spectralCoordinate x j * A i.succ j) =
        laurentRow x (m + 2 - i.succ.val + 1) + laurentRow x (m + 2 - i.succ.val - 1) := by
      funext j
      have ha : m + 2 - i.succ.val - 1 + 1 = m + 2 - i.succ.val := by have := i.isLt; simp only [Fin.val_succ]; omega
      have hb : m + 2 - i.succ.val - 1 + 2 = m + 2 - i.succ.val + 1 := by have := i.isLt; simp only [Fin.val_succ]; omega
      simpa only [A, firstRaised, Matrix.updateRow_ne (Fin.succ_ne_zero i),
        weylDenominator, Matrix.of_apply, laurentRow, spectralCoordinate, Pi.add_apply,
        powerDifference, ha, hb] using powerDifference_spectral (m + 2 - i.succ.val - 1) (x j)
    rw [he, det_updateRow_add, firstRaised_lower_zero x i.succ, add_zero]
  have hs := sum_det_updateRow_mul A (spectralCoordinate x)
  rw [Fin.sum_univ_succ, h0] at hs
  simp_rw [hrest] at hs
  rw [Fin.sum_univ_succ] at hs
  have h1 : (A.updateRow (0 : Fin (m + 1)).succ
      (laurentRow x (m + 2 - (0 : Fin (m + 1)).succ.val + 1))).det =
        (characterAlternant (columnTwoSignature m) x).det := by
    rw [columnTwo_alternant_matrix]
    rfl
  rw [h1] at hs
  have hz : (∑ i : Fin m, (A.updateRow i.succ.succ
      (laurentRow x (m + 2 - i.succ.succ.val + 1))).det) = 0 := by
    apply sum_eq_zero
    intro i _
    exact firstRaised_raise_zero x i.succ.succ (by simp only [Fin.val_succ]; omega)
  rw [hz, add_zero] at hs
  have hA : A.det = (∑ j, spectralCoordinate x j) * (weylDenominator x).det := by
    rw [show A = characterAlternant (firstFundamentalSignature (m + 1)) x from firstRaised_eq x,
      firstFundamental_alternant]
  rw [hA] at hs
  linear_combination hs

end BaileyKeating.TypeC
