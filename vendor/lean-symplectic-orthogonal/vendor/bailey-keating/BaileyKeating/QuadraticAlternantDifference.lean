import BaileyKeating.QuadraticAlternants

/-! # The second-power weighted alternant identity -/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset

variable {K : Type*} [Field K]

def secondPowerSum {r : ℕ} (x : Fin r → Kˣ) : K :=
  ∑ j, ((x j : K) ^ 2 + ((x j : K)⁻¹) ^ 2)

theorem powerDifference_two_step (a : ℕ) (x : Kˣ) :
    ((x : K) ^ 2 + ((x : K)⁻¹) ^ 2) * powerDifference (a + 2) x =
      powerDifference (a + 4) x + powerDifference a x := by
  unfold powerDifference
  simp only [pow_succ]
  field_simp
  ring

theorem powerDifference_two_one (x : Kˣ) :
    ((x : K) ^ 2 + ((x : K)⁻¹) ^ 2) * powerDifference 1 x =
      powerDifference 3 x - powerDifference 1 x := by
  unfold powerDifference
  field_simp
  ring

theorem denominator_raise_two_zero {m : ℕ} (x : Fin (m + 2) → Kˣ)
    (i : Fin (m + 2)) (hi : 2 ≤ i.val) :
    ((weylDenominator x).updateRow i (laurentRow x (m + 2 - i.val + 2))).det = 0 := by
  let t : Fin (m + 2) := ⟨i.val - 2, by have := i.isLt; omega⟩
  have ht : t ≠ i := by intro h; have := congrArg Fin.val h; dsimp [t] at this; omega
  have he : laurentRow x (m + 2 - i.val + 2) = weylDenominator x t := by
    funext j
    change powerDifference _ (x j) = powerDifference _ (x j)
    congr 1
    dsimp [t]
    have := i.isLt
    omega
  rw [he]
  exact det_updateRow_eq_zero ht

theorem denominator_lower_two_zero {m : ℕ} (x : Fin (m + 2) → Kˣ)
    (i : Fin (m + 1)) :
    ((weylDenominator x).updateRow i.castSucc
      (laurentRow x (m + 2 - i.castSucc.val - 2))).det = 0 := by
  by_cases hi : i.val < m
  · let t : Fin (m + 2) := ⟨i.val + 2, by omega⟩
    have ht : t ≠ i.castSucc := by
      intro h
      have := congrArg Fin.val h
      dsimp [t] at this
      omega
    have he : laurentRow x (m + 2 - i.castSucc.val - 2) = weylDenominator x t := by
      funext j
      change powerDifference _ (x j) = powerDifference _ (x j)
      congr 1
    rw [he]
    exact det_updateRow_eq_zero ht
  · have hn : m + 2 - i.val - 2 = 0 := by have := i.isLt; omega
    have he : laurentRow x (m + 2 - i.castSucc.val - 2) = 0 := by
      funext j
      change powerDifference (m + 2 - i.val - 2) (x j) = 0
      rw [hn, powerDifference_zero]
    rw [he]
    exact det_eq_zero_of_row_eq_zero i.castSucc (by simp)

theorem denominator_raise_two_one {m : ℕ} (x : Fin (m + 2) → Kˣ) :
    ((weylDenominator x).updateRow 1 (laurentRow x (m + 3))).det =
      -(characterAlternant (columnTwoSignature m) x).det := by
  have he : (weylDenominator x).updateRow 1 (laurentRow x (m + 3)) =
      (characterAlternant (columnTwoSignature m) x).submatrix
        (Equiv.swap (0 : Fin (m + 2)) 1) id := by
    rw [columnTwo_alternant_matrix]
    ext i j
    by_cases h0 : i = 0
    · subst i
      simp [firstRaised, laurentRow, powerDifference, weylDenominator]
    · by_cases h1 : i = 1
      · subst i
        simp [firstRaised, laurentRow]
      · simp [firstRaised, Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, h0, h1]
  have hne : (0 : Fin (m + 2)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [he, Matrix.det_permute, Equiv.Perm.sign_swap hne]
  simp

def lowerTwoRow {m : ℕ} (x : Fin (m + 2) → Kˣ) (i : Fin (m + 2)) : Fin (m + 2) → K :=
  if i = Fin.last (m + 1) then -weylDenominator x i else laurentRow x (m + 2 - i.val - 2)

theorem denominator_two_row {m : ℕ} (x : Fin (m + 2) → Kˣ) (i : Fin (m + 2)) :
    (fun j => ((x j : K) ^ 2 + ((x j : K)⁻¹) ^ 2) * weylDenominator x i j) =
      laurentRow x (m + 2 - i.val + 2) + lowerTwoRow x i := by
  by_cases hi : i = Fin.last (m + 1)
  · subst i
    funext j
    simpa [lowerTwoRow, laurentRow, weylDenominator, powerDifference, Pi.add_apply,
      sub_eq_add_neg] using powerDifference_two_one (x j)
  · have hip : i.val < m + 1 := by
      have hn : i.val ≠ m + 1 := by intro h; exact hi (Fin.ext (by simpa using h))
      have := i.isLt
      omega
    have ha : m + 2 - i.val - 2 + 2 = m + 2 - i.val := by omega
    have hb : m + 2 - i.val - 2 + 4 = m + 2 - i.val + 2 := by omega
    funext j
    simpa only [lowerTwoRow, if_neg hi, laurentRow, weylDenominator, Matrix.of_apply,
      Pi.add_apply, powerDifference, ha, hb] using
      powerDifference_two_step (m + 2 - i.val - 2) (x j)

theorem quadratic_alternant_difference {m : ℕ} (x : Fin (m + 2) → Kˣ) :
    (characterAlternant (rowTwoSignature (m + 1)) x).det -
      (characterAlternant (columnTwoSignature m) x).det - (weylDenominator x).det =
        secondPowerSum x * (weylDenominator x).det := by
  have hs := sum_det_updateRow_mul (weylDenominator x)
    (fun j => (x j : K) ^ 2 + ((x j : K)⁻¹) ^ 2)
  simp_rw [denominator_two_row, det_updateRow_add] at hs
  rw [sum_add_distrib] at hs
  have hup : (∑ i, ((weylDenominator x).updateRow i
      (laurentRow x (m + 2 - i.val + 2))).det) =
      (characterAlternant (rowTwoSignature (m + 1)) x).det -
        (characterAlternant (columnTwoSignature m) x).det := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : ((weylDenominator x).updateRow 0
      (laurentRow x (m + 2 - (0 : Fin (m + 2)).val + 2))).det =
        (characterAlternant (rowTwoSignature (m + 1)) x).det := by
      rw [rowTwo_alternant_matrix]
      rfl
    have h1 : ((weylDenominator x).updateRow (0 : Fin (m + 1)).succ
      (laurentRow x (m + 2 - (0 : Fin (m + 1)).succ.val + 2))).det =
        -(characterAlternant (columnTwoSignature m) x).det := by
      exact denominator_raise_two_one x
    rw [h0, h1]
    have hz : (∑ i : Fin m, ((weylDenominator x).updateRow i.succ.succ
      (laurentRow x (m + 2 - i.succ.succ.val + 2))).det) = 0 := by
      apply sum_eq_zero
      intro i _
      exact denominator_raise_two_zero x i.succ.succ (by simp only [Fin.val_succ]; omega)
    rw [hz]
    ring
  have hdown : (∑ i, ((weylDenominator x).updateRow i (lowerTwoRow x i)).det) =
      -(weylDenominator x).det := by
    rw [Fin.sum_univ_castSucc]
    have hz : (∑ i : Fin (m + 1), ((weylDenominator x).updateRow i.castSucc
      (lowerTwoRow x i.castSucc)).det) = 0 := by
      apply sum_eq_zero
      intro i _
      simp only [lowerTwoRow, Fin.castSucc_ne_last, if_false]
      exact denominator_lower_two_zero x i
    rw [hz, zero_add]
    simp only [lowerTwoRow, if_true]
    rw [show -(weylDenominator x (Fin.last (m + 1))) =
      (-1 : K) • weylDenominator x (Fin.last (m + 1)) from (neg_one_smul K _).symm,
      det_updateRow_smul, Matrix.updateRow_eq_self, neg_one_mul]
  rw [hup, hdown] at hs
  simpa only [secondPowerSum, sub_eq_add_neg] using hs

end BaileyKeating.TypeC
