module

public import ExchangeableArrays.HankelAppendixB
public import ExchangeableArrays.HankelAppendixMatrices

/-! The actions of the four lower-shift matrices in Proposition 4.11. -/

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace ExchangeableArrays.HankelAppendix

private def lowerHookMatrix (l b : ℕ) (u v : ℕ → ℂ) : Matrix (Fin l) (Fin (l-b)) ℂ :=
  fun i j =>
    if i.val < j.val+b then (-1 : ℂ)^(i.val+j.val)*u j.val /
      (((j.val+b : ℕ) : ℂ)*((j.val+b+1 : ℕ) : ℂ))
    else if i.val = j.val+b then (-1 : ℂ)^b*v j.val/((i.val+1 : ℕ) : ℂ)
    else 0

private theorem lowerHookMatrix_mulVec (n b : ℕ) (hb : 0 < b) (hbn : b ≤ n)
    (u v x : ℕ → ℂ) (i : Fin (n+1)) :
    ((lowerHookMatrix (n+1) b u v).mulVec fun j => x j.val) i =
      (-1 : ℂ)^i.val * ((if b ≤ i.val then
        v (i.val-b)*((-1 : ℂ)^(i.val-b)*x (i.val-b))/((i.val+1 : ℕ) : ℂ) else 0) +
        ∑ j ∈ Ico (max i.val (b-1)) n,
          u (j+1-b)*((-1 : ℂ)^(j+1-b)*x (j+1-b))/(((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ))) := by
  let d (j : ℕ) := v j*((-1 : ℂ)^j*x j)/((i.val+1 : ℕ) : ℂ)
  let a (j : ℕ) := u j*((-1 : ℂ)^j*x j)/(((j+b : ℕ) : ℂ)*((j+b+1 : ℕ) : ℂ))
  let row (j : ℕ) := (if i.val = j+b then d j else 0) + (if i.val < j+b then a j else 0)
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  have hRow (j : Fin (n+1-b)) :
      lowerHookMatrix (n+1) b u v i j * x j.val = (-1 : ℂ)^i.val * row j.val := by
    by_cases hu : i.val < j.val+b
    · have hd : i.val ≠ j.val+b := by omega
      simp only [lowerHookMatrix, row, ite_eq_left hu, ite_eq_right hd, zero_add, a, pow_add]
      ring
    · by_cases hd : i.val = j.val+b
      · simp only [lowerHookMatrix, row, ite_eq_right hu, ite_eq_left hd, add_zero, d]
        have hsign : (-1 : ℂ)^i.val * (-1 : ℂ)^j.val = (-1 : ℂ)^b := by
          rw [hd, Nat.add_comm j.val b, pow_add, mul_assoc, ← mul_pow]
          simp
        linear_combination (v j.val * x j.val / ((i.val+1 : ℕ) : ℂ)) * (-hsign)
      · simp [lowerHookMatrix, row, hu, hd]
  have hDiagonal : (∑ j ∈ range (n+1-b), if i.val = j+b then d j else 0) =
      if b ≤ i.val then d (i.val-b) else 0 := by
    by_cases hp : b ≤ i.val
    · rw [ite_eq_left hp, sum_eq_single (i.val-b)]
      · rw [ite_eq_left (by omega)]
      · intro j _ hj
        rw [ite_eq_right (by omega)]
      · intro hn
        have hmem : i.val-b ∈ range (n+1-b) := mem_range.mpr (by omega)
        exact (hn hmem).elim
    · rw [ite_eq_right hp]
      exact sum_eq_zero fun j _ => ite_eq_right (by omega)
  have hUpper : (∑ j ∈ range (n+1-b), if i.val < j+b then a j else 0) =
      ∑ j ∈ Ico (max i.val (b-1)) n,
        u (j+1-b)*((-1 : ℂ)^(j+1-b)*x (j+1-b))/(((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ)) := by
    let lo := max i.val (b-1)-(b-1)
    have hSet : (range (n+1-b)).filter (fun j => i.val < j+b) = Ico lo (n+1-b) := by
      ext j
      simp only [mem_filter, mem_range, mem_Ico, lo]
      omega
    have hlo : lo+(b-1) = max i.val (b-1) := Nat.sub_add_cancel (le_max_right _ _)
    have hhi : (n+1-b)+(b-1) = n := by omega
    have hshift := sum_Ico_add' (fun j : ℕ =>
      u (j+1-b)*((-1 : ℂ)^(j+1-b)*x (j+1-b))/(((j+1 : ℕ) : ℂ)*((j+2 : ℕ) : ℂ)))
      lo (n+1-b) (b-1)
    rw [hlo, hhi] at hshift
    rw [← sum_filter, hSet, ← hshift]
    apply sum_congr rfl
    intro j _
    simp only [a]
    have h₀ : j+(b-1)+1-b = j := by omega
    have h₁ : j+(b-1)+1 = j+b := by omega
    have h₂ : j+(b-1)+2 = j+b+1 := by omega
    rw [h₀, h₁, h₂]
  rw [Matrix.mulVec, dotProduct]
  simp_rw [hRow, ← mul_sum]
  rw [Fin.sum_univ_eq_sum_range row]
  dsimp only [row]
  rw [sum_add_distrib, hDiagonal, hUpper]

private theorem B_mulVec_lower_eq (n b : ℕ) (hb : 0 < b) (hbn : b ≤ n)
    (w a x : ℕ → ℂ) :
    (B (n+1)).mulVec (lowerSignedHookCombination (n+1) b
      (fun q => a q*((-1 : ℂ)^q*x q)) (fun q => w q*((-1 : ℂ)^q*x q))) =
    (lowerHookMatrix (n+1) b (fun q => (b : ℂ)*w q+a q)
      (fun q => ((q+1 : ℕ) : ℂ)*w q-a q)).mulVec (fun j => x j.val) := by
  funext i
  rw [B_mulVec_lowerSignedHookCombination n b hb hbn,
    lowerHookMatrix_mulVec n b hb hbn]
  simp only [sub_mul, add_mul, mul_assoc]

private theorem entrySign_eq (i : Fin n) (j : Fin m) :
    entrySign i j = (-1 : ℂ)^(i.val+j.val) := by
  rw [entrySign, oneBased, oneBased, show i.val+1+(j.val+1) = i.val+j.val+2 by omega, pow_add]
  norm_num

/-- The lower shift by one uses the exact Appendix matrix `Q₁`. -/
theorem B_mulVec_delayed_one (n : ℕ) (hn : 0 < n) (x : ℕ → ℂ) :
    (B (n+1)).mulVec (delayedSignedHookCombination (n+1) 1 0 (fun q => (-1 : ℂ)^q*x q)) =
      (Q1 (n+1)).mulVec (fun j => x j.val) := by
  have h := B_mulVec_lower_eq n 1 (by decide) hn (fun _ => 1) (fun _ => 0) x
  simp only [Nat.cast_one, one_mul, zero_mul, add_zero, sub_zero] at h
  rw [delayedSignedHookCombination]
  simp only [zero_mul]
  rw [h]
  congr 1
  ext i j
  have hle : oneBased i ≤ oneBased j ↔ i.val < j.val+1 := by unfold oneBased; omega
  have heq : oneBased j + 1 = oneBased i ↔ i.val = j.val+1 := by unfold oneBased; omega
  simp only [Q1, lowerHookMatrix, hle, heq, entrySign_eq]
  by_cases hu : i.val < j.val+1
  · simp only [ite_eq_left hu, oneBased, mul_one]
    push_cast
    rfl
  · by_cases hd : i.val = j.val+1
    · simp only [ite_eq_right hu, ite_eq_left hd, oneBased, pow_one]
      rw [hd]
      push_cast
      ring
    · simp only [ite_eq_right hu, ite_eq_right hd]

/-- The lower shift by two uses the exact Appendix matrix `Q̂₂`. -/
theorem B_mulVec_delayed_two (n : ℕ) (hn : 2 ≤ n) (N : ℂ) (x : ℕ → ℂ) :
    (B (n+1)).mulVec (delayedSignedHookCombination (n+1) 2 N (fun q => (-1 : ℂ)^q*x q)) =
      (hatQ2 (n+1) N).mulVec (fun j => x j.val) := by
  have h := B_mulVec_lower_eq n 2 (by decide) hn (fun _ => 1) (fun _ => N) x
  simp only [Nat.cast_ofNat, one_mul, mul_one] at h
  rw [delayedSignedHookCombination, h]
  congr 1
  ext i j
  have hle : oneBased i ≤ oneBased j+1 ↔ i.val < j.val+2 := by unfold oneBased; omega
  have heq : oneBased j+2 = oneBased i ↔ i.val = j.val+2 := by unfold oneBased; omega
  simp only [hatQ2, lowerHookMatrix, hle, heq, entrySign_eq]
  by_cases hu : i.val < j.val+2
  · simp only [ite_eq_left hu, oneBased]
    push_cast
    ring
  · by_cases hd : i.val = j.val+2
    · simp only [ite_eq_right hu, ite_eq_left hd, oneBased]
      rw [hd]
      push_cast
      ring
    · simp only [ite_eq_right hu, ite_eq_right hd]

/-- The weight of the hook with `q+1` rows in the empty-partition trace. -/
def lowerHookWeight (L : ℕ) (N : ℂ) (q : ℕ) : ℂ :=
  2*N-2*((q+1 : ℕ) : ℂ)+(L : ℂ)

/-- The lower-shift weighted combination with the indicated zero-shift coefficient. -/
def weightedLowerShiftCombination (l b : ℕ) (N A : ℂ) (x : ℕ → ℂ) : Fin l → ℂ :=
  lowerSignedHookCombination l b
    (fun q => (A+(q : ℂ)*((l-b : ℕ)-(q : ℂ)-1))*((-1 : ℂ)^q*x q))
    (fun q => lowerHookWeight (l-b) N q*((-1 : ℂ)^q*x q))

/-- The weighted lower shift by one uses the exact Appendix matrix `Q̃₁`. -/
theorem B_mulVec_weightedLower_one (n : ℕ) (hn : 0 < n) (N : ℂ) (x : ℕ → ℂ) :
    (B (n+1)).mulVec (weightedLowerShiftCombination (n+1) 1 N 0 x) =
      (tildeQ1 (n+1) N).mulVec (fun j => x j.val) := by
  rw [weightedLowerShiftCombination, B_mulVec_lower_eq n 1 (by decide) hn]
  congr 1
  ext i j
  have hle : oneBased i ≤ oneBased j ↔ i.val < j.val+1 := by unfold oneBased; omega
  have heq : oneBased j + 1 = oneBased i ↔ i.val = j.val+1 := by unfold oneBased; omega
  simp only [tildeQ1, lowerHookMatrix, hle, heq, entrySign_eq, lowerHookWeight,
    Nat.add_sub_cancel, Nat.cast_one, one_mul, zero_add]
  by_cases hu : i.val < j.val+1
  · simp only [ite_eq_left hu, oneBased]
    push_cast
    have h₁ : (j.val : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j.val
    have h₂ : (j.val : ℂ)+2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (j.val+1)
    field_simp [h₁,h₂]
    ring
  · by_cases hd : i.val = j.val+1
    · simp only [ite_eq_right hu, ite_eq_left hd, oneBased, pow_one]
      rw [hd]
      push_cast
      ring
    · simp only [ite_eq_right hu, ite_eq_right hd]

/-- The weighted lower shift by two uses the exact Appendix matrix `Q̃₂`. -/
theorem B_mulVec_weightedLower_two (n : ℕ) (hn : 2 ≤ n) (N : ℂ) (x : ℕ → ℂ) :
    (B (n+1)).mulVec
      (weightedLowerShiftCombination (n+1) 2 N (N*(N-1)+(((n+1-2 : ℕ)) : ℂ)) x) =
      (tildeQ2 (n+1) N).mulVec (fun j => x j.val) := by
  rw [weightedLowerShiftCombination, B_mulVec_lower_eq n 2 (by decide) hn]
  congr 1
  ext i j
  have hle : oneBased i ≤ oneBased j+1 ↔ i.val < j.val+2 := by unfold oneBased; omega
  have heq : oneBased j+2 = oneBased i ↔ i.val = j.val+2 := by unfold oneBased; omega
  have hL : ((n+1-2 : ℕ) : ℂ) = (n : ℂ)-1 := by
    rw [Nat.cast_sub (show 2 ≤ n+1 by omega)]
    push_cast
    ring
  simp only [tildeQ2, lowerHookMatrix, hle, heq, entrySign_eq, lowerHookWeight, hL]
  by_cases hu : i.val < j.val+2
  · simp only [ite_eq_left hu, oneBased]
    push_cast
    ring
  · by_cases hd : i.val = j.val+2
    · simp only [ite_eq_right hu, ite_eq_left hd, oneBased]
      rw [hd]
      push_cast
      ring
    · simp only [ite_eq_right hu, ite_eq_right hd]

end ExchangeableArrays.HankelAppendix
