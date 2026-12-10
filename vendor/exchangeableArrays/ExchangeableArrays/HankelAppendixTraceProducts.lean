import ExchangeableArrays.HankelAppendixLowerMatrices
import ExchangeableArrays.HankelHookAlternatingTranslations

/-! The higher-shift Appendix product on the actual trace vector from Proposition 4.11. -/

open Finset Matrix
open scoped BigOperators

namespace ExchangeableArrays.HankelAppendix

noncomputable section

/-- The actual vector `R′ₘ` from the proof of Proposition 4.11, with `r=m-2`. -/
def RPrime (ψ : ℕ → ℂ) (N l r : ℕ) (j : Fin l) : ℂ :=
  if hlast : j.val + 1 = l then
    shiftedHankelTrace ψ N emptyHankelPartition (l + r)
  else
    let b := j.val + 1 + r
    ∑ h ∈ Icc 1 b, if hh : h ≤ b then
      (-1 : ℂ)^(h + r) * hankelHookTrace ψ N (l + r - h)
        ⟨b - h, by have := j.isLt; dsimp [b]; omega⟩ h
    else 0

/-- Signed hook determinant data padded by zero past the hook size. -/
def signedHookDetData (ψ : ℕ → ℂ) (N l i : ℕ) : ℂ :=
  if hi : i < l then (-1 : ℂ)^i * hankelHookDet ψ N l ⟨i, hi⟩ else 0

/-- Hook determinant data padded by zero beyond the hook size. -/
def hookDetData (ψ : ℕ → ℂ) (N l i : ℕ) : ℂ :=
  if hi : i < l then hankelHookDet ψ N l ⟨i, hi⟩ else 0

@[simp] theorem hookDetData_fin (ψ : ℕ → ℂ) (N l : ℕ) (i : Fin l) :
    hookDetData ψ N l i.val = hankelHookDet ψ N l i :=
  dite_eq_left i.isLt

theorem signedHookDetData_eq (ψ : ℕ → ℂ) (N l : ℕ) :
    signedHookDetData ψ N l = fun i => (-1 : ℂ)^i * hookDetData ψ N l i := by
  funext i
  by_cases hi : i < l <;> simp [signedHookDetData, hookDetData, hi]

private theorem neg_one_pow_sq (k : ℕ) : (-1 : ℂ)^k * (-1 : ℂ)^k = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

private theorem signedHookDetData_cancel (ψ : ℕ → ℂ) (N l : ℕ) (j : Fin l) :
    (-1 : ℂ)^j.val * signedHookDetData ψ N l j.val = hankelHookDet ψ N l j := by
  rw [signedHookDetData, dite_eq_left j.isLt, ← mul_assoc, neg_one_pow_sq, one_mul]

private theorem empty_trace_eq_prefix (ψ : ℕ → ℂ) (N l : ℕ) (hl : 0 < l) :
    shiftedHankelTrace ψ N emptyHankelPartition l =
      hookPrefixSum (signedHookDetData ψ N l) l := by
  rw [shiftedHankelTrace_empty_eq_hook_sum ψ N l hl, hookPrefixSum, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [signedHookDetData, dite_eq_left i.isLt]

private theorem sum_signedHooks_eq_prefix (ψ : ℕ → ℂ) (N l : ℕ) (j : Fin l) :
    (∑ h ∈ Icc 1 j.val, (-1 : ℂ)^h *
      hankelHookDet ψ N l ⟨j.val - h, (Nat.sub_le _ _).trans_lt j.isLt⟩) =
      (-1 : ℂ)^j.val * hookPrefixSum (signedHookDetData ψ N l) j.val := by
  rw [hookPrefixSum, Finset.mul_sum]
  refine Finset.sum_bij' (fun h _ => j.val - h) (fun q _ => j.val - q)
    ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_Icc] at hh
    simp only [mem_range]
    omega
  · intro q hq
    simp only [mem_range] at hq
    simp only [mem_Icc]
    omega
  · intro h hh
    simp only [mem_Icc] at hh
    omega
  · intro q hq
    simp only [mem_range] at hq
    omega
  · intro h hh
    have hhle := (mem_Icc.mp hh).2
    have hj : j.val - h < l := (Nat.sub_le _ _).trans_lt j.isLt
    have hsign : (-1 : ℂ)^j.val = (-1 : ℂ)^h * (-1 : ℂ)^(j.val - h) := by
      rw [← pow_add, Nat.add_sub_of_le hhle]
    rw [signedHookDetData, dite_eq_left hj, hsign]
    rw [mul_assoc, ← mul_assoc ((-1 : ℂ)^(j.val - h)), neg_one_pow_sq, one_mul]

private theorem hankelHookTrace_alternating_eq_prefix (ψ : ℕ → ℂ) (N l : ℕ) (j : Fin l) :
    (∑ h ∈ Icc 1 j.val, if hh : h ≤ j.val then
      (-1 : ℂ)^h *
        hankelHookTrace ψ N (l - h) ⟨j.val - h, by have := j.isLt; omega⟩ h
      else 0) =
      (-1 : ℂ)^j.val * hookPrefixDifference (signedHookDetData ψ N l) j.val := by
  rw [hankelHookTrace_alternating, sum_signedHooks_eq_prefix, hookPrefixDifference, mul_sub,
    mul_left_comm ((-1 : ℂ)^j.val), signedHookDetData_cancel]

/-- Rewriting the actual translated determinants by Theorem 15 gives the selected
rows of the larger inverse used in the Appendix product. -/
theorem RPrime_eq_shiftedSignedHookCombination (ψ : ℕ → ℂ) (N l r : ℕ) :
    RPrime ψ N l r = shiftedSignedHookCombination l r (signedHookDetData ψ N (l + r)) := by
  funext j
  by_cases hl : j.val + 1 = l
  · rw [RPrime, dite_eq_left hl, shiftedSignedHookCombination, ite_eq_left hl,
      empty_trace_eq_prefix ψ N (l + r) (by omega)]
  · let b : Fin (l + r) := ⟨j.val + 1 + r, by have := j.isLt; omega⟩
    rw [RPrime, dite_eq_right hl, shiftedSignedHookCombination, ite_eq_right hl]
    change (∑ h ∈ Icc 1 b.val, if hh : h ≤ b.val then
        (-1 : ℂ)^(h + r) * hankelHookTrace ψ N (l + r - h)
          ⟨b.val - h, by have := b.isLt; omega⟩ h else 0) =
      (-1 : ℂ)^(j.val + 1) * hookPrefixDifference (signedHookDetData ψ N (l+r)) b.val
    have hfactor :
        (∑ h ∈ Icc 1 b.val, if hh : h ≤ b.val then
          (-1 : ℂ)^(h+r) * hankelHookTrace ψ N (l + r - h)
            ⟨b.val - h, by have := b.isLt; omega⟩ h else 0) =
        (-1 : ℂ)^r * ∑ h ∈ Icc 1 b.val, if hh : h ≤ b.val then
          (-1 : ℂ)^h * hankelHookTrace ψ N (l + r - h)
            ⟨b.val - h, by have := b.isLt; omega⟩ h else 0 := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro h hh
      rw [dite_eq_left (mem_Icc.mp hh).2, dite_eq_left (mem_Icc.mp hh).2, pow_add]
      ring
    rw [hfactor, hankelHookTrace_alternating_eq_prefix ψ N (l + r) b]
    have hsign : (-1 : ℂ)^r * (-1 : ℂ)^b.val = (-1 : ℂ)^(j.val + 1) := by
      change (-1 : ℂ)^r * (-1 : ℂ)^(j.val + 1 + r) = _
      rw [pow_add, mul_left_comm, neg_one_pow_sq, mul_one]
    rw [← mul_assoc, hsign]

/-- The product with the actual `R′ₘ` has sign `(-1)^r=(-1)^m`, as in
the statement of Proposition 4.11. -/
theorem B_mulVec_RPrime_eq_higherQ (ψ : ℕ → ℂ) (N l r : ℕ) :
    (B l).mulVec (RPrime ψ N l r) =
      (-1 : ℂ)^r • (higherQ l r).mulVec (hankelHookDet ψ N (l + r)) := by
  rw [RPrime_eq_shiftedSignedHookCombination, B_mulVec_shiftedSignedHookCombination_eq_higherQ]
  have h : (fun j : Fin (l + r) => (-1 : ℂ)^j.val * signedHookDetData ψ N (l+r) j.val) =
      hankelHookDet ψ N (l+r) := by
    funext j
    exact signedHookDetData_cancel ψ N (l+r) j
  rw [h]

/-- The lower trace vector with a nonnegative translation delay. -/
def lowerTraceVector (ψ : ℕ → ℂ) (N l d : ℕ) (j : Fin l) : ℂ :=
  if hlast : j.val + 1 = l then
    shiftedHankelTrace ψ N emptyHankelPartition (l - d)
  else
    ∑ h ∈ Icc 2 (j.val + 1), if hh : h ≤ j.val + 1 then
      (-1 : ℂ)^h * hankelHookTrace ψ N (l - h)
        ⟨j.val + 1 - h, by have := j.isLt; omega⟩ (h - d)
    else 0

/-- The unweighted vector `R₁` from the proof of Proposition 4.11. -/
def R1 (ψ : ℕ → ℂ) (N l : ℕ) : Fin l → ℂ := lowerTraceVector ψ N l 1

/-- The unweighted vector `R₂` from the proof of Proposition 4.11. -/
def R2 (ψ : ℕ → ℂ) (N l : ℕ) : Fin l → ℂ := lowerTraceVector ψ N l 2

private theorem sum_Icc_translate (f : ℕ → ℂ) (a b d : ℕ) :
    (∑ h ∈ Icc (a + d) (b + d), f h) = ∑ e ∈ Icc a b, f (e + d) := by
  simp only [← Finset.Ico_add_one_right_eq_Icc]
  rw [show b + d + 1 = b + 1 + d by omega, ← Finset.sum_Ico_add']

private theorem hankelHookTrace_congr (ψ : ℕ → ℂ) (N : ℕ) {l l' h h' : ℕ}
    {i : Fin l} {i' : Fin l'} (hl : l = l') (hi : i.val = i'.val) (hh : h = h') :
    hankelHookTrace ψ N l i h = hankelHookTrace ψ N l' i' h' := by
  subst l'
  subst h'
  rw [Fin.ext hi]

private theorem lowerTraceVector_reindex (ψ : ℕ → ℂ) (N l d : ℕ)
    (j : Fin l) (hd : d ≤ 2) (hdj : d ≤ j.val + 1) (hj : j.val + 1 < l) :
    lowerTraceVector ψ N l d j =
      (-1 : ℂ)^d *
        ∑ e ∈ Icc (2 - d) (j.val + 1 - d), if he : e ≤ j.val + 1 - d then
          (-1 : ℂ)^e * hankelHookTrace ψ N (l - d - e)
            ⟨j.val + 1 - d - e, by omega⟩ e
        else 0 := by
  rw [lowerTraceVector, dite_eq_right (by omega),
    show Icc 2 (j.val + 1) = Icc ((2 - d) + d) ((j.val + 1 - d) + d) by
      rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel hdj],
    sum_Icc_translate, Finset.mul_sum]
  apply sum_congr rfl
  intro e he
  have he₁ := (mem_Icc.mp he).2
  have he₂ : e + d ≤ j.val + 1 := by omega
  rw [dite_eq_left he₂, dite_eq_left he₁]
  have htrace : hankelHookTrace ψ N (l - (e + d))
      ⟨j.val + 1 - (e + d), by omega⟩ (e + d - d) =
      hankelHookTrace ψ N (l - d - e) ⟨j.val + 1 - d - e, by omega⟩ e :=
    hankelHookTrace_congr ψ N (by omega) (by dsimp; omega) (by omega)
  rw [htrace, pow_add]
  ring

/-- The literal unweighted `R₁` is the delay-one signed prefix combination. -/
theorem R1_eq_delayedSignedHookCombination (ψ : ℕ → ℂ) (N l : ℕ) (hl : 2 ≤ l) :
    R1 ψ N l = delayedSignedHookCombination l 1 0 (signedHookDetData ψ N (l - 1)) := by
  funext j
  by_cases hlast : j.val + 1 = l
  · rw [R1, lowerTraceVector, dite_eq_left hlast, delayedSignedHookCombination, lowerSignedHookCombination, ite_eq_left hlast,
      empty_trace_eq_prefix ψ N (l - 1) (by omega)]
  · let i : Fin (l - 1) := ⟨j.val, by have := j.isLt; omega⟩
    rw [R1, lowerTraceVector_reindex ψ N l 1 j (by decide) (by omega) (by have := j.isLt; omega)]
    simp only [Nat.reduceSub, Nat.add_sub_cancel, pow_one]
    rw [hankelHookTrace_alternating_eq_prefix ψ N (l - 1) i]
    simp only [delayedSignedHookCombination, lowerSignedHookCombination, ite_eq_right hlast, delayedHookDifference,
      show 1 ≤ j.val + 1 by omega, ite_true, Nat.add_sub_cancel, zero_mul, add_zero, pow_succ]
    change (-1 : ℂ) * ((-1 : ℂ)^j.val * hookPrefixDifference _ _) = _
    ring

/-- The literal unweighted `R₂` is the delay-two prefix combination with a
zero-shift term weighted by the rank. -/
theorem R2_eq_delayedSignedHookCombination (ψ : ℕ → ℂ) (N l : ℕ) (hl : 3 ≤ l) :
    R2 ψ N l = delayedSignedHookCombination l 2 (N : ℂ) (signedHookDetData ψ N (l - 2)) := by
  funext j
  by_cases hlast : j.val + 1 = l
  · rw [R2, lowerTraceVector, dite_eq_left hlast, delayedSignedHookCombination, lowerSignedHookCombination, ite_eq_left hlast,
      empty_trace_eq_prefix ψ N (l - 2) (by omega)]
  · by_cases hj : 2 ≤ j.val + 1
    · let i : Fin (l - 2) := ⟨j.val + 1 - 2, by have := j.isLt; omega⟩
      rw [R2, lowerTraceVector_reindex ψ N l 2 j le_rfl hj (by have := j.isLt; omega)]
      have hset : Icc (2 - 2) (j.val + 1 - 2) = insert 0 (Icc 1 i.val) := by
        ext e
        simp only [mem_Icc, mem_insert]
        dsimp [i]
        omega
      rw [hset, sum_insert (by simp)]
      simp only [neg_sq, one_pow, one_mul, zero_le, dite_true, pow_zero, Nat.sub_zero]
      rw [hankelHookTrace_alternating_eq_prefix ψ N (l - 2) i, hankelHookTrace_zero,
        delayedSignedHookCombination, lowerSignedHookCombination, ite_eq_right hlast, delayedHookDifference, ite_eq_left hj]
      have hsign : (-1 : ℂ)^(j.val + 1) = (-1 : ℂ)^i.val := by
        rw [show j.val + 1 = i.val + 2 by dsimp [i]; omega, pow_add]
        norm_num
      rw [hsign, mul_add,
        mul_left_comm ((-1 : ℂ)^i.val) (N : ℂ), signedHookDetData_cancel ψ N (l - 2) i]
      exact add_comm _ _
    · rw [R2, lowerTraceVector, dite_eq_right hlast, delayedSignedHookCombination, lowerSignedHookCombination,
        ite_eq_right hlast, delayedHookDifference, ite_eq_right hj, mul_zero]
      rw [Icc_eq_empty_of_lt (by omega), sum_empty]

/-- The actual unweighted `R₁` product in the proof of Proposition 4.11. -/
theorem B_mulVec_R1_eq_Q1 (ψ : ℕ → ℂ) (N l : ℕ) (hl : 2 ≤ l) :
    (B l).mulVec (R1 ψ N l) = (Q1 l).mulVec (hankelHookDet ψ N (l-1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [R1_eq_delayedSignedHookCombination ψ N _ hl, signedHookDetData_eq, B_mulVec_delayed_one _ (by omega)]
  simp only [hookDetData_fin]

/-- The actual unweighted `R₂` product in the proof of Proposition 4.11. -/
theorem B_mulVec_R2_eq_hatQ2 (ψ : ℕ → ℂ) (N l : ℕ) (hl : 3 ≤ l) :
    (B l).mulVec (R2 ψ N l) = (hatQ2 l N).mulVec (hankelHookDet ψ N (l-2)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  rw [R2_eq_delayedSignedHookCombination ψ N _ hl, signedHookDetData_eq, B_mulVec_delayed_two _ (by omega)]
  simp only [hookDetData_fin]

end
end ExchangeableArrays.HankelAppendix
