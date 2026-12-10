import ExchangeableArrays.HankelAppendixLowerMatrices
import ExchangeableArrays.HankelAppendixTraceProducts
import ExchangeableArrays.HankelWeightedHookColumn
import ExchangeableArrays.HankelWeightedHookRow
import ExchangeableArrays.HankelHookVectorRecurrence

/-! The two weighted lower-shift Appendix products on genuine Hankel traces. -/

open Finset Matrix
open scoped BigOperators

namespace ExchangeableArrays
noncomputable section

theorem weightedShiftedHankelTrace_eq_row_add_column {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    weightedShiftedHankelTrace ψ N lam h =
      rowWeightedShiftedHankelTrace ψ N lam h + columnWeightedShiftedHankelTrace ψ N lam h := by
  have hm : weightedShiftedHankelMatrix ψ N lam h =
      rowWeightedShiftedHankelMatrix ψ N lam h + columnWeightedShiftedHankelMatrix ψ N lam h := by
    unfold weightedShiftedHankelMatrix rowWeightedShiftedHankelMatrix columnWeightedShiftedHankelMatrix
    split_ifs
    · ext i j
      simp only [Matrix.of_apply, Matrix.add_apply, shiftedHankelIndex, Nat.cast_add]
      ring
    · simp
  unfold weightedShiftedHankelTrace rowWeightedShiftedHankelTrace columnWeightedShiftedHankelTrace
  rw [hm, Matrix.mul_add, Matrix.trace_add]

private theorem sum_hole_weight (N b : ℕ) :
    (∑ h ∈ Icc 1 b, ((N : ℂ)-1-(b : ℂ)+(h : ℂ))) =
      (b : ℂ)*((N : ℂ)-((b : ℂ)+1)/2) := by
  have hs (b : ℕ) : 2*(∑ h ∈ Icc 1 b, (h : ℂ)) = (b : ℂ)*((b : ℂ)+1) := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      linear_combination ih
  calc
    _ = (b : ℂ)*((N : ℂ)-1-(b : ℂ)) + ∑ h ∈ Icc 1 b, (h : ℂ) := by
      rw [sum_add_distrib]
      simp [sum_const, Nat.card_Icc, nsmul_eq_mul]
      ring
    _ = _ := by linear_combination (1/2 : ℂ)*(hs b)

/-- The full weighted alternating hook identity [69, Proposition 20], obtained
by adding its column and row contributions. -/
theorem weightedShiftedHankelTrace_hook_alternating (ψ : ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (r b : ℕ) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) *
      weightedShiftedHankelTrace ψ N (hookByArmLeg r (b-h) hr) h) =
    (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) *
      HankelAppendix.lowerHookWeight (r+b) (N : ℂ) (b-h) *
        shiftedHankelDet ψ N (hookByArmLeg (r+h) (b-h) (by omega))) +
      (b : ℂ)*(2*(N : ℂ)-(b : ℂ)-1)*shiftedHankelDet ψ N (hookByArmLeg r b hr) := by
  simp_rw [weightedShiftedHankelTrace_eq_row_add_column, mul_add, Finset.sum_add_distrib]
  rw [rowWeightedShiftedHankelTrace_hook_alternating ψ N r b hr,
    columnWeightedShiftedHankelTrace_hook_alternating ψ N hN r b hr]
  have hs :
      (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) * ((N : ℂ)-(b : ℂ)-1+(h : ℂ)) *
        shiftedHankelDet ψ N (hookByArmLeg (r+h) (b-h) (by omega))) +
      (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) * ((N : ℂ)-1+(r : ℂ)+(h : ℂ)) *
        shiftedHankelDet ψ N (hookByArmLeg (r+h) (b-h) (by omega))) =
      ∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) *
        HankelAppendix.lowerHookWeight (r+b) (N : ℂ) (b-h) *
          shiftedHankelDet ψ N (hookByArmLeg (r+h) (b-h) (by omega)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro h hh
    have hhb := (mem_Icc.mp hh).2
    unfold HankelAppendix.lowerHookWeight
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hhb]
    push_cast
    ring
  calc
    _ =
      ((∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) * ((N : ℂ)-(b : ℂ)-1+(h : ℂ)) *
        shiftedHankelDet ψ N (hookByArmLeg (r+h) (b-h) (by omega))) +
      (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) * ((N : ℂ)-1+(r : ℂ)+(h : ℂ)) *
        shiftedHankelDet ψ N (hookByArmLeg (r+h) (b-h) (by omega)))) +
      ((b : ℂ)*((N : ℂ)-((b : ℂ)+1)/2) +
        ∑ h ∈ Icc 1 b, ((N : ℂ)-1-(b : ℂ)+(h : ℂ))) *
          shiftedHankelDet ψ N (hookByArmLeg r b hr) := by ring
    _ = _ := by rw [hs, sum_hole_weight]; ring

end
end ExchangeableArrays

namespace ExchangeableArrays.HankelAppendix
noncomputable section

@[simp] theorem hookDetData_apply (ψ : ℕ → ℂ) (N L : ℕ) (j : Fin L) :
    hookDetData ψ N L j.val = hankelHookDet ψ N L j := by
  rw [hookDetData, dite_eq_left j.isLt]

private theorem hookDetData_signed (ψ : ℕ → ℂ) (N L q : ℕ) :
    (-1 : ℂ)^q * hookDetData ψ N L q = signedHookDetData ψ N L q := by
  unfold hookDetData signedHookDetData
  split_ifs <;> simp

private def weightedSignedData (ψ : ℕ → ℂ) (N L q : ℕ) : ℂ :=
  lowerHookWeight L (N : ℂ) q * signedHookDetData ψ N L q

private theorem weightedLowerShiftCombination_data (ψ : ℕ → ℂ) (N l d : ℕ) (A : ℂ) :
    weightedLowerShiftCombination l d (N : ℂ) A (hookDetData ψ N (l-d)) =
    lowerSignedHookCombination l d
      (fun q => (A + (q : ℂ)*((l-d : ℕ)-(q : ℂ)-1))*signedHookDetData ψ N (l-d) q)
      (weightedSignedData ψ N (l-d)) := by
  unfold weightedLowerShiftCombination
  simp_rw [hookDetData_signed]
  rfl

private theorem weighted_empty_trace_eq_prefix (ψ : ℕ → ℂ) (N L : ℕ) (hL : 0 < L) :
    weightedShiftedHankelTrace ψ N emptyHankelPartition L =
      hookPrefixSum (weightedSignedData ψ N L) L := by
  rw [weightedShiftedHankelTrace_empty_eq_hook_sum ψ N L hL, hookPrefixSum,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  simp only [weightedSignedData, signedHookDetData, dite_eq_left j.isLt, lowerHookWeight]
  ring

def weightedHankelHookTrace (ψ : ℕ → ℂ) (N L : ℕ) (j : Fin L) (h : ℕ) : ℂ :=
  weightedShiftedHankelTrace ψ N
    (hookHankelPartition L (j.val+1) (by omega) (by have := j.isLt; omega)) h

private theorem weightedHankelHookTrace_congr (ψ : ℕ → ℂ) (N : ℕ)
    {L L' h h' : ℕ} {i : Fin L} {i' : Fin L'}
    (hL : L=L') (hi : i.val=i'.val) (hh : h=h') :
    weightedHankelHookTrace ψ N L i h = weightedHankelHookTrace ψ N L' i' h' := by
  subst L'
  subst h'
  rw [Fin.ext hi]

private theorem weightedHankelHookTrace_zero (ψ : ℕ → ℂ) (N L : ℕ) (j : Fin L) :
    weightedHankelHookTrace ψ N L j 0 =
      ((N : ℂ)*((N : ℂ)-1)+(L : ℂ))*hankelHookDet ψ N L j := by
  unfold weightedHankelHookTrace hankelHookDet
  rw [weightedShiftedHankelTrace_zero_eq_size, hookHankelPartition_sum]
  congr 2
  by_cases hN : N=0
  · subst N
    simp
  · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]

/-- The literal weighted lower vector, before using the cleared recurrence. -/
def literalWeightedLowerTraceVector (ψ : ℕ → ℂ) (N l d : ℕ) (j : Fin l) : ℂ :=
  if hlast : j.val+1=l then weightedShiftedHankelTrace ψ N emptyHankelPartition (l-d)
  else ∑ h ∈ Icc 2 (j.val+1), if hh : h ≤ j.val+1 then
    (-1 : ℂ)^h * weightedHankelHookTrace ψ N (l-h)
      ⟨j.val+1-h, by have := j.isLt; omega⟩ (h-d) else 0

private theorem sum_Icc_translate (f : ℕ → ℂ) (a b d : ℕ) :
    (∑ h ∈ Icc (a+d) (b+d), f h) = ∑ e ∈ Icc a b, f (e+d) := by
  simp only [← Finset.Ico_add_one_right_eq_Icc]
  rw [show b+d+1=b+1+d by omega, ← Finset.sum_Ico_add']

private theorem literalWeightedLowerTraceVector_reindex (ψ : ℕ → ℂ) (N l d : ℕ)
    (j : Fin l) (hd : d ≤ 2) (hdj : d ≤ j.val+1) (hj : j.val+1<l) :
    literalWeightedLowerTraceVector ψ N l d j =
      (-1 : ℂ)^d * ∑ e ∈ Icc (2-d) (j.val+1-d), if he : e ≤ j.val+1-d then
        (-1 : ℂ)^e * weightedHankelHookTrace ψ N (l-d-e)
          ⟨j.val+1-d-e, by omega⟩ e else 0 := by
  rw [literalWeightedLowerTraceVector, dite_eq_right (by omega),
    show Icc 2 (j.val+1) = Icc ((2-d)+d) ((j.val+1-d)+d) by
      rw [Nat.sub_add_cancel hd, Nat.sub_add_cancel hdj],
    sum_Icc_translate, Finset.mul_sum]
  apply sum_congr rfl
  intro e he
  have he₁ := (mem_Icc.mp he).2
  have he₂ : e+d ≤ j.val+1 := by omega
  rw [dite_eq_left he₂, dite_eq_left he₁]
  have ht : weightedHankelHookTrace ψ N (l-(e+d))
      ⟨j.val+1-(e+d), by omega⟩ (e+d-d) =
      weightedHankelHookTrace ψ N (l-d-e) ⟨j.val+1-d-e, by omega⟩ e :=
    weightedHankelHookTrace_congr ψ N (by omega) (by dsimp; omega) (by omega)
  rw [ht, pow_add]
  ring

private def WeightedPrefixRule (ψ : ℕ → ℂ) (N : ℕ) : Prop :=
  ∀ (L : ℕ) (i : Fin L),
    (∑ h ∈ Icc 1 i.val, if hh : h ≤ i.val then
      (-1 : ℂ)^h * weightedHankelHookTrace ψ N (L-h) ⟨i.val-h, by have := i.isLt; omega⟩ h
      else 0) =
    (-1 : ℂ)^i.val *
      (hookPrefixDifference (weightedSignedData ψ N L) i.val +
        ((i.val : ℂ)*((L : ℂ)-(i.val : ℂ)-1))*signedHookDetData ψ N L i.val)

private theorem sum_weighted_signedHooks_eq_prefix (ψ : ℕ → ℂ) (N L : ℕ) (j : Fin L) :
    (∑ h ∈ Icc 1 j.val, (-1 : ℂ)^h * lowerHookWeight L (N : ℂ) (j.val-h) *
      hankelHookDet ψ N L ⟨j.val-h, (Nat.sub_le _ _).trans_lt j.isLt⟩) =
      (-1 : ℂ)^j.val * hookPrefixSum (weightedSignedData ψ N L) j.val := by
  rw [hookPrefixSum, Finset.mul_sum]
  refine Finset.sum_bij' (fun h _ => j.val-h) (fun q _ => j.val-q) ?_ ?_ ?_ ?_ ?_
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
    have hj : j.val-h < L := (Nat.sub_le _ _).trans_lt j.isLt
    have hsign : (-1 : ℂ)^j.val = (-1 : ℂ)^h * (-1 : ℂ)^(j.val-h) := by
      rw [← pow_add, Nat.add_sub_of_le hhle]
    simp only [weightedSignedData, signedHookDetData, dite_eq_left hj]
    rw [hsign]
    have hs : (-1 : ℂ)^(j.val-h) * (-1 : ℂ)^(j.val-h) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    calc
      _ = ((-1 : ℂ)^(j.val-h)*(-1 : ℂ)^(j.val-h)) *
        ((-1 : ℂ)^h * lowerHookWeight L (N : ℂ) (j.val-h) *
          hankelHookDet ψ N L ⟨j.val-h,hj⟩) := by rw [hs, one_mul]
      _ = _ := by ring

private theorem weightedPrefixRule_of_alternating (ψ : ℕ → ℂ) (N : ℕ)
    (hW : ∀ (r b : ℕ) (hr : 0 < r),
      (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) *
        weightedShiftedHankelTrace ψ N (hookByArmLeg r (b-h) hr) h) =
      (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) * lowerHookWeight (r+b) (N : ℂ) (b-h) *
        shiftedHankelDet ψ N (hookByArmLeg (r+h) (b-h) (by omega))) +
        (b : ℂ)*(2*(N : ℂ)-(b : ℂ)-1)*shiftedHankelDet ψ N (hookByArmLeg r b hr)) :
    WeightedPrefixRule ψ N := by
  intro L i
  let r := L-i.val
  have hr : 0 < r := by dsimp [r]; have := i.isLt; omega
  have hsize : r+i.val=L := by dsimp [r]; have := i.isLt; omega
  have h := hW r i.val hr
  have ht : (∑ h ∈ Icc 1 i.val, (-1 : ℂ)^(h+1) *
        weightedShiftedHankelTrace ψ N (hookByArmLeg r (i.val-h) hr) h) =
      -(∑ h ∈ Icc 1 i.val, if hh : h ≤ i.val then
        (-1 : ℂ)^h * weightedHankelHookTrace ψ N (L-h) ⟨i.val-h, by have := i.isLt; omega⟩ h
        else 0) := by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro h hh
    have hh' := (mem_Icc.mp hh).2
    rw [dite_eq_left hh']
    have hs : r+(i.val-h)=L-h := by dsimp [r]; have := i.isLt; omega
    simp only [hookByArmLeg, weightedHankelHookTrace, hs, pow_succ, mul_neg_one, neg_mul]
  have hd : (∑ h ∈ Icc 1 i.val, (-1 : ℂ)^(h+1) * lowerHookWeight (r+i.val) (N : ℂ) (i.val-h) *
        shiftedHankelDet ψ N (hookByArmLeg (r+h) (i.val-h) (by omega))) =
      -(∑ h ∈ Icc 1 i.val, (-1 : ℂ)^h * lowerHookWeight L (N : ℂ) (i.val-h) *
        hankelHookDet ψ N L ⟨i.val-h, (Nat.sub_le _ _).trans_lt i.isLt⟩) := by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro h hh
    have hh' := (mem_Icc.mp hh).2
    have hs : r+h+(i.val-h)=L := by omega
    simp only [hsize, hookByArmLeg, hankelHookDet, hs, pow_succ, mul_neg_one, neg_mul]
  have hb : shiftedHankelDet ψ N (hookByArmLeg r i.val hr) = hankelHookDet ψ N L i := by
    simp only [hookByArmLeg, hankelHookDet, hsize]
  rw [ht, hd, hb, sum_weighted_signedHooks_eq_prefix] at h
  have hz : (-1 : ℂ)^i.val * signedHookDetData ψ N L i.val = hankelHookDet ψ N L i := by
    rw [signedHookDetData, dite_eq_left i.isLt, ← mul_assoc, ← mul_pow]
    simp
  rw [← hz] at h
  change _ = (-1 : ℂ)^i.val *
    (hookPrefixSum (weightedSignedData ψ N L) i.val -
      (i.val : ℂ)*((2*(N : ℂ)-2*((i.val+1 : ℕ) : ℂ)+(L : ℂ))*signedHookDetData ψ N L i.val) +
      ((i.val : ℂ)*((L : ℂ)-(i.val : ℂ)-1))*signedHookDetData ψ N L i.val)
  have hi : ((i.val+1 : ℕ) : ℂ) = (i.val : ℂ)+1 := by push_cast; rfl
  simp only [hi]
  linear_combination -h

private theorem literalWeightedLower_one_eq_of_prefix (ψ : ℕ → ℂ) (N l : ℕ)
    (hl : 2 ≤ l) (hW : WeightedPrefixRule ψ N) :
    literalWeightedLowerTraceVector ψ N l 1 =
      weightedLowerShiftCombination l 1 (N : ℂ) 0 (hookDetData ψ N (l-1)) := by
  funext j
  rw [weightedLowerShiftCombination_data]
  by_cases hlast : j.val+1=l
  · rw [literalWeightedLowerTraceVector, dite_eq_left hlast, lowerSignedHookCombination,
      ite_eq_left hlast, weighted_empty_trace_eq_prefix ψ N (l-1) (by omega)]
  · let i : Fin (l-1) := ⟨j.val, by have := j.isLt; omega⟩
    rw [literalWeightedLowerTraceVector_reindex ψ N l 1 j (by decide) (by omega)
      (by have := j.isLt; omega)]
    simp only [Nat.reduceSub, Nat.add_sub_cancel, pow_one]
    rw [hW (l-1) i]
    simp only [lowerSignedHookCombination, ite_eq_right hlast, delayedHookDifference,
      show 1 ≤ j.val+1 by omega, ite_true, Nat.add_sub_cancel, zero_add]
    change (-1 : ℂ) * ((-1 : ℂ)^j.val * _) = (-1 : ℂ)^(j.val+1) * _
    rw [pow_succ]
    ring

private theorem literalWeightedLower_two_eq_of_prefix (ψ : ℕ → ℂ) (N l : ℕ)
    (hl : 3 ≤ l) (hW : WeightedPrefixRule ψ N) :
    literalWeightedLowerTraceVector ψ N l 2 =
      weightedLowerShiftCombination l 2 (N : ℂ)
        ((N : ℂ)*((N : ℂ)-1)+((l-2 : ℕ) : ℂ)) (hookDetData ψ N (l-2)) := by
  funext j
  rw [weightedLowerShiftCombination_data]
  by_cases hlast : j.val+1=l
  · rw [literalWeightedLowerTraceVector, dite_eq_left hlast, lowerSignedHookCombination,
      ite_eq_left hlast, weighted_empty_trace_eq_prefix ψ N (l-2) (by omega)]
  · by_cases hj : 2 ≤ j.val+1
    · let i : Fin (l-2) := ⟨j.val+1-2, by have := j.isLt; omega⟩
      rw [literalWeightedLowerTraceVector_reindex ψ N l 2 j le_rfl hj (by have := j.isLt; omega)]
      have hset : Icc (2-2) (j.val+1-2) = insert 0 (Icc 1 i.val) := by
        ext e
        simp only [mem_Icc, mem_insert]
        dsimp [i]
        omega
      rw [hset, sum_insert (by simp)]
      simp only [neg_sq, one_pow, one_mul, zero_le, dite_true, pow_zero, Nat.sub_zero]
      rw [hW (l-2) i, weightedHankelHookTrace_zero,
        lowerSignedHookCombination, ite_eq_right hlast, delayedHookDifference, ite_eq_left hj]
      have hsign : (-1 : ℂ)^(j.val+1) = (-1 : ℂ)^i.val := by
        rw [show j.val+1=i.val+2 by dsimp [i]; omega, pow_add]
        norm_num
      have hcancel : (-1 : ℂ)^i.val * signedHookDetData ψ N (l-2) i.val =
          hankelHookDet ψ N (l-2) i := by
        rw [signedHookDetData, dite_eq_left i.isLt, ← mul_assoc, ← mul_pow]
        simp
      rw [hsign]
      have hbase : hankelHookDet ψ N (l-2) i =
          (-1 : ℂ)^i.val * signedHookDetData ψ N (l-2) i.val := hcancel.symm
      rw [hbase]
      change _ = (-1 : ℂ)^i.val * _
      ring
    · rw [literalWeightedLowerTraceVector, dite_eq_right hlast,
        lowerSignedHookCombination, ite_eq_right hlast, delayedHookDifference,
        ite_eq_right hj, mul_zero]
      rw [Icc_eq_empty_of_lt (by omega), sum_empty]

private theorem weightedPrefixRule_actual (ψ : ℕ → ℂ) (N : ℕ) (hN : 0 < N) :
    WeightedPrefixRule ψ N :=
  weightedPrefixRule_of_alternating ψ N (weightedShiftedHankelTrace_hook_alternating ψ N hN)

theorem weightedRLower_eq_literal (ψ : ℕ → ℂ) (N l d : ℕ) :
    weightedRLower ψ N l d = literalWeightedLowerTraceVector ψ N l d := by
  funext j
  rw [weightedRLower_apply, literalWeightedLowerTraceVector]
  split_ifs with hj
  · rfl
  · apply sum_congr rfl
    intro h hh
    rw [dite_eq_left (mem_Icc.mp hh).2, dite_eq_left (mem_Icc.mp hh).2]
    rfl

/-- The actual weighted `R₁` is the exact lower-shift combination used by Q̃₁. -/
theorem weightedRLower_one_eq_weightedLowerShiftCombination (ψ : ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (l : ℕ) (hl : 2 ≤ l) :
    weightedRLower ψ N l 1 =
      weightedLowerShiftCombination l 1 (N : ℂ) 0 (hookDetData ψ N (l-1)) := by
  rw [weightedRLower_eq_literal]
  exact literalWeightedLower_one_eq_of_prefix ψ N l hl (weightedPrefixRule_actual ψ N hN)

/-- The weighted `R₂` includes the genuine zero-shift weight N(N−1)+l−2. -/
theorem weightedRLower_two_eq_weightedLowerShiftCombination (ψ : ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (l : ℕ) (hl : 3 ≤ l) :
    weightedRLower ψ N l 2 =
      weightedLowerShiftCombination l 2 (N : ℂ)
        ((N : ℂ)*((N : ℂ)-1)+((l-2 : ℕ) : ℂ)) (hookDetData ψ N (l-2)) := by
  rw [weightedRLower_eq_literal]
  exact literalWeightedLower_two_eq_of_prefix ψ N l hl (weightedPrefixRule_actual ψ N hN)

/-- The first weighted Appendix matrix product, on the actual translated trace vector. -/
theorem B_mulVec_weightedRLower_one_eq_tildeQ1 (ψ : ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (l : ℕ) (hl : 2 ≤ l) :
    (B l).mulVec (weightedRLower ψ N l 1) =
      (tildeQ1 l (N : ℂ)).mulVec (hankelHookDet ψ N (l-1)) := by
  rw [weightedRLower_one_eq_weightedLowerShiftCombination ψ N hN l hl]
  cases l with
  | zero => omega
  | succ n =>
    have h := B_mulVec_weightedLower_one n (by omega) (N : ℂ) (hookDetData ψ N (n+1-1))
    simpa only [hookDetData_apply] using h

/-- The second weighted Appendix matrix product, on the actual translated trace vector. -/
theorem B_mulVec_weightedRLower_two_eq_tildeQ2 (ψ : ℕ → ℂ)
    (N : ℕ) (hN : 0 < N) (l : ℕ) (hl : 3 ≤ l) :
    (B l).mulVec (weightedRLower ψ N l 2) =
      (tildeQ2 l (N : ℂ)).mulVec (hankelHookDet ψ N (l-2)) := by
  rw [weightedRLower_two_eq_weightedLowerShiftCombination ψ N hN l hl]
  cases l with
  | zero => omega
  | succ n =>
    have h := B_mulVec_weightedLower_two n (by omega) (N : ℂ) (hookDetData ψ N (n+1-2))
    simpa only [hookDetData_apply] using h

end
end ExchangeableArrays.HankelAppendix
