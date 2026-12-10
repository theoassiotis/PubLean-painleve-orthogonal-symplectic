module

public import ExchangeableArrays.ShiftedHankel
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination

/-! Column translations of the unshifted Hankel determinant.
These are the empty-partition hook terms in the recurrences of §4.3. -/

@[expose] public section
open Matrix Finset
open scoped BigOperators

namespace ExchangeableArrays

theorem shiftedHankelMatrix_empty_apply {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (h : ℕ) (i j : Fin N) :
    shiftedHankelMatrix ψ N emptyHankelPartition h i j = ψ (i.val+j.val+h) := by
  simp [shiftedHankelMatrix, shiftedHankelIndex, emptyHankelPartition,
    HankelPartition.length, HankelPartition.part]

theorem weightedShiftedHankelMatrix_empty_apply {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (h : ℕ) (i j : Fin N) :
    weightedShiftedHankelMatrix ψ N emptyHankelPartition h i j =
      ((i.val+j.val+h : ℕ) : R) * ψ (i.val+j.val+h) := by
  simp [weightedShiftedHankelMatrix, shiftedHankelIndex, emptyHankelPartition,
    HankelPartition.length, HankelPartition.part]

theorem shiftedHankelMatrix_empty_transpose {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N h : ℕ) :
    (shiftedHankelMatrix ψ N emptyHankelPartition h)ᵀ =
      shiftedHankelMatrix ψ N emptyHankelPartition h := by
  ext i j
  simp only [Matrix.transpose_apply, shiftedHankelMatrix_empty_apply, Nat.add_comm j.val i.val]

/-- The determinant obtained by translating a single column of the empty partition. -/
def emptyHankelColumnDet {R : Type*} [CommRing R] (ψ : ℕ → R) {N : ℕ}
    (h : ℕ) (j : Fin N) : R :=
  ((shiftedHankelMatrix ψ N emptyHankelPartition 0).updateCol j
    (fun i => ψ (i.val+j.val+h))).det

theorem shiftedHankelTrace_empty_eq_sum {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N h : ℕ) :
    shiftedHankelTrace ψ N emptyHankelPartition h = ∑ j : Fin N, emptyHankelColumnDet ψ h j := by
  rw [shiftedHankelTrace_eq_sum_columns]
  simp only [emptyHankelColumnDet, shiftedHankelMatrix_empty_apply]

/-- Row and column weights contribute equally because the base and translated
Hankel matrices are symmetric. -/
theorem weightedShiftedHankelTrace_empty_eq_sum {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N h : ℕ) :
    weightedShiftedHankelTrace ψ N emptyHankelPartition h =
      ∑ j : Fin N, ((2*j.val+h : ℕ) : R) * emptyHankelColumnDet ψ h j := by
  let A := shiftedHankelMatrix ψ N emptyHankelPartition 0
  let B := shiftedHankelMatrix ψ N emptyHankelPartition h
  let C : Matrix (Fin N) (Fin N) R := Matrix.of fun i j => (j.val : R) * B i j
  let D : Matrix (Fin N) (Fin N) R := Matrix.of fun i j => ((2*j.val+h : ℕ) : R) * B i j
  let L := adjugateTraceLinearMap A
  have hTrans : L Cᵀ = L C := by
    change (A.adjugate * Cᵀ).trace = (A.adjugate * C).trace
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.adjugate_transpose, shiftedHankelMatrix_empty_transpose, Matrix.trace_mul_comm]
  have hW : weightedShiftedHankelMatrix ψ N emptyHankelPartition h = Cᵀ + (D-C) := by
    ext i j
    simp only [C, D, B, Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply,
      Matrix.of_apply, weightedShiftedHankelMatrix_empty_apply,
      shiftedHankelMatrix_empty_apply, Nat.add_comm j.val i.val]
    push_cast
    ring
  change L _ = _
  rw [hW, map_add, map_sub, hTrans, ← add_sub_assoc, add_comm (L C), add_sub_cancel_right]
  change (A.adjugate * D).trace = _
  rw [trace_adjugate_mul_eq_sum_det_updateCol]
  congr 1
  funext j
  exact Matrix.det_updateCol_smul A _ _ _

theorem emptyHankelColumnDet_zero_shift {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (j : Fin N) :
    emptyHankelColumnDet ψ 0 j = shiftedHankelDet ψ N emptyHankelPartition := by
  unfold emptyHankelColumnDet
  rw [← show (fun i : Fin N => shiftedHankelMatrix ψ N emptyHankelPartition 0 i j) =
      (fun i => ψ (i.val+j.val+0)) from funext (fun i => shiftedHankelMatrix_empty_apply ψ 0 i j)]
  set A := shiftedHankelMatrix ψ N emptyHankelPartition 0
  have hA : A.updateCol j (fun i => A i j) = A := by
    ext i k
    by_cases hk : k = j
    · subst k
      simp
    · simp [hk]
  rw [hA]
  simp [A, shiftedHankelDet, HankelPartition.length, emptyHankelPartition]

/-- The displaced column collides with an untouched column when its new
exponent is smaller than the rank. -/
theorem emptyHankelColumnDet_eq_zero_of_add_lt {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (h : ℕ) (hh : 0 < h) (j : Fin N) (hj : j.val+h < N) :
    emptyHankelColumnDet ψ h j = 0 := by
  let k : Fin N := ⟨j.val+h, hj⟩
  have hk : k ≠ j := by
    intro he
    have hv := congrArg Fin.val he
    change j.val+h = j.val at hv
    omega
  have hv (i : Fin N) :
      shiftedHankelMatrix ψ N emptyHankelPartition 0 i k = ψ (i.val+j.val+h) := by
    simp [shiftedHankelMatrix_empty_apply, k, Nat.add_assoc]
  simp_rw [emptyHankelColumnDet, ← hv]
  exact Matrix.det_updateCol_eq_zero hk

theorem weightedShiftedHankelTrace_empty_zero {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) :
    weightedShiftedHankelTrace ψ N emptyHankelPartition 0 =
      ((N*(N-1) : ℕ) : R) * shiftedHankelDet ψ N emptyHankelPartition := by
  simp only [weightedShiftedHankelTrace_empty_eq_sum, emptyHankelColumnDet_zero_shift, add_zero,
    ← Finset.sum_mul]
  congr 1
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range, ← Finset.mul_sum,
    mul_comm 2, Finset.sum_range_id_mul_two]

theorem weightedShiftedHankelTrace_empty_one {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) :
    weightedShiftedHankelTrace ψ N emptyHankelPartition 1 =
      ((2*(N-1)+1 : ℕ) : R) * shiftedHankelTrace ψ N emptyHankelPartition 1 := by
  rw [weightedShiftedHankelTrace_empty_eq_sum, shiftedHankelTrace_empty_eq_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j.val+1 < N
  · rw [emptyHankelColumnDet_eq_zero_of_add_lt ψ 1 (by omega) j hj, mul_zero, mul_zero]
  · have he : j.val = N-1 := by omega
    rw [he]


theorem hookHankelPartition_part (h q i : ℕ) (hq : 1 ≤ q) (hqh : q ≤ h) :
    (hookHankelPartition h q hq hqh).part i =
      if i = 0 then h-q+1 else if i < q then 1 else 0 := by
  cases i with
  | zero => rfl
  | succ i =>
    by_cases hi : i < q-1
    · have hs : i+1 < q := by omega
      simp [HankelPartition.part, hookHankelPartition, hi, hs]
    · have hs : ¬ i+1 < q := by omega
      simp [HankelPartition.part, hookHankelPartition, hi, hs]

/-- Move column `j` to the last position, leaving the other columns in order. -/
def hankelColumnSlide {N : ℕ} (j : Fin N) : Equiv.Perm (Fin N) :=
  (Fin.revPerm.trans (Fin.cycleRange j.rev)).trans Fin.revPerm

theorem hankelColumnSlide_val {N : ℕ} (j k : Fin N) :
    (hankelColumnSlide j k).val =
      if k.val < j.val then k.val else if k.val = j.val then N-1 else k.val-1 := by
  have : NeZero N := j.neZero
  change (Fin.cycleRange j.rev k.rev).rev.val = _
  rcases lt_trichotomy k j with hk | rfl | hk
  · have hr : j.rev < k.rev := Fin.rev_lt_rev.mpr hk
    rw [Fin.cycleRange_of_gt hr, Fin.rev_rev]
    change k.val < j.val at hk
    simp [hk]
  · rw [Fin.cycleRange_self, Fin.val_rev_zero]
    simp [Nat.pred_eq_sub_one]
  · have hr : k.rev < j.rev := Fin.rev_lt_rev.mpr hk
    have hval := Fin.coe_cycleRange_of_lt hr
    rw [Fin.val_rev, hval, Fin.val_rev]
    change j.val < k.val at hk
    simp only [ite_eq_right (not_lt.mpr hk.le), ite_eq_right hk.ne']
    omega

theorem hankelColumnSlide_sign {N : ℕ} (j : Fin N) :
    Equiv.Perm.sign (hankelColumnSlide j) = (-1 : ℤˣ)^(N-1-j.val) := by
  have hcast : j.rev.val = N-1-j.val := by rw [Fin.val_rev]; omega
  simp only [hankelColumnSlide, Equiv.Perm.sign_trans]
  calc
    _ = (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N)) *
          Equiv.Perm.sign Fin.revPerm) * Equiv.Perm.sign (Fin.cycleRange j.rev) := by
      rw [mul_comm (Equiv.Perm.sign (Fin.cycleRange j.rev))
        (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin N))), ← mul_assoc]
    _ = _ := by rw [Int.units_mul_self, one_mul, Fin.sign_cycleRange, hcast]

/-- Every surviving one-column translation of the unshifted matrix is a hook,
with exactly the sign of sliding the translated column to the end. -/
theorem emptyHankelColumnDet_eq_signed_hook {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (h : ℕ) (j : Fin N) (hj : N ≤ j.val+h) :
    emptyHankelColumnDet ψ h j =
      (-1 : R)^(N-1-j.val) *
        shiftedHankelDet ψ N (hookHankelPartition h (N-j.val) (by omega) (by omega)) := by
  let q := N-j.val
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hqh : q ≤ h := by dsimp [q]; omega
  let lam := hookHankelPartition h q hq hqh
  have hlam : lam.length ≤ N := by simp [lam, q]
  let A := shiftedHankelMatrix ψ N emptyHankelPartition 0
  let B := shiftedHankelMatrix ψ N lam 0
  have ha (i k : Fin N) :
      A.updateCol j (fun i => ψ (i.val+j.val+h)) i k =
        if k = j then ψ (i.val+j.val+h) else ψ (i.val+k.val) := by
    rw [Matrix.updateCol_apply]
    split_ifs
    · rfl
    · simpa only [zero_add, add_zero] using shiftedHankelMatrix_empty_apply ψ 0 i k
  have hb (i k : Fin N) :
      B i k = ψ (i.val+k.val+lam.part (N-1-k.val)) := by
    simp [B, shiftedHankelMatrix, hlam, shiftedHankelIndex]
  have hmat : A.updateCol j (fun i => ψ (i.val+j.val+h)) =
      B.submatrix id (hankelColumnSlide j) := by
    ext i k
    rw [ha, Matrix.submatrix_apply, id_eq, hb, hankelColumnSlide_val,
      show lam.part _ = _ from hookHankelPartition_part h q _ hq hqh]
    rcases lt_trichotomy k j with hk | hk | hk
    · have hv : k.val < j.val := hk
      simp only [ite_eq_right hk.ne, ite_eq_left hv]
      have hz : N-1-k.val ≠ 0 := by omega
      have hlarge : ¬ N-1-k.val < q := by dsimp [q]; omega
      simp [hz, hlarge]
    · subst k
      simp only [lt_self_iff_false, ite_false, ite_true]
      have hz : N-1-(N-1) = 0 := Nat.sub_self _
      rw [hz, ite_eq_left rfl]
      congr 1
      dsimp [q]
      omega
    · have hv : j.val < k.val := hk
      simp only [ite_eq_right hk.ne', ite_eq_right (not_lt.mpr hv.le), ite_eq_right hv.ne']
      have hz : N-1-(k.val-1) ≠ 0 := by omega
      have hsmall : N-1-(k.val-1) < q := by dsimp [q]; omega
      rw [ite_eq_right hz, ite_eq_left hsmall]
      congr 1
      omega
  change (A.updateCol j (fun i => ψ (i.val+j.val+h))).det =
    _ * shiftedHankelDet ψ N lam
  rw [hmat, Matrix.det_permute', hankelColumnSlide_sign,
    shiftedHankelDet_eq_det_matrix_of_pos ψ N (by omega) lam]
  push_cast
  simp [B]

end ExchangeableArrays
