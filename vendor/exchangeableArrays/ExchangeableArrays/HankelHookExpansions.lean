module

public import ExchangeableArrays.HankelHookInitialConditions
public import ExchangeableArrays.HankelTraceUnrolling

/-! The signed hook sums and their weighted coefficients in (56)–(57). -/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace ExchangeableArrays

/-- The hook with `i+1` rows among the hooks of size `h`. -/
def hankelHookDet {R : Type*} [CommRing R] (ψ : ℕ → R) (N h : ℕ) (i : Fin h) : R :=
  shiftedHankelDet ψ N
    (hookHankelPartition h (i.val+1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt))

@[simp] theorem hankelHookDet_eq_zero_of_rank_le {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N h : ℕ) (i : Fin h) (hi : N ≤ i.val) : hankelHookDet ψ N h i = 0 := by
  unfold hankelHookDet
  apply shiftedHankelDet_eq_zero_of_length_lt
  simpa [hookHankelPartition, HankelPartition.length] using Nat.lt_succ_of_le hi

private theorem reversedEmptyHankelColumnDet_eq {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N h : ℕ) (hh : 0 < h) (i : Fin N) :
    emptyHankelColumnDet ψ h i.rev =
      if hi : i.val < h then (-1 : R)^i.val * hankelHookDet ψ N h ⟨i.val, hi⟩ else 0 := by
  have hiN := i.isLt
  have hRev : i.rev.val = N-1-i.val := by rw [Fin.val_rev]; omega
  by_cases hi : i.val < h
  · rw [dite_eq_left hi, emptyHankelColumnDet_eq_signed_hook ψ h i.rev (by omega)]
    have hE : N-1-i.rev.val = i.val := by omega
    have hQ : N-i.rev.val = i.val+1 := by omega
    simp only [hankelHookDet, hE, hQ]
  · rw [dite_eq_right hi]
    exact emptyHankelColumnDet_eq_zero_of_add_lt ψ h hh i.rev (by omega)

private theorem sum_reversedEmptyHankelColumnDet_eq_hook_sum {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N h : ℕ) (hh : 0 < h) (w : ℕ → R) :
    (∑ i : Fin N, w (N-1-i.val) * emptyHankelColumnDet ψ h i) =
      ∑ i : Fin h, w i.val * (-1 : R)^i.val * hankelHookDet ψ N h i := by
  let f (i : ℕ) : R := if hi : i < h then
    w i * (-1 : R)^i * hankelHookDet ψ N h ⟨i, hi⟩ else 0
  let g (i : Fin N) : R := w (N-1-i.val) * emptyHankelColumnDet ψ h i
  have hfN (i : ℕ) (hi : N ≤ i) : f i = 0 := by
    unfold f
    by_cases hh' : i < h
    · rw [dite_eq_left hh', hankelHookDet_eq_zero_of_rank_le ψ N h ⟨i,hh'⟩ hi, mul_zero]
    · exact dite_eq_right hh'
  have hfH (i : ℕ) (hi : h ≤ i) : f i = 0 := dite_eq_right (not_lt_of_ge hi)
  calc
    _ = ∑ i : Fin N, g (Fin.revPerm i) :=
      (Equiv.sum_comp (Fin.revPerm (n := N)) g).symm
    _ = ∑ i : Fin N, f i.val := by
      apply sum_congr rfl
      intro i _
      have hiN := i.isLt
      have hRev : i.rev.val = N-1-i.val := by rw [Fin.val_rev]; omega
      have hIdx : N-1-i.rev.val = i.val := by omega
      change w (N-1-i.rev.val) * emptyHankelColumnDet ψ h i.rev = f i.val
      rw [hIdx, reversedEmptyHankelColumnDet_eq ψ N h hh i]
      unfold f
      split <;> simp [mul_assoc]
    _ = ∑ i ∈ range N, f i := Fin.sum_univ_eq_sum_range f N
    _ = ∑ i ∈ range (max N h), f i := by
      apply Finset.sum_subset (range_mono (le_max_left N h))
      intro i _ hi
      exact hfN i (by simpa using hi)
    _ = ∑ i ∈ range h, f i := by
      symm
      apply Finset.sum_subset (range_mono (le_max_right N h))
      intro i _ hi
      exact hfH i (by simpa using hi)
    _ = ∑ i : Fin h, w i.val * (-1 : R)^i.val * hankelHookDet ψ N h i := by
      rw [← Fin.sum_univ_eq_sum_range f h]
      exact sum_congr rfl fun i _ => dite_eq_left i.isLt

/-- The literal signed hook expansion of the empty-partition trace. -/
theorem shiftedHankelTrace_empty_eq_hook_sum {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N h : ℕ) (hh : 0 < h) :
    shiftedHankelTrace ψ N emptyHankelPartition h =
      ∑ i : Fin h, (-1 : R)^i.val * hankelHookDet ψ N h i := by
  rw [shiftedHankelTrace_empty_eq_sum]
  simpa only [one_mul] using sum_reversedEmptyHankelColumnDet_eq_hook_sum ψ N h hh (fun _ => 1)

/-- The weighted signed hook expansion, with weight `2N-2(i+1)+h`. -/
theorem weightedShiftedHankelTrace_empty_eq_hook_sum {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N h : ℕ) (hh : 0 < h) :
    weightedShiftedHankelTrace ψ N emptyHankelPartition h =
      ∑ i : Fin h, (2*(N : R)-2*((i.val+1 : ℕ) : R)+(h : R)) *
        (-1 : R)^i.val * hankelHookDet ψ N h i := by
  let w (i : ℕ) : R := 2*(N : R)-2*((i+1 : ℕ) : R)+(h : R)
  rw [weightedShiftedHankelTrace_empty_eq_sum]
  calc
    _ = ∑ i : Fin N, w (N-1-i.val) * emptyHankelColumnDet ψ h i := by
      apply sum_congr rfl
      intro i _
      have hi := i.isLt
      have hIdx : (N-1-i.val)+1 = N-i.val := by omega
      have hCast : ((N-i.val : ℕ) : R) = (N : R)-(i.val : R) :=
        Nat.cast_sub (by omega)
      congr 1
      unfold w
      rw [hIdx, hCast]
      push_cast
      ring
    _ = _ := sum_reversedEmptyHankelColumnDet_eq_hook_sum ψ N h hh w

private theorem sum_list_getD_range (xs : List ℕ) (N : ℕ) (h : xs.length ≤ N) :
    (∑ j ∈ range N, (xs[j]?).getD 0) = xs.sum := by
  induction xs generalizing N with
  | nil => simp
  | cons x xs ih =>
    cases N with
    | zero => simp at h
    | succ N =>
      rw [sum_range_succ']
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        List.sum_cons]
      rw [ih N (by simpa using h), add_comm]

/-- The padded partition contributes exactly its size to the zero-shift weight. -/
theorem weightedShiftedHankelTrace_zero_eq_size {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) :
    weightedShiftedHankelTrace ψ N lam 0 =
      ((N*(N-1)+lam.parts.sum : ℕ) : R) * shiftedHankelDet ψ N lam := by
  by_cases hL : lam.length ≤ N
  · let A := shiftedHankelMatrix ψ N lam 0
    let di : Fin N → ℕ := fun i => i.val
    let dj : Fin N → ℕ := fun j => j.val+lam.part (N-1-j.val)
    let Di : Matrix (Fin N) (Fin N) R := Matrix.diagonal (fun i => (di i : R))
    let Dj : Matrix (Fin N) (Fin N) R := Matrix.diagonal (fun j => (dj j : R))
    have hMat : weightedShiftedHankelMatrix ψ N lam 0 = Di*A+A*Dj := by
      ext i j
      simp only [weightedShiftedHankelMatrix, A, Di, Dj, di, dj, shiftedHankelMatrix,
        ite_eq_left hL, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.add_apply,
        Matrix.of_apply, shiftedHankelIndex, Nat.add_zero, Nat.cast_add]
      ring
    have hRow : (A.adjugate*(Di*A)).trace = A.det*Di.trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.mul_adjugate, Matrix.smul_mul, one_mul, Matrix.trace_smul, smul_eq_mul]
    have hCol : (A.adjugate*(A*Dj)).trace = A.det*Dj.trace := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have hS : (∑ j : Fin N, lam.part (N-1-j.val)) = lam.parts.sum := by
      let F (j : Fin N) := lam.part (N-1-j.val)
      calc
        _ = ∑ i : Fin N, F (Fin.revPerm i) := (Equiv.sum_comp (Fin.revPerm (n := N)) F).symm
        _ = ∑ i : Fin N, lam.part i.val := by
          apply sum_congr rfl
          intro i _
          have hi := i.isLt
          have hIdx : N-1-i.rev.val = i.val := by rw [Fin.val_rev]; omega
          exact congrArg lam.part hIdx
        _ = _ := by rw [Fin.sum_univ_eq_sum_range]; exact sum_list_getD_range lam.parts N hL
    have hWeight : (∑ i : Fin N, di i) + ∑ j : Fin N, dj j = N*(N-1)+lam.parts.sum := by
      simp only [di, dj, sum_add_distrib, hS, ← add_assoc]
      congr 1
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i) N]
      rw [← two_mul, mul_comm 2, sum_range_id_mul_two]
    have hDiag : Di.trace+Dj.trace = ((N*(N-1)+lam.parts.sum : ℕ) : R) := by
      rw [Matrix.trace_diagonal, Matrix.trace_diagonal, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_add, hWeight]
    unfold weightedShiftedHankelTrace shiftedHankelDet
    rw [ite_eq_left hL, hMat, Matrix.mul_add, Matrix.trace_add]
    change (A.adjugate*(Di*A)).trace + (A.adjugate*(A*Dj)).trace = _ * A.det
    rw [hRow, hCol, ← mul_add, hDiag, mul_comm]
  · simp [weightedShiftedHankelTrace, shiftedHankelDet, weightedShiftedHankelMatrix, hL]

theorem hankelD_zero_eq {R : Type*} [CommRing R] (ψ : ℕ → R) (N : ℕ) (s t : R) :
    hankelTraceForcing ψ N emptyHankelPartition s t 0 = (N : R)^2*s*shiftedHankelDet ψ N emptyHankelPartition +
      (-2*s*(N : R)+2*t)*hankelHookDet ψ N 1 0 := by
  by_cases hN : 0 < N
  · unfold hankelTraceForcing
    simp only [Nat.zero_add, shiftedHankelTrace_zero,
      weightedShiftedHankelTrace_empty_zero, weightedShiftedHankelTrace_empty_one]
    rw [shiftedHankelTrace_empty_eq_hook_sum ψ N 1 (by decide)]
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one, Nat.cast_ofNat]
    ring
  · have hZ : N = 0 := by omega
    subst N
    simp [hankelTraceForcing, shiftedHankelTrace_empty_eq_hook_sum ψ 0 1 (by decide)]

/-- Both expressions for the zero-shift forcing in (56), on each higher-time coefficient. -/
theorem coeff_integerLaguerreHankelJet_D_zero (l N d : ℕ) (hN : 0 < N)
    (s : ℂ) (t : ℝ) (α : Fin l →₀ ℕ) :
    let ψ (u : ℝ) m := integerLaguerreJet l N d m (u : ℂ)
    let H (u : ℝ) := MvPowerSeries.coeff α (shiftedHankelDet (ψ u) N emptyHankelPartition)
    MvPowerSeries.coeff α
      (hankelTraceForcing (ψ t) N emptyHankelPartition (MvPowerSeries.C s)
        (MvPowerSeries.C (t : ℂ)) 0) =
      (s*(N : ℂ)^2-(N : ℂ)*(t : ℂ))*deriv H t + (N : ℂ)*(t : ℂ)*H t := by
  dsimp only
  rw [hankelD_zero_eq]
  have hNC : (N : MvPowerSeries (Fin l) ℂ) = MvPowerSeries.C (N : ℂ) :=
    (map_natCast MvPowerSeries.C N).symm
  rw [hNC]
  have hTwo : (2 : MvPowerSeries (Fin l) ℂ) = MvPowerSeries.C (2 : ℂ) :=
    (map_ofNat MvPowerSeries.C 2).symm
  rw [hTwo]
  rw [map_add]
  simp only [← map_pow, ← map_neg, ← map_mul, ← map_add, MvPowerSeries.coeff_C_mul]
  rw [show MvPowerSeries.coeff α (hankelHookDet
        (fun m => integerLaguerreJet l N d m (t : ℂ)) N 1 0) = _ from
    integerLaguerreHankelJet_size_one_initialCondition l N d hN t α]
  ring

/-- The coefficients in (57), indexed from zero for the two hook sums. -/
theorem hankelD_pos_eq_hook_sums {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N j : ℕ) (hj : 0 < j) (s t : R) :
    hankelTraceForcing ψ N emptyHankelPartition s t j =
      (∑ i : Fin (j+1),
        ((2-2*s+(j : R)-2*((i.val+1 : ℕ) : R))*(N : R)+2*t) *
          (-1 : R)^i.val*hankelHookDet ψ N (j+1) i) +
      ∑ i : Fin j, ((-(N : R)+s+2*((i.val+1 : ℕ) : R)-(j : R)-1)*(N : R)) *
        (-1 : R)^i.val*hankelHookDet ψ N j i := by
  let T := shiftedHankelTrace ψ N emptyHankelPartition
  let W := weightedShiftedHankelTrace ψ N emptyHankelPartition
  have h0 :
      (N : R)*(((N : R)+s-1)*T j-W j) =
        ∑ i : Fin j, ((-(N : R)+s+2*((i.val+1 : ℕ) : R)-(j : R)-1)*(N : R)) *
          (-1 : R)^i.val*hankelHookDet ψ N j i := by
    dsimp only [T, W]
    rw [shiftedHankelTrace_empty_eq_hook_sum ψ N j hj,
      weightedShiftedHankelTrace_empty_eq_hook_sum ψ N j hj, mul_sum, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have h1 :
      (N : R)*((1-2*(N : R)-2*s)*T (j+1)+W (j+1)) + 2*t*T (j+1) =
        ∑ i : Fin (j+1),
          ((2-2*s+(j : R)-2*((i.val+1 : ℕ) : R))*(N : R)+2*t) *
            (-1 : R)^i.val*hankelHookDet ψ N (j+1) i := by
    dsimp only [T, W]
    rw [shiftedHankelTrace_empty_eq_hook_sum ψ N (j+1) (Nat.succ_pos _),
      weightedShiftedHankelTrace_empty_eq_hook_sum ψ N (j+1) (Nat.succ_pos _),
      mul_sum, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    push_cast
    ring
  unfold hankelTraceForcing
  change ((N : R)*((N : R)+s-1)*T j-(N : R)*W j +
    ((N : R)*(1-2*(N : R)-2*s)+2*t)*T (j+1)+(N : R)*W (j+1)) = _
  rw [← h0, ← h1]
  ring

end ExchangeableArrays
