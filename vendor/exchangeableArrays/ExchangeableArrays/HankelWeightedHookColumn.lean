import ExchangeableArrays.HankelHookAlternatingTranslations
import Mathlib.Tactic.LinearCombination

/-! The column contribution to the weighted alternating hook identity
in [69, Lemma 21]. Column weights include the translation and exclude the row index. -/

open Matrix Finset
open scoped BigOperators

namespace ExchangeableArrays
noncomputable section

def columnWeightedShiftedHankelMatrix {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) : Matrix (Fin N) (Fin N) R :=
  if lam.length ≤ N then Matrix.of (fun i j =>
    ((j.val + lam.part (N-1-j.val) + h : ℕ) : R) *
      ψ (shiftedHankelIndex N lam i j + h)) else 0

/-- The weighted column part of the translated cofactor inner product. -/
def columnWeightedShiftedHankelTrace {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N : ℕ) (lam : HankelPartition) (h : ℕ) : R :=
  ((shiftedHankelMatrix ψ N lam 0).adjugate *
    columnWeightedShiftedHankelMatrix ψ N lam h).trace

@[simp] theorem columnWeightedShiftedHankelTrace_eq_zero_of_length_lt
    {R : Type*} [CommRing R] (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition)
    (h : ℕ) (hL : N < lam.length) : columnWeightedShiftedHankelTrace ψ N lam h = 0 := by
  simp [columnWeightedShiftedHankelTrace, columnWeightedShiftedHankelMatrix,
    shiftedHankelMatrix, not_le.mpr hL]

private def slotColumnWeightedMatrix (ψ : ℕ → ℂ) {N : ℕ}
    (u : Fin N) (M h : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i q => (((if q = u then M else q.val) + h : ℕ) : ℂ) *
    ψ (i.val + (if q = u then M else q.val) + h)

private def slotColumnWeightedTrace (ψ : ℕ → ℂ) {N : ℕ}
    (u : Fin N) (M h : ℕ) : ℂ :=
  ((slotMatrix ψ u M 0).adjugate * slotColumnWeightedMatrix ψ u M h).trace

private theorem slotColumnWeightedTrace_eq (ψ : ℕ → ℂ) {N : ℕ}
    (u : Fin N) (M h : ℕ) :
    slotColumnWeightedTrace ψ u M h =
      ((M+h : ℕ) : ℂ) * slotDet ψ u (M+h) +
      ∑ e ∈ univ.erase u, ((e.val+h : ℕ) : ℂ) * doubleSlotDet ψ u e M (e.val+h) := by
  rw [slotColumnWeightedTrace, trace_adjugate_mul_eq_sum_det_updateCol]
  have hc (q : Fin N) :
      ((slotMatrix ψ u M 0).updateCol q (fun i => slotColumnWeightedMatrix ψ u M h i q)).det =
      (((if q = u then M else q.val) + h : ℕ) : ℂ) *
        ((slotMatrix ψ u M 0).updateCol q (fun i => slotMatrix ψ u M h i q)).det := by
    change ((slotMatrix ψ u M 0).updateCol q
      ((((if q = u then M else q.val) + h : ℕ) : ℂ) •
        (fun i => slotMatrix ψ u M h i q))).det = _
    exact Matrix.det_updateCol_smul _ _ _ _
  simp_rw [hc]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), add_comm]
  congr 1
  · simp only [ite_true]
    congr 1
    unfold slotDet
    congr 1
    ext i q
    by_cases hq : q = u <;> simp [slotMatrix, hq, Nat.add_assoc]
  · apply Finset.sum_congr rfl
    intro e he
    simp only [ite_eq_right (Finset.mem_erase.mp he).1]
    congr 1
    unfold doubleSlotDet
    congr 1
    ext i q
    by_cases hq : q = e
    · subst q
      simp [slotMatrix, (Finset.mem_erase.mp he).1, Nat.add_assoc]
    · simp [hq]

private theorem slotExponent_eq_hook {n : ℕ} (u q : Fin (n+1)) (r : ℕ) (hr : 0 < r) :
    (if q = u then n+r else q.val) =
      (hankelColumnSlide u q).val +
        (hookByArmLeg r (n-u.val) hr).part (n-(hankelColumnSlide u q).val) := by
  have hu := u.isLt
  have hq := q.isLt
  have hp (i : ℕ) : (hookByArmLeg r (n-u.val) hr).part i =
      if i = 0 then r else if i < n-u.val+1 then 1 else 0 := by
    rw [hookByArmLeg, hookHankelPartition_part]
    have hx : r + (n-u.val) - (n-u.val+1) + 1 = r := by omega
    rw [hx]
  rw [hankelColumnSlide_val, hp]
  rcases lt_trichotomy q u with hlt | heq | hgt
  · have hval : q.val < u.val := hlt
    simp only [ite_eq_right hlt.ne, ite_eq_left hval]
    have hz : n-q.val ≠ 0 := by omega
    have hn : ¬ n-q.val < n-u.val+1 := by omega
    simp [hz, hn]
  · subst q
    simp
  · have hval : u.val < q.val := hgt
    simp only [ite_eq_right hgt.ne', ite_eq_right (not_lt.mpr hval.le),
      ite_eq_right hval.ne']
    have hz : n-(q.val-1) ≠ 0 := by omega
    have hn : n-(q.val-1) < n-u.val+1 := by omega
    simp only [ite_eq_right hz, ite_eq_left hn]
    omega

private theorem adjugateTrace_permute_columns {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) (σ : Equiv.Perm (Fin N)) :
    (((A.submatrix id σ).adjugate) * B.submatrix id σ).trace =
      (((Equiv.Perm.sign σ : ℤ) : ℂ)) * (A.adjugate * B).trace := by
  have hd (i j : Fin N) :
      HasDerivAt (fun t : ℂ => (A + t • B) i j) (B i j) 0 := by
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℂ)).mul_const (B i j)).const_add (A i j))
  have hA := hasDerivAt_matrix_det_of_entry_jets (fun t : ℂ => A + t • B) B 0 hd
  have hP := hasDerivAt_matrix_det_of_entry_jets
    (fun t : ℂ => (A + t • B).submatrix id σ) (B.submatrix id σ) 0
    (fun i j => hd i (σ j))
  simp only [zero_smul, add_zero] at hA hP
  have hf : (fun t : ℂ => ((A + t • B).submatrix id σ).det) =
      fun t => (((Equiv.Perm.sign σ : ℤ) : ℂ)) * (A + t • B).det := by
    funext t
    exact Matrix.det_permute' σ _
  rw [hf] at hP
  exact hP.unique (hA.const_mul _)

private theorem slotColumnWeightedTrace_hook (ψ : ℕ → ℂ) {n : ℕ}
    (u : Fin (n+1)) (r : ℕ) (hr : 0 < r) (h : ℕ) :
    slotColumnWeightedTrace ψ u (n+r) h = (-1 : ℂ)^(n-u.val) *
      columnWeightedShiftedHankelTrace ψ (n+1) (hookByArmLeg r (n-u.val) hr) h := by
  let lam := hookByArmLeg r (n-u.val) hr
  have hL : lam.length ≤ n+1 := by simp [lam]
  have hb : slotMatrix ψ u (n+r) 0 =
      (shiftedHankelMatrix ψ (n+1) lam 0).submatrix id (hankelColumnSlide u) := by
    ext i q
    simp only [slotMatrix, shiftedHankelMatrix, ite_eq_left hL, Matrix.submatrix_apply,
      Matrix.of_apply, shiftedHankelIndex, id_eq, Nat.add_sub_cancel, Nat.add_zero]
    dsimp only [lam]
    rw [Nat.add_assoc, ← slotExponent_eq_hook u q r hr]
  have hw : slotColumnWeightedMatrix ψ u (n+r) h =
      (columnWeightedShiftedHankelMatrix ψ (n+1) lam h).submatrix id (hankelColumnSlide u) := by
    ext i q
    simp only [slotColumnWeightedMatrix, columnWeightedShiftedHankelMatrix, ite_eq_left hL,
      Matrix.submatrix_apply, Matrix.of_apply, shiftedHankelIndex, id_eq, Nat.add_sub_cancel]
    have he := slotExponent_eq_hook u q r hr
    dsimp only [lam]
    rw [← he]
    congr 2
    omega
  rw [slotColumnWeightedTrace, hb, hw, adjugateTrace_permute_columns, hankelColumnSlide_sign]
  push_cast
  rfl

private def weightedHighTerm (ψ : ℕ → ℂ) (M b : ℕ) {n : ℕ}
    (u e : Fin (n+1)) : ℂ :=
  if u ≠ e ∧ n+1 ≤ e.val + holeShift b u then
    ((e.val + holeShift b u : ℕ) : ℂ) *
      doubleSlotDet ψ u e M (e.val + holeShift b u) else 0

private def weightedLowTerm (ψ : ℕ → ℂ) (M b : ℕ) {n : ℕ}
    (u e : Fin (n+1)) : ℂ :=
  if u ≠ e ∧ e.val + holeShift b u = u.val then
    -(u.val : ℂ) * slotDet ψ e M else 0

private theorem weightedDoubleSlotDet_sum (ψ : ℕ → ℂ) (M : ℕ) {n b : ℕ}
    (u : Fin (n+1)) (hu : u ∈ holeSet n b) :
    (∑ e ∈ univ.erase u, ((e.val + holeShift b u : ℕ) : ℂ) *
      doubleSlotDet ψ u e M (e.val + holeShift b u)) =
      (∑ e : Fin (n+1), weightedHighTerm ψ M b u e) +
        ∑ e : Fin (n+1), weightedLowTerm ψ M b u e := by
  have hul := u.isLt
  rw [mem_holeSet] at hu
  rw [← sum_add_distrib]
  calc
    _ = ∑ e ∈ univ.erase u, (weightedHighTerm ψ M b u e + weightedLowTerm ψ M b u e) := by
      apply sum_congr rfl
      intro e he
      have hne := (mem_erase.mp he).1.symm
      by_cases hh : n+1 ≤ e.val + holeShift b u
      · have hl : e.val + holeShift b u ≠ u.val := by omega
        simp [weightedHighTerm, weightedLowTerm, hne, hh, hl]
      · by_cases hl : e.val + holeShift b u = u.val
        · have hno : ¬ n+1 ≤ u.val := by omega
          simp [weightedHighTerm, weightedLowTerm, hne, hl, hno, doubleSlotDet_fill ψ hne]
        · have he' : e.val + holeShift b u ≠ e.val := by unfold holeShift; omega
          simp [weightedHighTerm, weightedLowTerm, hne, hh, hl,
            doubleSlotDet_collision ψ M _ (by omega) hl he']
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro e _ he
      have heq : e = u := by simpa using he
      subst e
      simp [weightedHighTerm, weightedLowTerm]

private theorem weightedHighTerm_sum_zero (ψ : ℕ → ℂ) (M n b : ℕ) :
    (∑ u ∈ holeSet n b, ∑ e : Fin (n+1), weightedHighTerm ψ M b u e) = 0 := by
  have hrestrict (u : Fin (n+1)) (hu : u ∈ holeSet n b) :
      (∑ e ∈ holeSet n b, weightedHighTerm ψ M b u e) =
        ∑ e : Fin (n+1), weightedHighTerm ψ M b u e := by
    apply sum_subset (subset_univ _)
    intro e _ he
    rw [mem_holeSet] at hu he
    have h := u.isLt
    have hno : ¬ n+1 ≤ e.val + holeShift b u := by unfold holeShift; omega
    simp [weightedHighTerm, hno]
  have hswap (u e : Fin (n+1)) (hu : u ∈ holeSet n b) (he : e ∈ holeSet n b) :
      weightedHighTerm ψ M b u e = -weightedHighTerm ψ M b e u := by
    rw [mem_holeSet] at hu he
    have heq : e.val + holeShift b u = u.val + holeShift b e := by unfold holeShift; omega
    by_cases hne : u = e
    · subst e
      simp [weightedHighTerm]
    · by_cases hL : n+1 ≤ e.val + holeShift b u
      · have hL' : n+1 ≤ u.val + holeShift b e := heq ▸ hL
        have h₁ : u ≠ e ∧ n+1 ≤ e.val + holeShift b u := ⟨hne, hL⟩
        have h₂ : e ≠ u ∧ n+1 ≤ u.val + holeShift b e := ⟨Ne.symm hne, hL'⟩
        simp only [weightedHighTerm, ite_eq_left h₁, ite_eq_left h₂]
        rw [heq, doubleSlotDet_swap ψ hne M]
        ring
      · have hL' : ¬ n+1 ≤ u.val + holeShift b e := heq ▸ hL
        simp [weightedHighTerm, hL, hL']
  let S := ∑ u ∈ holeSet n b, ∑ e ∈ holeSet n b, weightedHighTerm ψ M b u e
  have hS : S = -S := by
    calc
      S = ∑ u ∈ holeSet n b, ∑ e ∈ holeSet n b, weightedHighTerm ψ M b e u := Finset.sum_comm
      _ = -S := by
        dsimp only [S]
        simp only [← sum_neg_distrib]
        apply sum_congr rfl
        intro u hu
        apply sum_congr rfl
        intro e he
        exact hswap e u he hu
  have hz : S = 0 := by linear_combination (1/2 : ℂ) * hS
  calc
    _ = S := sum_congr rfl fun u hu => (hrestrict u hu).symm
    _ = 0 := hz

private theorem weightedLowTerm_sum (ψ : ℕ → ℂ) (M : ℕ) {n b : ℕ}
    (u : Fin (n+1)) (hu : u ∈ holeSet n b) :
    (∑ e : Fin (n+1), weightedLowTerm ψ M b u e) =
      if b ≤ n then -(u.val : ℂ) * slotDet ψ (shiftHole n b 0) M else 0 := by
  rw [mem_holeSet] at hu
  by_cases hb : b ≤ n
  · rw [ite_eq_left hb]
    let e₀ : Fin (n+1) := shiftHole n b 0
    have hv : e₀.val = n-b := by simp [e₀, shiftHole]
    have hne : u ≠ e₀ := fun he => by have := congrArg Fin.val he; omega
    have heq : e₀.val + holeShift b u = u.val := by unfold holeShift; omega
    rw [Finset.sum_eq_single e₀]
    · simp [weightedLowTerm, hne, heq, e₀]
    · intro e _ he
      have hv' : e.val ≠ e₀.val := fun h => he (Fin.ext h)
      have hno : e.val + holeShift b u ≠ u.val := by unfold holeShift; omega
      simp [weightedLowTerm, hno]
    · simp
  · rw [ite_eq_right hb]
    apply sum_eq_zero
    intro e _
    have hno : e.val + holeShift b u ≠ u.val := by unfold holeShift; omega
    simp [weightedLowTerm, hno]

private theorem signed_weighted_trace_sub_det (ψ : ℕ → ℂ) (n r b h : ℕ) (hr : 0 < r)
    (hh : h ∈ Icc 1 b) :
    (-1 : ℂ)^h *
      (columnWeightedShiftedHankelTrace ψ (n+1) (hookByArmLeg r (b-h) hr) h -
        ((n+r+h : ℕ) : ℂ) *
          shiftedHankelDet ψ (n+1) (hookByArmLeg (r+h) (b-h) (by omega))) =
      if b-h ≤ n then (-1 : ℂ)^b *
        (∑ e ∈ univ.erase (shiftHole n b h),
          ((e.val + holeShift b (shiftHole n b h) : ℕ) : ℂ) *
            doubleSlotDet ψ (shiftHole n b h) e (n+r)
              (e.val + holeShift b (shiftHole n b h))) else 0 := by
  have hh' := mem_Icc.mp hh
  by_cases hbn : b-h ≤ n
  · rw [ite_eq_left hbn]
    let u := shiftHole n b h
    have hu : u.val = n-(b-h) := rfl
    have hd : n-u.val = b-h := by omega
    have hshift : holeShift b u = h := by unfold holeShift; omega
    have htrace := slotColumnWeightedTrace_hook ψ u r hr h
    have hdet := slotDet_hook ψ u (r+h) (by omega)
    rw [hd] at htrace hdet
    rw [← Nat.add_assoc] at hdet
    change _ = (-1 : ℂ)^b *
      ∑ e ∈ univ.erase u, ((e.val + holeShift b u : ℕ) : ℂ) *
        doubleSlotDet ψ u e (n+r) (e.val + holeShift b u)
    have hsum : (∑ e ∈ univ.erase u, ((e.val+h : ℕ) : ℂ) *
        doubleSlotDet ψ u e (n+r) (e.val+h)) =
        slotColumnWeightedTrace ψ u (n+r) h -
          ((n+r+h : ℕ) : ℂ) * slotDet ψ u (n+r+h) := by
      rw [slotColumnWeightedTrace_eq]
      ring
    rw [hshift, hsum, htrace, hdet]
    have hsign : (-1 : ℂ)^b = (-1 : ℂ)^h * (-1 : ℂ)^(b-h) := by
      rw [← pow_add, Nat.add_sub_of_le hh'.2]
    have hs : (-1 : ℂ)^(b-h) * (-1 : ℂ)^(b-h) = 1 := by
      rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
    rw [hsign]
    calc
      _ = ((-1 : ℂ)^h * ((-1 : ℂ)^(b-h) * (-1 : ℂ)^(b-h))) *
        (columnWeightedShiftedHankelTrace ψ (n+1) (hookByArmLeg r (b-h) hr) h -
          ((n+r+h : ℕ) : ℂ) *
            shiftedHankelDet ψ (n+1) (hookByArmLeg (r+h) (b-h) (by omega))) := by
        rw [hs, mul_one]
      _ = _ := by ring
  · rw [ite_eq_right hbn, columnWeightedShiftedHankelTrace_eq_zero_of_length_lt,
      shiftedHankelDet_eq_zero_of_length_lt, mul_zero, sub_zero, mul_zero]
    all_goals simp only [hookByArmLeg_length]; omega

private theorem columnWeightedShiftedHankelTrace_hook_alternating_succ
    (ψ : ℕ → ℂ) (n r b : ℕ) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) *
      columnWeightedShiftedHankelTrace ψ (n+1) (hookByArmLeg r (b-h) hr) h) =
    (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) * ((n+r+h : ℕ) : ℂ) *
      shiftedHankelDet ψ (n+1) (hookByArmLeg (r+h) (b-h) (by omega))) +
      (∑ h ∈ Icc 1 b, ((n : ℂ)-(b : ℂ)+(h : ℂ))) *
        shiftedHankelDet ψ (n+1) (hookByArmLeg r b hr) := by
  let f (u : Fin (n+1)) :=
    ∑ e ∈ univ.erase u, ((e.val + holeShift b u : ℕ) : ℂ) *
      doubleSlotDet ψ u e (n+r) (e.val + holeShift b u)
  have hdiff :
      (∑ h ∈ Icc 1 b, (-1 : ℂ)^h *
        (columnWeightedShiftedHankelTrace ψ (n+1) (hookByArmLeg r (b-h) hr) h -
          ((n+r+h : ℕ) : ℂ) *
            shiftedHankelDet ψ (n+1) (hookByArmLeg (r+h) (b-h) (by omega)))) =
      -(∑ h ∈ Icc 1 b, ((n : ℂ)-(b : ℂ)+(h : ℂ))) *
        shiftedHankelDet ψ (n+1) (hookByArmLeg r b hr) := by
    calc
      _ = ∑ h ∈ Icc 1 b, if b-h ≤ n then (-1 : ℂ)^b * f (shiftHole n b h) else 0 :=
        sum_congr rfl fun h hh => signed_weighted_trace_sub_det ψ n r b h hr hh
      _ = (-1 : ℂ)^b * ∑ u ∈ holeSet n b, f u := by
        rw [← sum_hook_holes, Finset.mul_sum]
        apply sum_congr rfl
        intro h _
        split_ifs <;> simp
      _ = (-1 : ℂ)^b * ∑ u ∈ holeSet n b, ∑ e : Fin (n+1), weightedLowTerm ψ (n+r) b u e := by
        congr 1
        have hh := sum_congr (f := f) rfl fun u hu => weightedDoubleSlotDet_sum ψ (n+r) u hu
        rw [hh, sum_add_distrib, weightedHighTerm_sum_zero, zero_add]
      _ = (-1 : ℂ)^b * ∑ u ∈ holeSet n b,
          (if b ≤ n then -(u.val : ℂ) * slotDet ψ (shiftHole n b 0) (n+r) else 0) := by
        congr 1
        exact sum_congr rfl fun u hu => weightedLowTerm_sum ψ (n+r) u hu
      _ = _ := by
        by_cases hb : b ≤ n
        · simp only [hb, ite_true]
          have hconst : (∑ u ∈ holeSet n b, -(u.val : ℂ) * slotDet ψ (shiftHole n b 0) (n+r)) =
              -(∑ u ∈ holeSet n b, (u.val : ℂ)) * slotDet ψ (shiftHole n b 0) (n+r) := by
            rw [← Finset.sum_mul, Finset.sum_neg_distrib]
          have hsum : (∑ u ∈ holeSet n b, (u.val : ℂ)) =
              ∑ h ∈ Icc 1 b, ((n : ℂ)-(b : ℂ)+(h : ℂ)) := by
            rw [← sum_hook_holes n b (fun u => (u.val : ℂ))]
            apply sum_congr rfl
            intro h hh
            have hle : b-h ≤ n := (Nat.sub_le _ _).trans hb
            rw [ite_eq_left hle]
            have he : (shiftHole n b h).val = n-b+h := by
              have := mem_Icc.mp hh
              simp only [shiftHole]
              omega
            rw [he, Nat.cast_add, Nat.cast_sub hb]
          rw [hconst, hsum]
          have he := slotDet_hook ψ (shiftHole n b 0) r hr
          have hidx : n-(shiftHole n b 0).val = b := by simp [shiftHole]; omega
          rw [hidx] at he
          rw [he]
          have hs : (-1 : ℂ)^b * (-1 : ℂ)^b = 1 := by
            rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
          calc
            _ = -(∑ h ∈ Icc 1 b, ((n : ℂ)-(b : ℂ)+(h : ℂ))) *
              ((-1 : ℂ)^b * (-1 : ℂ)^b) *
                shiftedHankelDet ψ (n+1) (hookByArmLeg r b hr) := by ring
            _ = _ := by rw [hs, mul_one]
        · have hD := shiftedHankelDet_eq_zero_of_length_lt ψ (n+1) (hookByArmLeg r b hr)
            (by simp [hookByArmLeg_length]; omega)
          simp [hb, hD]
  simp only [mul_sub, sum_sub_distrib] at hdiff
  simp only [pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib]
  simp only [mul_assoc] at hdiff ⊢
  linear_combination -hdiff

/-- The column contribution [69, Lemma 21], valid in every positive rank,
including hooks whose length exceeds that rank. Subtraction is in ℂ. -/
theorem columnWeightedShiftedHankelTrace_hook_alternating
    (ψ : ℕ → ℂ) (N : ℕ) (hN : 0 < N) (r b : ℕ) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) *
      columnWeightedShiftedHankelTrace ψ N (hookByArmLeg r (b-h) hr) h) =
    (∑ h ∈ Icc 1 b, (-1 : ℂ)^(h+1) * ((N : ℂ)-1+(r : ℂ)+(h : ℂ)) *
      shiftedHankelDet ψ N (hookByArmLeg (r+h) (b-h) (by omega))) +
      (∑ h ∈ Icc 1 b, ((N : ℂ)-1-(b : ℂ)+(h : ℂ))) *
        shiftedHankelDet ψ N (hookByArmLeg r b hr) := by
  cases N with
  | zero => omega
  | succ n =>
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      columnWeightedShiftedHankelTrace_hook_alternating_succ ψ n r b hr

end
end ExchangeableArrays
