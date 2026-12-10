import ExchangeableArrays.HankelHookExpansions
import Mathlib.Tactic.LinearCombination

/-! Hook translations for determinants with arbitrary row-dependent entry sequences. -/

open Finset Matrix
open scoped BigOperators

namespace ExchangeableArrays

/-- The hook with first row of length `r` and `b` additional rows of length one. -/
def hookByArmLeg (r b : ℕ) (hr : 0 < r) : HankelPartition :=
  hookHankelPartition (r + b) (b + 1) (by omega) (by omega)

@[simp] theorem hookByArmLeg_length (r b : ℕ) (hr : 0 < r) :
    (hookByArmLeg r b hr).length = b + 1 := by simp [hookByArmLeg]


/-- A shifted determinant matrix whose entry sequence may vary by row. -/
def shiftedHankelMatrixFromRows {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) (lam : HankelPartition) (h : ℕ) : Matrix (Fin N) (Fin N) R :=
  if lam.length ≤ N then
    Matrix.of fun i j => ψ i (j.val + lam.part (N - 1 - j.val) + h)
  else 0

/-- The row-dependent shifted determinant with the partition-length cutoff. -/
def shiftedHankelDetFromRows {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) (lam : HankelPartition) : R :=
  if lam.length ≤ N then (shiftedHankelMatrixFromRows ψ lam 0).det else 0

/-- The trace-adjugate translation for the row-dependent determinant. -/
def shiftedHankelTraceFromRows {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) (lam : HankelPartition) (h : ℕ) : R :=
  ((shiftedHankelMatrixFromRows ψ lam 0).adjugate * shiftedHankelMatrixFromRows ψ lam h).trace

@[simp] theorem shiftedHankelMatrixFromRows_scalar {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    shiftedHankelMatrixFromRows (fun i : Fin N => fun m => ψ (i.val + m)) lam h =
      shiftedHankelMatrix ψ N lam h := by
  unfold shiftedHankelMatrixFromRows shiftedHankelMatrix
  split_ifs
  · ext i j
    simp only [Matrix.of_apply, shiftedHankelIndex, Nat.add_assoc]
  · rfl

@[simp] theorem shiftedHankelDetFromRows_scalar {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) :
    shiftedHankelDetFromRows (fun i : Fin N => fun m => ψ (i.val + m)) lam =
      shiftedHankelDet ψ N lam := by
  simp only [shiftedHankelDetFromRows, shiftedHankelDet, shiftedHankelMatrixFromRows_scalar]

@[simp] theorem shiftedHankelTraceFromRows_scalar {R : Type*} [CommRing R]
    (ψ : ℕ → R) (N : ℕ) (lam : HankelPartition) (h : ℕ) :
    shiftedHankelTraceFromRows (fun i : Fin N => fun m => ψ (i.val + m)) lam h =
      shiftedHankelTrace ψ N lam h := by
  simp only [shiftedHankelTraceFromRows, shiftedHankelTrace, shiftedHankelMatrixFromRows_scalar]

@[simp] theorem shiftedHankelDetFromRows_eq_zero_of_length_lt {R : Type*} [CommRing R]
    {N : ℕ} (ψ : Fin N → ℕ → R) (lam : HankelPartition) (hlam : N < lam.length) :
    shiftedHankelDetFromRows ψ lam = 0 := by
  simp [shiftedHankelDetFromRows, not_le.mpr hlam]

@[simp] theorem shiftedHankelTraceFromRows_eq_zero_of_length_lt {R : Type*} [CommRing R]
    {N : ℕ} (ψ : Fin N → ℕ → R) (lam : HankelPartition) (h : ℕ) (hlam : N < lam.length) :
    shiftedHankelTraceFromRows ψ lam h = 0 := by
  simp [shiftedHankelTraceFromRows, shiftedHankelMatrixFromRows, not_le.mpr hlam]

def slotMatrixFromRows {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) (u : Fin N) (M h : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => ψ i ((if j = u then M else j.val) + h)

def slotDetFromRows {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) (u : Fin N) (M : ℕ) : R :=
  (slotMatrixFromRows ψ u M 0).det

private def slotTraceFromRows {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) (u : Fin N) (M h : ℕ) : R :=
  ((slotMatrixFromRows ψ u M 0).adjugate * slotMatrixFromRows ψ u M h).trace

private theorem slotMatrixFromRows_hook {R : Type*} [CommRing R] {n : ℕ}
    (ψ : Fin (n + 1) → ℕ → R) (u : Fin (n + 1)) (r : ℕ) (hr : 0 < r) (h : ℕ) :
    slotMatrixFromRows ψ u (n + r) h =
      (shiftedHankelMatrixFromRows ψ (hookByArmLeg r (n - u.val) hr) h).submatrix
        id (hankelColumnSlide u) := by
  have hu := u.isLt
  have hlen : (hookByArmLeg r (n - u.val) hr).length ≤ n + 1 := by simp
  have he (k : ℕ) :
      (hookByArmLeg r (n - u.val) hr).part k =
        if k = 0 then r else if k < n - u.val + 1 then 1 else 0 := by
    rw [hookByArmLeg, hookHankelPartition_part]
    rw [show r + (n - u.val) - (n - u.val + 1) + 1 = r by omega]
  ext i q
  simp only [slotMatrixFromRows, shiftedHankelMatrixFromRows, ite_eq_left hlen,
    Matrix.submatrix_apply, Matrix.of_apply, id_eq, hankelColumnSlide_val, he,
    Nat.add_sub_cancel]
  have hq := q.isLt
  rcases lt_trichotomy q u with hqu | rfl | huq
  · have hqv : q.val < u.val := hqu
    have hz : n - q.val ≠ 0 := by omega
    have he : ¬ n - q.val < n - u.val + 1 := by omega
    simp [hqu.ne, hqv, hz, he]
  · simp
  · have huv : u.val < q.val := huq
    have hz : n - (q.val - 1) ≠ 0 := by omega
    have he : n - (q.val - 1) < n - u.val + 1 := by omega
    have hs : q.val - 1 + 1 = q.val := by omega
    simp [huq.ne', not_lt.mpr huv.le, huv.ne', hz, he, hs]

theorem slotDetFromRows_hook {R : Type*} [CommRing R] {n : ℕ}
    (ψ : Fin (n + 1) → ℕ → R) (u : Fin (n + 1)) (r : ℕ) (hr : 0 < r) :
    slotDetFromRows ψ u (n + r) = (-1 : R)^(n - u.val) *
      shiftedHankelDetFromRows ψ (hookByArmLeg r (n - u.val) hr) := by
  have hlen : (hookByArmLeg r (n - u.val) hr).length ≤ n + 1 := by simp
  unfold slotDetFromRows
  rw [slotMatrixFromRows_hook ψ u r hr, Matrix.det_permute', hankelColumnSlide_sign]
  simp only [shiftedHankelDetFromRows, ite_eq_left hlen, Nat.add_sub_cancel]
  push_cast
  simp

private theorem trace_adjugate_mul_permuteCols {R : Type*} [CommRing R] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) (σ : Equiv.Perm (Fin N)) :
    ((A.submatrix id σ).adjugate * B.submatrix id σ).trace =
      ((Equiv.Perm.sign σ : ℤ) : R) * (A.adjugate * B).trace := by
  rw [trace_adjugate_mul_eq_sum_det_updateCol, trace_adjugate_mul_eq_sum_det_updateCol, mul_sum]
  let f (j : Fin N) :=
    ((Equiv.Perm.sign σ : ℤ) : R) * (A.updateCol j (fun i => B i j)).det
  calc
    _ = ∑ j, f (σ j) := by
      apply sum_congr rfl
      intro j _
      have hm :
          (A.submatrix id σ).updateCol j (fun i => (B.submatrix id σ) i j) =
            (A.updateCol (σ j) (fun i => B i (σ j))).submatrix id σ := by
        ext i k
        simp only [Matrix.updateCol_apply, Matrix.submatrix_apply, id_eq, σ.injective.eq_iff]
      rw [hm, Matrix.det_permute']
    _ = _ := Equiv.sum_comp σ f

private theorem slotTraceFromRows_hook {R : Type*} [CommRing R] {n : ℕ}
    (ψ : Fin (n + 1) → ℕ → R) (u : Fin (n + 1)) (r : ℕ) (hr : 0 < r) (h : ℕ) :
    slotTraceFromRows ψ u (n + r) h = (-1 : R)^(n - u.val) *
      shiftedHankelTraceFromRows ψ (hookByArmLeg r (n - u.val) hr) h := by
  simp only [slotTraceFromRows, slotMatrixFromRows_hook ψ u r hr,
    trace_adjugate_mul_permuteCols, hankelColumnSlide_sign, Nat.add_sub_cancel,
    shiftedHankelTraceFromRows]
  push_cast
  simp

def doubleSlotDetFromRows {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) (u e : Fin N) (M L : ℕ) : R :=
  ((slotMatrixFromRows ψ u M 0).updateCol e (fun i => ψ i L)).det

private theorem slotTraceFromRows_eq {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) (u : Fin N) (M h : ℕ) :
    slotTraceFromRows ψ u M h = slotDetFromRows ψ u (M + h) +
      ∑ e ∈ (univ.erase u), doubleSlotDetFromRows ψ u e M (e.val + h) := by
  rw [slotTraceFromRows, trace_adjugate_mul_eq_sum_det_updateCol]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u), add_comm]
  congr 1
  · unfold slotDetFromRows
    congr 1
    ext i j
    by_cases hj : j = u <;> simp [slotMatrixFromRows, hj]
  · apply Finset.sum_congr rfl
    intro e he
    simp only [doubleSlotDetFromRows, slotMatrixFromRows, Matrix.of_apply,
      ite_eq_right (Finset.mem_erase.mp he).1]

theorem doubleSlotDetFromRows_swap {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) {u e : Fin N} (hne : u ≠ e) (M L : ℕ) :
    doubleSlotDetFromRows ψ u e M L = -doubleSlotDetFromRows ψ e u M L := by
  let A := (slotMatrixFromRows ψ u M 0).updateCol e (fun i => ψ i L)
  let B := (slotMatrixFromRows ψ e M 0).updateCol u (fun i => ψ i L)
  have hmat : A = B.submatrix id (Equiv.swap u e) := by
    ext i q
    rcases eq_or_ne q u with rfl | hqu
    · simp [A, B, Matrix.submatrix_apply, slotMatrixFromRows, hne, hne.symm]
    rcases eq_or_ne q e with rfl | hqe
    · simp [A, B, Matrix.submatrix_apply, slotMatrixFromRows]
    simp [A, B, Matrix.submatrix_apply, slotMatrixFromRows, hqu, hqe,
      Equiv.swap_apply_of_ne_of_ne hqu hqe]
  change A.det = -B.det
  rw [hmat, Matrix.det_permute', Equiv.Perm.sign_swap hne]
  simp

theorem doubleSlotDetFromRows_fill {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) {u e : Fin N} (hne : u ≠ e) (M : ℕ) :
    doubleSlotDetFromRows ψ u e M u.val = -slotDetFromRows ψ e M := by
  rw [doubleSlotDetFromRows_swap ψ hne]
  congr 1
  unfold doubleSlotDetFromRows slotDetFromRows
  congr 1
  ext i q
  rcases eq_or_ne q u with rfl | hqu
  · simp [slotMatrixFromRows, hne]
  · simp [hqu]

theorem doubleSlotDetFromRows_collision {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) {u e : Fin N} (M L : ℕ)
    (hL : L < N) (hneU : L ≠ u.val) (hneE : L ≠ e.val) :
    doubleSlotDetFromRows ψ u e M L = 0 := by
  let q : Fin N := ⟨L, hL⟩
  have hqu : q ≠ u := fun h => hneU (congrArg Fin.val h)
  have hqe : q ≠ e := fun h => hneE (congrArg Fin.val h)
  have hcol : (fun i => ψ i L) = fun i => slotMatrixFromRows ψ u M 0 i q := by
    funext i
    simp [slotMatrixFromRows, hqu, q]
  rw [doubleSlotDetFromRows, hcol]
  exact Matrix.det_updateCol_eq_zero hqe

def holeShift {n : ℕ} (b : ℕ) (u : Fin (n + 1)) : ℕ := b + u.val - n

def holeSet (n b : ℕ) : Finset (Fin (n + 1)) :=
  univ.filter fun u => n < b + u.val

theorem mem_holeSet {n b : ℕ} (u : Fin (n + 1)) :
    u ∈ holeSet n b ↔ n < b + u.val := by simp [holeSet]

def shiftHole (n b h : ℕ) : Fin (n + 1) := ⟨n - (b - h), by omega⟩

theorem sum_hook_holes {R : Type*} [AddCommMonoid R] (n b : ℕ)
    (f : Fin (n + 1) → R) :
    (∑ h ∈ Icc 1 b, if b - h ≤ n then f (shiftHole n b h) else 0) =
      ∑ u ∈ holeSet n b, f u := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij' (fun h _ => shiftHole n b h) (fun u _ => holeShift b u) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, mem_Icc] at hh
    rw [mem_holeSet]
    simp only [shiftHole]
    omega
  · intro u hu
    rw [mem_holeSet] at hu
    have hul := u.isLt
    simp only [Finset.mem_filter, mem_Icc, holeShift]
    omega
  · intro h hh
    simp only [Finset.mem_filter, mem_Icc] at hh
    simp only [holeShift, shiftHole]
    omega
  · intro u hu
    rw [mem_holeSet] at hu
    have hul := u.isLt
    apply Fin.ext
    simp only [shiftHole, holeShift]
    omega
  · intros
    rfl

private def highTermFromRows {R : Type*} [CommRing R] {n : ℕ}
    (ψ : Fin (n + 1) → ℕ → R) (M b : ℕ) (u e : Fin (n + 1)) : R :=
  if u ≠ e ∧ n + 1 ≤ e.val + holeShift b u then
    doubleSlotDetFromRows ψ u e M (e.val + holeShift b u)
  else 0

private def lowTermFromRows {R : Type*} [CommRing R] {n : ℕ}
    (ψ : Fin (n + 1) → ℕ → R) (M b : ℕ) (u e : Fin (n + 1)) : R :=
  if u ≠ e ∧ e.val + holeShift b u = u.val then -slotDetFromRows ψ e M else 0

private theorem doubleSlotDetFromRows_sum {R : Type*} [CommRing R] {n b : ℕ}
    (ψ : Fin (n + 1) → ℕ → R) (M : ℕ)
    (u : Fin (n + 1)) (hu : u ∈ holeSet n b) :
    (∑ e ∈ univ.erase u, doubleSlotDetFromRows ψ u e M (e.val + holeShift b u)) =
      (∑ e : Fin (n + 1), highTermFromRows ψ M b u e) + ∑ e : Fin (n + 1), lowTermFromRows ψ M b u e := by
  have hul := u.isLt
  rw [mem_holeSet] at hu
  rw [← sum_add_distrib]
  calc
    _ = ∑ e ∈ univ.erase u, (highTermFromRows ψ M b u e + lowTermFromRows ψ M b u e) := by
      apply sum_congr rfl
      intro e he
      have hne := (mem_erase.mp he).1.symm
      by_cases hh : n + 1 ≤ e.val + holeShift b u
      · have hl : e.val + holeShift b u ≠ u.val := by omega
        simp [highTermFromRows, lowTermFromRows, hne, hh, hl]
      · by_cases hl : e.val + holeShift b u = u.val
        · have hno : ¬ n + 1 ≤ u.val := by omega
          simp [highTermFromRows, lowTermFromRows, hne, hl, hno, doubleSlotDetFromRows_fill ψ hne]
        · have he' : e.val + holeShift b u ≠ e.val := by unfold holeShift; omega
          simp [highTermFromRows, lowTermFromRows, hne, hh, hl,
            doubleSlotDetFromRows_collision ψ M _ (by omega) hl he']
    _ = _ := by
      apply sum_subset (subset_univ _)
      intro e _ he
      have heq : e = u := by simpa using he
      subst e
      simp [highTermFromRows, lowTermFromRows]

private theorem highTermFromRows_sum_zero {R : Type*} [CommRing R] {n : ℕ}
    (ψ : Fin (n + 1) → ℕ → R) (M b : ℕ) :
    (∑ u ∈ holeSet n b, ∑ e : Fin (n + 1), highTermFromRows ψ M b u e) = 0 := by
  have hrestrict (u : Fin (n + 1)) (hu : u ∈ holeSet n b) :
      (∑ e ∈ holeSet n b, highTermFromRows ψ M b u e) =
        ∑ e : Fin (n + 1), highTermFromRows ψ M b u e := by
    apply sum_subset (subset_univ _)
    intro e _ he
    rw [mem_holeSet] at hu he
    have h := u.isLt
    have hno : ¬ n + 1 ≤ e.val + holeShift b u := by unfold holeShift; omega
    simp [highTermFromRows, hno]
  have hswap (u e : Fin (n + 1)) (hu : u ∈ holeSet n b) (he : e ∈ holeSet n b) :
      highTermFromRows ψ M b u e = -highTermFromRows ψ M b e u := by
    rw [mem_holeSet] at hu he
    have heq : e.val + holeShift b u = u.val + holeShift b e := by unfold holeShift; omega
    by_cases hne : u = e
    · subst e
      simp [highTermFromRows]
    · by_cases hL : n + 1 ≤ e.val + holeShift b u
      · have hL' : n + 1 ≤ u.val + holeShift b e := heq ▸ hL
        have h₁ : u ≠ e ∧ n + 1 ≤ e.val + holeShift b u := ⟨hne, hL⟩
        have h₂ : e ≠ u ∧ n + 1 ≤ u.val + holeShift b e := ⟨Ne.symm hne, hL'⟩
        simp only [highTermFromRows, ite_eq_left h₁, ite_eq_left h₂]
        rw [heq]
        exact doubleSlotDetFromRows_swap ψ hne M (u.val + holeShift b e)
      · have hL' : ¬ n + 1 ≤ u.val + holeShift b e := heq ▸ hL
        simp [highTermFromRows, hL, hL']
  calc
    _ = ∑ u ∈ holeSet n b, ∑ e ∈ holeSet n b, highTermFromRows ψ M b u e :=
      sum_congr rfl fun u hu => (hrestrict u hu).symm
    _ = 0 := by
      rw [← Finset.sum_product' _ _ (highTermFromRows ψ M b)]
      refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
      · intro p hp
        obtain ⟨hu, he⟩ := mem_product.mp hp
        change highTermFromRows ψ M b p.1 p.2 + highTermFromRows ψ M b p.2 p.1 = 0
        rw [hswap p.1 p.2 hu he, neg_add_cancel]
      · intro p _ hz heq
        have h := congrArg Prod.fst heq
        exact hz (by simp [highTermFromRows, show p.2 = p.1 from h])
      · intro p hp
        obtain ⟨hu, he⟩ := mem_product.mp hp
        exact mem_product.mpr ⟨he, hu⟩
      · intro p _
        exact Prod.swap_swap p

private theorem lowTermFromRows_sum {R : Type*} [CommRing R] {n b : ℕ}
    (ψ : Fin (n + 1) → ℕ → R) (M : ℕ)
    (u : Fin (n + 1)) (hu : u ∈ holeSet n b) :
    (∑ e : Fin (n + 1), lowTermFromRows ψ M b u e) =
      if b ≤ n then -slotDetFromRows ψ (shiftHole n b 0) M else 0 := by
  rw [mem_holeSet] at hu
  by_cases hb : b ≤ n
  · rw [ite_eq_left hb]
    let e₀ : Fin (n + 1) := shiftHole n b 0
    have hv : e₀.val = n - b := by simp [e₀, shiftHole]
    have hne : u ≠ e₀ := fun he => by have := congrArg Fin.val he; omega
    have heq : e₀.val + holeShift b u = u.val := by unfold holeShift; omega
    rw [Finset.sum_eq_single e₀]
    · simp [lowTermFromRows, hne, heq]
      rfl
    · intro e _ he
      have hv' : e.val ≠ e₀.val := fun h => he (Fin.ext h)
      have hno : e.val + holeShift b u ≠ u.val := by unfold holeShift; omega
      simp [lowTermFromRows, hno]
    · simp
  · rw [ite_eq_right hb]
    apply sum_eq_zero
    intro e _
    have hno : e.val + holeShift b u ≠ u.val := by unfold holeShift; omega
    simp [lowTermFromRows, hno]

private theorem neg_one_pow_square_rows {R : Type*} [CommRing R] (k : ℕ) : (-1 : R)^k * (-1 : R)^k = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

private theorem signed_trace_sub_det_rows {R : Type*} [CommRing R] {n : ℕ}
    (ψ : Fin (n + 1) → ℕ → R) (r b h : ℕ) (hr : 0 < r)
    (hh : h ∈ Icc 1 b) :
    (-1 : R)^h *
      (shiftedHankelTraceFromRows ψ (hookByArmLeg r (b - h) hr) h -
       shiftedHankelDetFromRows ψ (hookByArmLeg (r + h) (b - h) (by omega))) =
      if b - h ≤ n then (-1 : R)^b *
        (∑ e ∈ univ.erase (shiftHole n b h),
          doubleSlotDetFromRows ψ (shiftHole n b h) e (n + r) (e.val + holeShift b (shiftHole n b h)))
      else 0 := by
  have hh' := mem_Icc.mp hh
  by_cases hbn : b - h ≤ n
  · rw [ite_eq_left hbn]
    let u := shiftHole n b h
    have hu : u.val = n - (b - h) := rfl
    have hd : n - u.val = b - h := by omega
    have hshift : holeShift b u = h := by unfold holeShift; omega
    have htrace := slotTraceFromRows_hook ψ u r hr h
    have hdet := slotDetFromRows_hook ψ u (r + h) (by omega)
    rw [hd] at htrace hdet
    rw [← Nat.add_assoc] at hdet
    change _ = (-1 : R)^b *
      ∑ e ∈ univ.erase u, doubleSlotDetFromRows ψ u e (n + r) (e.val + holeShift b u)
    have hsum : (∑ e ∈ univ.erase u, doubleSlotDetFromRows ψ u e (n + r) (e.val + h)) =
        slotTraceFromRows ψ u (n + r) h - slotDetFromRows ψ u (n + r + h) := by
      rw [slotTraceFromRows_eq]
      ring
    rw [hshift, hsum, htrace, hdet]
    have hsign : (-1 : R)^b = (-1 : R)^h * (-1 : R)^(b - h) := by
      rw [← pow_add, Nat.add_sub_of_le hh'.2]
    rw [hsign]
    calc
      _ = ((-1 : R)^h * ((-1 : R)^(b - h) * (-1 : R)^(b - h))) *
          (shiftedHankelTraceFromRows ψ (hookByArmLeg r (b - h) hr) h -
            shiftedHankelDetFromRows ψ (hookByArmLeg (r + h) (b - h) (by omega))) := by
        rw [neg_one_pow_square_rows, mul_one]
      _ = _ := by ring
  · rw [ite_eq_right hbn, shiftedHankelTraceFromRows_eq_zero_of_length_lt,
      shiftedHankelDetFromRows_eq_zero_of_length_lt, sub_zero, mul_zero]
    all_goals simp only [hookByArmLeg_length]; omega

/-- The alternating hook-translation identity [69, Theorem 15, (28)].
Here the source length is `r+b` and the source height is `b+1`. -/
theorem shiftedHankelTraceFromRows_hook_alternating {R : Type*} [CommRing R] {N : ℕ}
    (ψ : Fin N → ℕ → R) (r b : ℕ) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1 : R)^h *
      shiftedHankelTraceFromRows ψ (hookByArmLeg r (b - h) hr) h) =
      (∑ h ∈ Icc 1 b, (-1 : R)^h *
        shiftedHankelDetFromRows ψ (hookByArmLeg (r + h) (b - h) (by omega))) -
        (b : R) * shiftedHankelDetFromRows ψ (hookByArmLeg r b hr) := by
  cases N with
  | zero => simp [shiftedHankelTraceFromRows_eq_zero_of_length_lt,
      shiftedHankelDetFromRows_eq_zero_of_length_lt, hookByArmLeg_length]
  | succ n =>
    let f (u : Fin (n + 1)) :=
      ∑ e ∈ univ.erase u, doubleSlotDetFromRows ψ u e (n + r) (e.val + holeShift b u)
    have hdiff :
        (∑ h ∈ Icc 1 b, (-1 : R)^h *
          (shiftedHankelTraceFromRows ψ (hookByArmLeg r (b - h) hr) h -
           shiftedHankelDetFromRows ψ (hookByArmLeg (r + h) (b - h) (by omega)))) =
          (-(b : R)) * shiftedHankelDetFromRows ψ (hookByArmLeg r b hr) := by
      calc
        _ = ∑ h ∈ Icc 1 b, if b - h ≤ n then (-1 : R)^b * f (shiftHole n b h) else 0 :=
          sum_congr rfl fun h hh => signed_trace_sub_det_rows ψ r b h hr hh
        _ = (-1 : R)^b * ∑ u ∈ holeSet n b, f u := by
          rw [← sum_hook_holes, Finset.mul_sum]
          apply sum_congr rfl
          intro h _
          split_ifs <;> simp
        _ = (-1 : R)^b * ∑ u ∈ holeSet n b, ∑ e : Fin (n + 1), lowTermFromRows ψ (n + r) b u e := by
          congr 1
          have h := sum_congr (f := f) rfl fun u hu => doubleSlotDetFromRows_sum ψ (n + r) u hu
          rw [h, sum_add_distrib, highTermFromRows_sum_zero, zero_add]
        _ = (-1 : R)^b * ∑ u ∈ holeSet n b,
              (if b ≤ n then -slotDetFromRows ψ (shiftHole n b 0) (n + r) else 0) := by
          congr 1
          exact sum_congr rfl fun u hu => lowTermFromRows_sum ψ (n + r) u hu
        _ = _ := by
          by_cases hb : b ≤ n
          · simp only [hb, ite_true]
            have hconst :
                (∑ _u ∈ holeSet n b, -slotDetFromRows ψ (shiftHole n b 0) (n + r)) =
                  (b : R) * (-slotDetFromRows ψ (shiftHole n b 0) (n + r)) := by
              rw [← sum_hook_holes n b (fun _ => -slotDetFromRows ψ (shiftHole n b 0) (n + r))]
              have hle (h : ℕ) : b - h ≤ n := (Nat.sub_le _ _).trans hb
              simp [hle, sum_const, Nat.card_Icc, nsmul_eq_mul]
            rw [hconst]
            have he := slotDetFromRows_hook ψ (shiftHole n b 0) r hr
            have hidx : n - (shiftHole n b 0).val = b := by simp [shiftHole]; omega
            rw [hidx] at he
            rw [he]
            calc
              _ = (-(b : R)) * ((-1 : R)^b * (-1 : R)^b) *
                    shiftedHankelDetFromRows ψ (hookByArmLeg r b hr) := by ring
              _ = _ := by rw [neg_one_pow_square_rows, mul_one]
          · have hD := shiftedHankelDetFromRows_eq_zero_of_length_lt ψ (hookByArmLeg r b hr)
                (by simp [hookByArmLeg_length]; omega)
            simp [hb, hD]
    simp only [mul_sub, sum_sub_distrib] at hdiff
    linear_combination hdiff

end ExchangeableArrays
