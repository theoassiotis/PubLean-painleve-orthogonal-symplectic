import ExchangeableArrays.HankelHookRowTranslations

/-! The ordinary Hankel specialization of the alternating hook translations
in [69, Theorem 15, (28)]. -/

open Matrix Finset
open scoped BigOperators

namespace ExchangeableArrays

noncomputable section

def slotMatrix {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (u : Fin N) (M h : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i q => ψ (i.val + (if q = u then M else q.val) + h)

def slotDet {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (u : Fin N) (M : ℕ) : R := (slotMatrix ψ u M 0).det

private theorem slotMatrixFromRows_scalar {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (u : Fin N) (M h : ℕ) :
    slotMatrixFromRows (fun i : Fin N => fun m => ψ (i.val + m)) u M h =
      slotMatrix ψ u M h := by
  ext i j
  simp only [slotMatrixFromRows, slotMatrix, Matrix.of_apply, Nat.add_assoc]

private theorem slotDetFromRows_scalar {R : Type*} [CommRing R] (ψ : ℕ → R)
    {N : ℕ} (u : Fin N) (M : ℕ) :
    slotDetFromRows (fun i : Fin N => fun m => ψ (i.val + m)) u M = slotDet ψ u M := by
  simp only [slotDetFromRows, slotDet, slotMatrixFromRows_scalar]

theorem slotDet_hook {R : Type*} [CommRing R] (ψ : ℕ → R)
    {n : ℕ} (u : Fin (n + 1)) (r : ℕ) (hr : 0 < r) :
    slotDet ψ u (n + r) = (-1 : R)^(n - u.val) *
      shiftedHankelDet ψ (n + 1) (hookByArmLeg r (n - u.val) hr) := by
  simpa only [slotDetFromRows_scalar, shiftedHankelDetFromRows_scalar] using
    slotDetFromRows_hook (fun i : Fin (n + 1) => fun m => ψ (i.val + m)) u r hr

def doubleSlotDet (ψ : ℕ → ℂ) {N : ℕ} (u e : Fin N) (M L : ℕ) : ℂ :=
  ((slotMatrix ψ u M 0).updateCol e (fun i => ψ (i.val + L))).det

private theorem doubleSlotDetFromRows_scalar (ψ : ℕ → ℂ)
    {N : ℕ} (u e : Fin N) (M L : ℕ) :
    doubleSlotDetFromRows (fun i : Fin N => fun m => ψ (i.val + m)) u e M L =
      doubleSlotDet ψ u e M L := by
  simp only [doubleSlotDetFromRows, doubleSlotDet, slotMatrixFromRows_scalar]

theorem doubleSlotDet_swap (ψ : ℕ → ℂ) {N : ℕ} {u e : Fin N} (hne : u ≠ e)
    (M L : ℕ) :
    doubleSlotDet ψ u e M L = -doubleSlotDet ψ e u M L := by
  simpa only [doubleSlotDetFromRows_scalar] using
    doubleSlotDetFromRows_swap (fun i : Fin N => fun m => ψ (i.val + m)) hne M L

theorem doubleSlotDet_fill (ψ : ℕ → ℂ) {N : ℕ} {u e : Fin N} (hne : u ≠ e)
    (M : ℕ) :
    doubleSlotDet ψ u e M u.val = -slotDet ψ e M := by
  simpa only [doubleSlotDetFromRows_scalar, slotDetFromRows_scalar] using
    doubleSlotDetFromRows_fill (fun i : Fin N => fun m => ψ (i.val + m)) hne M

theorem doubleSlotDet_collision (ψ : ℕ → ℂ) {N : ℕ} {u e : Fin N}
    (M L : ℕ) (hL : L < N) (hneU : L ≠ u.val) (hneE : L ≠ e.val) :
    doubleSlotDet ψ u e M L = 0 := by
  simpa only [doubleSlotDetFromRows_scalar] using
    doubleSlotDetFromRows_collision (fun i : Fin N => fun m => ψ (i.val + m)) M L hL hneU hneE

/-- The alternating hook-translation identity [69, Theorem 15, (28)].
Here the source length is `r+b` and the source height is `b+1`. -/
theorem shiftedHankelTrace_hook_alternating (ψ : ℕ → ℂ) (N r b : ℕ) (hr : 0 < r) :
    (∑ h ∈ Icc 1 b, (-1 : ℂ)^h *
      shiftedHankelTrace ψ N (hookByArmLeg r (b - h) hr) h) =
      (∑ h ∈ Icc 1 b, (-1 : ℂ)^h *
        shiftedHankelDet ψ N (hookByArmLeg (r + h) (b - h) (by omega))) -
        (b : ℂ) * shiftedHankelDet ψ N (hookByArmLeg r b hr) := by
  simpa only [shiftedHankelTraceFromRows_scalar, shiftedHankelDetFromRows_scalar] using
    shiftedHankelTraceFromRows_hook_alternating (fun i : Fin N => fun m => ψ (i.val + m)) r b hr

/-- The translated trace of the hook with `i+1` rows and total size `l`. -/
def hankelHookTrace {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N l : ℕ) (i : Fin l) (h : ℕ) : R :=
  shiftedHankelTrace ψ N
    (hookHankelPartition l (i.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)) h

@[simp] theorem hankelHookTrace_zero {R : Type*} [CommRing R] (ψ : ℕ → R)
    (N l : ℕ) (i : Fin l) : hankelHookTrace ψ N l i 0 = (N : R) * hankelHookDet ψ N l i := by
  simp only [hankelHookTrace, hankelHookDet, shiftedHankelTrace_zero]

/-- Theorem 15 written using the hook height index of `hankelHookDet`. -/
theorem hankelHookTrace_alternating (ψ : ℕ → ℂ) (N l : ℕ) (i : Fin l) :
    (∑ h ∈ Icc 1 i.val, if hh : h ≤ i.val then
      (-1 : ℂ)^h *
        hankelHookTrace ψ N (l - h) ⟨i.val - h, by have := i.isLt; omega⟩ h
      else 0) =
      (∑ h ∈ Icc 1 i.val, (-1 : ℂ)^h *
        hankelHookDet ψ N l ⟨i.val - h, (Nat.sub_le _ _).trans_lt i.isLt⟩) -
        (i.val : ℂ) * hankelHookDet ψ N l i := by
  let r := l - i.val
  have hi := i.isLt
  have hr : 0 < r := by dsimp [r]; omega
  have hsz : r + i.val = l := by dsimp [r]; omega
  calc
    _ = ∑ h ∈ Icc 1 i.val, (-1 : ℂ)^h *
        shiftedHankelTrace ψ N (hookByArmLeg r (i.val - h) hr) h := by
      apply sum_congr rfl
      intro h hh
      have hlo := (mem_Icc.mp hh).2
      have hs : r + (i.val - h) = l - h := by dsimp [r]; omega
      simp only [dite_eq_left hlo, hankelHookTrace, hookByArmLeg, hookHankelPartition, hs]
    _ = (∑ h ∈ Icc 1 i.val, (-1 : ℂ)^h *
          shiftedHankelDet ψ N (hookByArmLeg (r + h) (i.val - h) (by omega))) -
          (i.val : ℂ) * shiftedHankelDet ψ N (hookByArmLeg r i.val hr) :=
      shiftedHankelTrace_hook_alternating ψ N r i.val hr
    _ = _ := by
      have hsum : (∑ h ∈ Icc 1 i.val, (-1 : ℂ)^h *
          shiftedHankelDet ψ N (hookByArmLeg (r + h) (i.val - h) (by omega))) =
          ∑ h ∈ Icc 1 i.val, (-1 : ℂ)^h *
            hankelHookDet ψ N l ⟨i.val - h, (Nat.sub_le _ _).trans_lt i.isLt⟩ := by
        apply sum_congr rfl
        intro h hh
        have hlo := (mem_Icc.mp hh).2
        have hs : r + h + (i.val - h) = l := by omega
        simp only [hookByArmLeg, hankelHookDet, hookHankelPartition, hs]
      rw [hsum]
      simp only [hookByArmLeg, hankelHookDet, hookHankelPartition, hsz]

end
end ExchangeableArrays
