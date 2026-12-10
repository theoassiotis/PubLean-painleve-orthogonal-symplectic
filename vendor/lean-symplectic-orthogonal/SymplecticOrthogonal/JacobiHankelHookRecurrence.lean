module

public import SymplecticOrthogonal.JacobiHankelTraceRecurrence

/-! The tail of the Jacobi hook-vector recurrence from Proposition 4.9.
The common time denominator is cleared before applying the Appendix matrix. -/

open Finset ExchangeableArrays MvPowerSeries

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The alternating hook trace tail, with the final coordinate given by
the empty partition. Coordinates and hook heights start at zero in Lean. -/
def hankelHookTraceTail {R : Type*} [CommRing R] (l : ℕ) :
    (HankelPartition → ℕ → R) →ₗ[R] (Fin l → R) :=
  let ev (lam : HankelPartition) (h : ℕ) : (HankelPartition → ℕ → R) →ₗ[R] R :=
    { toFun := fun F => F lam h, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  LinearMap.pi fun i =>
    if hlast : i.val + 1 = l then ev emptyHankelPartition l
    else ∑ h ∈ Icc 2 (i.val + 1), if hh : h ≤ i.val + 1 then
      (-1 : R)^h • ev (hookHankelPartition (l - h) (i.val + 1 - h + 1)
        (by omega) (by have := i.isLt; omega)) h
      else 0

theorem hankelHookTraceTail_apply {R : Type*} [CommRing R] (l : ℕ)
    (F : HankelPartition → ℕ → R) (i : Fin l) :
    hankelHookTraceTail l F i =
      if hlast : i.val + 1 = l then F emptyHankelPartition l
      else ∑ h ∈ Icc 2 (i.val + 1), if hh : h ≤ i.val + 1 then
        (-1 : R)^h * F (hookHankelPartition (l - h) (i.val + 1 - h + 1)
          (by omega) (by have := i.isLt; omega)) h else 0 := by
  unfold hankelHookTraceTail
  simp only [LinearMap.pi_apply]
  split_ifs
  · rfl
  · simp only [LinearMap.sum_apply]
    apply sum_congr rfl
    intro h hm
    rw [dite_eq_left (mem_Icc.mp hm).2, dite_eq_left (mem_Icc.mp hm).2]
    rfl

private theorem hankelHookTraceTail_congr {R : Type*} [CommRing R] (l : ℕ) (hl : 2 ≤ l)
    {F G : HankelPartition → ℕ → R} (hFG : ∀ lam r, 2 ≤ r → F lam r = G lam r) :
    hankelHookTraceTail l F = hankelHookTraceTail l G := by
  funext i
  rw [hankelHookTraceTail_apply, hankelHookTraceTail_apply]
  split_ifs
  · exact hFG _ _ hl
  · apply sum_congr rfl
    intro h hm
    rw [dite_eq_left (mem_Icc.mp hm).2, dite_eq_left (mem_Icc.mp hm).2,
      hFG _ _ (mem_Icc.mp hm).1]

set_option maxHeartbeats 1200000 in
/-- The cleared Jacobi hook-vector recurrence before the Appendix products.
The ordinary shifted vectors correspond to `𝒲ₘ`, and the two weighted
vectors correspond to `𝒲₁⁽ʷ⁾, 𝒲₂⁽ʷ⁾` in the proof of Proposition 4.9. -/
theorem jacobiHankelHookTraceTail_recurrence (k N l : ℕ) (hl : 2 ≤ l)
    (a : ℝ) {b t : ℝ} (hb : -1 < b) (ht : 0 < t) :
    let E := jacobiHankelEntrySeries (k + 1) N a b t
    let T (d : ℕ) := hankelHookTraceTail l (fun lam r => shiftedHankelTrace E N lam (r + d))
    let L (d : ℕ) := hankelHookTraceTail l (fun lam r => shiftedHankelTrace E N lam (r - d))
    let W (d : ℕ) := hankelHookTraceTail l (fun lam r => weightedShiftedHankelTrace E N lam (r - d))
    let S := MvPowerSeries (Fin (k + 1)) ℝ
    let s : S := C 2 * X 0
    (C t + s) • T 0 = (C (a + 2 * (N : ℝ) + b - 1) : S) • L 2 - W 2 +
      (C (t - a - 2 * (N : ℝ) + 1) : S) • L 1 + W 1 + s • T 1 +
      ∑ q : Fin k, (C ((q.val + 3 : ℕ) : ℝ) * X q.succ) • (T (q.val + 2) - T (q.val + 1)) := by
  dsimp only
  simp only [← map_add, ← map_sub, ← map_smul, ← map_sum]
  apply hankelHookTraceTail_congr l hl
  intro lam r hr
  have h := jacobiHankelSeriesTrace_recurrence_secondTime k N a lam (r - 2) hb ht
  dsimp only at h
  have h₂ : r - 2 + 2 = r := Nat.sub_add_cancel hr
  have h₁ : r - 2 + 1 = r - 1 := by omega
  have h₃ : r - 2 + 3 = r + 1 := by omega
  have ha (q : Fin k) : r - 1 + (q.val + 3) = r + (q.val + 2) := by omega
  have hb' (q : Fin k) : r - 2 + (q.val + 3) = r + (q.val + 1) := by omega
  simp only [h₂, h₁, h₃, ha, hb'] at h
  simpa only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply,
    Nat.add_zero, mul_assoc] using h

end SymplecticOrthogonal
