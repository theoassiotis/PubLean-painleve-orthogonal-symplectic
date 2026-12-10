import BaileyKeating.Patterns

/-!
# The two-half-pattern description of the reduced arrays

Definition 4.1(1–3), before imposing the weight constraints.
The paper's row `i` is row `i-1` here, and reflection sends `r` to `2*m-2-r`.
-/

namespace BaileyKeating

def mirror (m r : ℕ) : ℕ := 2 * m - 2 - r

structure ReducedPattern (m N : ℕ) (y : Grid) : Prop where
  padding : ∀ r j, ¬ FreeCell m r j → y r j = 0
  bound : ∀ r j, y r j ≤ N
  lower_up : ∀ r j, r + 1 < m → 2 * j ≤ r → y r j ≤ y (r + 1) j
  lower_down : ∀ r j, r + 1 < m → 2 * (j + 1) ≤ r + 1 →
    y (r + 1) (j + 1) ≤ y r j
  upper_up : ∀ r j, r + 1 < m → 2 * j ≤ r →
    y (mirror m r) j ≤ y (mirror m (r + 1)) j
  upper_down : ∀ r j, r + 1 < m → 2 * (j + 1) ≤ r + 1 →
    y (mirror m (r + 1)) (j + 1) ≤ y (mirror m r) j

theorem lower_free {m r j : ℕ} (hr : r < m) (hj : 2 * j ≤ r) :
    FreeCell m r j := by
  unfold FreeCell
  omega

theorem upper_free {m r j : ℕ} (hr : r < m) (hj : 2 * j ≤ r) :
    FreeCell m (mirror m r) j := by
  unfold FreeCell mirror
  omega

theorem restrict_lower {m r j : ℕ} {x : Grid} (hr : r < m) (hj : 2 * j ≤ r) :
    restrict m x r j = x r j := by
  have hs : shift m r = 0 := by unfold shift; omega
  simp only [restrict, if_pos (lower_free hr hj), hs, Nat.add_zero]

theorem restrict_upper {m r j : ℕ} {x : Grid} (hr : r < m) (hj : 2 * j ≤ r) :
    restrict m x (mirror m r) j =
      x (mirror m r) (j + shift m (mirror m r)) := by
  exact if_pos (upper_free hr hj)

theorem restrict_valid {m N : ℕ} {x : Grid} (h : RectPattern m N x) :
    ReducedPattern m N (restrict m x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r j hc
    exact if_neg hc
  · intro r j
    by_cases hc : FreeCell m r j
    · rw [restrict, if_pos hc]
      exact h.le_top (free_shift hc).1 (free_shift hc).2
    · rw [restrict, if_neg hc]
      exact Nat.zero_le N
  · intro r j hr hj
    rw [restrict_lower (by omega) hj, restrict_lower hr (by omega)]
    exact h.up r j (by omega) hj
  · intro r j hr hj
    rw [restrict_lower hr hj, restrict_lower (by omega) (by omega)]
    exact h.down r j (by omega) hj
  · intro r j hr hj
    rw [restrict_upper (by omega) hj, restrict_upper hr (by omega)]
    have er : mirror m (r + 1) + 1 = mirror m r := by unfold mirror; omega
    have ec : j + shift m (mirror m (r + 1)) + 1 = j + shift m (mirror m r) := by
      unfold shift mirror
      omega
    have hd := h.down (mirror m (r + 1)) (j + shift m (mirror m (r + 1)))
      (by unfold mirror; omega) (by unfold shift mirror; omega)
    simpa only [er, ec] using hd
  · intro r j hr hj
    rw [restrict_upper hr hj, restrict_upper (by omega) (by omega)]
    have er : mirror m (r + 1) + 1 = mirror m r := by unfold mirror; omega
    have ec : j + 1 + shift m (mirror m (r + 1)) = j + shift m (mirror m r) := by
      unfold shift mirror
      omega
    have hu := h.up (mirror m (r + 1)) (j + 1 + shift m (mirror m (r + 1)))
      (by unfold mirror; omega) (by unfold shift mirror; omega)
    simpa only [er, ec] using hu

theorem restore_le {m N : ℕ} {y : Grid} (h : ReducedPattern m N y) (r j : ℕ) :
    restore m N y r j ≤ N := by
  unfold restore
  split_ifs
  · exact le_refl N
  · exact h.bound _ _
  · exact Nat.zero_le N

theorem restore_valid {m N : ℕ} {y : Grid} (h : ReducedPattern m N y) :
    RectPattern m N (restore m N y) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro r j hc
    exact if_neg hc
  · intro r j hr hj
    have hc : FullCell (2 * m) r j := ⟨by omega, hj⟩
    have hn : FullCell (2 * m) (r + 1) j := ⟨hr, by omega⟩
    simp only [restore, if_pos hc, if_pos hn]
    by_cases hf : j < shift m r
    · rw [if_pos hf, if_pos (by unfold shift at *; omega)]
    · rw [if_neg hf]
      by_cases hfn : j < shift m (r + 1)
      · rw [if_pos hfn]
        exact h.bound _ _
      · rw [if_neg hfn]
        by_cases hl : r + 1 < m
        · have hs : shift m r = 0 := by unfold shift; omega
          have hsn : shift m (r + 1) = 0 := by unfold shift; omega
          simp only [hs, hsn, Nat.sub_zero]
          exact h.lower_up r j hl hj
        · have hr' : r + 3 ≤ 2 * m := by unfold shift at hf hfn; omega
          have hs : shift m (r + 1) = shift m r + 1 := by unfold shift; omega
          have hm1 : mirror m (2 * m - 3 - r) = r + 1 := by unfold mirror; omega
          have hm2 : mirror m (2 * m - 3 - r + 1) = r := by unfold mirror; omega
          have he : j - shift m r = j - shift m (r + 1) + 1 := by omega
          have hd := h.upper_down (2 * m - 3 - r) (j - shift m (r + 1))
            (by omega) (by unfold shift at *; omega)
          simpa only [hm1, hm2, ← he] using hd
  · intro r j hr hj
    have hc : FullCell (2 * m) r j := ⟨by omega, by omega⟩
    have hn : FullCell (2 * m) (r + 1) (j + 1) := ⟨hr, hj⟩
    by_cases hf : j < shift m r
    · have he : restore m N y r j = N := by
        simp only [restore, if_pos hc, if_pos hf]
      rw [he]
      exact restore_le h _ _
    · have hfn : ¬ j + 1 < shift m (r + 1) := by unfold shift at *; omega
      simp only [restore, if_pos hn, if_pos hc, if_neg hf, if_neg hfn]
      by_cases hl : r + 1 < m
      · have hs : shift m r = 0 := by unfold shift; omega
        have hsn : shift m (r + 1) = 0 := by unfold shift; omega
        simp only [hs, hsn, Nat.sub_zero]
        exact h.lower_down r j hl hj
      · have hr' : r + 3 ≤ 2 * m := by unfold shift at hf; omega
        have hs : shift m (r + 1) = shift m r + 1 := by unfold shift; omega
        have hm1 : mirror m (2 * m - 3 - r) = r + 1 := by unfold mirror; omega
        have hm2 : mirror m (2 * m - 3 - r + 1) = r := by unfold mirror; omega
        have he : j + 1 - shift m (r + 1) = j - shift m r := by omega
        have hu := h.upper_up (2 * m - 3 - r) (j - shift m r)
          (by omega) (by unfold shift at *; omega)
        simpa only [hm1, hm2, he] using hu
  · intro j hj
    have hc : FullCell (2 * m) (2 * m - 1) j := by unfold FullCell; omega
    have hf : j < shift m (2 * m - 1) := by unfold shift; omega
    simp only [restore, if_pos hc, if_pos hf]

/-- The §4.1 relabelling, before imposing the linear weight constraints. -/
def rectReducedEquiv (m N : ℕ) :
    {x : Grid // RectPattern m N x} ≃ {y : Grid // ReducedPattern m N y} where
  toFun x := ⟨restrict m x.val, restrict_valid x.property⟩
  invFun y := ⟨restore m N y.val, restore_valid y.property⟩
  left_inv x := Subtype.ext (restore_restrict x.property)
  right_inv y := Subtype.ext (restrict_restore y.property.padding)

/-- The reduced entries are non-increasing along each row, as required for signatures. -/
theorem ReducedPattern.row_decreasing {m N : ℕ} {y : Grid}
    (h : ReducedPattern m N y) {r j : ℕ} (hc : FreeCell m r (j + 1)) :
    y r (j + 1) ≤ y r j := by
  have hc₀ : FreeCell m r j := by unfold FreeCell at *; omega
  have hfull := free_shift hc
  have he : ∀ a, FreeCell m r a → restore m N y r (a + shift m r) = y r a := by
    intro a ha
    have hn : ¬ a + shift m r < shift m r := by omega
    simp only [restore, if_pos (free_shift ha), if_neg hn, Nat.add_sub_cancel]
  have hd := (restore_valid h).row_decreasing hfull.1
    (j := j + shift m r) (by have hj := hfull.2; omega)
  have ec : j + shift m r + 1 = j + 1 + shift m r := by omega
  simpa only [ec, he (j + 1) hc, he j hc₀] using hd

end BaileyKeating
