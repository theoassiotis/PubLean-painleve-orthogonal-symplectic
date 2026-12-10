import Mathlib.Tactic

/-!
# Symplectic half-patterns and the forced triangle

Source: arXiv:1910.12576v2, Definitions 2.2–2.4 and §4.1.
Row `r` and column `j` encode the paper's row `r+1`, column `j+1`.
Thus row `r` has `r / 2 + 1` entries, characterized by `2*j ≤ r`.
Arrays are zero-padded outside their finite coordinate domains. The padding is
representation data, and never contributes to a row sum.
-/

namespace BaileyKeating

abbrev Grid := ℕ → ℕ → ℕ

/-- The finite domain of a half-pattern with `n` rows. -/
def FullCell (n r j : ℕ) : Prop := r < n ∧ 2 * j ≤ r

instance (n r j : ℕ) : Decidable (FullCell n r j) :=
  inferInstanceAs (Decidable (r < n ∧ 2 * j ≤ r))

/-- The inequalities of Definitions 2.2–2.4, with nonnegative entries. -/
structure HalfPattern (n : ℕ) (x : Grid) : Prop where
  padding : ∀ r j, ¬ FullCell n r j → x r j = 0
  up : ∀ r j, r + 1 < n → 2 * j ≤ r → x r j ≤ x (r + 1) j
  down : ∀ r j, r + 1 < n → 2 * (j + 1) ≤ r + 1 →
    x (r + 1) (j + 1) ≤ x r j

/-- A `(2m)`-symplectic pattern with rectangular top row `N^m`. -/
structure RectPattern (m N : ℕ) (x : Grid) : Prop extends HalfPattern (2 * m) x where
  top : ∀ j, j < m → x (2 * m - 1) j = N

theorem RectPattern.le_top {m N : ℕ} {x : Grid} (h : RectPattern m N x)
    {r j : ℕ} (hr : r < 2 * m) (hj : 2 * j ≤ r) : x r j ≤ N := by
  have aux : ∀ d r j, r + d + 1 = 2 * m → 2 * j ≤ r → x r j ≤ N := by
    intro d
    induction d with
    | zero =>
      intro r j he hj
      have er : r = 2 * m - 1 := by omega
      rw [er, h.top j (by omega)]
    | succ d ih =>
      intro r j he hj
      exact (h.up r j (by omega) hj).trans (ih (r + 1) j (by omega) (by omega))
  exact aux (2 * m - r - 1) r j (by omega) hj

/-- Every entry removed by the §4.1 relabelling is forced to equal `N`. -/
theorem RectPattern.forced {m N : ℕ} {x : Grid} (h : RectPattern m N x)
    {r j : ℕ} (hr : r < 2 * m) (hj : 2 * j ≤ r)
    (hf : j < r + 1 - m) : x r j = N := by
  have aux : ∀ d r j, r + d + 1 = 2 * m → 2 * j ≤ r →
      j < r + 1 - m → x r j = N := by
    intro d
    induction d with
    | zero =>
      intro r j he hj hf
      have er : r = 2 * m - 1 := by omega
      exact er ▸ h.top j (by omega)
    | succ d ih =>
      intro r j he hj hf
      have hn := ih (r + 1) (j + 1) (by omega) (by omega) (by omega)
      have hd := h.down r j (by omega) (by omega)
      have hu := h.le_top (r := r) (j := j) (by omega) hj
      omega
  exact aux (2 * m - r - 1) r j (by omega) hj hf

/-- Signatures are non-increasing; the interlacing inequalities imply this. -/
theorem RectPattern.row_decreasing {m N : ℕ} {x : Grid} (h : RectPattern m N x)
    {r j : ℕ} (hr : r < 2 * m) (hj : 2 * (j + 1) ≤ r) :
    x r (j + 1) ≤ x r j := by
  by_cases ht : r + 1 < 2 * m
  · exact (h.up r (j + 1) ht hj).trans (h.down r j ht (by omega))
  · have er : r = 2 * m - 1 := by omega
    rw [er, h.top (j + 1) (by omega), h.top j (by omega)]

/-- Domain of the reduced array: two reflected half-patterns joined at the top. -/
def FreeCell (m r j : ℕ) : Prop := 2 * j ≤ r ∧ r + 2 * j + 2 ≤ 2 * m

instance (m r j : ℕ) : Decidable (FreeCell m r j) :=
  inferInstanceAs (Decidable (2 * j ≤ r ∧ r + 2 * j + 2 ≤ 2 * m))

/-- Number of forced entries at the beginning of full row `r`. -/
def shift (m r : ℕ) : ℕ := r + 1 - m

/-- The coordinate relabelling in equation (19). -/
def restrict (m : ℕ) (x : Grid) : Grid := fun r j =>
  if FreeCell m r j then x r (j + shift m r) else 0

/-- Inverse coordinate map, restoring all forced `N` entries. -/
def restore (m N : ℕ) (y : Grid) : Grid := fun r j =>
  if FullCell (2 * m) r j then
    if j < shift m r then N else y r (j - shift m r)
  else 0

theorem free_shift {m r j : ℕ} (h : FreeCell m r j) :
    FullCell (2 * m) r (j + shift m r) := by
  simp only [FullCell, FreeCell, shift] at *
  omega

theorem full_unshift {m r j : ℕ} (h : FullCell (2 * m) r j)
    (hf : shift m r ≤ j) : FreeCell m r (j - shift m r) := by
  simp only [FullCell, FreeCell, shift] at *
  omega

theorem restrict_restore {m N : ℕ} {y : Grid}
    (hp : ∀ r j, ¬ FreeCell m r j → y r j = 0) :
    restrict m (restore m N y) = y := by
  funext r j
  by_cases hc : FreeCell m r j
  · simp only [restrict, if_pos hc, restore, if_pos (free_shift hc)]
    rw [if_neg (by omega)]
    simp only [Nat.add_sub_cancel]
  · simp only [restrict, if_neg hc, hp r j hc]

theorem restore_restrict {m N : ℕ} {x : Grid} (h : RectPattern m N x) :
    restore m N (restrict m x) = x := by
  funext r j
  by_cases hc : FullCell (2 * m) r j
  · simp only [restore, if_pos hc]
    by_cases hf : j < shift m r
    · rw [if_pos hf]
      exact (h.forced hc.1 hc.2 hf).symm
    · rw [if_neg hf]
      simp only [restrict, if_pos (full_unshift hc (by omega))]
      congr 1
      omega
  · simp only [restore, if_neg hc, h.padding r j hc]

end BaileyKeating
