import BaileyKeating.RectanglePartitions
import BaileyKeating.RowWeights

/-!
# Symplectic patterns with an arbitrary bounded top signature

The grids and row weights are those already used for the rectangular patterns.
The top two rows give the double-interlacing branching step in rank.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Finset

/-- The source's `SP_lam`, with the established zero-padded grid coordinates. -/
structure TopPattern {m N : ℕ} (lam : RectanglePartition m N) (x : Grid) : Prop
    extends HalfPattern (2 * m) x where
  top : ∀ j : Fin m, x (2 * m - 1) j.val = (lam.val j).val

abbrev Pattern {m N : ℕ} (lam : RectanglePartition m N) := {x : Grid // TopPattern lam x}

namespace TopPattern

variable {m N : ℕ} {lam : RectanglePartition m N} {x : Grid} (h : TopPattern lam x)

include h

theorem le_bound {r j : ℕ} (hr : r < 2 * m) (hj : 2 * j ≤ r) : x r j ≤ N := by
  have aux : ∀ d r j, r + d + 1 = 2 * m → 2 * j ≤ r → x r j ≤ N := by
    intro d
    induction d with
    | zero =>
      intro r j he hj
      have er : r = 2 * m - 1 := by omega
      rw [er, h.top ⟨j, by omega⟩]
      exact Nat.le_of_lt_succ (lam.val ⟨j, by omega⟩).isLt
    | succ d ih =>
      intro r j he hj
      exact (h.up r j (by omega) hj).trans (ih (r + 1) j (by omega) (by omega))
  exact aux (2 * m - r - 1) r j (by omega) hj

theorem bound (r j : ℕ) : x r j ≤ N := by
  by_cases hc : FullCell (2 * m) r j
  · exact h.le_bound hc.1 hc.2
  · rw [h.padding r j hc]
    exact Nat.zero_le _

theorem row_decreasing {r j : ℕ} (hr : r < 2 * m) (hj : 2 * (j + 1) ≤ r) :
    x r (j + 1) ≤ x r j := by
  by_cases ht : r + 1 < 2 * m
  · exact (h.up r (j + 1) ht hj).trans (h.down r j ht (by omega))
  · have er : r = 2 * m - 1 := by omega
    rw [er, h.top ⟨j + 1, by omega⟩, h.top ⟨j, by omega⟩]
    exact lam.property (by change j ≤ j + 1; omega)

/-- Every displayed row is a signature, including the odd rows. -/
theorem row_antitone {r l : ℕ} (hr : r < 2 * m) (hl : 2 * l ≤ r + 2) :
    Antitone (fun j : Fin l => x r j.val) := by
  cases l with
  | zero => exact fun i => Fin.elim0 i
  | succ l =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    exact h.row_decreasing hr (by have := i.isLt; omega)

end TopPattern

instance pattern_finite {m N : ℕ} (lam : RectanglePartition m N) : Finite (Pattern lam) := by
  let encode : Pattern lam → Fin (2 * m) → Fin m → Fin (N + 1) :=
    fun p r j => ⟨p.val r.val j.val, Nat.lt_succ_of_le (p.property.bound _ _)⟩
  apply Finite.of_injective encode
  intro a b hab
  apply Subtype.ext
  funext r j
  by_cases hc : FullCell (2 * m) r j
  · have hr : r < 2 * m := hc.1
    have hj : j < m := by obtain ⟨_, _⟩ := hc; omega
    exact congrArg Fin.val (congrFun (congrFun hab ⟨r, hr⟩) ⟨j, hj⟩)
  · rw [a.property.padding _ _ hc, b.property.padding _ _ hc]

noncomputable instance pattern_fintype {m N : ℕ} (lam : RectanglePartition m N) :
    Fintype (Pattern lam) := Fintype.ofFinite _

/-- Same-length interlacing of the odd row `mu` with the even row `lam`. -/
def InterlacesSame {m N : ℕ} (mu lam : RectanglePartition m N) : Prop :=
  (∀ j, (mu.val j).val ≤ (lam.val j).val) ∧
    ∀ j : Fin (m - 1), (lam.val ⟨j.val + 1, by have := j.isLt; omega⟩).val ≤
      (mu.val ⟨j.val, by have := j.isLt; omega⟩).val

/-- Interlacing of a length-`m` row with the next length-`m+1` row. -/
def InterlacesNext {m N : ℕ} (nu : RectanglePartition m N)
    (mu : RectanglePartition (m + 1) N) : Prop :=
  ∀ j : Fin m, (nu.val j).val ≤ (mu.val j.castSucc).val ∧
    (mu.val j.succ).val ≤ (nu.val j).val

/-- The last odd row and preceding even row, satisfying the source interlacings. -/
abbrev Branch {m N : ℕ} (lam : RectanglePartition (m + 1) N) :=
  {p : RectanglePartition (m + 1) N × RectanglePartition m N //
    InterlacesSame p.1 lam ∧ InterlacesNext p.2 p.1}

namespace Branch

variable {m N : ℕ} {lam : RectanglePartition (m + 1) N}

def mu (b : Branch lam) : RectanglePartition (m + 1) N := b.val.1
def nu (b : Branch lam) : RectanglePartition m N := b.val.2

theorem mu_le (b : Branch lam) (j : Fin (m + 1)) :
    (b.mu.val j).val ≤ (lam.val j).val := b.property.1.1 j

theorem lam_next_le (b : Branch lam) (j : Fin m) :
    (lam.val j.succ).val ≤ (b.mu.val j.castSucc).val :=
  b.property.1.2 ⟨j.val, by have := j.isLt; omega⟩

theorem nu_le (b : Branch lam) (j : Fin m) :
    (b.nu.val j).val ≤ (b.mu.val j.castSucc).val := (b.property.2 j).1

theorem mu_next_le (b : Branch lam) (j : Fin m) :
    (b.mu.val j.succ).val ≤ (b.nu.val j).val := (b.property.2 j).2

/-- The exponent of the new variable in the branching formula. -/
def exponent (b : Branch lam) : ℤ :=
  (lam.size : ℤ) - 2 * (b.mu.size : ℤ) + (b.nu.size : ℤ)

end Branch

/-- Remove the last two rows and restore the established zero padding. -/
def trimGrid (m : ℕ) (x : Grid) : Grid := fun r j => if r < 2 * m then x r j else 0

namespace Pattern

variable {m N : ℕ} {lam : RectanglePartition (m + 1) N} (p : Pattern lam)

/-- The last odd row. -/
def oddRow : RectanglePartition (m + 1) N :=
  ⟨fun j => ⟨p.val (2 * m) j.val, Nat.lt_succ_of_le (p.property.bound _ _)⟩,
    p.property.row_antitone (by omega) (by omega)⟩

/-- The preceding even row (empty when the remaining rank is zero). -/
def previousRow : RectanglePartition m N :=
  ⟨fun j => ⟨p.val (2 * m - 1) j.val, Nat.lt_succ_of_le (p.property.bound _ _)⟩,
    p.property.row_antitone (by omega) (by omega)⟩

def lastBranch : Branch lam := by
  refine ⟨(p.oddRow, p.previousRow), ⟨?_, ?_⟩, ?_⟩
  · intro j
    have h := p.property.up (2 * m) j.val (by omega) (by have := j.isLt; omega)
    have ht := p.property.top j
    have he : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [he] at ht
    exact ht ▸ h
  · intro j
    have h := p.property.down (2 * m) j.val (by omega) (by have := j.isLt; omega)
    have ht := p.property.top ⟨j.val + 1, by have := j.isLt; omega⟩
    have he : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [he] at ht
    exact ht ▸ h
  · intro j
    constructor
    · have h := p.property.up (2 * m - 1) j.val (by omega) (by have := j.isLt; omega)
      have he : 2 * m - 1 + 1 = 2 * m := by have := j.isLt; omega
      rw [he] at h
      exact h
    · have h := p.property.down (2 * m - 1) j.val (by omega) (by have := j.isLt; omega)
      have he : 2 * m - 1 + 1 = 2 * m := by have := j.isLt; omega
      rw [he] at h
      exact h

def trim : Pattern p.lastBranch.nu := by
  refine ⟨trimGrid m p.val, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro r j hc
    by_cases hr : r < 2 * m
    · rw [trimGrid, if_pos hr]
      apply p.property.padding
      unfold FullCell at hc ⊢
      omega
    · exact if_neg hr
  · intro r j hr hj
    simp only [trimGrid, if_pos (show r < 2 * m by omega), if_pos hr]
    exact p.property.up r j (by omega) hj
  · intro r j hr hj
    simp only [trimGrid, if_pos (show r < 2 * m by omega), if_pos hr]
    exact p.property.down r j (by omega) hj
  · intro j
    rw [trimGrid, if_pos (by have := j.isLt; omega)]
    rfl

end Pattern

/-- A signature row with zeros outside its displayed coordinates. -/
def signatureRow {l N : ℕ} (a : RectanglePartition l N) (j : ℕ) : ℕ :=
  if hj : j < l then (a.val ⟨j, hj⟩).val else 0

theorem signatureRow_eq {l N : ℕ} (a : RectanglePartition l N) {j : ℕ} (hj : j < l) :
    signatureRow a j = (a.val ⟨j, hj⟩).val := dif_pos hj

/-- Add the branch's odd row and the prescribed even top row. -/
def joinGrid {m N : ℕ} {lam : RectanglePartition (m + 1) N}
    (b : Branch lam) (p : Pattern b.nu) : Grid := fun r j =>
  if r < 2 * m then p.val r j
  else if r = 2 * m then signatureRow b.mu j
  else if r = 2 * m + 1 then signatureRow lam j else 0

namespace Branch

variable {m N : ℕ} {lam : RectanglePartition (m + 1) N} (b : Branch lam) (p : Pattern b.nu)

theorem joinGrid_low {r j : ℕ} (hr : r < 2 * m) : joinGrid b p r j = p.val r j := if_pos hr

@[simp] theorem joinGrid_odd (j : ℕ) : joinGrid b p (2 * m) j = signatureRow b.mu j := by
  simp only [joinGrid, lt_self_iff_false, if_false, if_true]

@[simp] theorem joinGrid_top (j : ℕ) : joinGrid b p (2 * m + 1) j = signatureRow lam j := by
  have hl : ¬2 * m + 1 < 2 * m := by omega
  have hn : 2 * m + 1 ≠ 2 * m := by omega
  simp only [joinGrid, hl, hn, if_false, if_true]

theorem joinGrid_out {r j : ℕ} (hr : 2 * (m + 1) ≤ r) : joinGrid b p r j = 0 := by
  have hl : ¬r < 2 * m := by omega
  have h₀ : r ≠ 2 * m := by omega
  have h₁ : r ≠ 2 * m + 1 := by omega
  simp only [joinGrid, hl, h₀, h₁, if_false]

def join : Pattern lam := by
  refine ⟨joinGrid b p, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro r j hc
    by_cases hr : r < 2 * m
    · rw [b.joinGrid_low p hr]
      apply p.property.padding
      unfold FullCell at hc ⊢
      omega
    · by_cases h₀ : r = 2 * m
      · subst r
        rw [b.joinGrid_odd p]
        apply dif_neg
        unfold FullCell at hc
        omega
      · by_cases h₁ : r = 2 * m + 1
        · subst r
          rw [b.joinGrid_top p]
          apply dif_neg
          unfold FullCell at hc
          omega
        · exact b.joinGrid_out p (by omega)
  · intro r j hr hj
    by_cases hl : r + 1 < 2 * m
    · rw [b.joinGrid_low p (show r < 2 * m by omega), b.joinGrid_low p hl]
      exact p.property.up r j hl hj
    · by_cases he : r + 1 = 2 * m
      · have hl₀ : r < 2 * m := by omega
        have hj₀ : j < m := by omega
        rw [b.joinGrid_low p hl₀, he, b.joinGrid_odd p,
          signatureRow_eq _ (show j < m + 1 by omega)]
        have er : r = 2 * m - 1 := by omega
        simp only [er, p.property.top ⟨j, hj₀⟩]
        exact b.nu_le ⟨j, hj₀⟩
      · have er : r = 2 * m := by omega
        subst r
        rw [b.joinGrid_odd p, b.joinGrid_top p,
          signatureRow_eq _ (show j < m + 1 by omega),
          signatureRow_eq _ (show j < m + 1 by omega)]
        exact b.mu_le ⟨j, by omega⟩
  · intro r j hr hj
    by_cases hl : r + 1 < 2 * m
    · rw [b.joinGrid_low p hl, b.joinGrid_low p (show r < 2 * m by omega)]
      exact p.property.down r j hl hj
    · by_cases he : r + 1 = 2 * m
      · have hl₀ : r < 2 * m := by omega
        have hj₀ : j < m := by omega
        rw [he, b.joinGrid_odd p, b.joinGrid_low p hl₀,
          signatureRow_eq _ (show j + 1 < m + 1 by omega)]
        have er : r = 2 * m - 1 := by omega
        simp only [er, p.property.top ⟨j, hj₀⟩]
        exact b.mu_next_le ⟨j, hj₀⟩
      · have er : r = 2 * m := by omega
        subst r
        rw [b.joinGrid_top p, b.joinGrid_odd p,
          signatureRow_eq _ (show j + 1 < m + 1 by omega),
          signatureRow_eq _ (show j < m + 1 by omega)]
        exact b.lam_next_le ⟨j, by omega⟩
  · intro j
    have he : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [he, b.joinGrid_top p, signatureRow_eq _ j.isLt]

@[simp] theorem lastBranch_join : (b.join p).lastBranch = b := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext j
    apply Fin.ext
    change joinGrid b p (2 * m) j.val = (b.mu.val j).val
    rw [b.joinGrid_odd p, signatureRow_eq _ j.isLt]
  · apply Subtype.ext
    funext j
    apply Fin.ext
    change joinGrid b p (2 * m - 1) j.val = (b.nu.val j).val
    rw [b.joinGrid_low p (by have := j.isLt; omega), p.property.top j]

theorem trim_join_val : (b.join p).trim.val = p.val := by
  funext r j
  change trimGrid m (joinGrid b p) r j = p.val r j
  by_cases hr : r < 2 * m
  · rw [trimGrid, if_pos hr, b.joinGrid_low p hr]
  · rw [trimGrid, if_neg hr, p.property.padding r j (by unfold FullCell; omega)]

end Branch

namespace Pattern

variable {m N : ℕ} {lam : RectanglePartition (m + 1) N} (p : Pattern lam)

theorem signatureRow_oddRow (j : ℕ) : signatureRow p.oddRow j = p.val (2 * m) j := by
  by_cases hj : j < m + 1
  · rw [signatureRow_eq _ hj]
    rfl
  · rw [signatureRow, dif_neg hj, p.property.padding _ _ (by unfold FullCell; omega)]

theorem signatureRow_top (j : ℕ) : signatureRow lam j = p.val (2 * m + 1) j := by
  by_cases hj : j < m + 1
  · rw [signatureRow_eq _ hj]
    have h := p.property.top ⟨j, hj⟩
    have he : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [he] at h
    exact h.symm
  · rw [signatureRow, dif_neg hj, p.property.padding _ _ (by unfold FullCell; omega)]

theorem join_lastBranch_trim : p.lastBranch.join p.trim = p := by
  apply Subtype.ext
  funext r j
  by_cases hr : r < 2 * m
  · change joinGrid p.lastBranch p.trim r j = p.val r j
    rw [Branch.joinGrid_low _ _ hr]
    exact if_pos hr
  · by_cases h₀ : r = 2 * m
    · subst r
      change joinGrid p.lastBranch p.trim (2 * m) j = _
      rw [Branch.joinGrid_odd]
      exact p.signatureRow_oddRow j
    · by_cases h₁ : r = 2 * m + 1
      · subst r
        change joinGrid p.lastBranch p.trim (2 * m + 1) j = _
        rw [Branch.joinGrid_top]
        exact p.signatureRow_top j
      · change joinGrid p.lastBranch p.trim r j = _
        rw [Branch.joinGrid_out _ _ (by omega),
          p.property.padding _ _ (by unfold FullCell; omega)]

end Pattern

/-- Removing and restoring the last two rows is an exact pattern equivalence. -/
def branchingEquiv {m N : ℕ} (lam : RectanglePartition (m + 1) N) :
    Pattern lam ≃ Σ b : Branch lam, Pattern b.nu where
  toFun p := ⟨p.lastBranch, p.trim⟩
  invFun q := q.1.join q.2
  left_inv p := p.join_lastBranch_trim
  right_inv q := by
    obtain ⟨b, p⟩ := q
    apply Sigma.ext (b.lastBranch_join p)
    apply (Subtype.heq_iff_coe_eq (fun x => by
      change TopPattern (b.join p).lastBranch.nu x ↔ TopPattern b.nu x
      rw [b.lastBranch_join p])).mpr
    exact b.trim_join_val p

end BaileyKeating.TypeC
