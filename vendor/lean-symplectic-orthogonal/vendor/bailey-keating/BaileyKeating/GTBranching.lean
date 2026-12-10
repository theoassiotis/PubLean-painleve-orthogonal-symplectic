import BaileyKeating.GeneralPatterns

/-!
# Branching of the actual symplectic GT weight sum

This is a recurrence for the combinatorial definition in §2.1, obtained by
removing and restoring its last two rows. It does not assume a character formula.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Finset

variable {K : Type*} [Field K]

noncomputable instance branch_fintype {m N : ℕ} (lam : RectanglePartition (m + 1) N) :
    Fintype (Branch lam) := Fintype.ofFinite _

/-- The literal source monomial attached to a pattern. -/
def patternMonomial {m N : ℕ} {lam : RectanglePartition m N}
    (p : Pattern lam) (x : Fin m → Kˣ) : K :=
  ∏ j, (x j : K) ^ weight p.val (j.val + 1)

/-- The symplectic Schur Laurent polynomial as the actual finite GT weight sum. -/
def gtSymplecticSchur {m N : ℕ} (lam : RectanglePartition m N) (x : Fin m → Kˣ) : K :=
  ∑ p : Pattern lam, patternMonomial p x

theorem rowSum_trimGrid (m : ℕ) (x : Grid) {t : ℕ} (ht : t ≤ 2 * m) :
    rowSum (trimGrid m x) t = rowSum x t := by
  by_cases hz : t = 0
  · subst t
    exact rowSum_zero _
  · unfold rowSum
    apply sum_congr rfl
    intro j _
    rw [trimGrid, if_pos (show t - 1 < 2 * m by omega)]

namespace Pattern

variable {m N : ℕ}

theorem rowSum_top {lam : RectanglePartition m N} (p : Pattern lam) :
    rowSum p.val (2 * m) = (lam.size : ℤ) := by
  unfold rowSum RectanglePartition.size
  rw [show (2 * m + 1) / 2 = m by omega, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [p.property.top j]

variable {lam : RectanglePartition (m + 1) N} (p : Pattern lam)

theorem rowSum_lastOdd : rowSum p.val (2 * m + 1) = (p.lastBranch.mu.size : ℤ) := by
  unfold rowSum RectanglePartition.size
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  rfl

theorem rowSum_previous : rowSum p.val (2 * m) = (p.lastBranch.nu.size : ℤ) := by
  rw [← rowSum_trimGrid m p.val (le_refl _)]
  exact p.trim.rowSum_top

theorem weight_trim {j : ℕ} (hj : j ≤ m) : weight p.trim.val j = weight p.val j := by
  change weight (trimGrid m p.val) j = weight p.val j
  unfold weight
  rw [rowSum_trimGrid _ _ (by omega), rowSum_trimGrid _ _ (by omega),
    rowSum_trimGrid _ _ (by omega)]

theorem weight_last : weight p.val (m + 1) = p.lastBranch.exponent := by
  unfold weight Branch.exponent
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
    show 2 * (m + 1) - 2 = 2 * m by omega,
    p.rowSum_top, p.rowSum_lastOdd, p.rowSum_previous]

/-- The lower-rank weight times exactly the last-variable power in the source. -/
theorem patternMonomial_split (x : Fin (m + 1) → Kˣ) :
    patternMonomial p x =
      patternMonomial p.trim (fun j => x j.castSucc) *
        (x (Fin.last m) : K) ^ p.lastBranch.exponent := by
  unfold patternMonomial
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.coe_castSucc, Fin.val_last, p.weight_last]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [p.weight_trim (show j.val + 1 ≤ m by have := j.isLt; omega)]

end Pattern

/-- Branching by the last two rows, with all double-interlacing possibilities. -/
theorem gtSymplecticSchur_branching {m N : ℕ} (lam : RectanglePartition (m + 1) N)
    (x : Fin (m + 1) → Kˣ) :
    gtSymplecticSchur lam x =
      ∑ b : Branch lam, gtSymplecticSchur b.nu (fun j => x j.castSucc) *
        (x (Fin.last m) : K) ^ b.exponent := by
  calc
    gtSymplecticSchur lam x =
        ∑ q : (Σ b : Branch lam, Pattern b.nu),
          patternMonomial q.2 (fun j => x j.castSucc) *
            (x (Fin.last m) : K) ^ q.1.exponent := by
      apply Fintype.sum_equiv (branchingEquiv lam)
      intro p
      exact p.patternMonomial_split x
    _ = _ := by
      rw [Fintype.sum_sigma]
      apply sum_congr rfl
      intro b _
      unfold gtSymplecticSchur
      rw [sum_mul]

/-- The unique empty pattern at rank zero. -/
def emptyPattern {N : ℕ} (lam : RectanglePartition 0 N) : Pattern lam :=
  ⟨fun _ _ => 0, ⟨fun _ _ _ => rfl, fun _ _ _ _ => le_refl 0,
    fun _ _ _ _ => le_refl 0⟩, fun j => Fin.elim0 j⟩

instance pattern_zero_unique {N : ℕ} (lam : RectanglePartition 0 N) : Unique (Pattern lam) where
  default := emptyPattern lam
  uniq p := by
    apply Subtype.ext
    funext r j
    exact p.property.padding r j (by unfold FullCell; omega)

@[simp] theorem gtSymplecticSchur_zero {N : ℕ} (lam : RectanglePartition 0 N)
    (x : Fin 0 → Kˣ) : gtSymplecticSchur lam x = 1 := by
  simp only [gtSymplecticSchur, patternMonomial, Fin.prod_univ_zero, sum_const,
    card_univ, Fintype.card_unique, nsmul_eq_mul, Nat.cast_one, one_mul]

end BaileyKeating.TypeC
