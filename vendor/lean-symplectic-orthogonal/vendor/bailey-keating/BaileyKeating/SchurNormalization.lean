import BaileyKeating.GTDualCauchy

/-!
# The zero signature and the rectangular summand

These are the exact combinatorial normalisations used to select the trivial
character term in Bump–Gamburd's finite Cauchy expansion.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Finset

/-- The source's zero partition, padded to the prescribed rank. -/
def zeroSignature (m N : ℕ) : RectanglePartition m N :=
  ⟨fun _ => ⟨0, Nat.succ_pos N⟩, fun _ _ _ => le_refl _⟩

instance zeroSignature_pattern_unique (m N : ℕ) : Unique (Pattern (zeroSignature m N)) where
  default := ⟨fun _ _ => 0, ⟨fun _ _ _ => rfl,
    fun _ _ _ _ => le_refl 0, fun _ _ _ _ => le_refl 0⟩, fun _ => rfl⟩
  uniq p := by
    apply Subtype.ext
    funext r j
    have hp : RectPattern m 0 p.val :=
      ⟨p.property.toHalfPattern, fun j hj => p.property.top ⟨j, hj⟩⟩
    by_cases hc : FullCell (2 * m) r j
    · exact Nat.eq_zero_of_le_zero (hp.le_top hc.1 hc.2)
    · exact p.property.padding r j hc

/-- The zero-shape GT sum is exactly one, at every unit parameter. -/
theorem gtSymplecticSchur_zeroSignature {K : Type*} [Field K] (m N : ℕ)
    (x : Fin m → Kˣ) : gtSymplecticSchur (zeroSignature m N) x = 1 := by
  unfold gtSymplecticSchur
  rw [Fintype.sum_unique]
  unfold patternMonomial
  have hw (j : Fin m) : weight (default : Pattern (zeroSignature m N)).val (j.val + 1) = 0 := by
    change weight (fun _ _ => 0) (j.val + 1) = 0
    simp only [weight, rowSum, Nat.cast_zero, sum_const_zero, mul_zero, sub_self, add_zero]
  simp only [hw, zpow_zero, prod_const_one]

/-- Precisely the rectangular partition has zero complementary partition. -/
theorem complement_eq_zeroSignature_iff {k n : ℕ} (lam : RectanglePartition k n) :
    lam.complement = zeroSignature n k ↔ lam = rectangleSignature k n := by
  constructor
  · intro h
    apply Subtype.ext
    funext i
    apply Fin.ext
    cases n with
    | zero =>
      have hi := (lam.val i).isLt
      change (lam.val i).val = 0
      omega
    | succ n =>
      have hv := congrArg (fun q : RectanglePartition (n + 1) k => (q.val 0).val) h
      change k - lam.conjugate (n + 1 - 1 - 0) = 0 at hv
      simp only [Nat.add_sub_cancel, Nat.sub_zero] at hv
      have hc : lam.conjugate n = k := by
        have := lam.conjugate_le n
        omega
      have hlt : n < (lam.val i).val :=
        (lam.lt_conjugate_iff n i).mp (by rw [hc]; exact i.isLt)
      have hb := (lam.val i).isLt
      change (lam.val i).val = n + 1
      omega
  · intro h
    subst lam
    apply Subtype.ext
    funext j
    apply Fin.ext
    change k - (rectangleSignature k n).conjugate (n - 1 - j.val) = 0
    have hlt : n - 1 - j.val < n := by have := j.isLt; omega
    have hc : (rectangleSignature k n).conjugate (n - 1 - j.val) = k := by
      simp only [RectanglePartition.conjugate, rectangleSignature, hlt, filter_true, card_univ,
        Fintype.card_fin]
    rw [hc, Nat.sub_self]

@[simp] theorem rectangle_complement (k n : ℕ) :
    (rectangleSignature k n).complement = zeroSignature n k :=
  (complement_eq_zeroSignature_iff _).mpr rfl

end BaileyKeating.TypeC
