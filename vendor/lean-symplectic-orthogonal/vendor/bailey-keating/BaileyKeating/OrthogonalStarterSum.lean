import BaileyKeating.OrthogonalGeneralPatterns

/-! # Exact sums over an orthogonal starter of fixed magnitude

There is one starter at magnitude zero and two at positive magnitude. The
source sign convention is used throughout.
-/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

instance signedEntry_zero_unique : Unique (SignedEntry 0) where
  default := ⟨0,rfl⟩
  uniq z := by apply Subtype.ext; exact Int.natAbs_eq_zero.mp z.property

def signedEntryPositiveEquiv (a : ℕ) (ha : 0 < a) : Bool ≃ SignedEntry a where
  toFun b := if b then ⟨-(a : ℤ),by simp⟩ else ⟨a,by simp⟩
  invFun z := decide (z.val < 0)
  left_inv b := by
    cases b <;> simp [ha]
  right_inv z := by
    apply Subtype.ext
    obtain h | h := z.eq_or_neg
    · have hz : ¬z.val < 0 := by rw [h]; exact not_lt_of_ge (Int.natCast_nonneg a)
      simp only [hz,decide_false,Bool.false_eq_true,if_false]
      exact h.symm
    · have hz : z.val < 0 := by rw [h]; exact neg_neg_of_pos (Nat.cast_pos.mpr ha)
      simp only [hz,decide_true,if_true]
      exact h.symm

theorem sum_signedEntry {A : Type*} [AddCommMonoid A] (a : ℕ) (f : ℤ → A) :
    (∑ z : SignedEntry a, f z.val)=if a=0 then f 0 else f (a : ℤ)+f (-(a : ℤ)) := by
  by_cases ha : a=0
  · subst a
    rw [if_pos rfl,Fintype.sum_unique]
    rfl
  · rw [if_neg ha,← Equiv.sum_comp (signedEntryPositiveEquiv a (Nat.pos_of_ne_zero ha))]
    simp [signedEntryPositiveEquiv,add_comm]

theorem sourceSign_natCast (a : ℕ) : sourceSign (a : ℤ)=1 := if_pos (Int.natCast_nonneg a)

theorem sourceSign_neg_natCast (a : ℕ) (ha : 0 < a) : sourceSign (-(a : ℤ)) = -1 := by
  exact if_neg (not_le.mpr (neg_neg_of_pos (Nat.cast_pos.mpr ha)))

theorem zpow_sourceSign_pair {K : Type*} [Field K] (z : Kˣ) (t e : ℤ) :
    (z : K)^(sourceSign t*e)+(z : K)^(-(sourceSign t*e))=(z : K)^e+(z : K)^(-e) := by
  by_cases ht : 0 ≤ t
  · simp only [sourceSign,if_pos ht,one_mul]
  · simp only [sourceSign,if_neg ht,neg_one_mul,neg_neg,add_comm]

theorem sum_signedEntry_zpow {K : Type*} [Field K] (a : ℕ) (z : Kˣ) (t e : ℤ) :
    (∑ s : SignedEntry a, (z : K)^(sourceSign s.val*sourceSign t*e)) =
      if a=0 then (z : K)^(sourceSign t*e) else (z : K)^e+(z : K)^(-e) := by
  rw [sum_signedEntry a (fun s => (z : K)^(sourceSign s*sourceSign t*e))]
  by_cases ha : a=0
  · simp only [ha,if_true,sourceSign_zero,one_mul]
  · rw [if_neg ha,if_neg ha,sourceSign_natCast,sourceSign_neg_natCast a (Nat.pos_of_ne_zero ha)]
    simp only [one_mul,neg_mul]
    exact zpow_sourceSign_pair z t e

end BaileyKeating.Orthogonal
