import BaileyKeating.OrthogonalWeights
import BaileyKeating.GeneralPatterns
import BaileyKeating.GTDualCauchy

/-! # Signed orthogonal patterns with arbitrary bounded top magnitude

The last top entry may have either sign; zero is a single integer entry.
Thus this is a literal union, rather than a sum with a repeated zero top.
-/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
open TypeC (RectanglePartition)

abbrev SignedEntry (a : ℕ) := {z : ℤ // z.natAbs = a}

instance signedEntry_finite (a : ℕ) : Finite (SignedEntry a) := by
  let f : SignedEntry a → Set.Icc (-(a : ℤ)) (a : ℤ) := fun z =>
    ⟨z.val, abs_le.mp (by rw [← Int.natCast_natAbs, z.property])⟩
  apply Finite.of_injective f
  intro x y h
  apply Subtype.ext
  exact congrArg (Subtype.val : Set.Icc (-(a : ℤ)) (a : ℤ) → ℤ) h

instance signedEntry_fintype (a : ℕ) : Fintype (SignedEntry a) := Fintype.ofFinite _

theorem SignedEntry.eq_or_neg {a : ℕ} (z : SignedEntry a) : z.val = a ∨ z.val = -(a : ℤ) := by
  obtain h | h := Int.natAbs_eq z.val
  · exact Or.inl (by rw [z.property] at h; exact h)
  · exact Or.inr (by rw [z.property] at h; exact h)

structure TopPattern {m N : ℕ} (lam : RectanglePartition m N) (x : SignedGrid) : Prop
    extends Pattern m x where
  top : ∀ j : Fin m, magnitude x (2*m-2) j.val = (lam.val j).val

abbrev TopPatterns {m N : ℕ} (lam : RectanglePartition m N) := {x : SignedGrid // TopPattern lam x}

namespace TopPattern
variable {m N : ℕ} {lam : RectanglePartition m N} {x : SignedGrid} (h : TopPattern lam x)
include h

theorem magnitude_bound (r j : ℕ) : magnitude x r j ≤ N := by
  by_cases hc : FullCell (2*m-1) r j
  · have aux : ∀ d r j, r+d+1=2*m-1 → 2*j ≤ r → magnitude x r j ≤ N := by
      intro d
      induction d with
      | zero =>
        intro r j he hj
        have er : r=2*m-2 := by omega
        rw [er,h.top ⟨j,by omega⟩]
        exact Nat.le_of_lt_succ (lam.val ⟨j,by omega⟩).isLt
      | succ d ih =>
        intro r j he hj
        exact (h.interlacing.up r j (by omega) hj).trans (ih (r+1) j (by omega) (by omega))
    obtain ⟨hr,hj⟩ := hc
    exact aux (2*m-1-r-1) r j (by omega) hj
  · change (x r j).natAbs ≤ N
    rw [h.toPattern.padding r j hc]
    exact Nat.zero_le _

theorem magnitude_row_decreasing {r j : ℕ} (hr : r < 2*m-1) (hj : 2*(j+1) ≤ r) :
    magnitude x r (j+1) ≤ magnitude x r j := by
  by_cases ht : r+1 < 2*m-1
  · exact (h.interlacing.up r (j+1) ht hj).trans (h.interlacing.down r j ht (by omega))
  · have er : r=2*m-2 := by omega
    rw [er,h.top ⟨j+1,by omega⟩,h.top ⟨j,by omega⟩]
    exact lam.property (by change j ≤ j+1; omega)

theorem magnitude_row_antitone {r l : ℕ} (hr : r < 2*m-1) (hl : 2*l ≤ r+2) :
    Antitone (fun j : Fin l => magnitude x r j.val) := by
  cases l with
  | zero => exact fun i => Fin.elim0 i
  | succ l =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    exact h.magnitude_row_decreasing hr (by have := i.isLt; omega)

end TopPattern

instance topPatterns_finite {m N : ℕ} (lam : RectanglePartition m N) : Finite (TopPatterns lam) := by
  let encode : TopPatterns lam → Fin (2*m-1) → Fin m → Set.Icc (-(N : ℤ)) (N : ℤ) := fun p r j =>
    ⟨p.val r.val j.val,abs_le.mp (by
      rw [← Int.natCast_natAbs]
      exact_mod_cast p.property.magnitude_bound r.val j.val)⟩
  apply Finite.of_injective encode
  intro p q h
  apply Subtype.ext
  funext r j
  by_cases hc : FullCell (2*m-1) r j
  · exact congrArg Subtype.val (congrFun (congrFun h ⟨r,hc.1⟩) ⟨j,by obtain ⟨_,_⟩ := hc; omega⟩)
  · rw [p.property.toPattern.padding r j hc,q.property.toPattern.padding r j hc]

instance topPatterns_fintype {m N : ℕ} (lam : RectanglePartition m N) : Fintype (TopPatterns lam) :=
  Fintype.ofFinite _

theorem topPattern_rectangle_iff (m N : ℕ) (x : SignedGrid) :
    TopPattern (TypeC.rectangleSignature m N) x ↔ RectPattern m N false x ∨ RectPattern m N true x := by
  constructor
  · intro h
    by_cases hn : x (2*m-2) (m-1) < 0
    · right
      refine ⟨h.toPattern,?_⟩
      intro j hj
      have ht := h.top ⟨j,hj⟩
      change (x (2*m-2) j).natAbs=N at ht
      by_cases hjl : j+1=m
      · have he : j=m-1 := by omega
        rw [if_pos ⟨hjl,rfl⟩]
        have ha : |x (2*m-2) j|=(N : ℤ) := by rw [← Int.natCast_natAbs,ht]
        rw [he,abs_of_neg hn] at ha
        rw [he]
        omega
      · rw [if_neg (by simp only [hjl,false_and,not_false_eq_true])]
        have hp := h.nonnegative (2*m-2) j ⟨by omega,by omega⟩ (by omega)
        have ha : |x (2*m-2) j|=(N : ℤ) := by rw [← Int.natCast_natAbs,ht]
        rwa [abs_of_nonneg hp] at ha
    · left
      refine ⟨h.toPattern,?_⟩
      intro j hj
      rw [if_neg (by simp)]
      have ht := h.top ⟨j,hj⟩
      change (x (2*m-2) j).natAbs=N at ht
      have hp : 0 ≤ x (2*m-2) j := by
        by_cases hjl : j+1=m
        · have he : j=m-1 := by omega
          rw [he]
          exact le_of_not_gt hn
        · exact h.nonnegative (2*m-2) j ⟨by omega,by omega⟩ (by omega)
      have ha : |x (2*m-2) j|=(N : ℤ) := by rw [← Int.natCast_natAbs,ht]
      rwa [abs_of_nonneg hp] at ha
  · intro h
    rcases h with h | h <;> refine ⟨h.toPattern,?_⟩ <;> intro j <;>
      exact h.magnitude_top j.val j.isLt

def rectangularTopEquiv (m N : ℕ) : TopPatterns (TypeC.rectangleSignature m N) ≃ RectangularPatterns m N :=
  Equiv.subtypeEquivRight (topPattern_rectangle_iff m N)

def patternMonomial {K : Type*} [Field K] {m N : ℕ} {lam : RectanglePartition m N}
    (p : TopPatterns lam) (x : Fin m → Kˣ) : K := ∏ j, (x j : K)^weight p.val (j.val+1)

def gtOrthogonalSchur {K : Type*} [Field K] {m N : ℕ} (lam : RectanglePartition m N)
    (x : Fin m → Kˣ) : K := ∑ p : TopPatterns lam, patternMonomial p x

end BaileyKeating.Orthogonal
