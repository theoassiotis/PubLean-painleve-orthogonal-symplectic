import BaileyKeating.Patterns
import Mathlib.Data.Int.Interval

/-! # Integer orthogonal Gelfand--Tsetlin patterns

Rows and columns are zero based. Only a last entry of an odd source row
may be negative: in these coordinates this means r=2*j. Magnitude
interlacing includes the source's two adjacent bounds on odd starters.
The integer case is precisely the case used for the paper's moments.
-/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

abbrev SignedGrid := ℕ → ℕ → ℤ

def magnitude (x : SignedGrid) : Grid := fun r j => (x r j).natAbs

/-- The source convention assigns sign +1 at zero. -/
def sourceSign (z : ℤ) : ℤ := if 0 ≤ z then 1 else -1

@[simp] theorem sourceSign_zero : sourceSign 0=1 := if_pos le_rfl

theorem sourceSign_mul (z : ℤ) : sourceSign z*z=|z| := by
  by_cases hz : 0 ≤ z
  · simp only [sourceSign,if_pos hz,one_mul,abs_of_nonneg hz]
  · simp only [sourceSign,if_neg hz,neg_one_mul,abs_of_neg (lt_of_not_ge hz)]

theorem sourceSign_mul_abs (z : ℤ) : sourceSign z*|z|=z := by
  by_cases hz : 0 ≤ z
  · simp only [sourceSign,if_pos hz,one_mul,abs_of_nonneg hz]
  · simp only [sourceSign,if_neg hz,abs_of_neg (lt_of_not_ge hz),neg_mul,one_mul,neg_neg]

def starter (x : SignedGrid) (i : ℕ) : ℤ := if i=0 then 0 else x (2*i-2) (i-1)

@[simp] theorem starter_zero (x : SignedGrid) : starter x 0=0 := if_pos rfl

theorem starter_succ (x : SignedGrid) (i : ℕ) : starter x (i+1)=x (2*i) i := by
  simp only [starter,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,if_false,Nat.add_sub_cancel]
  congr 2

structure Pattern (m : ℕ) (x : SignedGrid) : Prop where
  interlacing : BaileyKeating.HalfPattern (2*m-1) (magnitude x)
  nonnegative : ∀ r j, FullCell (2*m-1) r j → r ≠ 2*j → 0 ≤ x r j

structure RectPattern (m N : ℕ) (negativeTop : Bool) (x : SignedGrid) : Prop
    extends Pattern m x where
  top : ∀ j, j < m → x (2*m-2) j=if j+1=m ∧ negativeTop=true then -(N : ℤ) else N

theorem Pattern.padding {m : ℕ} {x : SignedGrid} (hx : Pattern m x) (r j : ℕ)
    (hcell : ¬ FullCell (2*m-1) r j) : x r j=0 := by
  have he := hx.interlacing.padding r j hcell
  exact Int.natAbs_eq_zero.mp he

theorem RectPattern.magnitude_top {m N : ℕ} {s : Bool} {x : SignedGrid}
    (hx : RectPattern m N s x) (j : ℕ) (hj : j < m) : magnitude x (2*m-2) j=N := by
  unfold magnitude
  rw [hx.top j hj]
  split_ifs <;> simp only [Int.natAbs_neg,Int.natAbs_natCast]

theorem RectPattern.magnitude_bound {m N : ℕ} {s : Bool} {x : SignedGrid}
    (hx : RectPattern m N s x) (r j : ℕ) : magnitude x r j ≤ N := by
  by_cases hcell : FullCell (2*m-1) r j
  · have aux : ∀ d r j, r+d+1=2*m-1 → 2*j ≤ r → magnitude x r j ≤ N := by
      intro d
      induction d with
      | zero =>
        intro r j he hj
        have hr : r=2*m-2 := by omega
        rw [hr,hx.magnitude_top j (by omega)]
      | succ d ih =>
        intro r j he hj
        exact (hx.interlacing.up r j (by omega) hj).trans (ih (r+1) j (by omega) (by omega))
    have hr : r < 2*m-1 := hcell.1
    exact aux (2*m-1-r-1) r j (by omega) hcell.2
  · rw [hx.interlacing.padding r j hcell]
    exact Nat.zero_le N

theorem RectPattern.abs_bound {m N : ℕ} {s : Bool} {x : SignedGrid}
    (hx : RectPattern m N s x) (r j : ℕ) : |x r j| ≤ (N : ℤ) := by
  have hb := hx.magnitude_bound r j
  change (x r j).natAbs ≤ N at hb
  have he : ((x r j).natAbs : ℤ) ≤ (N : ℤ) := Nat.cast_le.mpr hb
  simpa only [Int.natCast_natAbs] using he

abbrev RectangularPatterns (m N : ℕ) :=
  {x : SignedGrid // RectPattern m N false x ∨ RectPattern m N true x}

theorem rectangular_pattern_bound {m N : ℕ} (p : RectangularPatterns m N) (r j : ℕ) :
    |p.val r j| ≤ (N : ℤ) := p.property.elim (fun h => h.abs_bound r j) (fun h => h.abs_bound r j)

theorem rectangular_pattern_padding {m N : ℕ} (p : RectangularPatterns m N) (r j : ℕ)
    (hcell : ¬ FullCell (2*m-1) r j) : p.val r j=0 :=
  p.property.elim (fun h => h.toPattern.padding r j hcell) (fun h => h.toPattern.padding r j hcell)

instance rectangularPatterns_finite (m N : ℕ) : Finite (RectangularPatterns m N) := by
  let encode : RectangularPatterns m N → Fin (2*m-1) → Fin m → Set.Icc (-(N : ℤ)) (N : ℤ) :=
    fun p r j => ⟨p.val r.val j.val,abs_le.mp (rectangular_pattern_bound p r.val j.val)⟩
  apply Finite.of_injective encode
  intro p q hpq
  apply Subtype.ext
  funext r j
  by_cases hcell : FullCell (2*m-1) r j
  · have hj : j < m := by obtain ⟨_,_⟩ := hcell; omega
    exact congrArg Subtype.val (congrFun (congrFun hpq ⟨r,hcell.1⟩) ⟨j,hj⟩)
  · rw [rectangular_pattern_padding p r j hcell,rectangular_pattern_padding q r j hcell]

instance rectangularPatterns_fintype (m N : ℕ) : Fintype (RectangularPatterns m N) := Fintype.ofFinite _

end BaileyKeating.Orthogonal
