import BaileyKeating.OrthogonalPatterns

/-! # Exact signed weights and constraints of orthogonal GT patterns -/
noncomputable section
namespace BaileyKeating.Orthogonal
open Finset

def rowAbsSum (x : SignedGrid) (r : ℕ) : ℤ := ∑ j ∈ range ((r+1)/2), |x (r-1) j|

@[simp] theorem rowAbsSum_zero (x : SignedGrid) : rowAbsSum x 0=0 := by
  simp only [rowAbsSum,Nat.zero_add,Nat.reduceDiv,Finset.range_zero,Finset.sum_empty]

def weight (x : SignedGrid) (i : ℕ) : ℤ :=
  sourceSign (starter x i)*sourceSign (starter x (i-1))*
    (rowAbsSum x (2*i-1)-2*rowAbsSum x (2*i-2)+rowAbsSum x (2*i-3))

def block (x : SignedGrid) (a β : ℕ) : ℤ := ∑ t ∈ range β, weight x (a+t+1)

def Balanced (k β : ℕ) (x : SignedGrid) : Prop :=
  ∀ i : Fin k, block x (2*i.val*β) β=block x ((2*i.val+1)*β) β

abbrev GT (N k β : ℕ) := {p : RectangularPatterns (2*(k*β)) N // Balanced k β p.val}

instance gt_finite (N k β : ℕ) : Finite (GT N k β) := inferInstance
instance gt_fintype (N k β : ℕ) : Fintype (GT N k β) := Fintype.ofFinite _

def frequency {N k β : ℕ} (p : RectangularPatterns (2*(k*β)) N) (i : Fin k) : ℤ :=
  block p.val ((2*i.val+1)*β) β-block p.val (2*i.val*β) β

theorem balanced_iff_frequency_zero {N k β : ℕ} (p : RectangularPatterns (2*(k*β)) N) :
    Balanced k β p.val ↔ ∀ i : Fin k, frequency p i=0 := by
  constructor
  · intro h i
    exact sub_eq_zero.mpr (h i).symm
  · intro h i
    exact (sub_eq_zero.mp (h i)).symm

def signProfile {m N : ℕ} (p : RectangularPatterns m N) : Fin m → Bool :=
  fun i => decide (starter p.val (i.val+1) < 0)

abbrev SignSector (N k β : ℕ) (ε : Fin (2*(k*β)) → Bool) :=
  {p : GT N k β // signProfile p.val=ε}

def signSectorEquiv (N k β : ℕ) : (Σ ε, SignSector N k β ε) ≃ GT N k β where
  toFun p := p.2.val
  invFun p := ⟨signProfile p.val,⟨p,rfl⟩⟩
  left_inv p := by
    rcases p with ⟨ε,⟨p,hp⟩⟩
    change signProfile p.val=ε at hp
    subst ε
    rfl
  right_inv _ := rfl

theorem card_gt_eq_sum_signSectors (N k β : ℕ) :
    Nat.card (GT N k β)=∑ ε : Fin (2*(k*β)) → Bool, Nat.card (SignSector N k β ε) := by
  rw [← Nat.card_congr (signSectorEquiv N k β),Nat.card_sigma]

theorem sourceSign_eq_profile {m N : ℕ} (p : RectangularPatterns m N) (i : Fin m) :
    sourceSign (starter p.val (i.val+1))=if signProfile p i then -1 else 1 := by
  by_cases hi : starter p.val (i.val+1) < 0
  · simp only [sourceSign,not_le.mpr hi,if_false,signProfile,hi,decide_true,if_true]
  · simp only [sourceSign,le_of_not_gt hi,if_true,signProfile,hi,decide_false,Bool.false_eq_true,if_false]

end BaileyKeating.Orthogonal
