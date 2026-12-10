import BaileyKeating.OrthogonalGeneralPatterns

/-! # Exact removal and restoration of the last two orthogonal rows

The branch consists of two length-m signatures below a length-(m+1) top,
the lower signed pattern and the actual signed top starter. The latter has
one choice at zero and two otherwise. This equivalence precedes any character
or determinant identity.
-/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
open TypeC (RectanglePartition)

abbrev Branch {m N : ℕ} (lam : RectanglePartition (m+1) N) :=
  {b : RectanglePartition m N × RectanglePartition m N //
    TypeC.InterlacesNext b.1 lam ∧ TypeC.InterlacesSame b.2 b.1}

namespace Branch
variable {m N : ℕ} {lam : RectanglePartition (m+1) N}
def mu (b : Branch lam) : RectanglePartition m N := b.val.1
def nu (b : Branch lam) : RectanglePartition m N := b.val.2
theorem mu_le (b : Branch lam) (j : Fin m) : (b.mu.val j).val ≤ (lam.val j.castSucc).val :=
  (b.property.1 j).1
theorem lam_next_le (b : Branch lam) (j : Fin m) : (lam.val j.succ).val ≤ (b.mu.val j).val :=
  (b.property.1 j).2
theorem nu_le (b : Branch lam) (j : Fin m) : (b.nu.val j).val ≤ (b.mu.val j).val := b.property.2.1 j
theorem mu_next_le {m : ℕ} {lam : RectanglePartition (m+2) N} (b : Branch lam) (j : Fin m) :
    (b.mu.val j.succ).val ≤ (b.nu.val j.castSucc).val :=
  b.property.2.2 ⟨j.val,by have := j.isLt; omega⟩
def exponent (b : Branch lam) : ℤ := (lam.size : ℤ)-2*(b.mu.size : ℤ)+(b.nu.size : ℤ)
end Branch

instance branch_fintype {m N : ℕ} (lam : RectanglePartition (m+1) N) : Fintype (Branch lam) :=
  Fintype.ofFinite _

def trimGrid (m : ℕ) (x : SignedGrid) : SignedGrid := fun r j => if r < 2*m+1 then x r j else 0

namespace TopPatterns
variable {m N : ℕ} {lam : RectanglePartition (m+2) N} (p : TopPatterns lam)

def oddRow : RectanglePartition (m+1) N :=
  ⟨fun j => ⟨magnitude p.val (2*m+1) j.val,Nat.lt_succ_of_le (p.property.magnitude_bound _ _)⟩,
    p.property.magnitude_row_antitone (by omega) (by omega)⟩

def previousRow : RectanglePartition (m+1) N :=
  ⟨fun j => ⟨magnitude p.val (2*m) j.val,Nat.lt_succ_of_le (p.property.magnitude_bound _ _)⟩,
    p.property.magnitude_row_antitone (by omega) (by omega)⟩

def lastBranch : Branch lam := by
  refine ⟨(p.oddRow,p.previousRow),?_,?_,?_⟩
  · intro j
    have hu := p.property.interlacing.up (2*m+1) j.val (by omega) (by have := j.isLt; omega)
    have hd := p.property.interlacing.down (2*m+1) j.val (by omega) (by have := j.isLt; omega)
    have ht0 := p.property.top j.castSucc
    have ht1 := p.property.top j.succ
    rw [show 2*(m+2)-2=2*m+2 by omega] at ht0 ht1
    exact ⟨ht0 ▸ hu,ht1 ▸ hd⟩
  · intro j
    exact p.property.interlacing.up (2*m) j.val (by omega) (by have := j.isLt; omega)
  · intro j
    have hd := p.property.interlacing.down (2*m) j.val (by omega) (by have := j.isLt; omega)
    exact hd

def trim : TopPatterns p.lastBranch.nu := by
  refine ⟨trimGrid m p.val,{ toPattern := { interlacing := ⟨?_,?_,?_⟩, nonnegative := ?_ }, top := ?_ }⟩
  · intro r j hc
    change (trimGrid m p.val r j).natAbs=0
    by_cases hr : r < 2*m+1
    · rw [trimGrid,if_pos hr,p.property.toPattern.padding r j (by unfold FullCell at hc ⊢; omega)]
      rfl
    · rw [trimGrid,if_neg hr]
      rfl
  · intro r j hr hj
    change (trimGrid m p.val r j).natAbs ≤ (trimGrid m p.val (r+1) j).natAbs
    simp only [trimGrid,if_pos (show r < 2*m+1 by omega),if_pos (show r+1 < 2*m+1 by omega)]
    exact p.property.interlacing.up r j (by omega) hj
  · intro r j hr hj
    change (trimGrid m p.val (r+1) (j+1)).natAbs ≤ (trimGrid m p.val r j).natAbs
    simp only [trimGrid,if_pos (show r < 2*m+1 by omega),if_pos (show r+1 < 2*m+1 by omega)]
    exact p.property.interlacing.down r j (by omega) hj
  · intro r j hc hs
    rw [trimGrid,if_pos (by obtain ⟨_,_⟩ := hc; omega)]
    exact p.property.nonnegative r j (by obtain ⟨_,_⟩ := hc; constructor <;> omega) hs
  · intro j
    change (trimGrid m p.val (2*(m+1)-2) j.val).natAbs = magnitude p.val (2*m) j.val
    rw [show 2*(m+1)-2=2*m by omega,trimGrid,if_pos (by omega)]
    rfl

def topStarter : SignedEntry ((lam.val (Fin.last (m+1))).val) :=
  ⟨p.val (2*m+2) (m+1),by
    have h := p.property.top (Fin.last (m+1))
    simpa only [show 2*(m+2)-2=2*m+2 by omega,Fin.val_last,magnitude] using h⟩
end TopPatterns

def signedTopRow {m N : ℕ} (lam : RectanglePartition (m+2) N)
    (a : SignedEntry (lam.val (Fin.last (m+1))).val) (j : ℕ) : ℤ :=
  if j=m+1 then a.val else (TypeC.signatureRow lam j : ℤ)

theorem signedTopRow_magnitude {m N : ℕ} (lam : RectanglePartition (m+2) N)
    (a : SignedEntry (lam.val (Fin.last (m+1))).val) (j : ℕ) :
    (signedTopRow lam a j).natAbs=TypeC.signatureRow lam j := by
  by_cases hj : j=m+1
  · subst j
    rw [signedTopRow,if_pos rfl,a.property,TypeC.signatureRow_eq _ (by omega)]
    rfl
  · simp only [signedTopRow,if_neg hj,Int.natAbs_natCast]

def joinGrid {m N : ℕ} {lam : RectanglePartition (m+2) N} (b : Branch lam)
    (p : TopPatterns b.nu) (a : SignedEntry (lam.val (Fin.last (m+1))).val) : SignedGrid := fun r j =>
  if r < 2*m+1 then p.val r j else if r=2*m+1 then (TypeC.signatureRow b.mu j : ℤ)
  else if r=2*m+2 then signedTopRow lam a j else 0

namespace Branch
variable {m N : ℕ} {lam : RectanglePartition (m+2) N} (b : Branch lam)
  (p : TopPatterns b.nu) (a : SignedEntry (lam.val (Fin.last (m+1))).val)

theorem joinGrid_low {r j : ℕ} (hr : r < 2*m+1) : joinGrid b p a r j=p.val r j := if_pos hr

@[simp] theorem joinGrid_odd (j : ℕ) : joinGrid b p a (2*m+1) j=(TypeC.signatureRow b.mu j : ℤ) := by
  simp only [joinGrid,lt_self_iff_false,if_false,if_true]

@[simp] theorem joinGrid_top (j : ℕ) : joinGrid b p a (2*m+2) j=signedTopRow lam a j := by
  simp only [joinGrid,show ¬2*m+2 < 2*m+1 by omega,show ¬2*m+2=2*m+1 by omega,if_false,if_true]

theorem joinGrid_out {r j : ℕ} (hr : 2*m+3 ≤ r) : joinGrid b p a r j=0 := by
  simp only [joinGrid,show ¬r < 2*m+1 by omega,show ¬r=2*m+1 by omega,
    show ¬r=2*m+2 by omega,if_false]

def join : TopPatterns lam := by
  refine ⟨joinGrid b p a,{ toPattern := { interlacing := ⟨?_,?_,?_⟩, nonnegative := ?_ }, top := ?_ }⟩
  · intro r j hc
    change (joinGrid b p a r j).natAbs=0
    suffices h : joinGrid b p a r j=0 by rw [h]; rfl
    by_cases hr : r < 2*m+1
    · rw [b.joinGrid_low p a hr]
      exact p.property.toPattern.padding r j (by unfold FullCell at hc ⊢; omega)
    · by_cases ho : r=2*m+1
      · subst r
        rw [b.joinGrid_odd]
        rw [TypeC.signatureRow,dif_neg (show ¬j < m+1 by unfold FullCell at hc; omega)]
        rfl
      · by_cases ht : r=2*m+2
        · subst r
          rw [b.joinGrid_top,signedTopRow,if_neg (by unfold FullCell at hc; omega)]
          rw [TypeC.signatureRow,dif_neg (show ¬j < m+2 by unfold FullCell at hc; omega)]
          rfl
        · exact b.joinGrid_out p a (by unfold FullCell at hc; omega)
  · intro r j hr hj
    change (joinGrid b p a r j).natAbs ≤ (joinGrid b p a (r+1) j).natAbs
    by_cases hl : r+1 < 2*m+1
    · rw [b.joinGrid_low p a (by omega),b.joinGrid_low p a hl]
      exact p.property.interlacing.up r j (by omega) hj
    · by_cases ho : r+1=2*m+1
      · have er : r=2*m := by omega
        subst r
        rw [b.joinGrid_low p a (by omega),b.joinGrid_odd,Int.natAbs_natCast,
          TypeC.signatureRow_eq _ (by omega)]
        have ht := p.property.top ⟨j,by omega⟩
        rw [show 2*(m+1)-2=2*m by omega] at ht
        change magnitude p.val (2*m) j ≤ _
        rw [ht]
        exact b.nu_le ⟨j,by omega⟩
      · have er : r=2*m+1 := by omega
        subst r
        rw [b.joinGrid_odd,b.joinGrid_top,Int.natAbs_natCast,signedTopRow_magnitude,
          TypeC.signatureRow_eq _ (by omega),TypeC.signatureRow_eq _ (by omega)]
        exact b.mu_le ⟨j,by omega⟩
  · intro r j hr hj
    change (joinGrid b p a (r+1) (j+1)).natAbs ≤ (joinGrid b p a r j).natAbs
    by_cases hl : r+1 < 2*m+1
    · rw [b.joinGrid_low p a hl,b.joinGrid_low p a (by omega)]
      exact p.property.interlacing.down r j (by omega) hj
    · by_cases ho : r+1=2*m+1
      · have er : r=2*m := by omega
        subst r
        rw [b.joinGrid_odd,b.joinGrid_low p a (by omega),Int.natAbs_natCast,
          TypeC.signatureRow_eq _ (by omega)]
        have ht := p.property.top ⟨j,by omega⟩
        rw [show 2*(m+1)-2=2*m by omega] at ht
        change _ ≤ magnitude p.val (2*m) j
        rw [ht]
        exact b.mu_next_le ⟨j,by omega⟩
      · have er : r=2*m+1 := by omega
        subst r
        rw [b.joinGrid_top,b.joinGrid_odd,Int.natAbs_natCast,signedTopRow_magnitude,
          TypeC.signatureRow_eq _ (by omega),TypeC.signatureRow_eq _ (by omega)]
        exact b.lam_next_le ⟨j,by omega⟩
  · intro r j hc hs
    by_cases hl : r < 2*m+1
    · rw [b.joinGrid_low p a hl]
      exact p.property.nonnegative r j ⟨by omega,hc.2⟩ hs
    · by_cases ho : r=2*m+1
      · subst r
        rw [b.joinGrid_odd]
        exact Int.natCast_nonneg _
      · have ht : r=2*m+2 := by obtain ⟨_,_⟩ := hc; omega
        subst r
        rw [b.joinGrid_top,signedTopRow,if_neg (by omega)]
        exact Int.natCast_nonneg _
  · intro j
    change (joinGrid b p a (2*(m+2)-2) j.val).natAbs=(lam.val j).val
    rw [show 2*(m+2)-2=2*m+2 by omega,b.joinGrid_top,signedTopRow_magnitude,
      TypeC.signatureRow_eq _ j.isLt]

@[simp] theorem lastBranch_join : (b.join p a).lastBranch=b := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext j
    apply Fin.ext
    change (joinGrid b p a (2*m+1) j.val).natAbs=(b.mu.val j).val
    rw [b.joinGrid_odd,Int.natAbs_natCast,TypeC.signatureRow_eq _ j.isLt]
  · apply Subtype.ext
    funext j
    apply Fin.ext
    change (joinGrid b p a (2*m) j.val).natAbs=(b.nu.val j).val
    rw [b.joinGrid_low p a (by omega)]
    exact p.property.top j

theorem trim_join_val : (b.join p a).trim.val=p.val := by
  funext r j
  change trimGrid m (joinGrid b p a) r j=p.val r j
  by_cases hr : r < 2*m+1
  · rw [trimGrid,if_pos hr,b.joinGrid_low p a hr]
  · rw [trimGrid,if_neg hr,p.property.toPattern.padding r j (by unfold FullCell; omega)]

theorem topStarter_join : (b.join p a).topStarter=a := by
  apply Subtype.ext
  change joinGrid b p a (2*m+2) (m+1)=a.val
  rw [b.joinGrid_top,signedTopRow,if_pos rfl]

end Branch

namespace TopPatterns
variable {m N : ℕ} {lam : RectanglePartition (m+2) N} (p : TopPatterns lam)

theorem signatureRow_oddRow (j : ℕ) : (TypeC.signatureRow p.oddRow j : ℤ)=p.val (2*m+1) j := by
  by_cases hj : j < m+1
  · rw [TypeC.signatureRow_eq _ hj]
    change ((p.val (2*m+1) j).natAbs : ℤ)=p.val (2*m+1) j
    rw [Int.natCast_natAbs,abs_of_nonneg (p.property.nonnegative _ _ ⟨by omega,by omega⟩ (by omega))]
  · rw [TypeC.signatureRow,dif_neg hj,p.property.toPattern.padding _ _ (by unfold FullCell; omega)]
    rfl

theorem signedTopRow_topStarter (j : ℕ) : signedTopRow lam p.topStarter j=p.val (2*m+2) j := by
  by_cases hl : j=m+1
  · rw [signedTopRow,if_pos hl,hl]
    rfl
  · rw [signedTopRow,if_neg hl]
    by_cases hj : j < m+2
    · rw [TypeC.signatureRow_eq _ hj]
      have ht := p.property.top ⟨j,hj⟩
      change (p.val (2*(m+2)-2) j).natAbs=(lam.val ⟨j,hj⟩).val at ht
      rw [show 2*(m+2)-2=2*m+2 by omega] at ht
      rw [← ht,Int.natCast_natAbs,
        abs_of_nonneg (p.property.nonnegative _ _ ⟨by omega,by omega⟩ (by omega))]
    · rw [TypeC.signatureRow,dif_neg hj,p.property.toPattern.padding _ _ (by unfold FullCell; omega)]
      rfl

theorem join_lastBranch_trim : p.lastBranch.join p.trim p.topStarter=p := by
  apply Subtype.ext
  funext r j
  change joinGrid p.lastBranch p.trim p.topStarter r j=p.val r j
  by_cases hr : r < 2*m+1
  · rw [Branch.joinGrid_low _ _ _ hr]
    exact if_pos hr
  · by_cases ho : r=2*m+1
    · subst r
      rw [Branch.joinGrid_odd]
      exact p.signatureRow_oddRow j
    · by_cases ht : r=2*m+2
      · subst r
        rw [Branch.joinGrid_top]
        exact p.signedTopRow_topStarter j
      · rw [Branch.joinGrid_out _ _ _ (by omega),p.property.toPattern.padding _ _ (by unfold FullCell; omega)]

end TopPatterns

universe u v
theorem branchPair_heq {A C : Type u} {B D : Type v} {a : A} {b : B} {c : C} {d : D}
    (h₁ : HEq a c) (h₂ : HEq b d) : HEq (a,b) (c,d) := by
  cases h₁
  cases h₂
  rfl

def branchingEquiv {m N : ℕ} (lam : RectanglePartition (m+2) N) :
    TopPatterns lam ≃ Σ b : Branch lam, TopPatterns b.nu × SignedEntry (lam.val (Fin.last (m+1))).val where
  toFun p := ⟨p.lastBranch,p.trim,p.topStarter⟩
  invFun q := q.1.join q.2.1 q.2.2
  left_inv p := p.join_lastBranch_trim
  right_inv q := by
    obtain ⟨b,p,a⟩ := q
    apply Sigma.ext (b.lastBranch_join p a)
    apply branchPair_heq
    · apply (Subtype.heq_iff_coe_eq (fun x => by
        change TopPattern (b.join p a).lastBranch.nu x ↔ TopPattern b.nu x
        rw [b.lastBranch_join p a])).mpr
      exact b.trim_join_val p a
    · exact heq_of_eq (b.topStarter_join p a)

end BaileyKeating.Orthogonal
