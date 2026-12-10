import BaileyKeating.IntervalKernels

/-!
# Reindexing double interlacing by independent degree intervals
-/

noncomputable section

namespace BaileyKeating.TypeC

open Finset

variable {m N : ℕ}

/-- Positive decreasing degrees in the source Weyl numerator. -/
def characterDegree {r N : ℕ} (lam : RectanglePartition r N) (i : Fin r) : ℕ :=
  (lam.val i).val + r - i.val

theorem characterDegree_pos {r N : ℕ} (lam : RectanglePartition r N) (i : Fin r) :
    0 < characterDegree lam i := by
  unfold characterDegree
  have := i.isLt
  omega

theorem characterDegree_next_le (lam : RectanglePartition (m + 1) N) (i : Fin (m + 1)) :
    nextDegree (characterDegree lam) i ≤ characterDegree lam i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [nextDegree_last]
    exact Nat.zero_le _
  · rw [nextDegree_castSucc]
    have h := lam.property (Fin.castSucc_le_succ i)
    unfold characterDegree
    simp only [Fin.val_succ, Fin.coe_castSucc] at *
    have := i.isLt
    omega

theorem nextDegree_ge_shift (lam : RectanglePartition (m + 1) N) (i : Fin (m + 1)) :
    m - i.val ≤ nextDegree (characterDegree lam) i := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [nextDegree_last, Fin.val_last, Nat.sub_self, le_refl]
  · rw [nextDegree_castSucc]
    unfold characterDegree
    simp only [Fin.val_succ, Fin.coe_castSucc]
    have := i.isLt
    omega

abbrev BranchChoice (lam : RectanglePartition (m + 1) N) :=
  Σ b : OuterChoice (characterDegree lam), InnerChoice (fun i => (b i).val)

namespace OuterChoice

variable (lam : RectanglePartition (m + 1) N) (b : OuterChoice (characterDegree lam))

theorem lower_shift (i : Fin (m + 1)) : m - i.val ≤ (b i).val :=
  (nextDegree_ge_shift lam i).trans (mem_Ico.mp (b i).property).1

def signature : RectanglePartition (m + 1) N := by
  refine ⟨fun i => ⟨(b i).val - (m - i.val), ?_⟩, ?_⟩
  · have hu := (mem_Ico.mp (b i).property).2
    have hl := lower_shift lam b i
    have hi := i.isLt
    have hn := (lam.val i).isLt
    unfold characterDegree at hu
    omega
  · apply Fin.antitone_iff_succ_le.mpr
    intro i
    have hl := (mem_Ico.mp (b i.castSucc).property).1
    have hu := (mem_Ico.mp (b i.succ).property).2
    simp only [nextDegree_castSucc] at hl
    unfold characterDegree at hl hu
    change (b i.succ).val - (m - i.succ.val) ≤ (b i.castSucc).val - (m - i.castSucc.val)
    simp only [Fin.val_succ, Fin.coe_castSucc] at *
    have := i.isLt
    omega

@[simp] theorem signature_val (i : Fin (m + 1)) :
    ((signature lam b).val i).val = (b i).val - (m - i.val) := rfl

theorem signature_le (i : Fin (m + 1)) : ((signature lam b).val i).val ≤ (lam.val i).val := by
  have hu := (mem_Ico.mp (b i).property).2
  have hl := lower_shift lam b i
  have hi := i.isLt
  unfold characterDegree at hu
  rw [signature_val]
  omega

theorem lam_next_le (i : Fin m) :
    (lam.val i.succ).val ≤ ((signature lam b).val i.castSucc).val := by
  have hl := (mem_Ico.mp (b i.castSucc).property).1
  simp only [nextDegree_castSucc] at hl
  unfold characterDegree at hl
  rw [signature_val]
  simp only [Fin.val_succ, Fin.coe_castSucc] at *
  have := i.isLt
  omega

end OuterChoice

namespace InnerChoice

variable (lam : RectanglePartition (m + 1) N) (b : OuterChoice (characterDegree lam))
    (c : InnerChoice (fun i => (b i).val))

theorem lower_shift (i : Fin m) : m - i.val ≤ (c i).val := by
  have hc := (mem_Ico.mp (c i).property).1
  dsimp only at hc
  have hb := OuterChoice.lower_shift lam b i.succ
  simp only [Fin.val_succ] at hb
  have := i.isLt
  omega

def signature : RectanglePartition m N := by
  refine ⟨fun i => ⟨(c i).val - (m - i.val), ?_⟩, ?_⟩
  · have hc := (mem_Ico.mp (c i).property).2
    dsimp only at hc
    have hb := OuterChoice.signature_le lam b i.castSucc
    have hl := lower_shift lam b c i
    simp only [OuterChoice.signature_val, Fin.coe_castSucc] at hb
    have hn := (lam.val i.castSucc).isLt
    omega
  · cases m with
    | zero => exact fun i => Fin.elim0 i
    | succ m =>
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      have hc := (mem_Ico.mp (c i.castSucc).property).1
      have hd := (mem_Ico.mp (c i.succ).property).2
      dsimp only at hc hd
      simp only [Fin.succ_castSucc] at hc
      change (c i.succ).val - (m + 1 - i.succ.val) ≤
        (c i.castSucc).val - (m + 1 - i.castSucc.val)
      simp only [Fin.val_succ, Fin.coe_castSucc] at *
      have := i.isLt
      omega

@[simp] theorem signature_val (i : Fin m) :
    ((signature lam b c).val i).val = (c i).val - (m - i.val) := rfl

theorem signature_le (i : Fin m) :
    ((signature lam b c).val i).val ≤ ((OuterChoice.signature lam b).val i.castSucc).val := by
  have hc := (mem_Ico.mp (c i).property).2
  dsimp only at hc
  rw [signature_val, OuterChoice.signature_val]
  simp only [Fin.coe_castSucc]
  omega

theorem mu_next_le (i : Fin m) :
    ((OuterChoice.signature lam b).val i.succ).val ≤ ((signature lam b c).val i).val := by
  have hc := (mem_Ico.mp (c i).property).1
  dsimp only at hc
  have hb := OuterChoice.lower_shift lam b i.succ
  have hl := lower_shift lam b c i
  rw [signature_val, OuterChoice.signature_val]
  simp only [Fin.val_succ] at *
  have := i.isLt
  omega

end InnerChoice

/-- Turn interval degrees back into the two source interlacing signatures. -/
def branchOfChoice (lam : RectanglePartition (m + 1) N) (q : BranchChoice lam) : Branch lam := by
  refine ⟨(OuterChoice.signature lam q.1, InnerChoice.signature lam q.1 q.2), ⟨?_, ?_⟩, ?_⟩
  · exact OuterChoice.signature_le lam q.1
  · intro j
    exact OuterChoice.lam_next_le lam q.1 ⟨j.val, by have := j.isLt; omega⟩
  · intro j
    exact ⟨InnerChoice.signature_le lam q.1 q.2 j, InnerChoice.mu_next_le lam q.1 q.2 j⟩

/-- Shift the two interlacing signatures to positive degree coordinates. -/
def choiceOfBranch {lam : RectanglePartition (m + 1) N} (b : Branch lam) : BranchChoice lam := by
  let u : OuterChoice (characterDegree lam) := fun i =>
    ⟨(b.mu.val i).val + (m - i.val), by
      apply mem_Ico.mpr
      constructor
      · refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [nextDegree_last]
          exact Nat.zero_le _
        · rw [nextDegree_castSucc]
          have h := b.lam_next_le j
          unfold characterDegree
          simp only [Fin.coe_castSucc, Fin.val_succ]
          have := j.isLt
          omega
      · have h := b.mu_le i
        unfold characterDegree
        have := i.isLt
        omega⟩
  refine ⟨u, fun i => ⟨(b.nu.val i).val + (m - i.val), ?_⟩⟩
  apply mem_Ico.mpr
  have h₁ := b.nu_le i
  have h₂ := b.mu_next_le i
  change (b.mu.val i.succ).val + (m - i.succ.val) + 1 ≤
      (b.nu.val i).val + (m - i.val) ∧
    (b.nu.val i).val + (m - i.val) < (b.mu.val i.castSucc).val + (m - i.castSucc.val) + 1
  simp only [Fin.val_succ, Fin.coe_castSucc]
  have := i.isLt
  omega

/-- Every pair of source interlacing signatures corresponds to exactly one interval choice. -/
def branchChoiceEquiv (lam : RectanglePartition (m + 1) N) : Branch lam ≃ BranchChoice lam where
  toFun := choiceOfBranch
  invFun := branchOfChoice lam
  left_inv b := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext i
      apply Fin.ext
      change (b.mu.val i).val + (m - i.val) - (m - i.val) = (b.mu.val i).val
      exact Nat.add_sub_cancel _ _
    · apply Subtype.ext
      funext i
      apply Fin.ext
      change (b.nu.val i).val + (m - i.val) - (m - i.val) = (b.nu.val i).val
      exact Nat.add_sub_cancel _ _
  right_inv q := by
    obtain ⟨b, c⟩ := q
    have hb : (choiceOfBranch (branchOfChoice lam ⟨b, c⟩)).1 = b := by
      funext i
      apply Subtype.ext
      change (b i).val - (m - i.val) + (m - i.val) = (b i).val
      exact Nat.sub_add_cancel (OuterChoice.lower_shift lam b i)
    apply Sigma.ext hb
    apply Function.hfunext rfl
    intro i j hij
    have he : i = j := eq_of_heq hij
    subst j
    apply (Subtype.heq_iff_coe_eq (fun v => by
      rw [hb])).mpr
    change (c i).val - (m - i.val) + (m - i.val) = (c i).val
    exact Nat.sub_add_cancel (InnerChoice.lower_shift lam b c i)

end BaileyKeating.TypeC
