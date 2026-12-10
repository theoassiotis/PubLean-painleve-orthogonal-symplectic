import BaileyKeating.OrthogonalIntervalKernels
import BaileyKeating.OrthogonalZeroLastBranching
import BaileyKeating.AlternantBranching

/-! # The cosine degree intervals are exactly the source double interlacings -/

noncomputable section
namespace BaileyKeating.TypeD
open Finset
open TypeC (RectanglePartition)
variable {m N : ℕ}

abbrev BranchChoice (lam : RectanglePartition (m+2) N) :=
  Σ b : OuterChoice (characterDegree lam), InnerChoice (fun i => (b i).val)

theorem characterDegree_next_le (lam : RectanglePartition (m+2) N) (i : Fin (m+1)) :
    characterDegree lam i.succ ≤ characterDegree lam i.castSucc := by
  have h := lam.property (Fin.castSucc_le_succ i)
  unfold characterDegree
  simp only [Fin.val_succ,Fin.coe_castSucc]
  have := i.isLt
  omega

namespace OuterChoice
variable (lam : RectanglePartition (m+2) N) (b : OuterChoice (characterDegree lam))

theorem lower_shift (i : Fin (m+1)) : m-i.val ≤ (b i).val := by
  have h := (mem_Ico.mp (b i).property).1
  unfold characterDegree at h
  simp only [Fin.val_succ] at h
  have := i.isLt
  omega

def signature : RectanglePartition (m+1) N :=
  ⟨fun i => ⟨(b i).val-(m-i.val),by
    have hu := (mem_Ico.mp (b i).property).2
    have hl := lower_shift lam b i
    have hn := (lam.val i.castSucc).isLt
    unfold characterDegree at hu
    simp only [Fin.coe_castSucc] at hu
    have := i.isLt
    omega⟩,by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have hl := (mem_Ico.mp (b i.castSucc).property).1
    have hu := (mem_Ico.mp (b i.succ).property).2
    unfold characterDegree at hl hu
    simp only [Fin.val_succ,Fin.coe_castSucc,Fin.succ_castSucc] at hl hu
    change (b i.succ).val-(m-i.succ.val) ≤ (b i.castSucc).val-(m-i.castSucc.val)
    simp only [Fin.val_succ,Fin.coe_castSucc]
    have := i.isLt
    omega⟩

theorem signature_le (i : Fin (m+1)) : ((signature lam b).val i).val ≤ (lam.val i.castSucc).val := by
  have hu := (mem_Ico.mp (b i).property).2
  have hl := lower_shift lam b i
  unfold characterDegree at hu
  simp only [Fin.coe_castSucc] at hu
  change (b i).val-(m-i.val) ≤ _
  have := i.isLt
  omega

theorem lam_next_le (i : Fin (m+1)) : (lam.val i.succ).val ≤ ((signature lam b).val i).val := by
  have hl := (mem_Ico.mp (b i).property).1
  unfold characterDegree at hl
  simp only [Fin.val_succ] at hl
  change _ ≤ (b i).val-(m-i.val)
  have := i.isLt
  omega
end OuterChoice

namespace InnerChoice
variable (lam : RectanglePartition (m+2) N) (b : OuterChoice (characterDegree lam))
  (c : InnerChoice (fun i => (b i).val))

theorem lower_shift (i : Fin (m+1)) : m-i.val ≤ (c i).val := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [Fin.val_last,Nat.sub_self]; exact Nat.zero_le _
  · have hc := (mem_Ico.mp (c i.castSucc).property).1
    simp only [innerLower,Fin.snoc_castSucc] at hc
    have hb := OuterChoice.lower_shift lam b i.succ
    simp only [Fin.val_succ,Fin.coe_castSucc] at *
    have := i.isLt
    omega

def signature : RectanglePartition (m+1) N :=
  ⟨fun i => ⟨(c i).val-(m-i.val),by
    have hc := (mem_Ico.mp (c i).property).2
    dsimp only at hc
    have hb := OuterChoice.signature_le lam b i
    have hn := (lam.val i.castSucc).isLt
    change (b i).val-(m-i.val) ≤ _ at hb
    have hs := lower_shift lam b c i
    omega⟩,by
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have hl := (mem_Ico.mp (c i.castSucc).property).1
    have hu := (mem_Ico.mp (c i.succ).property).2
    dsimp only at hl hu
    simp only [innerLower,Fin.snoc_castSucc] at hl
    change (c i.succ).val-(m-i.succ.val) ≤ (c i.castSucc).val-(m-i.castSucc.val)
    simp only [Fin.val_succ,Fin.coe_castSucc]
    have := i.isLt
    omega⟩

theorem signature_le (i : Fin (m+1)) :
    ((signature lam b c).val i).val ≤ ((OuterChoice.signature lam b).val i).val := by
  have hc := (mem_Ico.mp (c i).property).2
  dsimp only at hc
  change (c i).val-(m-i.val) ≤ (b i).val-(m-i.val)
  omega

theorem mu_next_le (i : Fin m) :
    ((OuterChoice.signature lam b).val i.succ).val ≤ ((signature lam b c).val i.castSucc).val := by
  have hc := (mem_Ico.mp (c i.castSucc).property).1
  simp only [innerLower,Fin.snoc_castSucc] at hc
  change (b i.succ).val-(m-i.succ.val) ≤ (c i.castSucc).val-(m-i.castSucc.val)
  simp only [Fin.val_succ,Fin.coe_castSucc]
  have := i.isLt
  omega
end InnerChoice

def branchOfChoice (lam : RectanglePartition (m+2) N) (q : BranchChoice lam) : Orthogonal.Branch lam := by
  refine ⟨(OuterChoice.signature lam q.1,InnerChoice.signature lam q.1 q.2),?_,?_,?_⟩
  · intro i
    exact ⟨OuterChoice.signature_le lam q.1 i,OuterChoice.lam_next_le lam q.1 i⟩
  · exact InnerChoice.signature_le lam q.1 q.2
  · intro i
    exact InnerChoice.mu_next_le lam q.1 q.2 ⟨i.val,by have := i.isLt; omega⟩

def choiceOfBranch {lam : RectanglePartition (m+2) N} (b : Orthogonal.Branch lam) : BranchChoice lam := by
  let u : OuterChoice (characterDegree lam) := fun i => ⟨(b.mu.val i).val+(m-i.val),by
    apply mem_Ico.mpr
    have hl := b.lam_next_le i
    have hu := b.mu_le i
    unfold characterDegree
    simp only [Fin.val_succ,Fin.coe_castSucc]
    have := i.isLt
    omega⟩
  refine ⟨u,fun i => ⟨(b.nu.val i).val+(m-i.val),?_⟩⟩
  apply mem_Ico.mpr
  constructor
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [innerLower,Fin.snoc_last]; exact Nat.zero_le _
    · simp only [innerLower,Fin.snoc_castSucc,u,Fin.val_succ,Fin.coe_castSucc]
      have h := b.mu_next_le j
      have := j.isLt
      omega
  · have h := b.nu_le i
    change (b.nu.val i).val+(m-i.val) < (b.mu.val i).val+(m-i.val)+1
    omega

def branchChoiceEquiv (lam : RectanglePartition (m+2) N) : Orthogonal.Branch lam ≃ BranchChoice lam where
  toFun := choiceOfBranch
  invFun := branchOfChoice lam
  left_inv b := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> funext i <;> apply Fin.ext <;>
      exact Nat.add_sub_cancel _ _
  right_inv q := by
    obtain ⟨b,c⟩ := q
    have hb : (choiceOfBranch (branchOfChoice lam ⟨b,c⟩)).1=b := by
      funext i
      apply Subtype.ext
      exact Nat.sub_add_cancel (OuterChoice.lower_shift lam b i)
    apply Sigma.ext hb
    apply Function.hfunext rfl
    intro i j hij
    have he : i=j := eq_of_heq hij
    subst j
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [hb])).mpr
    exact Nat.sub_add_cancel (InnerChoice.lower_shift lam b c i)

end BaileyKeating.TypeD
