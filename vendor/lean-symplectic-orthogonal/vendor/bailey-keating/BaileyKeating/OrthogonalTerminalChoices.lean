import BaileyKeating.OrthogonalChoiceWeights

/-! # The geometric correction has one extra bounded terminal degree -/

noncomputable section
namespace BaileyKeating.TypeD
open Finset
open TypeC (RectanglePartition)
variable {m N : ℕ}

abbrev GeometricChoice (lam : RectanglePartition (m+2) N) :=
  Σ b : TypeC.OuterChoice (characterDegree lam), TypeC.InnerChoice (fun i => (b i).val)

abbrev TerminalBranch (lam : RectanglePartition (m+2) N) :=
  Σ b : Orthogonal.Branch lam, ↥(range (min (lam.val (Fin.last (m+1))).val (b.nu.val (Fin.last m)).val))

def geometricShortChoice {lam : RectanglePartition (m+2) N} (q : GeometricChoice lam) : BranchChoice lam := by
  let b : OuterChoice (characterDegree lam) := fun i => ⟨(q.1 i.castSucc).val,by
    have h := (q.1 i.castSucc).property
    simpa only [TypeC.nextDegree_castSucc] using h⟩
  refine ⟨b,fun i => ⟨(q.2 i).val,?_⟩⟩
  apply mem_Ico.mpr
  have hc := mem_Ico.mp (q.2 i).property
  dsimp only at hc
  constructor
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [innerLower,Fin.snoc_last]; exact Nat.zero_le _
    · simp only [innerLower,Fin.snoc_castSucc,b]
      have hj := (mem_Ico.mp (q.2 j.castSucc).property).1
      simpa only [Fin.succ_castSucc] using hj
  · exact hc.2

def terminalBranchOfChoice {lam : RectanglePartition (m+2) N} (q : GeometricChoice lam) : TerminalBranch lam := by
  refine ⟨branchOfChoice lam (geometricShortChoice q),⟨(q.1 (Fin.last (m+1))).val,?_⟩⟩
  apply mem_range.mpr
  apply lt_min
  · have h := (mem_Ico.mp (q.1 (Fin.last (m+1))).property).2
    simpa only [characterDegree_last] using h
  · have h := (mem_Ico.mp (q.2 (Fin.last m)).property).1
    dsimp only at h
    change _ < (q.2 (Fin.last m)).val-(m-(Fin.last m).val)
    simp only [Fin.val_last,Nat.sub_self,Nat.sub_zero]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) h

def geometricChoiceOfBranch {lam : RectanglePartition (m+2) N} (q : TerminalBranch lam) : GeometricChoice lam := by
  let b := (choiceOfBranch q.1).1
  let c := (choiceOfBranch q.1).2
  let u : TypeC.OuterChoice (characterDegree lam) := fun i =>
    Fin.lastCases ⟨q.2.val,by
      apply mem_Ico.mpr
      simp only [TypeC.nextDegree_last]
      exact ⟨Nat.zero_le _,by
        have h := lt_min_iff.mp (mem_range.mp q.2.property)
        simpa only [characterDegree_last] using h.1⟩⟩
      (fun j => ⟨(b j).val,by simpa only [TypeC.nextDegree_castSucc] using (b j).property⟩) i
  refine ⟨u,fun i => ⟨(c i).val,?_⟩⟩
  apply mem_Ico.mpr
  constructor
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [u,Fin.succ_last,Fin.lastCases_last]
      change q.2.val+1 ≤ (q.1.nu.val (Fin.last m)).val+(m-(Fin.last m).val)
      simp only [Fin.val_last,Nat.sub_self,Nat.add_zero]
      exact Nat.succ_le_of_lt (lt_min_iff.mp (mem_range.mp q.2.property)).2
    · have h := (mem_Ico.mp (c j.castSucc).property).1
      simpa only [innerLower,Fin.snoc_castSucc,u,Fin.lastCases_castSucc,Fin.succ_castSucc] using h
  · have h := (mem_Ico.mp (c i).property).2
    simpa only [u,Fin.lastCases_castSucc] using h

def terminalBranchEquiv (lam : RectanglePartition (m+2) N) : GeometricChoice lam ≃ TerminalBranch lam where
  toFun := terminalBranchOfChoice
  invFun := geometricChoiceOfBranch
  left_inv q := by
    obtain ⟨b,c⟩ := q
    have hb : (geometricChoiceOfBranch (terminalBranchOfChoice ⟨b,c⟩)).1=b := by
      funext i
      apply Subtype.ext
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [geometricChoiceOfBranch,terminalBranchOfChoice,Fin.lastCases_last]
      · simp only [geometricChoiceOfBranch,terminalBranchOfChoice,Fin.lastCases_castSucc,
          choiceOfBranch,branchOfChoice,geometricShortChoice,OuterChoice.signature,Orthogonal.Branch.mu]
        exact Nat.sub_add_cancel (OuterChoice.lower_shift lam (geometricShortChoice ⟨b,c⟩).1 j)
    apply Sigma.ext hb
    apply Function.hfunext rfl
    intro i j hij
    have he : i=j := eq_of_heq hij
    subst j
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [hb])).mpr
    change (c i).val-(m-i.val)+(m-i.val)=(c i).val
    exact Nat.sub_add_cancel (InnerChoice.lower_shift lam (geometricShortChoice ⟨b,c⟩).1
      (geometricShortChoice ⟨b,c⟩).2 i)
  right_inv q := by
    obtain ⟨b,d⟩ := q
    have hb : (terminalBranchOfChoice (geometricChoiceOfBranch ⟨b,d⟩)).1=b := by
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> funext i <;> apply Fin.ext <;>
        simp [terminalBranchOfChoice,geometricShortChoice,geometricChoiceOfBranch,branchOfChoice,
          OuterChoice.signature,InnerChoice.signature,choiceOfBranch,Orthogonal.Branch.mu,Orthogonal.Branch.nu]
    apply Sigma.ext hb
    apply (Subtype.heq_iff_coe_eq (fun v => by rw [hb])).mpr
    simp only [terminalBranchOfChoice,geometricChoiceOfBranch,Fin.lastCases_last]

end BaileyKeating.TypeD
