import BaileyKeating.OrthogonalTerminalChoices

/-! # The bounded terminal degree gives the geometric correction -/

noncomputable section
namespace BaileyKeating.TypeD
open Finset Matrix
open TypeC (RectanglePartition bordered)
variable {K : Type*} [Field K] {m N : ℕ}

theorem terminal_inner_alternant {lam : RectanglePartition (m+2) N} (q : TerminalBranch lam)
    (x : Fin (m+1) → Kˣ) :
    (Matrix.of fun i j => normalizedLaurentPower (((geometricChoiceOfBranch q).2 i).val) (x j))=
      characterAlternant q.1.nu x := by
  exact choice_inner_alternant q.1 x

theorem terminal_weight_exponent {lam : RectanglePartition (m+2) N} (q : TerminalBranch lam) (z : Kˣ) :
    (∏ i,(z : K)^((characterDegree lam i : ℤ)-1))*(z : K)*
      (∏ i,(z : K)^(-2*(((geometricChoiceOfBranch q).1 i).val : ℤ)))*
      (∏ i,(z : K)^((geometricChoiceOfBranch q).2 i).val)=
      (z : K)^q.1.exponent*(z : K)^(-2*(q.2.val : ℤ)) := by
  have ho : (∏ i,(z : K)^(-2*(((geometricChoiceOfBranch q).1 i).val : ℤ)))=
      (∏ i,(z : K)^(-2*(((choiceOfBranch q.1).1 i).val : ℤ)))*(z : K)^(-2*(q.2.val : ℤ)) := by
    rw [Fin.prod_univ_castSucc]
    simp only [geometricChoiceOfBranch,Fin.lastCases_castSucc,Fin.lastCases_last]
  rw [ho]
  change _*(∏ i,(z : K)^((choiceOfBranch q.1).2 i).val)=_
  calc
    _ = ((∏ i,(z : K)^((characterDegree lam i : ℤ)-1))*(z : K)*
        (∏ i,(z : K)^(-2*(((choiceOfBranch q.1).1 i).val : ℤ)))*
        (∏ i,(z : K)^((choiceOfBranch q.1).2 i).val))*(z : K)^(-2*(q.2.val : ℤ)) := by ring
    _ = _ := by rw [choice_weight_exponent]

theorem outer_geometric_det_eq_branches (lam : RectanglePartition (m+2) N)
    (z : Kˣ) (x : Fin (m+1) → Kˣ) :
    (∏ i,(z : K)^((characterDegree lam i : ℤ)-1))*(z : K)*
      (bordered (fun i j => outerKernel (characterDegree lam i) z (x j))
        (fun i => TypeC.geometricKernel (characterDegree lam i) z)).det =
      ∑ b : Orthogonal.Branch lam,(characterAlternant b.nu x).det*(z : K)^b.exponent*
        TypeC.geometricKernel (min (lam.val (Fin.last (m+1))).val (b.nu.val (Fin.last m)).val) z := by
  have ha (i : Fin (m+2)) : TypeC.nextDegree (characterDegree lam) i ≤ characterDegree lam i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [TypeC.nextDegree_last]; exact Nat.zero_le _
    · rw [TypeC.nextDegree_castSucc]; exact characterDegree_next_le lam i
  rw [outer_geometric_interval_det _ ha,mul_sum]
  have hinner (b : TypeC.OuterChoice (characterDegree lam)) := inner_bordered_interval_det
    (fun i => (b i).val) (fun i => (TypeC.outerChoice_decreasing _ b i).le) z x
  simp_rw [hinner,mul_sum]
  let P : K := (∏ i,(z : K)^((characterDegree lam i : ℤ)-1))*(z : K)
  let f (q : GeometricChoice lam) : K := P*((∏ i,(z : K)^(-2*((q.1 i).val : ℤ)))*
    ((∏ i,(z : K)^(q.2 i).val)*(Matrix.of fun i j => normalizedLaurentPower (q.2 i).val (x j)).det))
  change (∑ b,∑ c,f ⟨b,c⟩)=_
  rw [← Fintype.sum_sigma f]
  have hs : (∑ q : GeometricChoice lam,f q)=∑ q : TerminalBranch lam,
      (characterAlternant q.1.nu x).det*(z : K)^q.1.exponent*(z : K)^(-2*(q.2.val : ℤ)) := by
    symm
    apply Fintype.sum_equiv (terminalBranchEquiv lam).symm
    intro q
    change _=f (geometricChoiceOfBranch q)
    dsimp only [f]
    rw [terminal_inner_alternant]
    dsimp [P]
    rw [← mul_assoc,← mul_assoc,terminal_weight_exponent]
    ring
  rw [hs,Fintype.sum_sigma]
  apply sum_congr rfl
  intro b _
  change (∑ d : ↥(range (min (lam.val (Fin.last (m+1))).val (b.nu.val (Fin.last m)).val)),
    (characterAlternant b.nu x).det*(z : K)^b.exponent*(z : K)^(-2*(d.val : ℤ)))=_
  rw [← mul_sum,sum_coe_sort _ (fun d : ℕ => (z : K)^(-2*(d : ℤ)))]
  rfl

end BaileyKeating.TypeD
