import BaileyKeating.OrthogonalDegreeChoices

/-! # Exact Laurent weights of the cosine interval expansion -/

noncomputable section
namespace BaileyKeating.TypeD
open Finset Matrix
open TypeC (RectanglePartition bordered)
variable {K : Type*} [Field K] {m N : ℕ}

theorem outerChoice_decreasing (lam : RectanglePartition (m+2) N)
    (b : OuterChoice (characterDegree lam)) (i : Fin m) : (b i.succ).val < (b i.castSucc).val := by
  have hl := (mem_Ico.mp (b i.castSucc).property).1
  have hu := (mem_Ico.mp (b i.succ).property).2
  simp only [Fin.succ_castSucc] at hl
  omega

theorem choice_inner_alternant {lam : RectanglePartition (m+2) N} (b : Orthogonal.Branch lam)
    (x : Fin (m+1) → Kˣ) :
    (Matrix.of fun i j => normalizedLaurentPower (((choiceOfBranch b).2 i).val) (x j))=
      characterAlternant b.nu x := by
  ext i j
  change normalizedLaurentPower ((b.nu.val i).val+(m-i.val)) (x j)=_
  unfold characterAlternant characterDegree
  simp only [of_apply]
  congr 1
  have := i.isLt
  omega

theorem choice_weight_exponent {lam : RectanglePartition (m+2) N} (b : Orthogonal.Branch lam) (z : Kˣ) :
    (∏ i,(z : K)^((characterDegree lam i : ℤ)-1))*(z : K)*
      (∏ i,(z : K)^(-2*(((choiceOfBranch b).1 i).val : ℤ)))*
      (∏ i,(z : K)^((choiceOfBranch b).2 i).val) = (z : K)^b.exponent := by
  have hc : (∏ i,(z : K)^((choiceOfBranch b).2 i).val)=
      (z : K)^(∑ i,(((choiceOfBranch b).2 i).val : ℤ)) := by
    simpa only [zpow_natCast] using TypeC.prod_zpow_eq_sum univ
      (fun i => (((choiceOfBranch b).2 i).val : ℤ)) z
  rw [TypeC.prod_zpow_eq_sum,TypeC.prod_zpow_eq_sum,hc]
  have hfirst : (z : K)^(∑ i,((characterDegree lam i : ℤ)-1))*(z : K)=
      (z : K)^((∑ i,((characterDegree lam i : ℤ)-1))+1) := by
    simpa only [zpow_one] using (zpow_add₀ (Units.ne_zero z)
      (∑ i,((characterDegree lam i : ℤ)-1)) 1).symm
  rw [hfirst,← zpow_add₀ (Units.ne_zero z),← zpow_add₀ (Units.ne_zero z)]
  congr 1
  have ha (i : Fin (m+2)) : (characterDegree lam i : ℤ)-1=
      ((lam.val i).val : ℤ)+((m+1-i.val : ℕ) : ℤ)-1 := by
    unfold characterDegree
    have := i.isLt
    have he : (lam.val i).val+(m+2)-1-i.val=(lam.val i).val+(m+1-i.val) := by omega
    rw [he,Nat.cast_add]
  have hshift : (∑ i : Fin (m+2),((m+1-i.val : ℕ) : ℤ))=
      (m+1 : ℤ)+(∑ i : Fin (m+1),((m-i.val : ℕ) : ℤ)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ]
    congr 1
    apply sum_congr rfl
    intro i _
    congr 1
    omega
  simp_rw [ha,sum_sub_distrib,sum_add_distrib]
  rw [hshift]
  change _+1+(∑ i,-2*(((b.mu.val i).val+(m-i.val) : ℕ) : ℤ))+
    (∑ i,(((b.nu.val i).val+(m-i.val) : ℕ) : ℤ))=b.exponent
  simp only [Nat.cast_add,mul_add,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  unfold Orthogonal.Branch.exponent TypeC.RectanglePartition.size
  simp only [Nat.cast_sum]
  push_cast
  ring

theorem outer_ones_det_eq_branches (lam : RectanglePartition (m+2) N)
    (z : Kˣ) (x : Fin (m+1) → Kˣ) :
    (∏ i,(z : K)^((characterDegree lam i : ℤ)-1))*(z : K)*
      (bordered (fun i j => outerKernel (characterDegree lam i) z (x j)) (fun _ => 1)).det =
      ∑ b : Orthogonal.Branch lam,(characterAlternant b.nu x).det*(z : K)^b.exponent := by
  rw [outer_ones_interval_det _ (characterDegree_next_le lam),mul_sum]
  have hinner (b : OuterChoice (characterDegree lam)) :=
    inner_prefix_interval_det (fun i => (b i).val) (fun i => (outerChoice_decreasing lam b i).le) z x
  simp_rw [hinner,mul_sum]
  let P : K := (∏ i,(z : K)^((characterDegree lam i : ℤ)-1))*(z : K)
  let f (q : BranchChoice lam) : K := P*((∏ i,(z : K)^(-2*((q.1 i).val : ℤ)))*
    ((∏ i,(z : K)^(q.2 i).val)*(Matrix.of fun i j => normalizedLaurentPower (q.2 i).val (x j)).det))
  change (∑ b,∑ c,f ⟨b,c⟩)=_
  rw [← Fintype.sum_sigma f]
  symm
  apply Fintype.sum_equiv (branchChoiceEquiv lam)
  intro b
  change (characterAlternant b.nu x).det*(z : K)^b.exponent=
    P*((∏ i,(z : K)^(-2*(((choiceOfBranch b).1 i).val : ℤ)))*
      ((∏ i,(z : K)^((choiceOfBranch b).2 i).val)*
        (Matrix.of fun i j => normalizedLaurentPower (((choiceOfBranch b).2 i).val) (x j)).det))
  rw [choice_inner_alternant]
  dsimp [P]
  rw [← mul_assoc,← mul_assoc,choice_weight_exponent]
  ring

end BaileyKeating.TypeD
