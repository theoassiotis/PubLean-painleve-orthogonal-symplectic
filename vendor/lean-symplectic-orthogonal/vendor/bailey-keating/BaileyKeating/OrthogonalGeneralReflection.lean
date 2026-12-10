import BaileyKeating.OrthogonalZeroLastBranching

/-! # The general center of the intermediate-row reflection -/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
open TypeC (RectanglePartition)
variable {m N : ℕ}

theorem branch_endpoint_sum (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N) :
    (∑ i,branchLower lam nu i)+(∑ i,branchUpper lam nu i)+
      min (α := ℕ) (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val=lam.size+nu.size := by
  have hp (i : Fin m) : branchLower lam nu i.castSucc+branchUpper lam nu i.succ =
      (lam.val i.succ.castSucc).val+(nu.val i.castSucc).val := by
    rw [branchLower,branchUpper_succ,Fin.succ_castSucc,max_add_min]
  have ht : branchLower lam nu (Fin.last m)=
      max (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val := rfl
  have hlow := Fin.sum_univ_castSucc (fun i => branchLower lam nu i)
  have hupp := Fin.sum_univ_succ (fun i => branchUpper lam nu i)
  have hlam := Fin.sum_univ_castSucc (fun i => (lam.val i).val)
  have hlam0 := Fin.sum_univ_succ (fun i : Fin (m+1) => (lam.val i.castSucc).val)
  have hnu := Fin.sum_univ_castSucc (fun i => (nu.val i).val)
  rw [hlow,hupp,ht,branchUpper_zero]
  unfold TypeC.RectanglePartition.size
  rw [hlam,hlam0,hnu]
  have he : (∑ i : Fin m,branchLower lam nu i.castSucc)+(∑ i : Fin m,branchUpper lam nu i.succ)=
      (∑ i : Fin m,(lam.val i.succ.castSucc).val)+(∑ i : Fin m,(nu.val i.castSucc).val) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => hp i)
  have hlast := max_add_min (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val
  simp only [branchUpper_zero,Fin.castSucc_zero] at *
  omega

theorem intermediateReflection_exponent (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N)
    (q : Intermediate lam nu) :
    intermediateExponent lam nu (intermediateReflection lam nu q)=
      2*(min (α := ℕ) (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val : ℤ)-intermediateExponent lam nu q := by
  have hi (i : Fin (m+1)) : (((intermediateReflection lam nu q).val.val i).val : ℤ)=
      (branchLower lam nu i : ℤ)+(branchUpper lam nu i : ℤ)-((q.val.val i).val : ℤ) := by
    rw [intermediateReflection_val,Nat.cast_sub (by have h := q.le_upper i; omega),Nat.cast_add]
  have hs : ((intermediateReflection lam nu q).val.size : ℤ)=
      (lam.size : ℤ)+(nu.size : ℤ)-
        (min (α := ℕ) (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val : ℕ)-(q.val.size : ℤ) := by
    simp only [TypeC.RectanglePartition.size,Nat.cast_sum,hi,sum_sub_distrib,sum_add_distrib]
    have h := congrArg (fun n : ℕ => (n : ℤ)) (branch_endpoint_sum lam nu)
    simp only [Nat.cast_add,Nat.cast_sum,TypeC.RectanglePartition.size] at h
    linear_combination h
  unfold intermediateExponent
  rw [hs]
  ring

theorem intermediate_sum_zpow_shift {K : Type*} [Field K] (lam : RectanglePartition (m+2) N)
    (nu : RectanglePartition (m+1) N) (z : Kˣ) :
    (∑ q : Intermediate lam nu,(z : K)^(intermediateExponent lam nu q-
      2*(min (α := ℕ) (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val : ℤ)))=
      ∑ q : Intermediate lam nu,(z : K)^(-intermediateExponent lam nu q) := by
  rw [← Equiv.sum_comp (intermediateReflection lam nu) (fun q => (z : K)^(intermediateExponent lam nu q-
    2*(min (α := ℕ) (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val : ℤ)))]
  apply sum_congr rfl
  intro q _
  rw [intermediateReflection_exponent]
  congr 1
  ring

theorem intermediate_cosine_coefficient {K : Type*} [Field K] (lam : RectanglePartition (m+2) N)
    (nu : RectanglePartition (m+1) N) (z : Kˣ) :
    (∑ q : Intermediate lam nu,(z : K)^intermediateExponent lam nu q*
      (1+(z : K)^(-2*(min (α := ℕ) (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val : ℤ))))=
      (if (lam.val (Fin.last (m+1))).val=0 then 2 else 1)*branchingKernel lam nu z := by
  by_cases hl : (lam.val (Fin.last (m+1))).val=0
  · simp only [hl,Nat.zero_min,Nat.cast_zero,mul_zero,zpow_zero,one_add_one_eq_two,if_true,
      branchingKernel,← sum_mul]
    ring
  · rw [if_neg hl,one_mul]
    simp only [mul_add,mul_one,← zpow_add₀ (Units.ne_zero z),sum_add_distrib]
    have he : (∑ q : Intermediate lam nu,(z : K)^(intermediateExponent lam nu q+
        (-2*(min (α := ℕ) (lam.val (Fin.last (m+1))).val (nu.val (Fin.last m)).val : ℤ))))=
        ∑ q : Intermediate lam nu,(z : K)^(-intermediateExponent lam nu q) := by
      simpa only [sub_eq_add_neg,neg_mul] using intermediate_sum_zpow_shift lam nu z
    rw [he]
    simp only [branchingKernel,hl,if_false,sum_add_distrib]

end BaileyKeating.Orthogonal
