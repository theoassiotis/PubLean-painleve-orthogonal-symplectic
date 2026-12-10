import BaileyKeating.OrthogonalGTBranching

/-! # Independent intermediate-row intervals and their reflection

For fixed top and lower magnitudes, the intervening row is a product of
integer intervals. Reflection in each interval preserves all interlacings.
When the last top part is zero it negates the last-variable exponent.
-/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
open TypeC (RectanglePartition)

abbrev Intermediate {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N) :=
  {mu : RectanglePartition (m+1) N // TypeC.InterlacesNext mu lam ∧ TypeC.InterlacesSame nu mu}

instance intermediate_fintype {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N) :
    Fintype (Intermediate lam nu) := Fintype.ofFinite _

def branchLower {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N)
    (i : Fin (m+1)) : ℕ := max (lam.val i.succ).val (nu.val i).val

def branchUpper {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N)
    (i : Fin (m+1)) : ℕ :=
  if h : i.val=0 then (lam.val i.castSucc).val
  else min (lam.val i.castSucc).val (nu.val ⟨i.val-1,by have := i.isLt; omega⟩).val

@[simp] theorem branchUpper_zero {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N) :
    branchUpper lam nu 0=(lam.val 0).val := rfl

@[simp] theorem branchUpper_succ {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N)
    (i : Fin m) : branchUpper lam nu i.succ=min (lam.val i.succ.castSucc).val (nu.val i.castSucc).val := by
  simp only [branchUpper,Fin.val_succ,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,
    Nat.add_sub_cancel]
  rfl

abbrev IntermediateIntervals {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N) :=
  (i : Fin (m+1)) → Set.Icc (branchLower lam nu i) (branchUpper lam nu i)

namespace Intermediate
variable {m N : ℕ} {lam : RectanglePartition (m+2) N} {nu : RectanglePartition (m+1) N}

theorem lower_le (q : Intermediate lam nu) (i : Fin (m+1)) : branchLower lam nu i ≤ (q.val.val i).val :=
  max_le ((q.property.1 i).2) (q.property.2.1 i)

theorem le_upper (q : Intermediate lam nu) (i : Fin (m+1)) : (q.val.val i).val ≤ branchUpper lam nu i := by
  unfold branchUpper
  split_ifs with hi
  · exact (q.property.1 i).1
  · apply le_min ((q.property.1 i).1)
    have h := q.property.2.2 ⟨i.val-1,by have := i.isLt; omega⟩
    simpa only [Nat.sub_add_cancel (show 1 ≤ i.val by omega)] using h

def toIntervals (q : Intermediate lam nu) : IntermediateIntervals lam nu :=
  fun i => ⟨(q.val.val i).val,q.lower_le i,q.le_upper i⟩

def ofIntervals (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N)
    (u : IntermediateIntervals lam nu) : Intermediate lam nu := by
  have hup (i : Fin (m+1)) : (u i).val ≤ (lam.val i.castSucc).val := by
    have h := (u i).property.2
    unfold branchUpper at h
    split_ifs at h
    · exact h
    · exact h.trans (min_le_left _ _)
  let mu : RectanglePartition (m+1) N :=
    ⟨fun i => ⟨(u i).val,lt_of_le_of_lt (hup i) (lam.val i.castSucc).isLt⟩,by
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      have hl := (u i.castSucc).property.1
      have hu := (u i.succ).property.2
      simp only [branchUpper_succ] at hu
      exact (hu.trans (min_le_left _ _)).trans ((le_max_left _ _).trans hl)⟩
  refine ⟨mu,?_,?_,?_⟩
  · intro i
    exact ⟨hup i,(le_max_left _ _).trans (u i).property.1⟩
  · intro i
    exact (le_max_right _ _).trans (u i).property.1
  · intro i
    have h := (u (⟨i.val+1,by have := i.isLt; omega⟩ : Fin (m+1))).property.2
    have he : (⟨i.val+1,by have := i.isLt; omega⟩ : Fin (m+1)) =
        (⟨i.val,by have := i.isLt; omega⟩ : Fin m).succ := rfl
    simp only [he,branchUpper_succ] at h
    exact h.trans (min_le_right _ _)

end Intermediate

def intermediateIntervalEquiv {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N) :
    Intermediate lam nu ≃ IntermediateIntervals lam nu where
  toFun := Intermediate.toIntervals
  invFun := Intermediate.ofIntervals lam nu
  left_inv q := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply Fin.ext
    rfl
  right_inv u := by funext i; apply Subtype.ext; rfl

def intervalReflection (a b : ℕ) : Set.Icc a b ≃ Set.Icc a b where
  toFun x := ⟨a+b-x.val,by obtain ⟨hl,hu⟩ := x.property; constructor <;> omega⟩
  invFun x := ⟨a+b-x.val,by obtain ⟨hl,hu⟩ := x.property; constructor <;> omega⟩
  left_inv x := by apply Subtype.ext; obtain ⟨hl,hu⟩ := x.property; dsimp; omega
  right_inv x := by apply Subtype.ext; obtain ⟨hl,hu⟩ := x.property; dsimp; omega

def intermediateReflection {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N) :
    Intermediate lam nu ≃ Intermediate lam nu :=
  (intermediateIntervalEquiv lam nu).trans
    ((Equiv.piCongrRight (fun i => intervalReflection (branchLower lam nu i) (branchUpper lam nu i))).trans
      (intermediateIntervalEquiv lam nu).symm)

theorem intermediateReflection_val {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N)
    (q : Intermediate lam nu) (i : Fin (m+1)) :
    ((intermediateReflection lam nu q).val.val i).val=branchLower lam nu i+branchUpper lam nu i-(q.val.val i).val := rfl

theorem branch_endpoint_sum_zero {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N)
    (hl : (lam.val (Fin.last (m+1))).val=0) :
    (∑ i,branchLower lam nu i)+(∑ i,branchUpper lam nu i)=lam.size+nu.size := by
  have hp (i : Fin m) : branchLower lam nu i.castSucc+branchUpper lam nu i.succ =
      (lam.val i.succ.castSucc).val+(nu.val i.castSucc).val := by
    rw [branchLower,branchUpper_succ,Fin.succ_castSucc,max_add_min]
  have ht : branchLower lam nu (Fin.last m)=(nu.val (Fin.last m)).val := by
    unfold branchLower
    rw [show (Fin.last m).succ=Fin.last (m+1) by rfl,hl,Nat.zero_max]
  have hlow := Fin.sum_univ_castSucc (fun i => branchLower lam nu i)
  have hupp := Fin.sum_univ_succ (fun i => branchUpper lam nu i)
  have hlam := Fin.sum_univ_castSucc (fun i => (lam.val i).val)
  have hlam0 := Fin.sum_univ_succ (fun i : Fin (m+1) => (lam.val i.castSucc).val)
  have hnu := Fin.sum_univ_castSucc (fun i => (nu.val i).val)
  rw [hlow,hupp,ht,branchUpper_zero]
  unfold TypeC.RectanglePartition.size
  rw [hlam,hlam0,hnu,hl,add_zero]
  have he : (∑ i : Fin m,branchLower lam nu i.castSucc)+(∑ i : Fin m,branchUpper lam nu i.succ)=
      (∑ i : Fin m,(lam.val i.succ.castSucc).val)+(∑ i : Fin m,(nu.val i.castSucc).val) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => hp i)
  simp only [branchUpper_zero,Fin.castSucc_zero] at *
  omega

def intermediateExponent {m N : ℕ} (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N)
    (q : Intermediate lam nu) : ℤ := (lam.size : ℤ)-2*(q.val.size : ℤ)+(nu.size : ℤ)

theorem intermediateReflection_exponent_zero {m N : ℕ} (lam : RectanglePartition (m+2) N)
    (nu : RectanglePartition (m+1) N) (hl : (lam.val (Fin.last (m+1))).val=0) (q : Intermediate lam nu) :
    intermediateExponent lam nu (intermediateReflection lam nu q) = -intermediateExponent lam nu q := by
  have hi (i : Fin (m+1)) : (((intermediateReflection lam nu q).val.val i).val : ℤ)=
      (branchLower lam nu i : ℤ)+(branchUpper lam nu i : ℤ)-((q.val.val i).val : ℤ) := by
    rw [intermediateReflection_val,Nat.cast_sub (by have h := q.le_upper i; omega),Nat.cast_add]
  have hs : ((intermediateReflection lam nu q).val.size : ℤ)=
      (lam.size : ℤ)+(nu.size : ℤ)-(q.val.size : ℤ) := by
    simp only [TypeC.RectanglePartition.size,Nat.cast_sum,hi,sum_sub_distrib,sum_add_distrib]
    have h := congrArg (fun n : ℕ => (n : ℤ)) (branch_endpoint_sum_zero lam nu hl)
    simp only [Nat.cast_add,Nat.cast_sum,TypeC.RectanglePartition.size] at h
    linear_combination h
  unfold intermediateExponent
  rw [hs]
  ring

theorem intermediate_sum_zpow_sourceSign_zero {K : Type*} [Field K] {m N : ℕ}
    (lam : RectanglePartition (m+2) N) (nu : RectanglePartition (m+1) N)
    (hl : (lam.val (Fin.last (m+1))).val=0) (z : Kˣ) (t : ℤ) :
    (∑ q : Intermediate lam nu,(z : K)^(sourceSign t*intermediateExponent lam nu q)) =
      ∑ q : Intermediate lam nu,(z : K)^intermediateExponent lam nu q := by
  by_cases ht : 0 ≤ t
  · simp only [sourceSign,if_pos ht,one_mul]
  · simp only [sourceSign,if_neg ht,neg_one_mul]
    rw [← Equiv.sum_comp (intermediateReflection lam nu) (fun q => (z : K)^intermediateExponent lam nu q)]
    simp only [intermediateReflection_exponent_zero lam nu hl]

end BaileyKeating.Orthogonal
