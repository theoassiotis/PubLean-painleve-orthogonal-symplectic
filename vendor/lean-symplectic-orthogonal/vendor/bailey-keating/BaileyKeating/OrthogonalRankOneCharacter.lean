import BaileyKeating.OrthogonalStarterSum
import BaileyKeating.OrthogonalDualCauchy

/-! # The signed GT/cosine-alternant identity in rank one

This is the base of the orthogonal branching induction, including zero top.
The weight is the actual signed starter, and a zero top contributes once.
-/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
open TypeC (RectanglePartition)

def rankOneGrid (a : ℤ) : SignedGrid := fun r j => if r=0 ∧ j=0 then a else 0

def rankOnePattern {N : ℕ} (lam : RectanglePartition 1 N) (a : SignedEntry (lam.val 0).val) :
    TopPatterns lam := by
  refine ⟨rankOneGrid a.val,{ toPattern := { interlacing := ⟨?_,?_,?_⟩, nonnegative := ?_ }, top := ?_ }⟩
  · intro r j hc
    change (rankOneGrid a.val r j).natAbs=0
    rw [rankOneGrid,if_neg (by unfold FullCell at hc; omega)]
    rfl
  · intro r j hr _
    omega
  · intro r j hr _
    omega
  · intro r j hc hs
    obtain ⟨hr,hj⟩ := hc
    omega
  · intro j
    have hj : j=0 := Fin.eq_zero j
    subst j
    change (rankOneGrid a.val 0 0).natAbs=(lam.val 0).val
    simpa only [rankOneGrid,and_self,ite_true] using a.property

def rankOnePatternEquiv {N : ℕ} (lam : RectanglePartition 1 N) :
    SignedEntry (lam.val 0).val ≃ TopPatterns lam where
  toFun := rankOnePattern lam
  invFun p := ⟨p.val 0 0,p.property.top 0⟩
  left_inv a := by apply Subtype.ext; rfl
  right_inv p := by
    apply Subtype.ext
    funext r j
    change rankOneGrid (p.val 0 0) r j=p.val r j
    by_cases hc : r=0 ∧ j=0
    · obtain ⟨rfl,rfl⟩ := hc
      rfl
    · rw [rankOneGrid,if_neg hc,p.property.toPattern.padding r j (by unfold FullCell; omega)]

theorem weight_rankOneGrid (a : ℤ) : weight (rankOneGrid a) 1=a := by
  simp [weight,starter,rowAbsSum,rankOneGrid,sourceSign_mul_abs]

theorem gtOrthogonalSchur_rank_one {K : Type*} [Field K] {N : ℕ} (lam : RectanglePartition 1 N)
    (x : Fin 1 → Kˣ) : gtOrthogonalSchur lam x=TypeD.normalizedLaurentPower (lam.val 0).val (x 0) := by
  unfold gtOrthogonalSchur
  rw [← Equiv.sum_comp (rankOnePatternEquiv lam)]
  change (∑ a : SignedEntry (lam.val 0).val, patternMonomial (rankOnePattern lam a) x)=_
  have hm (a : SignedEntry (lam.val 0).val) : patternMonomial (rankOnePattern lam a) x=(x 0 : K)^a.val := by
    simp only [patternMonomial,Fin.prod_univ_one,Fin.val_zero,zero_add]
    change (x 0 : K)^weight (rankOneGrid a.val) 1=_
    rw [weight_rankOneGrid]
  simp_rw [hm]
  rw [sum_signedEntry (lam.val 0).val (fun a => (x 0 : K)^a)]
  by_cases ha : (lam.val 0).val=0
  · simp only [ha,if_true,Int.natCast_zero,zpow_zero,TypeD.normalizedLaurentPower]
  · simp only [ha,if_false,TypeD.normalizedLaurentPower,zpow_natCast,zpow_neg,inv_pow]

theorem gtOrthogonalSchur_alternant_rank_one {K : Type*} [Field K] {N : ℕ}
    (lam : RectanglePartition 1 N) (x : Fin 1 → Kˣ) :
    (TypeD.normalizedDenominator x).det * gtOrthogonalSchur lam x=(TypeD.characterAlternant lam x).det := by
  rw [gtOrthogonalSchur_rank_one]
  simp only [Matrix.det_fin_one,TypeD.normalizedDenominator,TypeD.characterAlternant,
    Matrix.of_apply,Fin.val_zero,Nat.sub_self,Nat.sub_zero,TypeD.characterDegree]
  simp only [show (lam.val 0).val+1-1=(lam.val 0).val by omega,
    TypeD.normalizedLaurentPower,ite_true,one_mul]

end BaileyKeating.Orthogonal
