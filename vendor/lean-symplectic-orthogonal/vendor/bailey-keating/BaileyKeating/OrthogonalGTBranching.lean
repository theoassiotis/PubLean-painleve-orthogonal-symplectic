import BaileyKeating.OrthogonalBranchingPatterns
import BaileyKeating.OrthogonalPatternFourier
import BaileyKeating.OrthogonalStarterSum

/-! # Branching of the literal signed orthogonal GT weight sum

The last two rows are removed by the proved pattern equivalence. The exact
source sign factors are retained, including sign +1 at a zero starter.
-/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
open TypeC (RectanglePartition)

theorem rowAbsSum_trimGrid (m : ℕ) (x : SignedGrid) {t : ℕ} (ht : t ≤ 2*m+1) :
    rowAbsSum (trimGrid m x) t=rowAbsSum x t := by
  by_cases hz : t=0
  · subst t
    simp only [rowAbsSum_zero]
  · unfold rowAbsSum
    apply sum_congr rfl
    intro j _
    rw [trimGrid,if_pos (by omega)]

theorem starter_trimGrid (m : ℕ) (x : SignedGrid) {i : ℕ} (hi : i ≤ m+1) :
    starter (trimGrid m x) i=starter x i := by
  cases i with
  | zero => simp only [starter_zero]
  | succ i =>
    rw [starter_succ,starter_succ,trimGrid,if_pos (by omega)]

namespace TopPatterns
variable {r N : ℕ} {lam : RectanglePartition r N}

theorem rowAbsSum_top (p : TopPatterns lam) : rowAbsSum p.val (2*r-1)=(lam.size : ℤ) := by
  unfold rowAbsSum TypeC.RectanglePartition.size
  rw [show (2*r-1+1)/2=r by omega,show 2*r-1-1=2*r-2 by omega,
    Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rw [← Int.natCast_natAbs]
  exact congrArg (fun n : ℕ => (n : ℤ)) (p.property.top j)

variable {m N : ℕ} {lam : RectanglePartition (m+2) N} (p : TopPatterns lam)

theorem rowAbsSum_lastOdd : rowAbsSum p.val (2*m+2)=(p.lastBranch.mu.size : ℤ) := by
  unfold rowAbsSum TypeC.RectanglePartition.size
  rw [show (2*m+2+1)/2=m+1 by omega,show 2*m+2-1=2*m+1 by omega,
    Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  exact (Int.natCast_natAbs _).symm

theorem rowAbsSum_previous : rowAbsSum p.val (2*m+1)=(p.lastBranch.nu.size : ℤ) := by
  rw [← rowAbsSum_trimGrid m p.val (le_refl _)]
  exact p.trim.rowAbsSum_top

theorem weight_trim {j : ℕ} (hj : j ≤ m+1) : weight p.trim.val j=weight p.val j := by
  change weight (trimGrid m p.val) j=weight p.val j
  unfold weight
  rw [starter_trimGrid _ _ hj,starter_trimGrid _ _ (by omega),rowAbsSum_trimGrid _ _ (by omega),
    rowAbsSum_trimGrid _ _ (by omega),rowAbsSum_trimGrid _ _ (by omega)]

theorem starter_last : starter p.val (m+2)=p.topStarter.val := by
  change starter p.val ((m+1)+1)=p.topStarter.val
  rw [starter_succ]
  change p.val (2*(m+1)) (m+1)=p.val (2*m+2) (m+1)
  rw [show 2*(m+1)=2*m+2 by omega]

theorem weight_last : weight p.val (m+2)=
    sourceSign p.topStarter.val * sourceSign (starter p.trim.val (m+1)) * p.lastBranch.exponent := by
  unfold weight
  rw [show m+2-1=m+1 by omega,p.starter_last,
    show 2*(m+2)-1=2*m+3 by omega,show 2*(m+2)-2=2*m+2 by omega,
    show 2*(m+2)-3=2*m+1 by omega,← show 2*(m+2)-1=2*m+3 by omega,
    p.rowAbsSum_top,p.rowAbsSum_lastOdd,p.rowAbsSum_previous]
  rw [show starter p.trim.val (m+1)=starter p.val (m+1) by exact starter_trimGrid _ _ (le_refl _)]
  rfl

theorem patternMonomial_split {K : Type*} [Field K] (x : Fin (m+2) → Kˣ) :
    patternMonomial p x = patternMonomial p.trim (fun j => x j.castSucc) *
      (x (Fin.last (m+1)) : K)^
        (sourceSign p.topStarter.val * sourceSign (starter p.trim.val (m+1)) * p.lastBranch.exponent) := by
  unfold patternMonomial
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.coe_castSucc,Fin.val_last,p.weight_last]
  congr 1
  apply prod_congr rfl
  intro j _
  rw [p.weight_trim (by have := j.isLt; omega)]

end TopPatterns

/-- The literal source branching recurrence; no character identity is used. -/
theorem gtOrthogonalSchur_branching {K : Type*} [Field K] {m N : ℕ}
    (lam : RectanglePartition (m+2) N) (x : Fin (m+2) → Kˣ) :
    gtOrthogonalSchur lam x = ∑ b : Branch lam, ∑ p : TopPatterns b.nu,
      ∑ a : SignedEntry (lam.val (Fin.last (m+1))).val,
        patternMonomial p (fun j => x j.castSucc) * (x (Fin.last (m+1)) : K)^
          (sourceSign a.val * sourceSign (starter p.val (m+1)) * b.exponent) := by
  calc
    _ = ∑ q : (Σ b : Branch lam, TopPatterns b.nu × SignedEntry (lam.val (Fin.last (m+1))).val),
        patternMonomial q.2.1 (fun j => x j.castSucc) * (x (Fin.last (m+1)) : K)^
          (sourceSign q.2.2.val * sourceSign (starter q.2.1.val (m+1)) * q.1.exponent) := by
      apply Fintype.sum_equiv (branchingEquiv lam)
      intro p
      exact p.patternMonomial_split x
    _ = _ := by rw [Fintype.sum_sigma]; simp only [Fintype.sum_prod_type]

theorem gtOrthogonalSchur_rectangle (N M : ℕ) (x : Fin M → ℂˣ) :
    gtOrthogonalSchur (TypeC.rectangleSignature M N) x=rectangularOrthogonalSchur N M x := by
  unfold gtOrthogonalSchur rectangularOrthogonalSchur patternMonomial
  apply Fintype.sum_equiv (rectangularTopEquiv M N)
  intro p
  rfl

/-- Summing the top starter preserves the single choice at zero. -/
theorem gtOrthogonalSchur_branching_starterSum {K : Type*} [Field K] {m N : ℕ}
    (lam : RectanglePartition (m+2) N) (x : Fin (m+2) → Kˣ) :
    gtOrthogonalSchur lam x = ∑ b : Branch lam, ∑ p : TopPatterns b.nu,
      patternMonomial p (fun j => x j.castSucc) *
        (if (lam.val (Fin.last (m+1))).val=0 then
          (x (Fin.last (m+1)) : K)^(sourceSign (starter p.val (m+1))*b.exponent)
        else (x (Fin.last (m+1)) : K)^b.exponent + (x (Fin.last (m+1)) : K)^(-b.exponent)) := by
  rw [gtOrthogonalSchur_branching]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro p _
  rw [← mul_sum,sum_signedEntry_zpow]

/-- Positive last part gives the two cosine terms, independently of the lower top sign. -/
theorem gtOrthogonalSchur_branching_of_last_pos {K : Type*} [Field K] {m N : ℕ}
    (lam : RectanglePartition (m+2) N) (x : Fin (m+2) → Kˣ)
    (hl : 0 < (lam.val (Fin.last (m+1))).val) :
    gtOrthogonalSchur lam x = ∑ b : Branch lam,
      gtOrthogonalSchur b.nu (fun j => x j.castSucc) *
        ((x (Fin.last (m+1)) : K)^b.exponent + (x (Fin.last (m+1)) : K)^(-b.exponent)) := by
  rw [gtOrthogonalSchur_branching_starterSum]
  simp only [Nat.ne_of_gt hl,if_false]
  apply sum_congr rfl
  intro b _
  exact (sum_mul _ _ _).symm

end BaileyKeating.Orthogonal
