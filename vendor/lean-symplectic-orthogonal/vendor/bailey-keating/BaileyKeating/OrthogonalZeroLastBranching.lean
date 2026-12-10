import BaileyKeating.OrthogonalBranchIntervals

/-! # The orthogonal branching recurrence at zero last part

Reindexing by the lower top and reflecting the independent intermediate-row
intervals removes the lower starter sign when the last upper part is zero.
This supplies the missing single-top case without dividing by two.
-/

noncomputable section
namespace BaileyKeating.Orthogonal
open Finset
open TypeC (RectanglePartition)

def branchByNuEquiv {m N : ℕ} (lam : RectanglePartition (m+2) N) :
    Branch lam ≃ Σ nu : RectanglePartition (m+1) N, Intermediate lam nu where
  toFun b := ⟨b.nu,⟨b.mu,b.property⟩⟩
  invFun q := ⟨(q.2.val,q.1),q.2.property⟩
  left_inv b := by obtain ⟨⟨mu,nu⟩,h⟩ := b; rfl
  right_inv q := by obtain ⟨nu,mu,h⟩ := q; rfl

/-- Zero last part: the actual single top gives a single Laurent-power kernel. -/
theorem gtOrthogonalSchur_branching_of_last_zero {K : Type*} [Field K] {m N : ℕ}
    (lam : RectanglePartition (m+2) N) (x : Fin (m+2) → Kˣ)
    (hl : (lam.val (Fin.last (m+1))).val=0) :
    gtOrthogonalSchur lam x = ∑ nu : RectanglePartition (m+1) N,
      gtOrthogonalSchur nu (fun j => x j.castSucc) *
        ∑ q : Intermediate lam nu, (x (Fin.last (m+1)) : K)^intermediateExponent lam nu q := by
  rw [gtOrthogonalSchur_branching_starterSum]
  simp only [hl,if_true]
  rw [← Equiv.sum_comp (branchByNuEquiv lam).symm,Fintype.sum_sigma]
  change (∑ nu : RectanglePartition (m+1) N, ∑ q : Intermediate lam nu, ∑ p : TopPatterns nu,
      patternMonomial p (fun j => x j.castSucc) * (x (Fin.last (m+1)) : K)^
        (sourceSign (starter p.val (m+1))*intermediateExponent lam nu q))=_
  apply sum_congr rfl
  intro nu _
  rw [sum_comm]
  simp_rw [← mul_sum,intermediate_sum_zpow_sourceSign_zero lam nu hl]
  exact (sum_mul _ _ _).symm

/-- Positive last part: the two distinct top signs give the cosine kernel. -/
theorem gtOrthogonalSchur_branching_positive_byNu {K : Type*} [Field K] {m N : ℕ}
    (lam : RectanglePartition (m+2) N) (x : Fin (m+2) → Kˣ)
    (hl : 0 < (lam.val (Fin.last (m+1))).val) :
    gtOrthogonalSchur lam x = ∑ nu : RectanglePartition (m+1) N,
      gtOrthogonalSchur nu (fun j => x j.castSucc) *
        ∑ q : Intermediate lam nu, ((x (Fin.last (m+1)) : K)^intermediateExponent lam nu q +
          (x (Fin.last (m+1)) : K)^(-intermediateExponent lam nu q)) := by
  rw [gtOrthogonalSchur_branching_of_last_pos lam x hl,
    ← Equiv.sum_comp (branchByNuEquiv lam).symm,Fintype.sum_sigma]
  apply sum_congr rfl
  intro nu _
  change (∑ q : Intermediate lam nu, gtOrthogonalSchur nu (fun j => x j.castSucc) *
    ((x (Fin.last (m+1)) : K)^intermediateExponent lam nu q +
      (x (Fin.last (m+1)) : K)^(-intermediateExponent lam nu q)))=_
  rw [mul_sum]

def branchingKernel {K : Type*} [Field K] {m N : ℕ} (lam : RectanglePartition (m+2) N)
    (nu : RectanglePartition (m+1) N) (z : Kˣ) : K :=
  ∑ q : Intermediate lam nu, if (lam.val (Fin.last (m+1))).val=0 then
    (z : K)^intermediateExponent lam nu q
  else (z : K)^intermediateExponent lam nu q+(z : K)^(-intermediateExponent lam nu q)

/-- The complete magnitude-signature recurrence, with the zero-top normalization proved. -/
theorem gtOrthogonalSchur_branching_kernel {K : Type*} [Field K] {m N : ℕ}
    (lam : RectanglePartition (m+2) N) (x : Fin (m+2) → Kˣ) :
    gtOrthogonalSchur lam x = ∑ nu : RectanglePartition (m+1) N,
      gtOrthogonalSchur nu (fun j => x j.castSucc) * branchingKernel lam nu (x (Fin.last (m+1))) := by
  by_cases hl : (lam.val (Fin.last (m+1))).val=0
  · simpa only [branchingKernel,hl,if_true] using gtOrthogonalSchur_branching_of_last_zero lam x hl
  · simpa only [branchingKernel,hl,if_false] using
      gtOrthogonalSchur_branching_positive_byNu lam x (Nat.pos_of_ne_zero hl)

end BaileyKeating.Orthogonal
