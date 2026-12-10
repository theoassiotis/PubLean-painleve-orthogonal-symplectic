import SymplecticOrthogonal.JacobiHankelHookDegreeCore
import SymplecticOrthogonal.JacobiHankelHookMatrices

/-! The lower Appendix matrix terms preserve the Jacobi polynomial grades. -/

open Finset Matrix ExchangeableArrays.HankelHookInduction
open SymplecticOrthogonal.JacobiHankelAppendix

namespace SymplecticOrthogonal.JacobiHankelDegree

noncomputable section

private theorem lowerMatrixTerm {k : ℕ} {J : JacobiMomentJets} (hJ : Cleared.SuccessorJets J)
    (α : Times k) (a l b : ℕ) (ha : a ≤ α 0) (hl : 3 ≤ l) (hb₁ : 0 < b) (hb₂ : b ≤ 2)
    (i : Fin l) (ih : ∀ y, Earlier y ⟨l,α⟩ → HookExpanded J y)
    (M : Matrix (Fin l) (Fin (l-b)) ℝ) (C : ℝ) {v n r s : ℕ} (hv : v ≤ 1)
    (hn : n ≤ 2*b) (hShape : r+s ≤ b) (hInd : s=0 ∨ n<2*b) :
    Cleared (Index.mk l α).weight (Index.mk l α).coefficientDegree (Index.mk l α).rank J
      (fun N A B t => C*t^v*(N:ℝ)^n*A^r*B^s * (M.mulVec
        (fun j => jacobiScaledHookJet N A B (lowerSecond α a) (l-b) j t)) i / t^(α 0-a+1)) := by
  let x : Index k := ⟨l,α⟩
  let β := lowerSecond α a
  let p := α 0-a+1
  let T (j : Fin (l-b)) : Moment := fun N A B t =>
    C * M i j * t^v * (N:ℝ)^n * A^r * B^s * jacobiScaledHookJet N A B β (l-b) j t / t^p
  have hB := lower54_coefficient α a l b v b b ha hl hb₁ hb₂ hv le_rfl le_rfl
  have hw : 0 < (Index.mk (l-b) β).weight := by
    change 0 < l-b + markedRank β + β.degree
    omega
  have hT (j : Fin (l-b)) : Cleared x.weight x.coefficientDegree x.rank J (T j) := by
    have hF := (ih _ hB.1).2 j
    exact (Cleared.termBudget hF hJ (C*M i j) hB.2 hn hShape (Or.inl hw) hInd).congr
      (fun _ _ _ _ _ _ _ _ => by simp [T, p, β])
  refine (Cleared.sum (s:=univ) (fun j _ => hT j)).congr ?_
  intro N A B t _ _ _ _
  simp only [Matrix.mulVec, dotProduct, mul_sum, Finset.sum_div, T]
  apply sum_congr rfl
  intro j _
  ring

set_option maxHeartbeats 600000 in
/-- The lower rows of the hook numerator in (66) have the required grades.
The degree-one rank terms of `P₂` contain its entire `b` dependence. -/
theorem hookExpanded_lowerNumerator {k : ℕ} {J : JacobiMomentJets}
    (hJ : Cleared.SuccessorJets J) (α : Times k) (a l : ℕ) (ha : a ≤ α 0) (hl : 3 ≤ l)
    (i : Fin l) (ih : ∀ y, Earlier y ⟨l,α⟩ → HookExpanded J y) :
    Cleared (Index.mk l α).weight (Index.mk l α).coefficientDegree (Index.mk l α).rank J
      (fun N A B t => ((N:ℝ)^2 * (jacobiHankelP2 ℝ l N A B).mulVec (fun j =>
        jacobiScaledHookJet N A B (lowerSecond α a) (l-2) j t) i +
        (t • Q1Algebra ℝ l + (N:ℝ)^2 • jacobiHankelP0 ℝ l A).mulVec (fun j =>
          jacobiScaledHookJet N A B (lowerSecond α a) (l-1) j t) i) / t^(α 0-a+1)) := by
  let Q := Q1Algebra ℝ l
  let M := jacobiHankelP2Leading ℝ l
  let H := hatQ2Algebra ℝ l 0
  let T := tildeQ2Algebra ℝ l 0
  have h1 := lowerMatrixTerm hJ α a l 1 ha hl (by decide) (by decide) i ih
  have h2 := lowerMatrixTerm hJ α a l 2 ha hl (by decide) (by decide) i ih
  have hQ0 := h1 Q 1 (v:=1) (n:=0) (r:=0) (s:=0) (by decide) (by decide) (by decide) (Or.inl rfl)
  have hQ2 := h1 Q 1 (v:=0) (n:=2) (r:=0) (s:=0) (by decide) (by decide) (by decide) (Or.inl rfl)
  have hQA := h1 Q (-1) (v:=0) (n:=2) (r:=1) (s:=0) (by decide) (by decide) (by decide) (Or.inl rfl)
  have hTA := h1 (tildeQ1Algebra ℝ l 0) 1 (v:=0) (n:=2) (r:=0) (s:=0)
    (by decide) (by decide) (by decide) (Or.inl rfl)
  have hM4 := h2 M 1 (v:=0) (n:=4) (r:=0) (s:=0) (by decide) (by decide) (by decide) (Or.inl rfl)
  have hMA := h2 M 1 (v:=0) (n:=3) (r:=1) (s:=0) (by decide) (by decide) (by decide) (Or.inl rfl)
  have hMB := h2 M 1 (v:=0) (n:=3) (r:=0) (s:=1) (by decide) (by decide) (by decide) (Or.inr (by decide))
  have hHA := h2 H 1 (v:=0) (n:=2) (r:=1) (s:=0) (by decide) (by decide) (by decide) (Or.inl rfl)
  have hHB := h2 H 1 (v:=0) (n:=2) (r:=0) (s:=1) (by decide) (by decide) (by decide) (Or.inr (by decide))
  have hH := h2 H (-1) (v:=0) (n:=2) (r:=0) (s:=0) (by decide) (by decide) (by decide) (Or.inl rfl)
  have hT := h2 T (-1) (v:=0) (n:=2) (r:=0) (s:=0) (by decide) (by decide) (by decide) (Or.inl rfl)
  have hP0 := ((hQ0.add hQ2).add hQA).add hTA
  have hP2 := ((((((hM4.add hMA).add hMB).add hHA).add hHB).add hH).add hT)
  refine (hP2.add hP0).congr ?_
  intro N A B t _ _ _ _
  rw [jacobiHankelP2_rank_expansion, jacobiHankelP0]
  simp only [Q, M, H, T, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_natCast, pow_zero, pow_one,
    one_mul, mul_one]
  ring

end
end SymplecticOrthogonal.JacobiHankelDegree
