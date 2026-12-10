import SymplecticOrthogonal.JacobiHankelHookDegreeCore
import SymplecticOrthogonal.JacobiHankelScaledHookRecurrence

/-! The first two hook sizes and the first-time derivative term in the
shifted-Hankel degree induction. -/

open Finset Matrix ExchangeableArrays.HankelHookInduction
open SymplecticOrthogonal.JacobiHankelAppendix

namespace SymplecticOrthogonal.JacobiHankelDegree

noncomputable section

private theorem hook_zero_empty_false {k : ℕ} {α : Times k} {l : ℕ} (hl : 0 < l)
    {J : JacobiMomentJets} (h : ∀ i : Fin l, Cleared (Index.mk l α).weight
      (Index.mk l α).coefficientDegree (Index.mk l α).rank J
      (fun N a b t => jacobiScaledHookJet N a b α l i t)) : HookExpanded J ⟨l, α⟩ :=
  ⟨fun hl0 => (hl.ne' hl0).elim, h⟩

/-- The normalized size-one hook is differentiated from the earlier empty
coefficient, and the size-two hooks use one further second-time mark. -/
theorem hookExpanded_initial {k : ℕ} {J : JacobiMomentJets} (hJ : Cleared.SuccessorJets J)
    (α : Times k) (l : ℕ) (hl₁ : 0 < l) (hl₂ : l ≤ 2)
    (ih : ∀ y, Earlier y ⟨l, α⟩ → HookExpanded J y) : HookExpanded J ⟨l, α⟩ := by
  apply hook_zero_empty_false hl₁
  intro i
  have hD := initial55_derivative α l l hl₁ hl₂ le_rfl
  have hE := (ih ⟨0, α⟩ hD.1).1 rfl
  have hcases : l = 1 ∨ l = 2 := by omega
  rcases hcases with rfl | rfl
  · have hi : i = 0 := Fin.eq_zero i
    subst i
    refine (Cleared.termBudget hE hJ (-1) hD.2 (np := 0) (a := 0) (b := 0)
      (by omega) le_rfl (Or.inr (by decide)) (Or.inl rfl)).congr ?_
    intro N a b t hN hb _ ht
    rw [jacobiScaledHookJet_one hN a α hb ht]
    simp
  · have hNext := initial55_next α
    have he := (ih ⟨0, α + Finsupp.single 0 1⟩ hNext.1).1 rfl
    have hA := Cleared.termBudget hE hJ (1/2) hD.2 (np := 2) (a := 0) (b := 0)
      (by omega) le_rfl (Or.inr (by decide)) (Or.inl rfl)
    have hW : 0 < (Index.mk 0 (α + Finsupp.single 0 1)).weight := by
      simp [Index.weight, map_add, Finsupp.degree_single]
    have hB (c : ℝ) := Cleared.termBudget he hJ c hNext.2 (np := 0) (a := 0) (b := 0)
      (by omega) le_rfl (Or.inl hW) (Or.inl rfl)
    have hn : (⇑((α + Finsupp.single 0 1 : Times k)) : Fin (k+1) → ℕ) =
        fun q => α q + if q = 0 then 1 else 0 := by
      ext q
      simp [Finsupp.single_apply, eq_comm]
    fin_cases i
    · refine (hA.add (hB (1/2))).congr ?_
      intro N a b t hN hb _ ht
      change jacobiScaledHookJet N a b α 2 0 t = _
      rw [(jacobiScaledHookJet_two hN a α hb ht).1]
      simp only [pow_zero, mul_one, iteratedDeriv_zero, div_one]
      rw [hn]
      ring
    · refine (hA.add (hB (-(1/2)))).congr ?_
      intro N a b t hN hb _ ht
      change jacobiScaledHookJet N a b α 2 1 t = _
      rw [(jacobiScaledHookJet_two hN a α hb ht).2]
      simp only [pow_zero, mul_one, iteratedDeriv_zero, div_one]
      rw [hn]
      ring

/-- The lower first-time derivative block in (66) meets all grades. -/
theorem hookExpanded_directDerivative {k : ℕ} {J : JacobiMomentJets} (hJ : Cleared.SuccessorJets J)
    (α : Times k) (l : ℕ) (hl : 3 ≤ l) (i : Fin l)
    (ih : ∀ y, Earlier y ⟨l, α⟩ → HookExpanded J y) :
    Cleared (Index.mk l α).weight (Index.mk l α).coefficientDegree (Index.mk l α).rank J
      (fun N a b t => (N:ℝ)^2 * ((BAlgebra ℝ l).mulVec (fun j => deriv
        (fun u => jacobiScaledPaddedHookJet N l 0 a b α u j) t)) i) := by
  have hD := lower54_direct α l 1 hl le_rfl
  let T (j : Fin l) : Moment := fun N a b t =>
    (BAlgebra ℝ l i j)*(N:ℝ)^2*deriv (fun u => jacobiScaledPaddedHookJet N l 0 a b α u j) t
  have hTerm (j : Fin l) :
      Cleared (Index.mk l α).weight (Index.mk l α).coefficientDegree (Index.mk l α).rank J (T j) := by
    by_cases hj : j.val+1 < l
    · let jj : Fin (l-1) := ⟨j.val, by omega⟩
      have hE := (ih ⟨l-1, α⟩ hD.1).2 jj
      refine (Cleared.termBudget hE hJ (BAlgebra ℝ l i j) hD.2 (np := 2) (a := 0) (b := 0)
        (by omega) le_rfl (Or.inr (by decide)) (Or.inl rfl)).congr ?_
      intro N a b t _ _ _ _
      have he : (fun u => jacobiScaledPaddedHookJet N l 0 a b α u j) =
          jacobiScaledHookJet N a b α (l-1) jj := by
        funext u
        simp [jacobiScaledPaddedHookJet_eq, hj, jj]
      simp [T, he, iteratedDeriv_one]
    · refine Cleared.zero.congr ?_
      intro N a b t _ _ _ _
      have hz : (fun u => jacobiScaledPaddedHookJet N l 0 a b α u j) = fun _ => 0 := by
        funext u
        simp [jacobiScaledPaddedHookJet_eq, hj]
      simp [T, hz]
  refine (Cleared.sum (s := univ) (fun j _ => hTerm j)).congr ?_
  intro N a b t _ _ _ _
  simp only [Matrix.mulVec, dotProduct, mul_sum, T]
  apply sum_congr rfl
  intro j _
  ring

end
end SymplecticOrthogonal.JacobiHankelDegree
