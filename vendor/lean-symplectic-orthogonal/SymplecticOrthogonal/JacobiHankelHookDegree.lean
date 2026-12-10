import SymplecticOrthogonal.JacobiHankelHookInitialDegree
import SymplecticOrthogonal.JacobiHankelHookHigherDegree
import SymplecticOrthogonal.JacobiHankelHookLowerDegree

/-! The nonempty hook cases in the proof of Theorem 1.9. -/

open Finset Matrix ExchangeableArrays.HankelHookInduction
open SymplecticOrthogonal.JacobiHankelAppendix

namespace SymplecticOrthogonal.JacobiHankelDegree

noncomputable section

private theorem lowerSecond_eq_update {k : ℕ} (α : Times k) (a : ℕ) :
    (⇑(lowerSecond α a) : Fin (k+1) → ℕ) = Function.update α 0 a := by
  classical
  funext q
  by_cases hq : q = 0
  · subst q
    simp
  · simp [lowerSecond_ne_zero α a q hq, Function.update_of_ne hq]

private theorem sub_single_eq_update {k : ℕ} (β : Times k) (j : Fin (k+1)) :
    (⇑((β-Finsupp.single j 1 : Times k)) : Fin (k+1) → ℕ) = Function.update β j (β j-1) := by
  classical
  funext q
  by_cases hq : q = j
  · subst q
    simp [Finsupp.tsub_apply]
  · simp [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hq, Function.update_of_ne hq]

private theorem hookExpanded_atOvershoot {k : ℕ} {J : JacobiMomentJets}
    (hJ : Cleared.SuccessorJets J) (α : Times k) (a l : ℕ) (ha : a ≤ α 0) (hl : 3 ≤ l)
    (ih : ∀ y, Earlier y ⟨l,α⟩ → HookExpanded J y) (i : Fin l) (c : ℝ) :
    Cleared (Index.mk l α).weight (Index.mk l α).coefficientDegree (Index.mk l α).rank J
      (fun N A B t => c * jacobiScaledHookNumerator N l A B (lowerSecond α a) t i /
        t^(α 0-a+1)) := by
  let x : Index k := ⟨l,α⟩
  let β := lowerSecond α a
  let p := α 0-a+1
  let V (r : ℕ) (j : Fin (k+1)) (N : ℕ) (A B t : ℝ) :=
    jacobiScaledHigherHookJet N l r A B (Function.update β j (β j-1)) t i
  have hV (r : ℕ) (j : Fin (k+1)) (hr : 0 < r) (hrj : r ≤ j.val+1) (b : ℝ) :
      Cleared x.weight x.coefficientDegree x.rank J (fun N A B t =>
        b * ((j.val+2 : ℕ) : ℝ) * (β j : ℝ) * V r j N A B t / t^p) := by
    by_cases hβj : 0 < β j
    · have h := hookExpanded_higherBlock hJ α a l r j ha hl hr hrj hβj ih i
        (b * ((j.val+2 : ℕ) : ℝ) * (β j : ℝ))
      simpa only [V, p, β, x, sub_single_eq_update] using h
    · have hz : β j = 0 := by omega
      exact Cleared.zero.congr fun _ _ _ _ _ _ _ _ => by simp [hz]
  have h0 := hV 1 0 (by decide) (by simp) c
  have hrest : Cleared x.weight x.coefficientDegree x.rank J (fun N A B t =>
      ∑ q : Fin k, (c * ((q.val+3 : ℕ) : ℝ) * (β q.succ : ℝ) *
        (V (q.val+2) q.succ N A B t - V (q.val+1) q.succ N A B t)) / t^p) := by
    apply Cleared.sum
    intro q _
    have hpos := hV (q.val+2) q.succ (by omega) (by simp) c
    have hneg := hV (q.val+1) q.succ (by omega) (by simp) c
    refine (hpos.sub hneg).congr ?_
    intro N A B t _ _ _ _
    simp only [Fin.val_succ]
    ring
  have hlo := (hookExpanded_lowerNumerator hJ α a l ha hl i ih).scale c
  refine ((hlo.add h0).add hrest).congr ?_
  intro N A B t hN _ _ _
  rw [jacobiScaledHookNumerator_eq hN]
  simp only [β, p, V, Fin.val_zero, zero_add, Nat.cast_ofNat, mul_add, add_div,
    mul_sum, Finset.sum_div]
  congr 1
  · ring
  · apply sum_congr rfl
    intro q _
    ring

private theorem hookExpanded_large {k : ℕ} {J : JacobiMomentJets} (hJ : Cleared.SuccessorJets J)
    (α : Times k) (l : ℕ) (hl : 3 ≤ l)
    (ih : ∀ y, Earlier y ⟨l,α⟩ → HookExpanded J y) : HookExpanded J ⟨l,α⟩ := by
  refine ⟨?_, ?_⟩
  · intro h
    change l = 0 at h
    omega
  intro i
  let x : Index k := ⟨l,α⟩
  have hD := hookExpanded_directDerivative hJ α l hl i ih
  have hS : Cleared x.weight x.coefficientDegree x.rank J (fun N A B t =>
      ∑ d ∈ range (α 0+1), ((-2:ℝ)^d*((α 0).descFactorial d : ℝ)/t^(d+1)) *
        jacobiScaledHookNumerator N l A B (Function.update α 0 (α 0-d)) t i) := by
    apply Cleared.sum
    intro d hd
    have hd' : d ≤ α 0 := Nat.le_of_lt_succ (mem_range.mp hd)
    let a := α 0-d
    have h := hookExpanded_atOvershoot hJ α a l (Nat.sub_le _ _) hl ih i
      ((-2:ℝ)^d*((α 0).descFactorial d : ℝ))
    refine h.congr ?_
    intro N A B t _ _ _ _
    rw [show α 0-a = d by dsimp [a]; omega, lowerSecond_eq_update]
    ring
  refine (hD.add hS).congr ?_
  intro N A B t hN hb _ ht
  exact jacobiScaledHookJet_recurrence k N l hN hl A hb ht α i

/-- Each nonempty hook has the requested coefficient grades once its
predecessors in the paper's induction order have those grades. -/
theorem hookExpanded_nonempty {k : ℕ} {J : JacobiMomentJets} (hJ : Cleared.SuccessorJets J)
    (x : Index k) (hx : 0 < x.size) (ih : ∀ y, Earlier y x → HookExpanded J y) : HookExpanded J x := by
  rcases x with ⟨l,α⟩
  by_cases h : l ≤ 2
  · exact hookExpanded_initial hJ α l hx h ih
  · exact hookExpanded_large hJ α l (by omega) ih

end
end SymplecticOrthogonal.JacobiHankelDegree
