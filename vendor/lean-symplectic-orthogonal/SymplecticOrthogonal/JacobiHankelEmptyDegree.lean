import SymplecticOrthogonal.JacobiHankelHookDegreeCore
import SymplecticOrthogonal.JacobiHankelScaledEmptyRecurrence

/-! The empty-partition step of the Jacobi degree induction in §4.4.
The scaled trace recurrence removes one higher-time mark at every
recursive step. Its lower hooks satisfy the checked portfolio order. -/

open Finset ExchangeableArrays.HankelHookInduction
open scoped BigOperators

namespace SymplecticOrthogonal.JacobiHankelDegree

noncomputable section

variable {k : ℕ}

private abbrev EmptyCleared (α : Times k) (J : JacobiMomentJets) (F : Moment) : Prop :=
  Cleared (markedRank α + α.degree) (markedRank α) (markedRank α) J F

private structure TraceBudget (α β : Times k) (r p : ℕ) : Prop where
  marks_le : β ≤ α
  degree_eq : β.degree + (p+1) = α.degree
  rank_le : markedRank β + (r+1) ≤ markedRank α

private theorem earlier_of_traceBudget {α β : Times k} {r p l : ℕ}
    (h : TraceBudget α β r p) (hl : l ≤ r+1) :
    Earlier ⟨l, β⟩ ⟨0, α⟩ := by
  by_cases hHigher : ∃ q, q ≠ 0 ∧ β q < α q
  · exact earlier_of_le_higher h.marks_le hHigher
  · have hEq (q : Fin (k+1)) (hq : q ≠ 0) : β q = α q :=
      (h.marks_le q).antisymm (Nat.le_of_not_gt fun hlt => hHigher ⟨q,hq,hlt⟩)
    have hzero : β + Finsupp.single 0 (α 0-β 0) = α := by
      ext q
      by_cases hq : q = 0
      · subst q
        simp [Nat.add_sub_of_le (h.marks_le 0)]
      · simp [hq, hEq q hq]
    have hd := congrArg Finsupp.degree hzero
    have hr := congrArg markedRank hzero
    simp only [map_add, Finsupp.degree_single, markedRank_single, Fin.val_zero,
      zero_add, one_mul] at hd hr
    have hd' := h.degree_eq
    have hr' := h.rank_le
    have hle₀ := h.marks_le 0
    apply earlier_of_stage hEq
    apply Prod.Lex.left
    simp only [show ¬ 2 ≤ (0 : ℕ) by decide, ite_false, add_zero]
    split_ifs with hbig
    · have hp : 0 < p := by
        by_contra! hp
        omega
      omega
    · omega

private theorem subtractOne_grades (β : Times k) (q : Fin (k+1)) (hq : 0 < β q) :
    let γ := β - Finsupp.single q 1
    γ.degree + 1 = β.degree ∧ markedRank γ + (q.val+1) = markedRank β := by
  have h := subtractMark_add_single β q hq
  refine ⟨?_, ?_⟩
  · simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree h
  · simpa only [map_add, markedRank_single, mul_one] using congrArg markedRank h

private theorem coe_subtractOne (β : Times k) (q : Fin (k+1)) :
    ((β - Finsupp.single q 1 : Times k) : Fin (k+1) → ℕ) =
      Function.update (β : Fin (k+1) → ℕ) q (β q-1) := by
  funext i
  by_cases hi : i = q
  · subst i
    simp [Finsupp.tsub_apply]
  · simp [Finsupp.tsub_apply, hi]

private theorem coe_addOne (β : Times k) (q : Fin (k+1)) :
    ((β + Finsupp.single q 1 : Times k) : Fin (k+1) → ℕ) =
      fun i => β i + if i=q then 1 else 0 := by
  funext i
  by_cases hi : i = q
  · subst i
    simp
  · simp [hi]

private theorem expandEmptyTerm {J : JacobiMomentJets} {α β : Times k} {p z u v : ℕ}
    (ih : ∀ x, Earlier x ⟨0, α⟩ → HookExpanded J x)
    (h : TraceBudget α β 0 p) (hz : z ≤ 2) (huv : u+v ≤ 1)
    (hInd : z=2 → v=0) (c : ℝ) :
    EmptyCleared α J (fun N a b t =>
      c * t^0 * (N:ℝ)^z * a^u * b^v * jacobiScaledEmptyJet N a b β t / t^(p+1)) := by
  have hF : EmptyCleared β J (fun N a b t => jacobiScaledEmptyJet N a b β t) := by
    simpa only [Index.weight, Index.rank, Index.coefficientDegree_empty, zero_add] using
      (ih _ (earlier_of_traceBudget h (l := 0) (by omega))).1 rfl
  have hd := h.degree_eq
  have hr := h.rank_le
  exact Cleared.poleMonomial hF c
    (W := markedRank α+α.degree) (D := markedRank α) (B := markedRank α)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (fun he => hInd (by omega))

private theorem expandHookTerm {J : JacobiMomentJets} {α β : Times k} {r p l x z u v : ℕ}
    (ih : ∀ y, Earlier y ⟨0, α⟩ → HookExpanded J y)
    (h : TraceBudget α β r p) (i : Fin l) (hl : l ≤ r+1)
    (hx : x ≤ 1) (hz : z ≤ 2) (huv : u+v ≤ 1)
    (hTime : z=2 → x=0) (hInd : l=r+1 → z=2 → v=0) (c : ℝ) :
    EmptyCleared α J (fun N a b t =>
      c * t^x * (N:ℝ)^z * a^u * b^v * jacobiScaledHookJet N a b β l i t / t^(p+1)) := by
  have hl₀ : 0 < l := Nat.zero_lt_of_lt i.isLt
  have hF : Cleared (l+markedRank β+β.degree) (l+markedRank β-1) (l+markedRank β) J
      (fun N a b t => jacobiScaledHookJet N a b β l i t) := by
    simpa only [Index.weight, Index.rank, Index.coefficientDegree_hook _ _ hl₀] using
      (ih _ (earlier_of_traceBudget h hl)).2 i
  have hd := h.degree_eq
  have hr := h.rank_le
  exact Cleared.poleMonomial hF c
    (W := markedRank α+α.degree) (D := markedRank α) (B := markedRank α)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun he => by have hx₀ := hTime (by omega); omega)
    (fun he => hInd (by omega) (by omega))

private theorem expandZeroForcing {J : JacobiMomentJets} {α β : Times k} {p : ℕ}
    (ih : ∀ y, Earlier y ⟨0, α⟩ → HookExpanded J y) (h : TraceBudget α β 0 p) :
    EmptyCleared α J (fun N a b t => jacobiScaledEmptyTraceForcing N a b β 0 t / t^(p+1)) := by
  have h₁ := expandEmptyTerm (z := 2) (u := 0) (v := 0) ih h
    (by decide) (by decide) (by simp) 1
  have h₂ := expandEmptyTerm (z := 1) (u := 1) (v := 0) ih h
    (by decide) (by decide) (by simp) 1
  have h₃ := expandEmptyTerm (z := 1) (u := 0) (v := 1) ih h
    (by decide) (by decide) (by simp) 1
  have h₄ := expandHookTerm (x := 1) (z := 0) (u := 0) (v := 0) ih h (0 : Fin 1)
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) 1
  have h₅ := expandHookTerm (x := 0) (z := 2) (u := 1) (v := 0) ih h (0 : Fin 1)
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp) (-1)
  refine ((((h₁.add h₂).add h₃).add h₄).add h₅).congr ?_
  intro N a b t hN _ _ _
  rw [jacobiScaledEmptyTraceForcing_zero hN]
  simp only [pow_zero, pow_one, mul_one, one_mul]
  ring

private theorem expandPositiveForcing {J : JacobiMomentJets} {α β : Times k} {r p : ℕ}
    (ih : ∀ y, Earlier y ⟨0, α⟩ → HookExpanded J y)
    (h : TraceBudget α β r p) (hr : 0 < r) :
    EmptyCleared α J (fun N a b t => jacobiScaledEmptyTraceForcing N a b β r t / t^(p+1)) := by
  have hLarge : EmptyCleared α J (fun N a b t => ∑ i : Fin (r+1),
      (t+(N:ℝ)^2*((r:ℝ)+2-2*((i.val+1 : ℕ):ℝ)-a)) *
        (-1:ℝ)^i.val * jacobiScaledHookJet N a b β (r+1) i t / t^(p+1)) := by
    refine Cleared.sum fun i _ => ?_
    let s : ℝ := (-1)^i.val
    have h₁ := expandHookTerm (x := 1) (z := 0) (u := 0) (v := 0) ih h i
      (by omega) (by decide) (by decide) (by decide) (by simp) (by simp) s
    have h₂ := expandHookTerm (x := 0) (z := 2) (u := 0) (v := 0) ih h i
      (by omega) (by decide) (by decide) (by decide) (by simp) (by simp)
      (s*((r:ℝ)+2-2*((i.val+1 : ℕ):ℝ)))
    have h₃ := expandHookTerm (x := 0) (z := 2) (u := 1) (v := 0) ih h i
      (by omega) (by decide) (by decide) (by decide) (by simp) (by simp) (-s)
    refine ((h₁.add h₂).add h₃).congr ?_
    intro N a b t _ _ _ _
    dsimp only [s]
    simp only [pow_zero, pow_one, mul_one]
    ring
  have hSmall : EmptyCleared α J (fun N a b t => ∑ i : Fin r,
      (N:ℝ)^2*(a+b-1+2*((i.val+1 : ℕ):ℝ)-(r:ℝ)) *
        (-1:ℝ)^i.val * jacobiScaledHookJet N a b β r i t / t^(p+1)) := by
    refine Cleared.sum fun i _ => ?_
    let s : ℝ := (-1)^i.val
    have h₁ := expandHookTerm (x := 0) (z := 2) (u := 1) (v := 0) ih h i
      (by omega) (by decide) (by decide) (by decide) (by simp) (by simp) s
    have h₂ := expandHookTerm (x := 0) (z := 2) (u := 0) (v := 1) ih h i
      (by omega) (by decide) (by decide) (by decide) (by simp) (by omega) s
    have h₃ := expandHookTerm (x := 0) (z := 2) (u := 0) (v := 0) ih h i
      (by omega) (by decide) (by decide) (by decide) (by simp) (by simp)
      (s*(-1+2*((i.val+1 : ℕ):ℝ)-(r:ℝ)))
    refine ((h₁.add h₂).add h₃).congr ?_
    intro N a b t _ _ _ _
    dsimp only [s]
    simp only [pow_zero, pow_one, mul_one]
    ring
  refine (hLarge.add hSmall).congr ?_
  intro N a b t hN _ _ _
  rw [jacobiScaledEmptyTraceForcing_pos hN _ _ _ _ hr, add_div, sum_div, sum_div]

set_option maxHeartbeats 700000 in
private theorem expandTrace {J : JacobiMomentJets} {α : Times k}
    (ih : ∀ y, Earlier y ⟨0, α⟩ → HookExpanded J y)
    (β : Times k) (r p : ℕ) (h : TraceBudget α β r p) :
    EmptyCleared α J (fun N a b t => jacobiScaledEmptyTraceJet N a b β (r+2) t / t^p) := by
  suffices hgen : ∀ m (γ : Times k), γ.degree = m → ∀ s e, TraceBudget α γ s e →
      EmptyCleared α J (fun N a b t => jacobiScaledEmptyTraceJet N a b γ (s+2) t / t^e) from
    hgen β.degree β rfl r p h
  intro m
  induction m using Nat.strong_induction_on with
  | h m rec =>
    intro γ hdeg s e hγ
    have hForce : EmptyCleared α J
        (fun N a b t => jacobiScaledEmptyTraceForcing N a b γ s t / t^(e+1)) := by
      by_cases hs : s = 0
      · subst s
        exact expandZeroForcing ih hγ
      · exact expandPositiveForcing ih hγ (Nat.pos_of_ne_zero hs)
    have hSum : EmptyCleared α J (fun N a b t =>
        ∑ q : Fin (k+1), ((q.val+2 : ℕ):ℝ)*(γ q:ℝ) *
          (jacobiScaledEmptyTraceJet N a b (Function.update (fun i => γ i) q (γ q-1))
              (s+1+(q.val+2)) t / t^(e+1) -
           jacobiScaledEmptyTraceJet N a b (Function.update (fun i => γ i) q (γ q-1))
              (s+(q.val+2)) t / t^(e+1))) := by
      refine Cleared.sum fun q _ => ?_
      by_cases hq : 0 < γ q
      · let δ := γ - Finsupp.single q 1
        obtain ⟨hDegree, hRank⟩ := subtractOne_grades γ q hq
        have hδ : δ.degree < m := by
          change δ.degree+1 = γ.degree at hDegree
          omega
        have hstep (v : ℕ) (hv : v ≤ q.val+1) : TraceBudget α δ (s+v) (e+1) := by
          have hγd := hγ.degree_eq
          have hγr := hγ.rank_le
          change δ.degree+1 = γ.degree at hDegree
          change markedRank δ + (q.val+1) = markedRank γ at hRank
          exact ⟨(tsub_le_self : δ ≤ γ).trans hγ.marks_le, by omega, by omega⟩
        have h₁ := rec δ.degree hδ δ rfl (s+(q.val+1)) (e+1) (hstep (q.val+1) le_rfl)
        have h₂ := rec δ.degree hδ δ rfl (s+q.val) (e+1) (hstep q.val (by omega))
        refine ((h₁.sub h₂).scale (((q.val+2 : ℕ):ℝ)*(γ q:ℝ))).congr ?_
        intro N a b t _ _ _ _
        rw [← coe_subtractOne γ q, show s+1+(q.val+2) = s+(q.val+1)+2 by omega,
          show s+(q.val+2) = s+q.val+2 by omega]
      · have hzero : γ q = 0 := Nat.eq_zero_of_not_pos hq
        refine Cleared.zero.congr ?_
        intro N a b t _ _ _ _
        simp [hzero]
    refine (hForce.add hSum).congr ?_
    intro N a b t hN hb _ ht
    let T (β : Fin (k+1) → ℕ) (j : ℕ) := jacobiScaledEmptyTraceJet N a b β j t
    let Z := jacobiScaledEmptyTraceForcing N a b γ s t
    let S := ∑ q : Fin (k+1), ((q.val+2 : ℕ):ℝ)*(γ q:ℝ) *
      (T (Function.update (fun i => γ i) q (γ q-1)) (s+1+(q.val+2)) -
        T (Function.update (fun i => γ i) q (γ q-1)) (s+(q.val+2)))
    have hClear : t * T γ (s+2) = Z+S :=
      jacobiScaledEmptyTraceJet_recurrence hN a γ s hb ht
    have hEq : T γ (s+2)/t^e = (Z+S)/t^(e+1) := by
      rw [← hClear, pow_succ']
      field_simp
    change T γ (s+2)/t^e = _
    rw [hEq]
    simp only [S, add_div, sum_div, mul_div_assoc, sub_div]
    rfl

/-- The empty-partition induction step from the rank-scaled forcing
recurrence and the checked portfolio order. -/
theorem jacobiHookExpanded_empty_of_earlier (J : JacobiMomentJets) (α : Times k)
    (hBase : ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
      jacobiScaledEmptyJet N a b (0 : Times k) t = J N a b 0 t)
    (ih : ∀ y, Earlier y ⟨0, α⟩ → HookExpanded J y) :
    HookExpanded J ⟨0, α⟩ := by
  constructor
  · intro _
    simp only [Index.weight, Index.rank, Index.coefficientDegree_empty, zero_add]
    by_cases hα : α = 0
    · subst α
      simp only [map_zero, zero_add]
      let u : JacobiRecurrenceMonomial := ⟨1, 0, 0, 0, 0, 0⟩
      refine ⟨[u], ?_, ?_⟩
      · intro v hv
        rw [List.mem_singleton.mp hv]
        exact ⟨le_rfl, fun h => (Nat.lt_irrefl _ h).elim, le_rfl, le_rfl, le_rfl, le_rfl,
          fun _ => le_rfl, fun _ => rfl⟩
      · intro N a b t hN hb ha ht
        simpa [u, JacobiRecurrenceMonomial.eval] using hBase N a b t hN hb ha ht
    · obtain ⟨q, hq⟩ : ∃ q : Fin (k+1), 0 < α q := by
        by_contra! h
        exact hα (Finsupp.ext fun q => Nat.le_zero.mp (h q))
      let β := α - Finsupp.single q 1
      obtain ⟨hDegree, hRank⟩ := subtractOne_grades α q hq
      have hStart : TraceBudget α β q.val 0 := ⟨tsub_le_self, hDegree, hRank.le⟩
      refine (expandTrace ih β q.val 0 hStart).congr ?_
      intro N a b t _ _ _ _
      simp only [pow_zero, div_one]
      have hm := jacobiScaledEmptyJet_addMark_eq_trace N a b (fun i => β i) q t
      rw [← coe_addOne β q, show β + Finsupp.single q 1 = α from subtractMark_add_single α q hq] at hm
      exact hm
  · intro i
    exact Fin.elim0 i

end
end SymplecticOrthogonal.JacobiHankelDegree
