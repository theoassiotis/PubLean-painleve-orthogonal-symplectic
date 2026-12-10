import SymplecticOrthogonal.JacobiHankelEmptyDegree
import SymplecticOrthogonal.JacobiHankelPositiveTime
import SymplecticOrthogonal.JacobiHankelScaledNormalization
import SymplecticOrthogonal.JacobiBesselLaplaceEndpoint

/-! Cancel the common zero-time Hankel mass in the §4.4 polynomial witness.
The resulting coefficients are the normalized finite coefficients in
(7), with the sharper top-rank bound used in (77). -/

open ExchangeableArrays.HankelHookInduction MeasureTheory Polynomial
open scoped BigOperators

namespace SymplecticOrthogonal.JacobiHankelDegree

noncomputable section

/-- The ordinary derivatives of the scaled empty determinant, including
its time-independent Jacobi mass. -/
def jacobiHankelMomentJets : JacobiMomentJets :=
  fun N a b m t => jacobiShiftedHankel N a b 0 (fun _ => 0) *
    iteratedDeriv m (jacobiLaplace N a b) t

theorem jacobiHankelMomentJets_succ : Cleared.SuccessorJets jacobiHankelMomentJets := by
  intro N a b t _ hb ha ht m
  exact hasDerivAt_normalization_mul_iteratedDeriv_jacobiLaplace N m ha hb ht

/-- Run the checked portfolio order once the nonempty-hook recurrence
has been proved. The empty branch uses the Jacobi trace forcing. -/
theorem jacobiHookExpanded_of_nonempty_step {d : ℕ}
    (hHook : ∀ (x : Index d), 0 < x.size →
      (∀ y, Earlier y x → HookExpanded jacobiHankelMomentJets y) →
      HookExpanded jacobiHankelMomentJets x) (x : Index d) :
    HookExpanded jacobiHankelMomentJets x := by
  refine (earlier_wellFounded d).induction x ?_
  intro x hx
  obtain ⟨l, α⟩ := x
  cases l with
  | zero =>
      refine jacobiHookExpanded_empty_of_earlier jacobiHankelMomentJets α ?_ hx
      intro N a b t hN hb ha ht
      simpa only [jacobiHankelMomentJets, iteratedDeriv_zero, Finsupp.coe_zero, Pi.zero_def] using
        jacobiScaledEmptyJet_zero_eq_normalization_mul_laplace (k := d+1) hN a hb ha ht.le
  | succ l => exact hHook ⟨l+1, α⟩ (Nat.succ_pos _) hx

private theorem markedRank_multiIndex {d : ℕ} (n : Fin (d+1) → ℕ) :
    markedRank (jacobiHankelMultiIndex n) = derivativeBound n := by
  simp [markedRank_eq_maxDeriv, ExchangeableArrays.Proposal.maxDeriv,
    ExchangeableArrays.Proposal.order, derivativeBound]

private theorem weight_multiIndex {d : ℕ} (n : Fin (d+1) → ℕ) :
    (Index.mk 0 (jacobiHankelMultiIndex n)).weight = insertionWeight n := by
  simp [Index.weight_eq, ExchangeableArrays.Proposal.weightedDegree,
    ExchangeableArrays.Proposal.order, insertionWeight]

theorem jacobiEmptyCleared_of_hankel_degree
    (h : ∀ (d : ℕ) (x : Index d), HookExpanded jacobiHankelMomentJets x)
    {d : ℕ} (n : Fin (d+1) → ℕ) :
    Cleared (insertionWeight n) (derivativeBound n) (derivativeBound n)
        jacobiHankelMomentJets (fun N a b t => jacobiScaledEmptyJet N a b n t) := by
  let α := jacobiHankelMultiIndex n
  let x : Index d := ⟨0, α⟩
  have hx := (h d x).1 rfl
  have hxW : x.weight = insertionWeight n := weight_multiIndex n
  have hxD : x.coefficientDegree = derivativeBound n :=
    (Index.coefficientDegree_empty _).trans (markedRank_multiIndex n)
  have hxB : x.rank = derivativeBound n := by
    change 0 + markedRank α = _
    rw [zero_add]
    exact markedRank_multiIndex n
  rw [hxW, hxD, hxB] at hx
  exact hx

set_option maxHeartbeats 500000 in
/-- Extract the normalized coefficient family from the empty Hankel witness. -/
theorem jacobiFinitePolynomials_of_hankel_degree
    (h : ∀ (d : ℕ) (x : Index d), HookExpanded jacobiHankelMomentJets x)
    {k : ℕ} (n : Fin k → ℕ) (hn : 0 < ∑ i, n i) :
    let W := insertionWeight n
    let D := derivativeBound n
    ∃ A : Fin (D+1) → JacobiCoefficient,
      (∀ m, (A m).natDegree ≤ W-1 ∧
        (∀ j, ((A m).coeff j).natDegree ≤ 2*D) ∧
        (∀ j l, (((A m).coeff j).coeff l).totalDegree ≤ D) ∧
        (Polynomial.X ^ (m.val-1) ∣ A m) ∧
        (jacobiTopRankCoefficient (2*D) (A m)).natDegree ≤ D-1 ∧
        JacobiRankCoefficientIndependent (2*D) (A m)) ∧
      ∀ (N : ℕ) (a b : ℝ), 0 < N → -1 < b → -1 < a → ∀ t : ℝ, 0 < t →
        laplaceRepresentation W D (fun m => evalJacobiCoefficient N a b (A m))
          (jacobiLaplace N a b) t = jacobiMixed N a b n t := by
  cases k with
  | zero => simp at hn
  | succ d =>
    have hW : 0 < insertionWeight n := by
      have hsum : (∑ i, n i) ≤ insertionWeight n := by
        unfold insertionWeight
        apply Finset.sum_le_sum
        intro i _
        simpa using Nat.mul_le_mul_right (n i) (show 1 ≤ i.val+2 by omega)
      omega
    have hExp := jacobiEmptyCleared_of_hankel_degree h n
    obtain ⟨A, hA, hEval⟩ := hExp.to_polynomials_with_rank_independence hW
    refine ⟨A, hA, ?_⟩
    intro N a b hN hb ha t ht
    let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
    have he := hEval N a b t hN hb ha ht
    have hz : Z ≠ 0 := by
      unfold Z
      rw [jacobiShiftedHankel_zero_eq_jacobiNormalization N ha hb]
      exact (jacobiNormalization_pos N ha hb).ne'
    have hMass : jacobiScaledEmptyJet N a b n t = Z * jacobiMixed N a b n t :=
      jacobiScaledEmptyJet_eq_normalization_mul_mixed_pos hN a n hb ha ht
    change (∑ m, (evalJacobiCoefficient N a b (A m)).eval t *
      (Z * iteratedDeriv m.val (jacobiLaplace N a b) t)) / t^(insertionWeight n-1) =
      jacobiScaledEmptyJet N a b n t at he
    simp_rw [mul_left_comm _ Z] at he
    rw [← Finset.mul_sum, mul_div_assoc, hMass] at he
    exact mul_left_cancel₀ hz he

theorem theorem1_9_of_hankel_degree
    (h : ∀ (d : ℕ) (x : Index d), HookExpanded jacobiHankelMomentJets x) : Theorem1_9 := by
  intro k n hn W D
  obtain ⟨A, hA, hF⟩ := jacobiFinitePolynomials_of_hankel_degree h n hn
  refine ⟨A, fun m => ⟨(hA m).1, (hA m).2.1, (hA m).2.2.1, fun _ => (hA m).2.2.2.1⟩, ?_⟩
  intro N a b hN hb ha
  have hEndpoint := jacobiMixed_endpoint N hb n ha
  have ha' : -1 < a := by
    have hw : (0:ℝ) ≤ W := Nat.cast_nonneg _
    linarith
  exact ⟨hEndpoint.1,
    extendsFromPositive_of_continuousWithinAt (hF N a b hN hb ha') hEndpoint.2⟩

theorem jacobiFiniteWitnessWithLimitDegree_of_hankel_degree
    (h : ∀ (d : ℕ) (x : Index d), HookExpanded jacobiHankelMomentJets x) :
    JacobiFiniteWitnessWithLimitDegree := by
  intro k n hn W D
  obtain ⟨A, hA, hF⟩ := jacobiFinitePolynomials_of_hankel_degree h n hn
  refine ⟨A, fun m => ⟨(hA m).2.1, fun j => (hA m).2.2.1 j (2*D),
    fun _ => (hA m).2.2.2.1, (hA m).2.2.2.2.1⟩, ?_⟩
  intro N a hN ha t ht
  have ha' : -1 < a := by
    have hw : (0:ℝ) ≤ W := Nat.cast_nonneg _
    linarith
  exact hF N a 0 hN (by norm_num) ha' t ht

theorem theorem1_6_of_hankel_degree
    (h : ∀ (d : ℕ) (x : Index d), HookExpanded jacobiHankelMomentJets x) : Theorem1_6 :=
  theorem1_6_of_finite_rank_degree (jacobiFiniteWitnessWithLimitDegree_of_hankel_degree h)

end
end SymplecticOrthogonal.JacobiHankelDegree
