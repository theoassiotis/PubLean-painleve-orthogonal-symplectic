import SymplecticOrthogonal.JacobiHankelDegreeAssembly
import SymplecticOrthogonal.JacobiMixedListLimit
import SymplecticOrthogonal.MixedLaplaceJets

/-! Extend the shifted-Hankel coefficient family to first-order insertions
by differentiating at positive time. This supplies the Newton expansion
without needing individual undamped power-sum moments. -/

open ExchangeableArrays.HankelHookInduction Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

namespace SymplecticOrthogonal.JacobiHankelDegree

noncomputable section

private theorem emptyCleared_all_widths
    (h : ∀ (d : ℕ) (x : Index d), HookExpanded jacobiHankelMomentJets x)
    {k : ℕ} (n : Fin k → ℕ) :
    Cleared (insertionWeight n) (derivativeBound n) (derivativeBound n)
        jacobiHankelMomentJets (fun N a b t => jacobiScaledEmptyJet N a b n t) := by
  cases k with
  | zero =>
    have hn : n = fun _ => 0 := funext fun i => i.elim0
    subst n
    have h₁ := jacobiEmptyCleared_of_hankel_degree h (fun _ : Fin (0+1) => 0)
    simp only [insertionWeight, derivativeBound, mul_zero, Finset.sum_const_zero] at h₁ ⊢
    refine h₁.congr ?_
    intro N a b t hN hb ha ht
    rw [jacobiScaledEmptyJet_zero_eq_normalization_mul_laplace hN a hb ha ht.le,
      jacobiScaledEmptyJet_zero_eq_normalization_mul_laplace hN a hb ha ht.le]
  | succ d => exact jacobiEmptyCleared_of_hankel_degree h n

private theorem scaledEmptyJet_derivative_eq_listMoment {k N : ℕ}
    (hN : 0 < N) {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t)
    (n : Fin k → ℕ) (r : ℕ) :
    (-1:ℝ)^r * iteratedDeriv r (jacobiScaledEmptyJet N a b n) t =
      jacobiShiftedHankel N a b 0 (fun _ => 0) *
        jacobiNormalizedListMoment N a b (jacobiOrdersWithOne r n) t := by
  let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
  have hLocal : jacobiScaledEmptyJet N a b n =ᶠ[𝓝 t] fun u => Z * jacobiMixed N a b n u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact jacobiScaledEmptyJet_eq_normalization_mul_mixed_pos hN a n hb ha hu
  rw [hLocal.iteratedDeriv_eq r, iteratedDeriv_const_mul_field,
    iteratedDeriv_jacobiMixed_eq_listMoment hN ha hb ht n r]
  have hsign : (-1:ℝ)^r * (-1:ℝ)^r = 1 := by rw [← mul_pow]; norm_num
  change (-1:ℝ)^r * (Z * ((-1:ℝ)^r * _)) = Z * _
  rw [mul_left_comm, ← mul_assoc ((-1:ℝ)^r), hsign, one_mul]

/-- The finite shifted-Hankel witness with an arbitrary number of
order-one insertions, on the entire positive-time Jacobi domain. -/
theorem jacobiOrdersWithOne_polynomials_of_hankel_degree
    (h : ∀ (d : ℕ) (x : Index d), HookExpanded jacobiHankelMomentJets x)
    {k : ℕ} (r : ℕ) (n : Fin k → ℕ) (hn : 0 < r + ∑ i, n i) :
    let W := r + insertionWeight n
    let D := derivativeBound n
    let B := r + D
    ∃ A : Fin (B+1) → JacobiCoefficient,
      (∀ m, (A m).natDegree ≤ W-1 ∧
        (∀ j, ((A m).coeff j).natDegree ≤ 2*D) ∧
        (∀ j l, (((A m).coeff j).coeff l).totalDegree ≤ D) ∧
        Polynomial.X^(m.val-1) ∣ A m ∧
        (jacobiTopRankCoefficient (2*D) (A m)).natDegree ≤ B-1 ∧
        JacobiRankCoefficientIndependent (2*D) (A m)) ∧
      ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
        laplaceRepresentation W B (fun m => evalJacobiCoefficient N a b (A m))
          (jacobiLaplace N a b) t = jacobiNormalizedListMoment N a b (jacobiOrdersWithOne r n) t := by
  dsimp only
  have hW : 0 < r + insertionWeight n := by
    have hs : (∑ i, n i) ≤ insertionWeight n := by
      unfold insertionWeight
      apply Finset.sum_le_sum
      intro i _
      simpa using Nat.mul_le_mul_right (n i) (show 1 ≤ i.val+2 by omega)
    omega
  have hE := JacobiMonomialExpansion.iteratedDeriv (emptyCleared_all_widths h n)
    jacobiHankelMomentJets_succ r
  rw [Nat.add_comm (insertionWeight n) r, Nat.add_comm (derivativeBound n) r] at hE
  have hS := Cleared.scale hE ((-1 : ℝ)^r)
  obtain ⟨A, hA, hF⟩ := hS.to_polynomials_with_rank_independence hW
  refine ⟨A, hA, ?_⟩
  intro N a b t hN hb ha ht
  let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
  have hZ : Z ≠ 0 := by
    unfold Z
    rw [jacobiShiftedHankel_zero_eq_jacobiNormalization N ha hb]
    exact (jacobiNormalization_pos N ha hb).ne'
  have he := hF N a b t hN hb ha ht
  change (∑ m, (evalJacobiCoefficient N a b (A m)).eval t *
    (Z * iteratedDeriv m.val (jacobiLaplace N a b) t)) / t^(r+insertionWeight n-1) =
    (-1:ℝ)^r * iteratedDeriv r (jacobiScaledEmptyJet N a b n) t at he
  simp_rw [mul_left_comm _ Z] at he
  rw [← Finset.mul_sum, mul_div_assoc, scaledEmptyJet_derivative_eq_listMoment hN ha hb ht] at he
  exact mul_left_cancel₀ hZ he

/-- The shifted-Hankel route to the all-order positive-time Bessel
representation used in the joint elementary expansion. -/
theorem besselOrdersWithOne_polynomials_of_hankel_degree
    (h : ∀ (d : ℕ) (x : Index d), HookExpanded jacobiHankelMomentJets x)
    {k : ℕ} (r : ℕ) (n : Fin k → ℕ) (hn : 0 < r + ∑ i, n i) :
    let W := r + insertionWeight n
    let D := derivativeBound n
    let B := r + D
    ∃ A : Fin (B+1) → Polynomial (Polynomial ℝ),
      (∀ m, (A m).natDegree ≤ B-1 ∧ (∀ j, ((A m).coeff j).natDegree ≤ D) ∧
        Polynomial.X^(m.val-1) ∣ A m) ∧
      ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
        0 < a → IsBesselLaw a ν → ∀ t : ℝ, 0 < t →
        laplaceRepresentation W B (fun m => (A m).map (Polynomial.evalRingHom a))
          (besselLaplace ν) t =
          ∫ ω, powerSumLaplaceIntegrand n r t (fun j => besselPowerSum (j.val+1) ω) ∂ν.toMeasure := by
  dsimp only
  obtain ⟨A, hA, hF⟩ := jacobiOrdersWithOne_polynomials_of_hankel_degree h r n hn
  let B (m : Fin (r+derivativeBound n+1)) := jacobiTopRankCoefficient (2*derivativeBound n) (A m)
  refine ⟨B, fun m => ?_, ?_⟩
  · obtain ⟨hShape, hDvd⟩ := jacobiTopRankCoefficient_bounds
      (fun j => (hA m).2.2.1 j (2*derivativeBound n)) (hA m).2.2.2.1
    exact ⟨(hA m).2.2.2.2.1, hShape, hDvd⟩
  · intro a ν ha hν t ht
    have hb : (-1:ℝ) < 0 := by norm_num
    exact besselLaplaceRepresentation_limit ν ha hν ht A (fun m => (hA m).2.1)
      (tendsto_jacobiNormalizedListMoment_withOne ha hb hν r n ht)
      (fun N hN => hF N a 0 t hN hb (by linarith) ht)

end
end SymplecticOrthogonal.JacobiHankelDegree
