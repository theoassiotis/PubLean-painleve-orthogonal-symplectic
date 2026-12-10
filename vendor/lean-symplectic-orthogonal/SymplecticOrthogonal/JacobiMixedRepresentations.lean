module

public import SymplecticOrthogonal.JacobiNormalizedRecurrences
public import SymplecticOrthogonal.JacobiMixedListLimit
public import SymplecticOrthogonal.JacobiBesselLaplaceEndpoint

/-! Exact finite and hard-edge representations from the weighted Jacobi
recurrences. The quotient is interpreted by its right limit at zero on
the strict moment domain. -/

open MeasureTheory Polynomial
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open JacobiMixedPolynomialInduction

/-- The graded positive-time representation for an arbitrary number of
first inverse power-sum insertions. The leading-rank time coefficients
are independent of the second Jacobi shape parameter. -/
theorem jacobiOrdersWithOne_positiveTime_polynomials_with_rank_independence {k : ℕ} (r : ℕ) (n : Fin k → ℕ)
    (hn : 0 < r + ∑ i, n i) :
    let W := r + insertionWeight n
    let D := derivativeBound n
    let B := r + D
    ∃ A : Fin (B+1) → JacobiCoefficient,
      (∀ m, (A m).natDegree ≤ W-1 ∧
        (∀ j, ((A m).coeff j).natDegree ≤ 2*D) ∧
        (∀ j l, (((A m).coeff j).coeff l).totalDegree ≤ D) ∧
        (Polynomial.X ^ (m.val-1) ∣ A m) ∧
        (jacobiTopRankCoefficient (2*D) (A m)).natDegree ≤ B-1 ∧
        JacobiRankCoefficientIndependent (2*D) (A m)) ∧
      ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
        laplaceRepresentation W B (fun m => evalJacobiCoefficient N a b (A m))
          (jacobiLaplace N a b) t = jacobiNormalizedListMoment N a b (jacobiOrdersWithOne r n) t := by
  have hsum : (∑ i, n i) ≤ insertionWeight n := by
    unfold insertionWeight
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [one_mul] using Nat.mul_le_mul_right (n i) (show 1 ≤ i.val+2 by omega)
  have hW : 0 < r + insertionWeight n := by omega
  have hWit := hasPolynomialWitness_of_recurrence jacobiNormalizedListMoment_perm
    jacobiNormalizedListMoment_allOnes jacobiNormalizedListMoment_secondOrder
    jacobiNormalizedListMoment_higherOrder (jacobiOrdersWithOne r n)
    (jacobiOrdersWithOne_positive r n)
  simp only [HasPolynomialWitness, jacobiOrdersWithOne_weight, jacobiOrdersWithOne_excess,
    jacobiOrdersWithOne_budget] at hWit
  exact hWit.to_polynomials_with_rank_independence hW

/-- The graded positive-time representation for an arbitrary number of
first inverse power-sum insertions. -/
theorem jacobiOrdersWithOne_positiveTime_polynomials {k : ℕ} (r : ℕ) (n : Fin k → ℕ)
    (hn : 0 < r + ∑ i, n i) :
    let W := r + insertionWeight n
    let D := derivativeBound n
    let B := r + D
    ∃ A : Fin (B+1) → JacobiCoefficient,
      (∀ m, (A m).natDegree ≤ W-1 ∧
        (∀ j, ((A m).coeff j).natDegree ≤ 2*D) ∧
        (∀ j l, (((A m).coeff j).coeff l).totalDegree ≤ D) ∧
        (Polynomial.X ^ (m.val-1) ∣ A m) ∧
        (jacobiTopRankCoefficient (2*D) (A m)).natDegree ≤ B-1) ∧
      ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
        laplaceRepresentation W B (fun m => evalJacobiCoefficient N a b (A m))
          (jacobiLaplace N a b) t = jacobiNormalizedListMoment N a b (jacobiOrdersWithOne r n) t := by
  obtain ⟨A, hA, hF⟩ := jacobiOrdersWithOne_positiveTime_polynomials_with_rank_independence r n hn
  exact ⟨A, fun m => ⟨(hA m).1, (hA m).2.1, (hA m).2.2.1,
    (hA m).2.2.2.1, (hA m).2.2.2.2.1⟩, hF⟩

theorem theorem1_9 : Theorem1_9 := by
  intro k n hn W D
  have h := jacobiOrdersWithOne_positiveTime_polynomials 0 n (by simpa using hn)
  dsimp only at h
  rw [Nat.zero_add (insertionWeight n), Nat.zero_add (derivativeBound n)] at h
  simp only [jacobiNormalizedListMoment_ordersWithOne_zero] at h
  obtain ⟨A, hA, hF⟩ := h
  refine ⟨A, fun m => ⟨(hA m).1, (hA m).2.1, (hA m).2.2.1,
    fun _ => (hA m).2.2.2.1⟩, ?_⟩
  intro N a b hN hb ha
  have hEndpoint := jacobiMixed_endpoint N hb n ha
  have ha' : -1 < a := by
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    linarith
  exact ⟨hEndpoint.1,
    extendsFromPositive_of_continuousWithinAt (fun t ht => hF N a b t hN hb ha' ht) hEndpoint.2⟩

theorem jacobiFiniteWitnessWithLimitDegree : JacobiFiniteWitnessWithLimitDegree := by
  intro k n hn W D
  have h := jacobiOrdersWithOne_positiveTime_polynomials 0 n (by simpa using hn)
  dsimp only at h
  rw [Nat.zero_add (insertionWeight n), Nat.zero_add (derivativeBound n)] at h
  simp only [jacobiNormalizedListMoment_ordersWithOne_zero] at h
  obtain ⟨A, hA, hF⟩ := h
  refine ⟨A, fun m => ⟨(hA m).2.1, fun j => (hA m).2.2.1 j (2*D),
    fun _ => (hA m).2.2.2.1, (hA m).2.2.2.2⟩, ?_⟩
  intro N a hN ha t ht
  have ha' : -1 < a := by
    have : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    linarith
  exact hF N a 0 t hN (by norm_num) ha' ht

theorem theorem1_6 : Theorem1_6 :=
  theorem1_6_of_finite_rank_degree jacobiFiniteWitnessWithLimitDegree

/-- At positive time the mixed Bessel moments have the same leading-rank
representation throughout `a > 0`, including arbitrary first-order insertions. -/
theorem besselOrdersWithOne_positiveTime_polynomials {k : ℕ} (r : ℕ) (n : Fin k → ℕ)
    (hn : 0 < r + ∑ i, n i) :
    let W := r + insertionWeight n
    let D := derivativeBound n
    let B := r + D
    ∃ A : Fin (B+1) → Polynomial (Polynomial ℝ),
      (∀ m, (A m).natDegree ≤ B-1 ∧ (∀ j, ((A m).coeff j).natDegree ≤ D) ∧
        Polynomial.X ^ (m.val-1) ∣ A m) ∧
      ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
        0 < a → IsBesselLaw a ν → ∀ t : ℝ, 0 < t →
        laplaceRepresentation W B (fun m => (A m).map (Polynomial.evalRingHom a))
          (besselLaplace ν) t =
          ∫ ω, powerSumLaplaceIntegrand n r t (fun j => besselPowerSum (j.val+1) ω) ∂ν.toMeasure := by
  dsimp only
  obtain ⟨A, hA, hF⟩ := jacobiOrdersWithOne_positiveTime_polynomials r n hn
  let B (m : Fin (r + derivativeBound n + 1)) :=
    jacobiTopRankCoefficient (2 * derivativeBound n) (A m)
  refine ⟨B, fun m => ?_, ?_⟩
  · obtain ⟨hShape, hDvd⟩ := jacobiTopRankCoefficient_bounds
      (fun j => (hA m).2.2.1 j (2*derivativeBound n)) (hA m).2.2.2.1
    exact ⟨(hA m).2.2.2.2, hShape, hDvd⟩
  · intro a ν ha hν t ht
    have hb : (-1 : ℝ) < 0 := by norm_num
    exact besselLaplaceRepresentation_limit ν ha hν ht A (fun m => (hA m).2.1)
      (tendsto_jacobiNormalizedListMoment_withOne ha hb hν r n ht)
      (fun N hN => hF N a 0 t hN hb (by linarith) ht)

theorem besselOrdersWithOne_positiveTime_representation {k : ℕ} (r : ℕ) (n : Fin k → ℕ)
    (hn : 0 < r + ∑ i, n i) :
    ∃ A : Fin (r+derivativeBound n+1) → Polynomial (Polynomial ℝ),
      ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
        0 < a → IsBesselLaw a ν → ∀ t : ℝ, 0 < t →
        laplaceRepresentation (r+insertionWeight n) (r+derivativeBound n)
          (fun m => (A m).map (Polynomial.evalRingHom a)) (besselLaplace ν) t =
          ∫ ω, powerSumLaplaceIntegrand n r t (fun j => besselPowerSum (j.val+1) ω) ∂ν.toMeasure := by
  obtain ⟨A, _, hA⟩ := besselOrdersWithOne_positiveTime_polynomials r n hn
  exact ⟨A, hA⟩

theorem besselMixed_positiveTime_polynomials {k : ℕ} (n : Fin k → ℕ) (hn : 0 < ∑ i, n i) :
    let W := insertionWeight n
    let D := derivativeBound n
    ∃ A : Fin (D+1) → Polynomial (Polynomial ℝ),
      (∀ m, (A m).natDegree ≤ D-1 ∧ (∀ j, ((A m).coeff j).natDegree ≤ D) ∧
        Polynomial.X ^ (m.val-1) ∣ A m) ∧
      ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
        0 < a → IsBesselLaw a ν → ∀ t : ℝ, 0 < t →
        laplaceRepresentation W D (fun m => (A m).map (Polynomial.evalRingHom a))
          (besselLaplace ν) t = besselMixed ν n t := by
  have h := besselOrdersWithOne_positiveTime_polynomials 0 n (by simpa using hn)
  dsimp only at h
  rw [Nat.zero_add (insertionWeight n), Nat.zero_add (derivativeBound n)] at h
  obtain ⟨A, hA, hF⟩ := h
  refine ⟨A, hA, ?_⟩
  intro a ν ha hν t ht
  simpa only [powerSumLaplaceIntegrand, Fin.val_zero, Fin.val_succ, zero_add,
    pow_zero, mul_one, besselMixed, besselMixedIntegrand] using hF a ν ha hν t ht

end SymplecticOrthogonal
