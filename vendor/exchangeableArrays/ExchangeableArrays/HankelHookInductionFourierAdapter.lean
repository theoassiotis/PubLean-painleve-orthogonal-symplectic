import ExchangeableArrays.HankelHookInductionLocal
import ExchangeableArrays.HankelPolynomialInduction
import ExchangeableArrays.HankelPolynomialInductionMoments
import ExchangeableArrays.HankelPolynomialOrders
import ExchangeableArrays.IntegerShiftedFourierHankelJets
import ExchangeableArrays.FinitePolynomialContinuation
import ExchangeableArrays.LargeRankFourierPassage

/-!
# From the hook induction to finite Fourier witnesses

The unshifted jet of the paper's determinant is the labeled multitime Hankel
jet. The polynomial functional carries a common rank factorial. The normalized
Fourier identities therefore use the determinant jets with a common zero-time
denominator.
-/

open Finset Filter Polynomial
open scoped BigOperators Topology

namespace ExchangeableArrays

open HankelPolynomialInduction

noncomputable section

/-- The unshifted mixed-time derivative appearing in (53) is the finite
multitime jet of Proposition 4.2. -/
theorem sourceEmptyJet_eq_integerLaguerreMultitimeJet {l : ℕ} (n : Fin l → ℕ)
    (N S : ℕ) (hN : 0 < N) (t : ℝ) :
    sourceEmptyJet l N S (Finsupp.equivFunOnFinite.symm n) t =
      integerLaguerreMultitimeJet n N (N+S-1) (t : ℂ) := by
  rw [sourceEmptyJet_eq_factorial_mul_coeff, integerLaguerreMultitimeJet_eq_coeff n N _ hN]
  rfl

/-- The product functional is the same mixed derivative with the factor (N!)
from Andréief's identity. -/
theorem factorial_mul_sourceEmptyJet_eq_mixedFunctional {l : ℕ} (n : Fin l → ℕ)
    (N S : ℕ) (hN : 0 < N) (t : ℝ) :
    (N.factorial : ℂ) * sourceEmptyJet l N S (Finsupp.equivFunOnFinite.symm n) t =
      integerLaguerreMixedFunctional N S (partitionOrders n) t := by
  rw [sourceEmptyJet_eq_integerLaguerreMultitimeJet n N S hN,
    integerLaguerreMixedFunctional, partitionOrders, hankelMarkedPolynomial_partitionOrders_list,
    mul_comm _ (hankelVandermonde N ^ 2)]
  exact (hankelPolynomialFunctional_vandermonde_sq_mul_jetPowers n N (N+S-1) (t : ℂ)).symm

theorem factorial_mul_sourceEmptyJet_zero_eq_mixedFunctional (l N S : ℕ) (t : ℝ) :
    (N.factorial : ℂ) * sourceEmptyJet l N S 0 t = integerLaguerreMixedFunctional N S [] t := by
  rw [sourceEmptyJet_zero_eq_integerLaguerreHankel, integerLaguerreMixedFunctional_nil,
    hankelPolynomialFunctional_vandermonde_sq]
  rfl

/-- The same factor (N!) relates every first-time base derivative. -/
theorem factorial_mul_sourceFirstTimeJet_eq_mixedJet (l N S j : ℕ) (t : ℝ) :
    (N.factorial : ℂ) * sourceFirstTimeJet l N S j t = integerLaguerreMixedJet N S j t := by
  unfold sourceFirstTimeJet integerLaguerreMixedJet
  rw [← funext (factorial_mul_sourceEmptyJet_zero_eq_mixedFunctional l N S),
    iteratedDeriv_const_mul_field]

/-- Normalize by the common zero-time determinant to obtain the finite
shifted Fourier moment in its strict moment range. -/
theorem proposal_shiftedFiniteMoment_eq_sourceEmptyJet_ratio {l : ℕ} (n : Fin l → ℕ)
    (N S : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (hs : Proposal.weightedDegree n < 2*S+1) :
    Proposal.shiftedFiniteMoment n N (S : ℂ) t =
      sourceEmptyJet l N S (Finsupp.equivFunOnFinite.symm n) t / sourceEmptyJet l N S 0 0 := by
  rw [proposal_shiftedFiniteMoment_eq_integerLaguerreMultitimeJet_ratio n N S hN t ht (by
    simpa only [shiftedWeightedDegree, Proposal.weightedDegree, Proposal.order] using hs),
    sourceEmptyJet_eq_integerLaguerreMultitimeJet n N S hN,
    sourceEmptyJet_zero_eq_integerLaguerreHankel]
  rfl

/-- First-time derivatives of the normalized finite characteristic function
use the same zero-time determinant. -/
theorem iteratedDeriv_proposal_finitePhi_eq_sourceFirstTimeJet_ratio
    (l N S j : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 < t) :
    iteratedDeriv j (Proposal.finitePhi N (S : ℂ)) t =
      sourceFirstTimeJet l N S j t / sourceEmptyJet l N S 0 0 := by
  have h : Proposal.finitePhi N (S : ℂ) =ᶠ[𝓝 t]
      fun u => sourceEmptyJet l N S 0 u / sourceEmptyJet l N S 0 0 := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [proposal_finitePhi_eq_normalizedFourierTrace,
      normalizedFourierTrace_eq_integerLaguerreHankel_ratio N S hN u (le_of_lt hu),
      sourceEmptyJet_zero_eq_integerLaguerreHankel,
      sourceEmptyJet_zero_eq_integerLaguerreHankel]
    rfl
  rw [h.iteratedDeriv_eq j, iteratedDeriv_div_const]
  rfl

end

namespace HankelHookInduction

noncomputable section

/-- The unshifted index for the multiplicities in the finite Fourier statement. -/
def partitionIndex {d : ℕ} (n : Fin (d+1) → ℕ) : Index d :=
  ⟨0, Finsupp.equivFunOnFinite.symm n⟩

@[simp] theorem partitionIndex_size {d : ℕ} (n : Fin (d+1) → ℕ) :
    (partitionIndex n).size = 0 := rfl

@[simp] theorem partitionIndex_times {d : ℕ} (n : Fin (d+1) → ℕ) :
    (partitionIndex n).times = Finsupp.equivFunOnFinite.symm n := rfl

@[simp] theorem partitionIndex_weight {d : ℕ} (n : Fin (d+1) → ℕ) :
    (partitionIndex n).weight = Proposal.weightedDegree n := by
  rw [Index.weight_eq, partitionIndex_size, zero_add]
  rfl

@[simp] theorem partitionIndex_rank {d : ℕ} (n : Fin (d+1) → ℕ) :
    (partitionIndex n).rank = Proposal.maxDeriv n := by
  rw [Index.rank, partitionIndex_size, zero_add, markedRank_eq_maxDeriv]
  rfl

@[simp] theorem partitionIndex_coefficientDegree {d : ℕ} (n : Fin (d+1) → ℕ) :
    (partitionIndex n).coefficientDegree = Proposal.maxDeriv n := by
  rw [Index.coefficientDegree, partitionIndex_size, Nat.zero_min, Nat.sub_zero,
    partitionIndex_rank]

/-- The native induction supplies a single family of polynomial witnesses on
the integer shape domain, including the top-rank time bound. -/
theorem sourceExpanded_integer_partition_witnesses {d : ℕ} (n : Fin (d+1) → ℕ)
    (h : SourceExpanded (partitionIndex n)) :
    let W := Proposal.weightedDegree n
    let D := Proposal.maxDeriv n
    ∃ P : Fin (D+1) → Proposal.FiniteCoefficients,
      (∀ m, Bounds (W-1) D (D-1) (P m)) ∧
      ∀ (N S : ℕ), 0 < N → ((W : ℝ)-1)/2 < S → ∀ t : ℝ, 0 < t →
        Proposal.shiftedFiniteMoment n N (S : ℂ) t =
          Proposal.differentialQuotient W D
            (fun m => Proposal.evalFiniteCoefficients (P m) N (S : ℂ))
            (Proposal.finitePhi N (S : ℂ)) t := by
  let W := Proposal.weightedDegree n
  let D := Proposal.maxDeriv n
  have hE : HasFactoredExpansion (fun _ _ => True) (sourceFirstTimeJet (d+1)) W D D
      (fun N S t => (t : ℂ)^(W-1) *
        sourceEmptyJet (d+1) N S (Finsupp.equivFunOnFinite.symm n) t) := by
    simpa only [SourceExpansion, partitionIndex_weight, partitionIndex_rank,
      partitionIndex_coefficientDegree, partitionIndex_times] using h.1 rfl
  obtain ⟨P, hP, hEq⟩ := hE
  refine ⟨P, fun m => (hP m).1, ?_⟩
  intro N S hN hS t ht
  have hWreal : (W : ℝ) < 2*(S : ℝ)+1 := by linarith
  have hWnat : W < 2*S+1 := by exact_mod_cast hWreal
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  let Z := sourceEmptyJet (d+1) N S 0 0
  rw [proposal_shiftedFiniteMoment_eq_sourceEmptyJet_ratio n N S hN t ht.le hWnat,
    Proposal.differentialQuotient]
  simp only [iteratedDeriv_proposal_finitePhi_eq_sourceFirstTimeJet_ratio (d+1) N S _ hN t ht]
  apply (eq_div_iff (pow_ne_zero _ htC)).mpr
  change sourceEmptyJet (d+1) N S (Finsupp.equivFunOnFinite.symm n) t / Z * (t : ℂ)^(W-1) =
    ∑ m : Fin (D+1), Proposal.evalFiniteCoefficients (P m) N (S : ℂ) t *
      (sourceFirstTimeJet (d+1) N S m.val t / Z)
  calc
    _ = ((t : ℂ)^(W-1) * sourceEmptyJet (d+1) N S (Finsupp.equivFunOnFinite.symm n) t) / Z := by
      rw [div_mul_eq_mul_div, mul_comm _ ((t : ℂ)^(W-1))]
    _ = _ := by
      have hh := hEq N S hN trivial t ht
      dsimp only at hh
      rw [hh, Finset.sum_div]
      simp only [evaluation_apply, mul_div_assoc]

/-- Finite Fourier witnesses together with the bound on their leading rank
coefficients. -/
abbrev FinitePartitionWitnesses {l : ℕ} (n : Fin l → ℕ) : Prop :=
  let W := Proposal.weightedDegree n
  let D := Proposal.maxDeriv n
  ∃ P : Fin (D+1) → Proposal.FiniteCoefficients,
    (∀ m, (P m).natDegree ≤ W-1) ∧
    (∀ m a, ((P m).coeff a).natDegree ≤ D) ∧
    (∀ m a b, (((P m).coeff a).coeff b).natDegree ≤ D) ∧
    (∀ m, (rankCoefficient D (P m)).natDegree ≤ D-1) ∧
    ∀ (N : ℕ) (s : ℂ), 0 < N → ((W : ℝ)-1)/2 < s.re →
      (∀ t, MeasureTheory.Integrable (fun x => Proposal.shiftedObservable n t x * Proposal.weight N s x)) ∧
      Proposal.RepresentsFromRight (Proposal.shiftedFiniteMoment n N s)
        (Proposal.differentialQuotient W D
          (fun m => Proposal.evalFiniteCoefficients (P m) N s) (Proposal.finitePhi N s))

private theorem finitePartitionWitnesses_of_integerBounds {l : ℕ} (n : Fin l → ℕ)
    (P : Fin (Proposal.maxDeriv n + 1) → Proposal.FiniteCoefficients)
    (hP : ∀ m, Bounds (Proposal.weightedDegree n - 1) (Proposal.maxDeriv n)
      (Proposal.maxDeriv n - 1) (P m))
    (hInt : ∀ (N S : ℕ), 0 < N → ((Proposal.weightedDegree n : ℝ)-1)/2 < S →
      ∀ t : ℝ, 0 < t → Proposal.shiftedFiniteMoment n N (S : ℂ) t =
        Proposal.differentialQuotient (Proposal.weightedDegree n) (Proposal.maxDeriv n)
          (fun m => Proposal.evalFiniteCoefficients (P m) N (S : ℂ)) (Proposal.finitePhi N (S : ℂ)) t) :
    FinitePartitionWitnesses n := by
  refine ⟨P, fun m => (hP m).natDegree_time, fun m => (hP m).natDegree_parameter,
    fun m => (hP m).natDegree_rank, ?_, finitePolynomialRepresentation_of_integer n P hInt⟩
  intro m
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro a ha
  ext b
  rw [coeff_coeff_rankCoefficient, Polynomial.coeff_zero]
  exact (hP m).coeff_top_rank_eq_zero ha b

/-- Continue the finite witness from the paper's native hook induction,
retaining the same coefficients for the leading-rank limit. -/
theorem sourceExpanded_finite_partition_witnesses {d : ℕ} (n : Fin (d+1) → ℕ)
    (h : SourceExpanded (partitionIndex n)) : FinitePartitionWitnesses n := by
  obtain ⟨P, hP, hInt⟩ := sourceExpanded_integer_partition_witnesses n h
  exact finitePartitionWitnesses_of_integerBounds n P hP hInt

/-- With no higher times the sole witness is the constant polynomial one. -/
theorem finite_partition_witnesses_zero_dimension (n : Fin 0 → ℕ) : FinitePartitionWitnesses n := by
  have hW : Proposal.weightedDegree n = 0 := by simp [Proposal.weightedDegree]
  have hD : Proposal.maxDeriv n = 0 := by simp [Proposal.maxDeriv]
  have hα : (Finsupp.equivFunOnFinite.symm n : Fin 0 →₀ ℕ) = 0 := by
    ext j
    exact Fin.elim0 j
  apply finitePartitionWitnesses_of_integerBounds n (fun _ => 1)
  · intro m
    have h : Bounds 0 0 0 (HankelPolynomialInduction.monomial 0 0 0 1) :=
      Bounds.monomial (by decide) (by decide) (by decide) (by simp)
    simpa [hW, hD, HankelPolynomialInduction.monomial] using h
  · intro N S hN _ t ht
    rw [proposal_shiftedFiniteMoment_eq_sourceEmptyJet_ratio n N S hN t ht.le (by simp [hW]),
      hα, Proposal.differentialQuotient]
    have h := iteratedDeriv_proposal_finitePhi_eq_sourceFirstTimeJet_ratio 0 N S 0 hN t ht
    simp only [hW, Nat.zero_sub, pow_zero, div_one, Proposal.evalFiniteCoefficients,
      Polynomial.eval₂_one, one_mul]
    have hs (v : ℕ) (hv : v = 0) :
        (∑ j : Fin (v+1), iteratedDeriv j.val (Proposal.finitePhi N (S : ℂ)) t) =
          iteratedDeriv 0 (Proposal.finitePhi N (S : ℂ)) t := by
      subst v
      exact Fin.sum_univ_one _
    rw [hs _ hD]
    simpa using h.symm

/-- Dispatch the native induction at every positive higher-time dimension.
The empty dimension has the direct constant witness. -/
theorem finite_partition_polynomial_witnesses_of_sourceExpanded
    (h : ∀ (d : ℕ) (x : Index d), SourceExpanded x) {l : ℕ} (n : Fin l → ℕ) :
    FinitePartitionWitnesses n := by
  cases l with
  | zero => exact finite_partition_witnesses_zero_dimension n
  | succ d => exact sourceExpanded_finite_partition_witnesses n (h d (partitionIndex n))

end

end HankelHookInduction
end ExchangeableArrays
