import ExchangeableArrays.HankelHookInduction
import ExchangeableArrays.HankelHookInductionFourierAdapter

/-! The shifted Hankel induction, continuation in the Hua–Pickrell parameter,
and extraction of the leading rank coefficient in Theorems 1.9 and 1.11. -/

open Polynomial

namespace ExchangeableArrays
noncomputable section

open HankelPolynomialInduction

/-- The same shifted-Hankel coefficients give the finite theorem and its
leading-rank bound. The latter is stated on literal polynomial coefficients. -/
theorem finite_partition_polynomial_witnesses {l : ℕ} (n : Fin l → ℕ) :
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
            (fun m => Proposal.evalFiniteCoefficients (P m) N s) (Proposal.finitePhi N s)) :=
  HankelHookInduction.finite_partition_polynomial_witnesses_of_sourceExpanded
    HankelHookInduction.sourceExpanded n

/-- The finite mixed Fourier identity, including its right limit at zero. -/
theorem theorem1_9 : Proposal.Theorem1_9 := by
  intro k n _ _ W D
  obtain ⟨P, hTime, hParameter, hRank, _, hRep⟩ := finite_partition_polynomial_witnesses n
  exact ⟨P, hTime, hParameter, hRank, hRep⟩

/-- The limiting mixed Fourier identity with the extracted leading
rank coefficients and the strict moment budget. -/
theorem theorem1_11 : Proposal.Theorem1_11 :=
  theorem1_11_of_finite_polynomial_witnesses (fun _ n _ _ => finite_partition_polynomial_witnesses n)

end
end ExchangeableArrays
