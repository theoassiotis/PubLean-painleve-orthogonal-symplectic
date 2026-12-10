import ExchangeableArrays.ApplicationConventions

/-! A uniform integer polynomial witness extends by Carlson continuation.
Carlson continuation, restoration of the common mass and the right endpoint
then apply to the exact statement of Theorem 1.9. -/

open Finset MeasureTheory Polynomial
open scoped BigOperators

namespace ExchangeableArrays
noncomputable section

theorem proposal_maxDeriv_le_weightedDegree {l : ℕ} (n : Fin l → ℕ) :
    Proposal.maxDeriv n ≤ Proposal.weightedDegree n := by
  unfold Proposal.maxDeriv Proposal.weightedDegree
  exact Finset.sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _))

/-- Complex continuation for a fixed rank and time. The polynomial coefficients
have already been specialized in rank and time. -/
theorem proposal_shiftedFiniteMoment_eq_derivativePolynomial_of_integer {l : ℕ}
    (n : Fin l → ℕ) (N D : ℕ) (hN : 0 < N) (t : ℝ)
    (P : Fin (D+1) → Polynomial ℂ) (hD : D ≤ Proposal.weightedDegree n)
    (hInteger : ∀ S : ℕ, ((Proposal.weightedDegree n : ℝ)-1)/2 < S →
      Proposal.shiftedFiniteMoment n N (S : ℂ) t = ∑ m, (P m).eval (S : ℂ) *
        iteratedDeriv m.val (Proposal.finitePhi N (S : ℂ)) t) :
    ∀ s : ℂ, ((Proposal.weightedDegree n : ℝ)-1)/2 < s.re →
      Proposal.shiftedFiniteMoment n N s t = ∑ m, (P m).eval s *
        iteratedDeriv m.val (Proposal.finitePhi N s) t := by
  let W := Proposal.weightedDegree n
  let c := (-2 * Complex.I)⁻¹ ^ shiftedWeightedDegree n /
    (N : ℂ) ^ shiftedTotalMultiplicity n
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hc : c ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (inv_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)))
      (pow_ne_zero _ hN')
  let Q (m : Fin (D+1)) := Polynomial.C c⁻¹ * P m
  have hΦ (s : ℂ) : Proposal.finitePhi N s = normalizedFourierTrace N s :=
    funext (proposal_finitePhi_eq_normalizedFourierTrace N s)
  have hQ (s : ℂ) :
      c * (∑ m, (Q m).eval s * iteratedDeriv m.val (normalizedFourierTrace N s) t) =
      ∑ m, (P m).eval s * iteratedDeriv m.val (normalizedFourierTrace N s) t := by
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    simp only [Q, Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc,
      mul_inv_cancel₀ hc, one_mul]
  have hb : ((W : ℝ)-1)/2 < (W : ℝ) := by
    have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg _
    linarith
  have hin (S : ℕ) (hS : W ≤ S) :
      normalizedShiftedFourier n N (S : ℂ) t = ∑ m, (Q m).eval (S : ℂ) *
        iteratedDeriv m.val (normalizedFourierTrace N (S : ℂ)) t := by
    have hSb : (W : ℝ) ≤ S := by exact_mod_cast hS
    apply mul_left_cancel₀ hc
    rw [hQ, ← hΦ, ← hInteger S (hb.trans_le hSb),
      proposal_shiftedFiniteMoment_eq_normalizedShiftedFourier]
  intro s hs
  rw [proposal_shiftedFiniteMoment_eq_normalizedShiftedFourier, hΦ]
  change c * normalizedShiftedFourier n N s t = _
  rw [normalizedShiftedFourier_eq_derivativePolynomial_of_integer_tail
    n N D t Q hD W hb hin s hs, hQ]

/-- Evaluate the rank and time variables while retaining the polynomial
variable for the Hua–Pickrell parameter. -/
def specializeFiniteCoefficients (P : Proposal.FiniteCoefficients) (N : ℕ) (t : ℝ) :
    Polynomial ℂ :=
  P.eval₂ (Polynomial.mapRingHom (Polynomial.evalRingHom (N : ℂ))) (.C (t : ℂ))

@[simp] theorem eval_specializeFiniteCoefficients (P : Proposal.FiniteCoefficients)
    (N : ℕ) (t : ℝ) (s : ℂ) :
    (specializeFiniteCoefficients P N t).eval s = Proposal.evalFiniteCoefficients P N s t := by
  unfold specializeFiniteCoefficients Proposal.evalFiniteCoefficients
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.coe_mapRingHom,
    Polynomial.eval_map]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  change _ = (P.coeff a).eval₂ (Polynomial.evalRingHom (N : ℂ)) s
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum]

/-- Continue the identity for one fixed polynomial family, retaining this
family for coefficient extraction in the large-rank limit. -/
theorem finitePolynomialRepresentation_of_integer {l : ℕ} (n : Fin l → ℕ)
    (P : Fin (Proposal.maxDeriv n + 1) → Proposal.FiniteCoefficients)
    (hInt : ∀ (N S : ℕ), 0 < N → ((Proposal.weightedDegree n : ℝ)-1)/2 < S →
      ∀ t : ℝ, 0 < t →
        Proposal.shiftedFiniteMoment n N (S : ℂ) t =
          Proposal.differentialQuotient (Proposal.weightedDegree n) (Proposal.maxDeriv n)
            (fun m => Proposal.evalFiniteCoefficients (P m) N (S : ℂ))
            (Proposal.finitePhi N (S : ℂ)) t) :
    ∀ (N : ℕ) (s : ℂ), 0 < N → ((Proposal.weightedDegree n : ℝ)-1)/2 < s.re →
      (∀ t, Integrable (fun x => Proposal.shiftedObservable n t x * Proposal.weight N s x)) ∧
      Proposal.RepresentsFromRight (Proposal.shiftedFiniteMoment n N s)
        (Proposal.differentialQuotient (Proposal.weightedDegree n) (Proposal.maxDeriv n)
          (fun m => Proposal.evalFiniteCoefficients (P m) N s) (Proposal.finitePhi N s)) := by
  let W := Proposal.weightedDegree n
  let D := Proposal.maxDeriv n
  intro N s hN hs
  have hW : (W : ℝ) < 2*s.re+1 := by linarith
  refine ⟨fun t => ?_, proposal_shiftedFiniteMoment_representsFromRight n N s _ hW ?_⟩
  · rw [proposal_weight_eq_complexDensity]
    exact integrable_shiftedFourierMoment n N s hW t
  · intro t ht
    symm
    let Q (m : Fin (D+1)) :=
      Polynomial.C (((t : ℂ)^(W-1))⁻¹) * specializeFiniteCoefficients (P m) N t
    have hQ (z : ℂ) : (∑ m, (Q m).eval z * iteratedDeriv m.val (Proposal.finitePhi N z) t) =
        Proposal.differentialQuotient W D
          (fun m => Proposal.evalFiniteCoefficients (P m) N z) (Proposal.finitePhi N z) t := by
      simp only [Q, Proposal.differentialQuotient, Polynomial.eval_mul,
        Polynomial.eval_C, eval_specializeFiniteCoefficients,
        div_eq_mul_inv, mul_assoc]
      rw [← Finset.mul_sum, mul_comm]
    rw [← hQ s]
    exact proposal_shiftedFiniteMoment_eq_derivativePolynomial_of_integer
      n N D hN t Q (proposal_maxDeriv_le_weightedDegree n)
      (fun S hS => (hInt N S hN hS t ht).trans (hQ (S : ℂ)).symm) s hs


 
theorem theorem1_9_of_integer_partition_witnesses
    (h : ∀ (k : ℕ) (n : Fin (k-1) → ℕ), 2 ≤ k → 0 < Proposal.totalMultiplicity n →
      let W := Proposal.weightedDegree n
      let D := Proposal.maxDeriv n
      ∃ P : Fin (D+1) → Proposal.FiniteCoefficients,
        (∀ m, (P m).natDegree ≤ W-1) ∧
        (∀ m a, ((P m).coeff a).natDegree ≤ D) ∧
        (∀ m a b, (((P m).coeff a).coeff b).natDegree ≤ D) ∧
        ∀ (N S : ℕ), 0 < N → ((W : ℝ)-1)/2 < S → ∀ t : ℝ, 0 < t →
          Proposal.shiftedFiniteMoment n N (S : ℂ) t =
            Proposal.differentialQuotient W D
              (fun m => Proposal.evalFiniteCoefficients (P m) N (S : ℂ))
              (Proposal.finitePhi N (S : ℂ)) t) : Proposal.Theorem1_9 := by
  intro k n hk hn W D
  obtain ⟨P, htdeg, hsdeg, hNdeg, hInt⟩ := h k n hk hn
  refine ⟨P, htdeg, hsdeg, hNdeg, ?_⟩
  exact finitePolynomialRepresentation_of_integer n P hInt

end
end ExchangeableArrays
