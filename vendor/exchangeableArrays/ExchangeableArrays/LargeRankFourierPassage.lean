import ExchangeableArrays.LargeRankFourierCoefficients
import ExchangeableArrays.LargeRankFourierDerivatives
import ExchangeableArrays.LargeRankFourierMoments

/-! The large-rank passage from the finite identity to the representation in
Theorem 1.11. The finite induction supplies the polynomial family and the
time-degree bound for its coefficient at rank degree `D`. -/

open Filter Finset MeasureTheory Polynomial
open scoped Topology

namespace ExchangeableArrays

noncomputable section

private theorem differentialQuotient_div_rankPower {W D N : ℕ}
    (P : Fin (D + 1) → ℝ → ℂ) (F : ℝ → ℂ) (t : ℝ) :
    Proposal.differentialQuotient W D P F t / (N : ℂ)^D =
      Proposal.differentialQuotient W D (fun m t => P m t / (N : ℂ)^D) F t := by
  unfold Proposal.differentialQuotient
  rw [div_div, mul_comm ((t : ℂ)^(W-1)), ← div_div, sum_div]
  congr 1
  apply sum_congr rfl
  intro m _
  exact mul_div_right_comm _ _ _

/-- The finite differential identity implies the limiting one for the literal
coefficient of `N^D`, at every real parameter in the strict moment range. -/
theorem proposal_limitingMoment_of_finite_identity {l : ℕ} (n : Fin l → ℕ)
    (hn : 0 < Proposal.totalMultiplicity n)
    (P : Fin (Proposal.maxDeriv n + 1) → Proposal.FiniteCoefficients)
    (hNdeg : ∀ m a b, (((P m).coeff a).coeff b).natDegree ≤ Proposal.maxDeriv n)
    (s : ℝ) (hs : 0 ≤ s) (hW : (Proposal.weightedDegree n : ℝ) < 2*s+1)
    (hFinite : ∀ N : ℕ, 0 < N → ∀ t : ℝ, 0 < t →
      Proposal.differentialQuotient (Proposal.weightedDegree n) (Proposal.maxDeriv n)
        (fun m => Proposal.evalFiniteCoefficients (P m) N (s : ℂ)) (Proposal.finitePhi N (s : ℂ)) t =
          Proposal.shiftedFiniteMoment n N (s : ℂ) t) :
    (∀ t, Integrable (Proposal.limitObservable n t) (Proposal.pointLaw s hs).toMeasure) ∧
      Proposal.RepresentsFromRight (Proposal.limitingMoment n s hs)
        (Proposal.differentialQuotient (Proposal.weightedDegree n) (Proposal.maxDeriv n)
          (fun m t => (rankCoefficient (Proposal.maxDeriv n) (P m)).eval₂
            (Polynomial.evalRingHom (s : ℂ)) (t : ℂ)) (Proposal.limitPhi s hs)) := by
  refine ⟨fun t => (tendsto_proposal_shiftedFiniteMoment_div_power n hn s hs hW t).1, ?_⟩
  apply proposal_limitingMoment_representsFromRight n hn s hs hW
  intro t ht
  let W := Proposal.weightedDegree n
  let D := Proposal.maxDeriv n
  let q (m : Fin (D+1)) :=
    (rankCoefficient D (P m)).eval₂ (Polynomial.evalRingHom (s : ℂ)) (t : ℂ)
  let r (m : Fin (D+1)) (N : ℕ) := Proposal.evalFiniteCoefficients (P m) N (s : ℂ) t / (N : ℂ)^D
  have hD : D ≤ W := by
    have h := proposal_weightedDegree_eq_maxDeriv_add_totalMultiplicity n
    change D ≤ Proposal.weightedDegree n
    rw [h]
    exact Nat.le_add_right _ _
  have hDer (m : Fin (D+1)) : (m.val : ℝ) < 2*s+1 :=
    lt_of_le_of_lt (by exact_mod_cast (Nat.le_of_lt_succ m.isLt).trans hD) hW
  have hTerm (m : Fin (D+1)) :
      Tendsto (fun N : ℕ => r m N * iteratedDeriv m.val (Proposal.finitePhi N (s : ℂ)) t) atTop
        (𝓝 (q m * iteratedDeriv m.val (Proposal.limitPhi s hs) t)) :=
    (tendsto_evalFiniteCoefficients_div_rankPower (P m) D (hNdeg m) (s : ℂ) t).mul
      (tendsto_proposal_iteratedDeriv_finitePhi s hs m.val (hDer m) t)
  have hDiff := (tendsto_finsetSum Finset.univ (fun m _ => hTerm m)).div_const ((t : ℂ)^(W-1))
  apply tendsto_nhds_unique hDiff
  refine (tendsto_proposal_shiftedFiniteMoment_div_power n hn s hs hW t).2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [← hFinite N hN t ht, differentialQuotient_div_rankPower]
  rfl



 
theorem theorem1_11_of_finite_polynomial_witnesses
    (hFinite : ∀ (k : ℕ) (n : Fin (k-1) → ℕ), 2 ≤ k → 0 < Proposal.totalMultiplicity n →
      let W := Proposal.weightedDegree n
      let D := Proposal.maxDeriv n
      ∃ P : Fin (D+1) → Proposal.FiniteCoefficients,
        (∀ m, (P m).natDegree ≤ W-1) ∧
        (∀ m a, ((P m).coeff a).natDegree ≤ D) ∧
        (∀ m a b, (((P m).coeff a).coeff b).natDegree ≤ D) ∧
        (∀ m, (rankCoefficient D (P m)).natDegree ≤ D-1) ∧
        ∀ (N : ℕ) (s : ℂ), 0 < N → ((W : ℝ)-1)/2 < s.re →
          (∀ t, Integrable (fun x => Proposal.shiftedObservable n t x * Proposal.weight N s x)) ∧
          Proposal.RepresentsFromRight (Proposal.shiftedFiniteMoment n N s)
            (Proposal.differentialQuotient W D (fun m => Proposal.evalFiniteCoefficients (P m) N s)
              (Proposal.finitePhi N s))) : Proposal.Theorem1_11 := by
  intro k n hk hn W D
  obtain ⟨P, _, hSDeg, hNDeg, hLead, hId⟩ := hFinite k n hk hn
  refine ⟨fun m => rankCoefficient D (P m), hLead, ?_, ?_⟩
  · intro m a
    exact (rankCoefficient_coeff_natDegree_le D a (P m)).trans (hSDeg m a)
  intro s hW hs
  refine proposal_limitingMoment_of_finite_identity n hn P hNDeg s hs (by linarith) ?_
  intro N hN t ht
  have h := (hId N (s : ℂ) hN (by simpa only [Complex.ofReal_re] using hW)).2.1
  exact h t ht

end

end ExchangeableArrays
