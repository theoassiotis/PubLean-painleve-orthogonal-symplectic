import ExchangeableArrays.FiniteSecondDerivativeHaar
import ExchangeableArrays.FinitePseudoJacobiCovariance

/-! The finite second-derivative Haar moment of Proposition 1.10. -/

open MeasureTheory

namespace ExchangeableArrays
noncomputable section

/-- The printed mixed Haar moment is integrable throughout the parameter range
of Proposition 1.10, including when its zeroth-derivative exponent is negative. -/
theorem integrable_haarZMoment_two_zero (N : ℕ) (s : ℝ) (hs : 1/2 < s) :
    Integrable (fun U : JointMoments.UnitaryMatrix N =>
      |iteratedDeriv 2 (Proposal.z U) 0|^2 * |Proposal.z U 0|^(2*(s-1)))
      (JointMoments.unitaryHaar N) := by
  cases N with
  | zero =>
    have hi := (integrable_haar_derivative_products_zero ![2,0] ![1,s-1]).1
    simp [Fin.prod_univ_two, Proposal.z] at hi ⊢
  | succ N =>
    exact (finiteSecondDerivativeMoment_transport (Nat.succ_pos N) s hs).1

/-- Proposition 1.10, with the zeroth Haar moment as its exact normalizer. -/
theorem proposition1_10 (N : ℕ) (s : ℝ) (hs : 1/2 < s) :
    Proposal.haarZMoment N ![2, 0] ![1, s-1] =
      Proposal.haarZMoment N (fun _ : Fin 1 => 0) (fun _ => s) / 16 *
        finiteSecondDerivativeFactor N s := by
  rw [haarZMoment_zero_eq_finiteGammaProduct N s (by linarith)]
  cases N with
  | zero =>
    rw [haarZMoment_two_zero_rank_zero]
    norm_num [finiteSecondDerivativeFactor]
  | succ n =>
    rw [haarZMoment_two_zero_eq_elementary_moments (Nat.succ_pos n) s hs,
      finiteSecondDerivativeFactor_eq_elementary (n+1) s hs]
    cases n with
    | zero =>
      have h (x : Fin 1 → ℝ) : rowElementary x 2 = 0 :=
        rowElementary_eq_zero_of_dimension_lt x (by decide)
      simp_rw [h]
      norm_num
    | succ n =>
      have hN : 2 ≤ n+1+1 := by omega
      rw [(finite_pseudoJacobi_elementary_two_mean (n+1+1) hN s hs).2,
        (finite_pseudoJacobi_elementary_two_square (n+1+1) hN s hs).2]

end
end ExchangeableArrays
