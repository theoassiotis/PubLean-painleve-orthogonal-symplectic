import ExchangeableArrays.HuaPickrellSecondMoments
import ExchangeableArrays.TwistedPseudoJacobiCovariance

/-! Corollary 1.6 for the actual Hua–Pickrell configuration. -/

open MeasureTheory

namespace ExchangeableArrays
noncomputable section

/-- The Gamma double sum, the twisted product, and both positive-probability
conclusions of Corollary 1.6. -/
theorem corollary1_6 (s : ℝ) (hs : 1/2 < s) (n : ℕ) :
    let μ := (Proposal.pointLaw s (by linarith : 0 ≤ s)).toMeasure
    (∫ C, |Proposal.Y n C|^2 ∂μ) = huaPickrellPrintedUntwistedMoment s n ∧
      (∫ C, ‖Proposal.twistedY n C‖^2 ∂μ) = huaPickrellPrintedTwistedMoment s n ∧
      0 < μ {C | 0 < ‖Proposal.twistedY n C‖} ∧ 0 < μ {C | 0 < |Proposal.Y n C|} := by
  have hs₀ : 0 ≤ s := by linarith
  let h n m := huaPickrell_twistedY_mixedSecondMoment s hs₀ hs n m
  exact huaPickrell_secondMoments_of_mixedCovariance hs
    (fun n m => (h n m).1) (fun n m => (h n m).2) n

end
end ExchangeableArrays
