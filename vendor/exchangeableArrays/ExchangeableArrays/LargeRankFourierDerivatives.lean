import ExchangeableArrays.ApplicationConventions
import ExchangeableArrays.FourierHankel
import DistinguishedPainleve.Section2Endpoint

/-! Large-rank convergence of the real Fourier derivatives in the paper's time convention. -/

open Filter MeasureTheory
open scoped Topology

namespace ExchangeableArrays

noncomputable section

/-- The Section 4 time `t` corresponds to the argument `-2*t` in the
normalized Hua–Pickrell characteristic function. -/
theorem proposal_finitePhi_eq_traceCharacteristic (n : ℕ) (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) :
    Proposal.finitePhi (n + 1) (s : ℂ) =
      fun t => JointMoments.normalizedTraceCharacteristic (n + 1) s (-2 * t) := by
  funext t
  rw [proposal_finitePhi_eq_normalizedFourierTrace,
    normalizedFourierTrace_eq_finiteCauchyHankel_ratio _ (Nat.succ_pos n) s t hs,
    JointMoments.normalizedTraceCharacteristic_eq_hankel_ratio s hs]

theorem proposal_limitPhi_eq_distinguishedPhi (s : ℝ) (hs : 0 ≤ s) :
    Proposal.limitPhi s hs =
      fun t => DistinguishedPainleve.phi s (by linarith) (-2 * t) := by
  funext t
  unfold Proposal.limitPhi DistinguishedPainleve.phi JointMoments.principalCharacteristic
  apply integral_congr_ae
  refine ae_of_all _ fun C => ?_
  change Complex.exp (-Complex.I * (t : ℂ) * (C.principalValue : ℂ)) =
    Complex.exp (Complex.I * (((-2 * t * C.principalValue / 2 : ℝ) : ℂ)))
  congr 1
  push_cast
  ring

/-- Every Fourier derivative in the strict moment range converges, including at time zero. -/
theorem tendsto_proposal_iteratedDeriv_finitePhi (s : ℝ) (hs : 0 ≤ s)
    (m : ℕ) (hm : (m : ℝ) < 2 * s + 1) (t : ℝ) :
    Tendsto (fun N : ℕ => iteratedDeriv m (Proposal.finitePhi N (s : ℂ)) t) atTop
      (𝓝 (iteratedDeriv m (Proposal.limitPhi s hs) t)) := by
  have hs' : -(1 / 2 : ℝ) < s := by linarith
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := DistinguishedPainleve.tendsto_iteratedDeriv_finitePhi_of_moment s hs' m hm (-2 * t)
  by_cases hm0 : m = 0
  · subst m
    simpa only [iteratedDeriv_zero, proposal_finitePhi_eq_traceCharacteristic _ s hs',
      proposal_limitPhi_eq_distinguishedPhi s hs] using h
  have hFinite (n : ℕ) : iteratedDeriv m (Proposal.finitePhi (n + 1) (s : ℂ)) t =
      (-2 : ℝ) ^ m • iteratedDeriv m (JointMoments.normalizedTraceCharacteristic (n + 1) s)
        (-2 * t) := by
    rw [proposal_finitePhi_eq_traceCharacteristic n s hs', iteratedDeriv_comp_const_smul
      (DistinguishedPainleve.contDiff_finitePhi_of_moment s hs' m hm0 hm n)]
  have hLimit : iteratedDeriv m (Proposal.limitPhi s hs) t =
      (-2 : ℝ) ^ m • iteratedDeriv m (DistinguishedPainleve.phi s hs') (-2 * t) := by
    rw [proposal_limitPhi_eq_distinguishedPhi s hs, iteratedDeriv_comp_const_smul
      (DistinguishedPainleve.contDiff_phi_of_moment s hs' m hm0 hm)]
  simp_rw [hFinite, hLimit]
  exact h.const_smul _

end

end ExchangeableArrays
