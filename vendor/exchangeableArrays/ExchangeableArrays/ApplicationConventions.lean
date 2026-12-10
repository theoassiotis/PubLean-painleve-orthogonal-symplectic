import ExchangeableArrays.ApplicationStatements
import ExchangeableArrays.ComplexCauchyNormalizer
import ExchangeableArrays.HuaPickrellSpectralLimits
import ExchangeableArrays.NormalizedFourierIdentities

 

open CauchyMoments MeasureTheory
open scoped ENNReal

namespace ExchangeableArrays

noncomputable section

theorem proposal_q_eq_configurationQ (n : ℕ) (C : JointMoments.Configuration) :
    Proposal.q n C = configurationQ C n := rfl

theorem proposal_Y_eq_configurationNewton (n : ℕ) (C : JointMoments.Configuration) :
    Proposal.Y n C = newtonY (configurationQ C) n := rfl

theorem huaPickrellPowerSumsExist : Proposal.HuaPickrellPowerSumsExist := by
  intro s hs
  exact ae_huaPickrellConfiguration_powerSums_exist s (by linarith)

theorem proposal_weight_eq_complexDensity (N : ℕ) (s : ℂ) :
    Proposal.weight N s = complexCauchyDensityWeight N s := by
  funext x
  rw [Proposal.weight, complexCauchyDensityWeight,
    squaredVandermonde_eq_eigenvalueVandermonde_sq, Complex.ofReal_pow]

theorem finiteNormalization : Proposal.FiniteNormalization := by
  intro N s hs
  rw [proposal_weight_eq_complexDensity]
  exact complexCauchyNormalization N s hs

theorem proposal_finiteLaw_eq_generalizedCauchy (N : ℕ) (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) :
    Proposal.finiteLaw N s = generalizedCauchyEigenvalueMeasure s N hs := by
  unfold Proposal.finiteLaw generalizedCauchyEigenvalueMeasure
  congr 1
  funext x
  rw [proposal_weight_eq_complexDensity, complexCauchyDensityWeight_ofReal,
    Complex.ofReal_re, generalizedCauchyEigenvalueDensity_eq_weight_div]
  exact congrArg _ (congrArg (fun b => cauchyDensityWeight N s x / b)
    (complexCauchyNormalizer_re_eq_generalizedCauchyEigenvalueNormalizer N s hs))


theorem proposal_finitePhi_eq_normalizedFourierTrace (N : ℕ) (s : ℂ) (t : ℝ) :
    Proposal.finitePhi N s t = normalizedFourierTrace N s t := by
  rw [Proposal.finitePhi, Proposal.finiteExpectation, proposal_weight_eq_complexDensity]
  all_goals rfl

theorem proposal_shiftedFiniteMoment_eq_normalizedShiftedFourier {l : ℕ}
    (n : Fin l → ℕ) (N : ℕ) (s : ℂ) (t : ℝ) :
    Proposal.shiftedFiniteMoment n N s t =
      ((-2 * Complex.I)⁻¹ ^ shiftedWeightedDegree n / (N : ℂ) ^ shiftedTotalMultiplicity n) *
        normalizedShiftedFourier n N s t := by
  rw [Proposal.shiftedFiniteMoment, Proposal.finiteExpectation, proposal_weight_eq_complexDensity]
  all_goals rfl


 
theorem proposal_shiftedFiniteMoment_representsFromRight {l : ℕ}
    (n : Fin l → ℕ) (N : ℕ) (s : ℂ) (g : ℝ → ℂ)
    (hs : (Proposal.weightedDegree n : ℝ) < 2*s.re+1)
    (hg : ∀ t : ℝ, 0 < t → g t = Proposal.shiftedFiniteMoment n N s t) :
    Proposal.RepresentsFromRight (Proposal.shiftedFiniteMoment n N s) g := by
  refine ⟨hg, tendsto_from_right_of_eqOn ?_ hg⟩
  have hc : Continuous (Proposal.shiftedFiniteMoment n N s) := by
    rw [show Proposal.shiftedFiniteMoment n N s =
      (fun t => ((-2 * Complex.I)⁻¹ ^ shiftedWeightedDegree n /
        (N : ℂ) ^ shiftedTotalMultiplicity n) * normalizedShiftedFourier n N s t)
      from funext (proposal_shiftedFiniteMoment_eq_normalizedShiftedFourier n N s)]
    exact ((continuous_shiftedFourierMoment n N s hs).div_const _).const_mul _
  exact hc.continuousAt

end

end ExchangeableArrays
