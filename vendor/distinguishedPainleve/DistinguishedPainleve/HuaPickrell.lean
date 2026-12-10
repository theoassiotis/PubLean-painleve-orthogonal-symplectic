import JointMoments.CharacteristicLimitRegularity
import JointMoments.ConfigurationLimit
import JointMoments.ScaledPainleveLimit

open Filter MeasureTheory Set
open scoped Topology

namespace DistinguishedPainleve

noncomputable section

/-- The law of the principal-value sum (1) for the corrected kernel in Definition 1.1. -/
def xLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s) : ProbabilityMeasure ℝ :=
  (JointMoments.huaPickrellConfiguration s hs).map JointMoments.Configuration.principalValue

/-- Equation (14), with the factor of one half in the Fourier variable. -/
def phi (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (t : ℝ) : ℂ :=
  JointMoments.principalCharacteristic (JointMoments.huaPickrellConfiguration s hs) t

/-- Equation (15). The positivity clause below justifies the real logarithm. -/
def tau (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (t : ℝ) : ℝ :=
  t * deriv (fun u => Real.log (phi s hs u).re) t

/-- Theorem 1.2, (14)–(17). Continuity and an actual derivative state the
endpoint assertions independently of Lean's conventions for totalized derivatives. -/
def Theorem1_2 : Prop :=
  ∀ (s : ℝ) (hs : -(1 / 2 : ℝ) < s),
    (∀ t : ℝ, (phi s hs t).im = 0 ∧ 0 < (phi s hs t).re) ∧
    (∀ t : ℝ, t ≠ 0 → AnalyticAt ℝ (tau s hs) t ∧
      JointMoments.SigmaPainleveIII s (tau s hs) t) ∧
    (0 < s → ContinuousAt (tau s hs) 0 ∧ tau s hs 0 = 0) ∧
    (1 / 2 < s → HasDerivAt (tau s hs) 0 0)

end

end DistinguishedPainleve
