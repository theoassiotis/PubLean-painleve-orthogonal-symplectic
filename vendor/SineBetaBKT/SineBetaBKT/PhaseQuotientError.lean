module

public import SineBetaBKT.PhaseDirectionalVariation
public import SineBetaBKT.PhaseQuotientLinearization

/-! Exact canonical equation for the error of the first variation. Its
initial value is zero, and its inhomogeneous coefficients are the
linearization remainders of the actual common-driver difference. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaBKT.CappedBrownianShift
open SineBetaBKT.PhaseJacobian MatrixBougerol.FiniteDriverDifferenceEnergy

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (θ ell p q : ℝ)

local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC
local notation "α" => phasePath (families θ) ell
local notation "αa" => phasePath_adapted (families θ) ell
local notation "αc" => phasePath_continuous (families θ) ell

/-- Concrete variation about the canonical phase driven by the same sample. -/
abbrev phaseDirectionalVariation : ℝ≥0 → ContinuousPairPath → ℝ :=
  directionalCandidate continuousDrivers b ℱ ba bind α αa αc a ell p q

local notation "V" => phaseDirectionalVariation families θ ell p q
local notation "D₀" => fun t w => variationRate families θ ell t w * V t w + q * variationSource families θ ell t w
local notation "K₀" => directionalCandidateDiffusion continuousDrivers b ℱ ba bind α αa αc a ell p q

variable (δ : ℝ)

local notation "Q" => directionalQuotient families θ ell δ p q
local notation "D₁" => directionalQuotientDrift families θ ell δ p q
local notation "K₁" => directionalQuotientNoise families θ ell δ p q

/-- Error of the directional difference quotient. -/
def phaseVariationError (t : ℝ≥0) (w : ContinuousPairPath) : ℝ := Q t w - V t w

/-- Actual drift of the error from subtracting the two equations. -/
def phaseVariationErrorDrift (t : ℝ≥0) (w : ContinuousPairPath) : ℝ := D₁ t w - D₀ t w

/-- Actual diffusion of the error from subtracting the two equations. -/
def phaseVariationErrorDiffusion (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) : ℝ := K₁ j t w - K₀ j t w

theorem phaseVariationError_adapted : StronglyAdapted ℱ (phaseVariationError families θ ell p q δ) :=
  fun t => (directionalQuotient_adapted families θ ell δ p q t).sub
    (directionalCandidate_adapted continuousDrivers b ℱ ba bind α αa αc a ell p q t)

theorem phaseVariationError_continuous : ∀ᵐ w ∂P, Continuous (fun t => phaseVariationError families θ ell p q δ t w) :=
  ((directionalQuotient_continuous families θ ell δ p q).and
    (directionalCandidate_continuous continuousDrivers b ℱ ba bind α αa αc a ell p q)).mono
      fun _ h => h.1.sub h.2

theorem phaseVariationErrorDrift_adapted : StronglyAdapted ℱ (phaseVariationErrorDrift families θ ell p q δ) :=
  fun t => (directionalQuotientDrift_adapted families θ ell δ p q t).sub
    (((variationRate_adapted families θ ell t).mul
      (directionalCandidate_adapted continuousDrivers b ℱ ba bind α αa αc a ell p q t)).add
        ((variationSource_adapted families θ ell t).const_mul q))

theorem phaseVariationErrorDrift_continuous : ∀ᵐ w ∂P,
    Continuous (fun t => phaseVariationErrorDrift families θ ell p q δ t w) := by
  filter_upwards [directionalQuotientDrift_continuous families θ ell δ p q, variationRate_continuous families θ ell,
    directionalCandidate_continuous continuousDrivers b ℱ ba bind α αa αc a ell p q,
    variationSource_continuous families θ ell] with w hD hA hV hF
  exact hD.sub ((hA.mul hV).add (hF.const_mul q))

theorem phaseVariationErrorDiffusion_adapted (j : Fin 2) :
    StronglyAdapted ℱ (phaseVariationErrorDiffusion families θ ell p q δ j) :=
  fun t => (directionalQuotientNoise_adapted families θ ell δ p q j t).sub
    (directionalCandidateDiffusion_adapted continuousDrivers b ℱ ba bind α αa αc a ell p q j t)

theorem phaseVariationErrorDiffusion_continuous (j : Fin 2) : ∀ᵐ w ∂P,
    Continuous (fun t => phaseVariationErrorDiffusion families θ ell p q δ j t w) :=
  ((directionalQuotientNoise_continuous families θ ell δ p q j).and
    (directionalCandidateDiffusion_continuous continuousDrivers b ℱ ba bind α αa αc a ell p q j)).mono
      fun _ h => h.1.sub h.2

theorem phaseVariationErrorDrift_eq (t : ℝ≥0) (w : ContinuousPairPath) :
    phaseVariationErrorDrift families θ ell p q δ t w =
      variationRate families θ ell t w * phaseVariationError families θ ell p q δ t w +
        quotientDriftError families θ ell δ p q t w := by
  simp only [phaseVariationErrorDrift, phaseVariationError, quotientDriftError]
  ring

theorem phaseVariationErrorDiffusion_eq (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) :
    phaseVariationErrorDiffusion families θ ell p q δ j t w =
      noise α j t w * phaseVariationError families θ ell p q δ t w +
        quotientNoiseError families θ ell δ p q j t w := by
  simp only [phaseVariationErrorDiffusion, directionalCandidateDiffusion, phaseVariationError, quotientNoiseError]
  ring

theorem phaseVariationError_eq_zero_at_zero (hδ : δ ≠ 0) :
    ∀ᵐ w ∂P, phaseVariationError families θ ell p q δ 0 w = 0 := by
  filter_upwards [(families θ).initial ell, (families (θ + δ*p)).initial (ell + δ*q),
    candidate_initial_one continuousDrivers b ℱ ba bind α αa αc a ell] with w h₀ h₁ hJ
  have ha₀ : α 0 w = θ := by simpa [phasePath, SineBetaPhaseFinite.initial] using congrFun h₀ 0
  have ha₁ : phasePath (families (θ + δ*p)) (ell + δ*q) 0 w = θ + δ*p := by
    simpa [phasePath, SineBetaPhaseFinite.initial] using congrFun h₁ 0
  have hL := congrFun (tiltCandidate_zero continuousDrivers b ℱ ba bind α αa αc a ell) w
  simp only [phaseVariationError, directionalQuotient, phaseDirectionalVariation, directionalCandidate,
    ha₀, ha₁, NNReal.coe_zero, hJ, hL, Pi.zero_apply, mul_one, mul_zero, add_zero]
  field_simp
  ring

/-- Exact canonical equation for the difference between the actual quotient
and the concrete variation, at all elapsed times on one event. -/
theorem phaseVariationError_equation (hδ : δ ≠ 0) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      phaseVariationError families θ ell p q δ T w - phaseVariationError families θ ell p q δ 0 w -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), phaseVariationErrorDrift families θ ell p q δ r.toNNReal w) =
        ∑ j : Fin 2, continuousLocalIto (b j) ℱ (ba j) (bind j)
          (phaseVariationErrorDiffusion families θ ell p q δ j)
          (phaseVariationErrorDiffusion_adapted families θ ell p q δ j)
          (phaseVariationErrorDiffusion_continuous families θ ell p q δ j) T w := by
  have hdiff j := continuousLocalIto_sub (b j) ℱ (ba j) (bind j) (K₁ j) (K₀ j)
    (directionalQuotientNoise_adapted families θ ell δ p q j)
    (directionalCandidateDiffusion_adapted continuousDrivers b ℱ ba bind α αa αc a ell p q j)
    (directionalQuotientNoise_continuous families θ ell δ p q j)
    (directionalCandidateDiffusion_continuous continuousDrivers b ℱ ba bind α αa αc a ell p q j)
  filter_upwards [directionalQuotient_equation families θ ell δ p q hδ,
    directionalCandidate_equation continuousDrivers b ℱ ba bind α αa αc a ell p q
      (drivers_cross_increment_indep hBC)
      (drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC),
    phaseVariationError_eq_zero_at_zero families θ ell p q δ hδ,
    directionalQuotientDrift_continuous families θ ell δ p q, variationRate_continuous families θ ell,
    variationSource_continuous families θ ell,
    directionalCandidate_continuous continuousDrivers b ℱ ba bind α αa αc a ell p q, ae_all_iff.mpr hdiff]
    with w hQ hV hinit hD hA hF hVc hK
  intro T
  have hD₁ : IntegrableOn (fun r : ℝ => D₁ r.toNNReal w) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((hD.comp continuous_real_toNNReal).intervalIntegrable 0 T)
  have hD₀ : IntegrableOn (fun r : ℝ => D₀ r.toNNReal w) (Ioc 0 (T : ℝ)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
      ((((hA.mul hVc).add (hF.const_mul q)).comp continuous_real_toNNReal).intervalIntegrable 0 T)
  rw [hinit, sub_zero, phaseVariationError]
  change (Q T w - V T w) - (∫ r in Ioc (0 : ℝ) (T : ℝ), D₁ r.toNNReal w - D₀ r.toNNReal w) = _
  have hVe : V T w = p + (∫ r in Ioc (0 : ℝ) (T : ℝ), D₀ r.toNNReal w) +
      ∑ j : Fin 2, continuousLocalIto (b j) ℱ (ba j) (bind j) (K₀ j)
        (directionalCandidateDiffusion_adapted continuousDrivers b ℱ ba bind α αa αc a ell p q j)
        (directionalCandidateDiffusion_continuous continuousDrivers b ℱ ba bind α αa αc a ell p q j) T w := hV T
  rw [integral_sub hD₁ hD₀, hQ T, hVe]
  have hS : (∑ j : Fin 2, continuousLocalIto (b j) ℱ (ba j) (bind j)
      (phaseVariationErrorDiffusion families θ ell p q δ j)
      (phaseVariationErrorDiffusion_adapted families θ ell p q δ j)
      (phaseVariationErrorDiffusion_continuous families θ ell p q δ j) T w) =
      ∑ j : Fin 2, (_ - _) := Finset.sum_congr rfl (fun j _ => hK j T)
  rw [hS, Finset.sum_sub_distrib]
  ring

end SineBetaBKT.CanonicalPhaseFamily
