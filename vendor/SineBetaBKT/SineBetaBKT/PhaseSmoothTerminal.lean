module

public import SineBetaBKT.CanonicalFlowDecay
public import SineBetaBKT.PhaseNonvanishing
public import SineBetaBKT.PhaseTiltDerivativeIdentity

/-! Narrow the smooth-flow input in Lemma 3.1. Its first derivative has the
paper's negative sign and inverse moments by the already checked first
variation. Compact-parameter nonvanishing follows on one event. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.PhaseJacobian SineBetaBKT.GaussianIBP

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable (families : ∀ a x θ : ℝ, Family P hB hC hBC a x θ)
variable {a : ℝ}

local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC
local notation "F" => canonicalTerminalPhase families a

/-- Assuming samplewise smoothness of the canonical terminal phase, the
actual first derivative has the checked sign and uniform inverse moments. -/
theorem terminal_deriv_sign_and_uniform_inverse_moments (ha : 0 < a)
    (hSmooth : ∀ x, 1 ≤ x → ∀ θ, ∀ᵐ w ∂P,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ell => F x θ ell w)) :
    (∀ p : FinitePhaseParameters, ∀ᵐ w ∂P, deriv (fun l => F p.1.val p.2.1 l w) p.2.2.val < 0) ∧
    UniformAbsMoments P (fun (p : FinitePhaseParameters) w =>
      (deriv (fun l => F p.1.val p.2.1 l w) p.2.2.val)⁻¹) := by
  let x := fun p : FinitePhaseParameters => p.1.val
  let θ := fun p : FinitePhaseParameters => p.2.1
  let l := fun p : FinitePhaseParameters => p.2.2.val
  let fam := fun p => families a (x p) (θ p)
  let X := fun p => (fam p).trajectory (l p)
  let hXa := fun p => (fam p).adapted (l p)
  let hXc := fun p => (fam p).continuous (l p)
  let C p := augmentedTiltCandidate continuousDrivers b ℱ ba bind (X p) (hXa p) (hXc p) a (l p) 1
  have hx (p : FinitePhaseParameters) : 1 ≤ x p := p.1.property
  have hell (p : FinitePhaseParameters) : |l p| ≤ 1 := abs_le.mpr p.2.2.property
  have heq p := (source_equation (fam p) (l p)).2
  have hcross := drivers_cross_increment_indep hBC
  have hjoint := drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC
  have hId (p : FinitePhaseParameters) : (fun w => deriv (fun l => F (x p) (θ p) l w) (l p)) =ᵐ[P] C p := by
    apply ae_deriv_eq_tiltCandidate_terminal (families a (x p)) (θ p) (l p) (F (x p) (θ p))
      (fun _ => EventuallyEq.rfl)
    filter_upwards [hSmooth (x p) (hx p) (θ p)] with w hw
    exact (hw.differentiable (by simp)) (l p)
  have hCmeas p : Measurable (C p) := by
    unfold C augmentedTiltCandidate
    exact (tiltCandidate_adapted continuousDrivers b ℱ ba bind _ _ _ a (l p)).stronglyMeasurable.measurable
  obtain ⟨d, ε, hd, hε, hSmall⟩ := exists_canonical_phaseOccupation_smallBall continuousDrivers b ℱ ba bind
    hcross hjoint ha x θ l hx hell X hXa hXc heq
  have hCsign (p : FinitePhaseParameters) : ∀ᵐ w ∂P, C p w < 0 := by
    have hpos := occupation_pos_ae_of_smallBall (by positivity : 0 < d^2/16) hε hSmall p
    have hsign := tiltCandidate_terminal_lt_zero_of_occupation continuousDrivers b ℱ ba bind
      (fun t w => X p t w 0) (fun t => (continuous_apply 0).comp_stronglyMeasurable (hXa p t))
      ((hXc p).mono fun _ h => (continuous_apply 0).comp h) a (l p)
    filter_upwards [hpos, hsign, phaseCompensator_occupation (X p) (hXc p)] with w hp hs ho
    change 0 < max 0 (phaseCompensator (X p) 1 w / 2) at hp
    rw [ho.1, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      max_eq_right (pathOccupation_nonneg _)] at hp
    exact hs hp
  refine ⟨fun p => ?_, ?_⟩
  · filter_upwards [hId p, hCsign p] with w he hs
    exact he.trans_lt hs
  have hm := uniform_augmentedTiltCandidate_terminal_inverse_moments continuousDrivers b ℱ ba bind hcross hjoint
    a ha x θ l hx hell X hXa hXc heq
  refine ⟨fun p => (hCmeas p).inv.aemeasurable.congr ((hId p).mono fun _ h => (congrArg Inv.inv h).symm), ?_⟩
  intro m
  obtain ⟨K, hK, hCK⟩ := hm m
  refine ⟨K, hK, fun p => ?_⟩
  have he : (fun w => |(deriv (fun l => F (x p) (θ p) l w) (l p))⁻¹|^m) =ᵐ[P]
      fun w => ((|C p w|)⁻¹)^m := (hId p).mono fun w h => by
    simpa only [abs_inv] using congrArg (fun z : ℝ => |z⁻¹|^m) h
  exact ⟨(hCK p).1.congr he.symm, (integral_congr_ae he).trans_le (hCK p).2⟩

/-- The stochastic regularity needed for the Fourier proof follows from a
smooth canonical version and its positive-order uniform moment bounds.
The inverse moments and common nonvanishing event are consequences. -/
theorem hasFinitePhaseFlowRegularity_of_smooth_and_positive_moments (ha : 0 < a)
    (hSmooth : ∀ x, 1 ≤ x → ∀ θ, ∀ᵐ w ∂P,
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun ell => F x θ ell w))
    (hMoments : ∀ k, UniformAbsMoments P (fun (p : FinitePhaseParameters) w =>
      iteratedDeriv (k + 1) (fun l => F p.1.val p.2.1 l w) p.2.2.val)) :
    HasFinitePhaseFlowRegularity P endpoint F := by
  obtain ⟨hSign, hInv⟩ := terminal_deriv_sign_and_uniform_inverse_moments families ha hSmooth
  have hNonvanishing (x : ℝ) (hx : 1 ≤ x) (θ : ℝ) :
      ∀ᵐ w ∂P, ∀ l ∈ Ioo (-1 : ℝ) 1, deriv (fun ell => F x θ ell w) l ≠ 0 := by
    let G (s : ℝ) (w : ContinuousPairPath) := deriv (fun ell => F x θ ell w) (2*s-1)
    let p (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : FinitePhaseParameters :=
      (⟨x, hx⟩, θ, ⟨2*s-1, by constructor <;> linarith [hs.1, hs.2]⟩)
    obtain ⟨C, hC, hm⟩ := hInv.bound 2
    have hG : ∀ᵐ w ∂P, ∀ s ∈ Icc (0 : ℝ) 1, G s w ≠ 0 := by
      apply PhaseNonvanishing.ae_nonvanishing_of_contDiff_inverse_second_moment G
        (fun s hs => (hSign (p s hs)).mono fun _ h => ne_of_lt h) C hC
      · intro s hs
        simpa only [abs_inv, G, p] using hm (p s hs)
      · filter_upwards [hSmooth x hx θ] with w hw
        have h2 : ContDiff ℝ (1+1) (fun ell => F x θ ell w) := hw.of_le (by simp)
        exact h2.deriv'.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
    filter_upwards [hG] with w hw l hl
    have hh := hw ((l+1)/2) ⟨by linarith [hl.1], by linarith [hl.2]⟩
    dsimp only [G] at hh
    rwa [show 2*((l+1)/2)-1 = l by ring] at hh
  refine hasFinitePhaseFlowRegularity_of_derivative_moments
    (fun x hx θ => (hSmooth x hx θ).and (hNonvanishing x hx θ)) hMoments ?_
  simpa only [iteratedDeriv_one] using hInv

end SineBetaBKT.CanonicalPhaseFamily
