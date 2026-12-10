module

public import SineBetaBKT.PhaseFirstVariation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Identifying the pathwise derivative of any smooth terminal version with
the concrete tilt variation. It suffices to have pointwise differentiability
at the tilt under consideration. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaBKT.CappedBrownianShift
open SineBetaBKT.PhaseJacobian

namespace SineBetaBKT.CanonicalPhaseFamily

/-- A pointwise derivative of a family of representatives agrees a.e. with
the derivative in `L²`. A common null set across the parameter is unnecessary
for this fixed-parameter identification. -/
theorem ae_deriv_eq_of_hasDerivAt_L2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (F : ℝ → Ω → ℝ) (hF : ∀ t, MemLp (F t) 2 P) (ell : ℝ) (U : Lp ℝ 2 P)
    (hL : HasDerivAt (fun t => (hF t).toLp (F t)) U ell)
    (hD : ∀ᵐ w ∂P, DifferentiableAt ℝ (fun t => F t w) ell) :
    (fun w => deriv (fun t => F t w) ell) =ᵐ[P] U := by
  let f := fun t => (hF t).toLp (F t)
  let Q := fun δ : ℝ => δ⁻¹ • (f (ell+δ) - f ell)
  have hq : Tendsto Q (𝓝[≠] (0 : ℝ)) (𝓝 U) := hL.tendsto_slope_zero
  obtain ⟨u, hu, hU⟩ := (tendstoInMeasure_of_tendsto_Lp hq).exists_seq_tendsto_ae'
  have he n : Q (u n) =ᵐ[P] fun w => (u n)⁻¹ * (F (ell+u n) w - F ell w) := by
    let d := f (ell+u n) - f ell
    filter_upwards [Lp.coeFn_smul (u n)⁻¹ d, Lp.coeFn_sub (f (ell+u n)) (f ell),
      MemLp.coeFn_toLp (hF (ell+u n)), MemLp.coeFn_toLp (hF ell)] with w hsm hsub hnew hold
    rw [show (Q (u n)) w = (u n)⁻¹ * d w from hsm]
    rw [show d w = f (ell+u n) w - f ell w from hsub, hnew, hold]
  filter_upwards [hD, hU, ae_all_iff.mpr he] with w hd hUw hew
  have hpoint := hd.hasDerivAt.tendsto_slope_zero.comp hu
  change Tendsto (fun n => (u n)⁻¹ * (F (ell+u n) w - F ell w)) atTop
    (𝓝 (deriv (fun t => F t w) ell)) at hpoint
  have hw : Tendsto (fun n => (u n)⁻¹ * (F (ell+u n) w - F ell w)) atTop (𝓝 (U w)) := by
    simpa only [hew] using hUw
  exact tendsto_nhds_unique hpoint hw

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (θ ell : ℝ)

local notation "α" => phasePath (families θ) ell
local notation "αa" => phasePath_adapted (families θ) ell
local notation "αc" => phasePath_continuous (families θ) ell
local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC

/-- The actual terminal phase is differentiable in `L²` at every tilt. -/
theorem hasDerivAt_terminalL2_tilt :
    HasDerivAt (terminalL2 (families θ)) (terminalEvaluationL2 (phaseVariationPathL2 families θ ell 0 1)) ell := by
  have h := hasDerivAt_terminalL2 families θ ell 0 1
  have hfun : (fun s : ℝ => terminalL2 (families (θ+s*0)) (ell+s*1)) =
      fun s => terminalL2 (families θ) (ell+s) := by
    funext s
    rw [mul_one]
    exact congrArg (fun t => terminalL2 (families t) (ell+s)) (show θ+s*0 = θ by ring)
  rw [hfun] at h
  have h' := HasDerivAt.comp_const_add (-ell) ell (by simpa only [neg_add_cancel] using h)
  simpa only [← add_assoc, add_neg_cancel, zero_add] using h'

theorem terminalEvaluationL2_phaseVariationPathL2_ae_eq (p q : ℝ) :
    terminalEvaluationL2 (phaseVariationPathL2 families θ ell p q) =ᵐ[P]
      phaseDirectionalVariation families θ ell p q 1 := by
  unfold terminalEvaluationL2
  let one : Icc (0 : ℝ≥0) 1 := ⟨1, by simp⟩
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := P) (ContinuousMap.evalCLM ℝ one)
    (phaseVariationPathL2 families θ ell p q), MemLp.coeFn_toLp (phaseVariationUnitPath_memLp families θ ell p q),
    phaseVariationUnitPath_ae_eq families θ ell p q] with w hEval hpath hvar
  rw [hEval]
  change (phaseVariationPathL2 families θ ell p q w) one = _
  rw [show phaseVariationPathL2 families θ ell p q w = phaseVariationUnitPath families θ ell p q w from hpath]
  exact hvar one

/-- The terminal derivative in any sample version agrees a.e. with the
inhomogeneous variation and hence has the integrating-factor formula. -/
theorem ae_deriv_eq_tiltCandidate_terminal (F : ℝ → ContinuousPairPath → ℝ)
    (hF : ∀ l, F l =ᵐ[P] terminal (families θ) l)
    (hd : ∀ᵐ w ∂P, DifferentiableAt ℝ (fun l => F l w) ell) :
    (fun w => deriv (fun l => F l w) ell) =ᵐ[P]
      tiltCandidate continuousDrivers b ℱ ba bind α αa αc a ell 1 := by
  have hMem l : MemLp (F l) 2 P := (memLp_terminal (families θ) l).ae_eq (hF l).symm
  have he : (fun l => (hMem l).toLp (F l)) = terminalL2 (families θ) := by
    funext l
    exact (hMem l).toLp_congr (memLp_terminal (families θ) l) (hF l)
  have h := ae_deriv_eq_of_hasDerivAt_L2 F hMem ell _ (by rw [he]; exact hasDerivAt_terminalL2_tilt families θ ell) hd
  refine h.trans ((terminalEvaluationL2_phaseVariationPathL2_ae_eq families θ ell 0 1).mono ?_)
  intro w hw
  simpa only [phaseDirectionalVariation, directionalCandidate, zero_mul, one_mul, zero_add] using hw

end SineBetaBKT.CanonicalPhaseFamily
