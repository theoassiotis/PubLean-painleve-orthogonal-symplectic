module

public import SineBetaBKT.PhaseSampleJets
public import SineBetaBKT.PhaseDifferenceQuotient

/-! All the differentiated Itô equations of Lemma 3.1 from a smooth sample
version of the actual phase. Their common linear coefficients and lower-order
forcing are identified by the checked parameter jet algebra. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.PhaseHigherVariation SineBetaBKT.PhaseSampleJets SineBetaBKT.ItoParameterDifferentiation
open MatrixBougerol.ContinuousMatrixItoProduct

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x θ : ℝ} (fam : Family P hB hC hBC a x θ)

local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC
local notation "α" => phasePath fam
local notation "U" => parameterJets α

theorem measurable_jetCoordinates (l : ℝ) (t : ℝ≥0) :
    Measurable[ℱ t] (fun w n => U n l t w) := by
  let : MeasurableSpace ContinuousPairPath := ℱ t
  exact measurable_pi_iff.mpr fun n => (parameterJets_adapted α ℱ (phasePath_adapted fam) n l t).measurable

theorem continuous_forcing_elapsed (a x : ℝ) : Continuous (fun t : ℝ≥0 => forcing a x (t : ℝ)) :=
  (lipschitz_forcing a x).continuous.comp NNReal.continuous_coe

/-- The scalar coordinate of the actual canonical phase, using the elapsed
clock in the drift. It requires no parameter-smooth version. -/
def scalarPhaseData (l : ℝ) : ScalarData P ℱ where
  state := α l
  drift t w := driftJet a (forcing a x (t : ℝ)) l (fun k => U k l t w) 0
  noise j t w := noiseJet j (fun k => U k l t w) 0
  state_adapted := phasePath_adapted fam l
  state_continuous := phasePath_continuous fam l
  drift_adapted t := ((continuous_driftJet a 0).measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_jetCoordinates fam l t)))).stronglyMeasurable
  noise_adapted j t := ((continuous_noiseJet j 0).measurable.comp
    (measurable_jetCoordinates fam l t)).stronglyMeasurable
  drift_continuous := by
    filter_upwards [phasePath_continuous fam l] with w h
    change Continuous (fun t : ℝ≥0 => forcing a x (t : ℝ) - a * Real.sin (α l t w) +
      l * (Real.cos (α l t w) - 1))
    exact ((continuous_forcing_elapsed a x).sub ((Real.continuous_sin.comp h).const_mul a)).add
      (((Real.continuous_cos.comp h).sub continuous_const).const_mul l)
  noise_continuous j := by
    filter_upwards [phasePath_continuous fam l] with w h
    by_cases hj : j = 0
    · simpa only [noiseJet, hj, ↓reduceIte, cosJet, parameterJets, Function.comp_def] using
        ((Real.continuous_cos.comp h).fun_sub (continuous_const : Continuous fun _ : ℝ≥0 => (1 : ℝ)))
    · simpa only [noiseJet, hj, ↓reduceIte, sinJet, parameterJets, Function.comp_def, sub_zero] using
        Real.continuous_sin.comp h

variable (hS : HasSmoothSampleParameters P (phasePath fam))

set_option maxHeartbeats 1000000 in
/-- At order zero these are exactly the actual finite phase coordinate and
its canonical coefficients. At positive orders the definition uses the
triangular drift and noise jets. -/
def tiltJetData (n : ℕ) (l : ℝ) : ScalarData P ℱ where
  state := U n l
  drift t w := driftJet a (forcing a x (t : ℝ)) l (fun k => U k l t w) n
  noise j t w := noiseJet j (fun k => U k l t w) n
  state_adapted := parameterJets_adapted α ℱ (phasePath_adapted fam) n l
  state_continuous := parameterJets_continuous hS n l
  drift_adapted t := ((continuous_driftJet a n).measurable.comp
    (measurable_const.prodMk (measurable_const.prodMk (measurable_jetCoordinates fam l t)))).stronglyMeasurable
  noise_adapted j t := ((continuous_noiseJet j n).measurable.comp
    (measurable_jetCoordinates fam l t)).stronglyMeasurable
  drift_continuous := by
    filter_upwards [parameterJets_jointContinuous hS] with w hc
    have h : Continuous (fun (t : ℝ≥0) (k : ℕ) => U k l t w) :=
      continuous_pi fun k => (hc k).comp (continuous_const.prodMk continuous_id)
    exact (continuous_driftJet a n).comp ((continuous_forcing_elapsed a x).prodMk
      (continuous_const.prodMk h))
  noise_continuous j := by
    filter_upwards [parameterJets_jointContinuous hS] with w hc
    have h : Continuous (fun (t : ℝ≥0) (k : ℕ) => U k l t w) :=
      continuous_pi fun k => (hc k).comp (continuous_const.prodMk continuous_id)
    exact (continuous_noiseJet j n).comp h

private theorem tiltJetData_drift_isParameterDerivative (n : ℕ) :
    IsParameterDerivative P (fun l => (tiltJetData fam hS n l).drift) (fun l => (tiltJetData fam hS (n+1) l).drift) := by
  filter_upwards [ae_all_iff.mpr (parameterJets_isParameterDerivative hS), parameterJets_jointContinuous hS] with w hJet hc
  refine ⟨fun l t => hasDerivAt_driftJet (fun k => (hJet k).1 l t) a (forcing a x (t : ℝ)) n, ?_⟩
  exact (continuous_driftJet a (n+1)).comp
    (f := fun p : ℝ × ℝ≥0 => (forcing a x (p.2 : ℝ), p.1, fun k => U k p.1 p.2 w))
    (((continuous_forcing_elapsed a x).comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_pi fun k => hc k)))

private theorem tiltJetData_noise_isParameterDerivative (n : ℕ) (j : Fin 2) :
    IsParameterDerivative P (fun l => (tiltJetData fam hS n l).noise j) (fun l => (tiltJetData fam hS (n+1) l).noise j) := by
  filter_upwards [ae_all_iff.mpr (parameterJets_isParameterDerivative hS), parameterJets_jointContinuous hS] with w hJet hc
  exact ⟨fun l t => hasDerivAt_noiseJet (fun k => (hJet k).1 l t) n j,
    (continuous_noiseJet j (n+1)).comp (continuous_pi fun k => hc k)⟩

theorem scalarPhaseData_equation (l : ℝ) :
    ScalarData.SatisfiesEquation continuousDrivers b ba bind (scalarPhaseData fam l) := by
  let Y := fam.trajectory l
  let X := scalarPhaseData fam l
  have hK (j : Fin 2) : X.noise j = fun t w => diffusion (Y t w) 0 j := by
    funext t w
    simp [X, scalarPhaseData, parameterJets, noiseJet, sinJet, cosJet, diffusion, phasePath, Y]
  have hIto (j : Fin 2) : X.ito continuousDrivers b ba bind j =
      phaseIto continuousDrivers b ℱ ba bind Y (fam.adapted l) (fam.continuous l) 0 j := by
    exact continuousLocalIto_eq_of_integrand_eq (b j) ℱ (ba j) (bind j) _ _
      (X.noise_adapted j)
      (fun t => (lipschitz_diffusion 0 j).continuous.comp_stronglyMeasurable (fam.adapted l t))
      (X.noise_continuous j)
      ((fam.continuous l).mono fun _ hc => (lipschitz_diffusion 0 j).continuous.comp hc) (hK j)
  filter_upwards [fam.equation l, trajectory_clock fam l] with w hE hclock
  intro T
  change X.residual T w = ∑ j, X.ito continuousDrivers b ba bind j T w
  simp_rw [hIto]
  have hD : (∫ r in Ioc (0 : ℝ) (T : ℝ), X.drift r.toNNReal w) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x l (Y r.toNNReal w) 0 := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    have hcl : Y r.toNNReal w 1 = (r.toNNReal : ℝ) := hclock _
    change driftJet a _ l _ 0 = _
    rw [driftJet]
    simp only [noiseJet, sinJet, cosJet, ↓reduceIte, drift, hcl, Y, parameterJets, phasePath]
  change Y T w 0 - Y 0 w 0 - (∫ r in Ioc (0 : ℝ) (T : ℝ), X.drift r.toNNReal w) = _
  rw [hD]
  exact hE T 0

/-- Once the actual phase has a smooth sample version, every positive-order
tilt variation obeys the differentiated canonical equation and starts at
zero. The stochastic integrals are on the original Brownian basis. -/
theorem tiltJetData_equation : ∀ n l,
    ScalarData.SatisfiesEquation continuousDrivers b ba bind (tiltJetData fam hS n l) := by
  intro n
  induction n with
  | zero => exact scalarPhaseData_equation fam
  | succ n ih =>
    intro l
    exact ScalarData.differentiate_equation _ _ _ _ (tiltJetData fam hS n) (tiltJetData fam hS (n+1)) l ih
      (parameterJets_isParameterDerivative hS n)
      (tiltJetData_drift_isParameterDerivative fam hS n)
      (tiltJetData_noise_isParameterDerivative fam hS n)

theorem tiltJetData_initial_succ : ∀ᵐ w ∂P, ∀ n l, (tiltJetData fam hS (n+1) l).state 0 w = 0 :=
  parameterJets_ae_initial_succ hS θ (fun l => (fam.initial l).mono fun _ h => by
    simpa [phasePath, initial] using congrFun h 0)

end SineBetaBKT.CanonicalPhaseFamily
