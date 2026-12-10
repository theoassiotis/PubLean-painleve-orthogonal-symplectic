module

public import SineBetaBKT.PhaseProjectiveAlgebra
public import SineBetaBKT.PhaseTiltJetEquation
public import MatrixBougerol.GeneralContinuousVectorIto

/-! Lift the actual canonical scalar phase to logarithmic polar coordinates.
This supplies a nonzero vector for the finite projective linearization. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.CappedBrownianShift
open SineBetaBKT.ItoParameterDifferentiation SineBetaBKT.PhaseHigherVariation
open SineBetaBKT.ExponentialIto SineBetaBKT.PhaseSampleJets
open MatrixBougerol.ContinuousMatrixItoProduct MatrixBougerol.GeneralContinuousVectorIto
open MatrixBougerol.LocalFiniteDriverItoSums MatrixBougerol.ContinuousLocalItoLinearity
open MatrixBougerol.FiniteLinearItoAssembly

namespace SineBetaBKT.PhaseProjective

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x θ : ℝ} (fam : Family P hB hC hBC a x θ) (l : ℝ)

local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "hind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC

private theorem continuous_plane_pair (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun y => (![f y, g y] : Plane)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> assumption

/-- The coefficients of the log radius depend only on the scalar phase. -/
def angleVector (s : ℝ) : Plane := ![0, s/2]

theorem angleVector_continuous : Continuous angleVector :=
  continuous_plane_pair _ _ continuous_const (continuous_id.div_const 2)

def radialDrift (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  logDrift a l 0 (angleVector (phasePath fam l t w)) 0

def radialNoise (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  logNoise (angleVector (phasePath fam l t w)) 0 j

theorem radialDrift_adapted : StronglyAdapted ℱ (radialDrift fam l) := by
  intro t
  have hf : Continuous (fun y : ℝ => ((0 : ℝ), angleVector y)) :=
    continuous_const.prodMk angleVector_continuous
  have hc : Continuous (fun y => logDrift a l 0 (angleVector y) 0) :=
    by simpa only [Function.comp_def] using (logDrift_continuous a l 0).comp hf
  change StronglyMeasurable[ℱ t] (fun w => logDrift a l 0 (angleVector (phasePath fam l t w)) 0)
  exact hc.comp_stronglyMeasurable (phasePath_adapted fam l t)

theorem radialDrift_continuous : ∀ᵐ w ∂P, Continuous (fun t => radialDrift fam l t w) := by
  filter_upwards [phasePath_continuous fam l] with w hw
  have hf : Continuous (fun y : ℝ => ((0 : ℝ), angleVector y)) :=
    continuous_const.prodMk angleVector_continuous
  exact ((logDrift_continuous a l 0).comp hf).comp hw

theorem radialNoise_adapted (j : Fin 2) : StronglyAdapted ℱ (radialNoise fam l j) :=
  fun t => ((logNoise_continuous 0 j).comp angleVector_continuous).comp_stronglyMeasurable
    (phasePath_adapted fam l t)

theorem radialNoise_continuous (j : Fin 2) : ∀ᵐ w ∂P, Continuous (fun t => radialNoise fam l j t w) :=
  (phasePath_continuous fam l).mono fun _ hw => (logNoise_continuous 0 j).comp (angleVector_continuous.comp hw)

def radialIto (j : Fin 2) : ℝ≥0 → ContinuousPairPath → ℝ :=
  continuousLocalIto (b j) ℱ (ba j) (hind j) (radialNoise fam l j)
    (radialNoise_adapted fam l j) (radialNoise_continuous fam l j)

/-- A log radius initially zero, obtained by integrating the actual adapted
phase coefficients on the same canonical Brownian pair. -/
def logRadius (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  adaptedTimePrimitive (radialDrift fam l) t w + ∑ j, radialIto fam l j t w

theorem logRadius_adapted : StronglyAdapted ℱ (logRadius fam l) := by
  intro t
  exact (adaptedTimePrimitive_stronglyAdapted ℱ _ (radialDrift_adapted fam l) t).add
    (Finset.stronglyMeasurable_fun_sum _ fun j _ =>
      (continuousLocalIto_spec (b j) ℱ (ba j) (hind j) _ (radialNoise_adapted fam l j)
        (radialNoise_continuous fam l j)).1 t)

theorem logRadius_continuous : ∀ᵐ w ∂P, Continuous (fun t => logRadius fam l t w) := by
  have hI j := (continuousLocalIto_spec (b j) ℱ (ba j) (hind j) _ (radialNoise_adapted fam l j)
    (radialNoise_continuous fam l j)).2.1
  filter_upwards [(adaptedTimePrimitive_spec P _ (radialDrift_continuous fam l)).2,
    ae_all_iff.mpr hI] with w hd hi
  exact hd.add (continuous_finsetSum _ fun j _ => hi j)

theorem logRadius_ae_initial : logRadius fam l 0 =ᵐ[P] 0 := by
  have h0 j := continuousLocalIto_zero_time (b j) ℱ (ba j) (hind j) _
    (radialNoise_adapted fam l j) (radialNoise_continuous fam l j)
  filter_upwards [ae_all_iff.mpr h0] with w hw
  simp [logRadius, radialIto, adaptedTimePrimitive_zero, hw]

theorem logRadius_residual : ∀ᵐ w ∂P, ∀ t,
    logRadius fam l t w - logRadius fam l 0 w -
      (∫ r in Ioc (0 : ℝ) (t : ℝ), radialDrift fam l r.toNNReal w) = ∑ j, radialIto fam l j t w := by
  filter_upwards [(adaptedTimePrimitive_spec P _ (radialDrift_continuous fam l)).1,
    logRadius_ae_initial fam l] with w hd h0
  intro t
  change logRadius fam l 0 w = 0 at h0
  rw [h0]
  unfold logRadius
  rw [hd t]
  ring

/-- The log radius and half angle, from a genuine scalar canonical
trajectory at fixed tilt. -/
def logPolarPath (t : ℝ≥0) (w : ContinuousPairPath) : Plane :=
  ![logRadius fam l t w, phasePath fam l t w / 2]

theorem logPolarPath_adapted : StronglyAdapted ℱ (logPolarPath fam l) := by
  intro t
  have hm : Measurable[ℱ t] (logPolarPath fam l t) := by
    let : MeasurableSpace ContinuousPairPath := ℱ t
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact (logRadius_adapted fam l t).measurable
    · exact ((continuous_id.div_const (2 : ℝ)).comp_stronglyMeasurable (phasePath_adapted fam l t)).measurable
  exact hm.stronglyMeasurable

theorem logPolarPath_continuous : ∀ᵐ w ∂P, Continuous (fun t => logPolarPath fam l t w) := by
  filter_upwards [logRadius_continuous fam l, phasePath_continuous fam l] with w hr hα
  apply continuous_pi
  intro i
  fin_cases i
  · exact hr
  · exact hα.div_const 2

theorem logPolarPath_ae_initial : ∀ᵐ w ∂P, logPolarPath fam l 0 w = ![0, θ/2] := by
  filter_upwards [logRadius_ae_initial fam l, fam.initial l] with w hr ha
  have hα : phasePath fam l 0 w = θ := by
    simpa only [phasePath, initial, ↓reduceIte] using congrFun ha 0
  funext i
  fin_cases i
  · exact hr
  · change phasePath fam l 0 w / 2 = θ / 2
    rw [hα]


def polarPathDrift (t : ℝ≥0) (w : ContinuousPairPath) : Plane :=
  logDrift a l (forcing a x (t : ℝ)) (logPolarPath fam l t w)

def polarPathNoise (i j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  logNoise (logPolarPath fam l t w) i j

theorem polarPathDrift_continuous (i : Fin 2) :
    ∀ᵐ w ∂P, Continuous (fun t => polarPathDrift fam l t w i) := by
  filter_upwards [logPolarPath_continuous fam l] with w hw
  have hp : Continuous (fun t : ℝ≥0 => (forcing a x (t : ℝ), logPolarPath fam l t w)) :=
    (continuous_forcing_elapsed a x).prodMk hw
  simpa only [Function.comp_def, polarPathDrift] using (logDrift_continuous a l i).comp hp

theorem polarPathNoise_adapted (i j : Fin 2) : StronglyAdapted ℱ (polarPathNoise fam l i j) :=
  fun t => (logNoise_continuous i j).comp_stronglyMeasurable (logPolarPath_adapted fam l t)

theorem polarPathNoise_continuous (i j : Fin 2) :
    ∀ᵐ w ∂P, Continuous (fun t => polarPathNoise fam l i j t w) :=
  (logPolarPath_continuous fam l).mono fun _ hw => (logNoise_continuous i j).comp hw

def polarPathIto (i j : Fin 2) : ℝ≥0 → ContinuousPairPath → ℝ :=
  continuousLocalIto (b j) ℱ (ba j) (hind j) (polarPathNoise fam l i j)
    (polarPathNoise_adapted fam l i j) (polarPathNoise_continuous fam l i j)

set_option maxHeartbeats 900000 in
theorem logPolarPath_equation (i : Fin 2) : ∀ᵐ w ∂P, ∀ T : ℝ≥0,
    logPolarPath fam l T w i - logPolarPath fam l 0 w i -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), polarPathDrift fam l r.toNNReal w i) =
      ∑ j, polarPathIto fam l i j T w := by
  fin_cases i
  · have hI (j : Fin 2) : polarPathIto fam l 0 j = radialIto fam l j := by
      apply continuousLocalIto_eq_of_integrand_eq
      funext t w
      simp [polarPathNoise, radialNoise, logNoise, logPolarPath, angleVector]
    filter_upwards [logRadius_residual fam l] with w hw T
    change logRadius fam l T w - logRadius fam l 0 w -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), radialDrift fam l r.toNNReal w) = ∑ j, polarPathIto fam l 0 j T w
    simp_rw [hI]
    exact hw T
  · let X := scalarPhaseData fam l
    have hI (j : Fin 2) : ∀ᵐ w ∂P, ∀ t, polarPathIto fam l 1 j t w =
        (1/2 : ℝ) * X.ito continuousDrivers b ba hind j t w := by
      have hK : polarPathNoise fam l 1 j = fun t w => (1/2 : ℝ) * X.noise j t w := by
        funext t w
        rw [polarPathNoise, logPolarPath, logNoise_angle]
        by_cases hj : j = 0 <;> simp [X, scalarPhaseData, noiseJet, parameterJets, cosJet, sinJet, hj] <;> ring
      have he := continuousLocalIto_eq_of_integrand_eq (b j) ℱ (ba j) (hind j)
        (polarPathNoise fam l 1 j) _ (polarPathNoise_adapted fam l 1 j)
        (fun t => (X.noise_adapted j t).const_mul (1/2 : ℝ))
        (polarPathNoise_continuous fam l 1 j)
        ((X.noise_continuous j).mono fun _ hc => hc.const_mul (1/2 : ℝ)) hK
      have hh := continuousLocalIto_const_mul (b j) ℱ (ba j) (hind j) (X.noise j)
        (X.noise_adapted j) (X.noise_continuous j) (1/2 : ℝ)
      filter_upwards [hh] with w hw t
      exact (congrFun (congrFun he t) w).trans (hw t)
    filter_upwards [scalarPhaseData_equation fam l, ae_all_iff.mpr hI] with w hw hj T
    have hd (r : ℝ) : polarPathDrift fam l r.toNNReal w 1 = (1/2 : ℝ) * X.drift r.toNNReal w := by
      rw [polarPathDrift, logPolarPath, logDrift_angle]
      simp [X, scalarPhaseData, driftJet, parameterJets, sinJet, noiseJet, cosJet]
      ring
    have he := hw T
    change phasePath fam l T w - phasePath fam l 0 w -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), X.drift r.toNNReal w) =
      ∑ j, X.ito continuousDrivers b ba hind j T w at he
    change phasePath fam l T w / 2 - phasePath fam l 0 w / 2 -
      (∫ r in Ioc (0 : ℝ) (T : ℝ), polarPathDrift fam l r.toNNReal w 1) = ∑ j, polarPathIto fam l 1 j T w
    simp_rw [hj, hd]
    rw [← Finset.mul_sum, integral_const_mul]
    linarith only [he]


/-- The two-dimensional projective vector is strictly nonzero pointwise. -/
def liftedPath (t : ℝ≥0) (w : ContinuousPairPath) : Plane := polar (logPolarPath fam l t w)

theorem liftedPath_ne_zero (t : ℝ≥0) (w : ContinuousPairPath) : liftedPath fam l t w ≠ 0 := by
  intro h
  have h0 : Real.exp (logRadius fam l t w) * Real.cos (phasePath fam l t w/2) = 0 := congrFun h 0
  have h1 : Real.exp (logRadius fam l t w) * Real.sin (phasePath fam l t w/2) = 0 := congrFun h 1
  have hp := Real.exp_ne_zero (logRadius fam l t w)
  have hc := (mul_eq_zero.mp h0).resolve_left hp
  have hs := (mul_eq_zero.mp h1).resolve_left hp
  simpa only [hs, hc, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, zero_ne_one] using
    Real.sin_sq_add_cos_sq (phasePath fam l t w/2)

theorem liftedPath_initial : ∀ᵐ w ∂P,
    liftedPath fam l 0 w = ![Real.cos (θ/2), Real.sin (θ/2)] := by
  filter_upwards [logPolarPath_ae_initial fam l] with w hw
  rw [liftedPath, hw]
  funext i
  fin_cases i <;> simp [polar]

theorem linearDrift_continuous (a l : ℝ) (i : Fin 2) :
    Continuous (fun p : ℝ × Plane => linearDrift a l p.1 p.2 i) := by
  fin_cases i <;> simp [linearDrift] <;> fun_prop

theorem linearNoise_continuous (i j : Fin 2) : Continuous (fun z => linearNoise z i j) := by
  by_cases h : i = j <;> simp only [linearNoise, h, ↓reduceIte]
  · exact continuous_apply 1
  · exact continuous_const

/-- Actual scalar data for each coordinate of the lifted linear equation. -/
def liftedData (i : Fin 2) : ScalarData P ℱ where
  state t w := liftedPath fam l t w i
  drift t w := linearDrift a l (forcing a x (t : ℝ)) (liftedPath fam l t w) i
  noise j t w := linearNoise (liftedPath fam l t w) i j
  state_adapted t := (polar_contDiff i).continuous.comp_stronglyMeasurable (logPolarPath_adapted fam l t)
  drift_adapted t := ((linearDrift_continuous a l i).comp
    (continuous_const.prodMk (continuous_pi fun j => (polar_contDiff j).continuous))).comp_stronglyMeasurable
      (logPolarPath_adapted fam l t)
  noise_adapted j t := ((linearNoise_continuous i j).comp
    (continuous_pi fun j => (polar_contDiff j).continuous)).comp_stronglyMeasurable (logPolarPath_adapted fam l t)
  state_continuous := (logPolarPath_continuous fam l).mono fun _ hw => (polar_contDiff i).continuous.comp hw
  drift_continuous := by
    filter_upwards [logPolarPath_continuous fam l] with w hw
    have hP : Continuous (fun t : ℝ≥0 => (forcing a x (t : ℝ), liftedPath fam l t w)) :=
      (continuous_forcing_elapsed a x).prodMk (continuous_pi fun j => (polar_contDiff j).continuous.comp hw)
    simpa only [Function.comp_def] using (linearDrift_continuous a l i).comp hP
  noise_continuous j := (logPolarPath_continuous fam l).mono fun _ hw => (linearNoise_continuous i j).comp
    (continuous_pi fun j => (polar_contDiff j).continuous.comp hw)

set_option maxHeartbeats 1500000 in
private theorem liftedData_ito_eq (i j : Fin 2) :
    ∀ᵐ w ∂P, ∀ T, (∑ k, partialIto (b j) ℱ (ba j) (hind j) (logPolarPath fam l)
      (logPolarPath_adapted fam l) (logPolarPath_continuous fam l) (polarPathNoise fam l k j)
      (polarPathNoise_adapted fam l k j) (polarPathNoise_continuous fam l k j)
      (fun z => polar z i) (polar_contDiff i) k T w) =
        (liftedData fam l i).ito continuousDrivers b ba hind j T w := by
  let F (k : Fin 2) t w := vectorPartial (fun z => polar z i) k (logPolarPath fam l t w)
  let K (k : Fin 2) t w := F k t w * polarPathNoise fam l k j t w
  have hFa (k : Fin 2) : StronglyAdapted ℱ (F k) := fun t =>
    (vectorPartial_continuous _ (polar_contDiff i) k).comp_stronglyMeasurable (logPolarPath_adapted fam l t)
  have hFc (k : Fin 2) : ∀ᵐ w ∂P, Continuous (fun t => F k t w) :=
    (logPolarPath_continuous fam l).mono fun _ hw => (vectorPartial_continuous _ (polar_contDiff i) k).comp hw
  have hKa (k : Fin 2) : StronglyAdapted ℱ (K k) := fun t =>
    (hFa k t).mul (polarPathNoise_adapted fam l k j t)
  have hKc (k : Fin 2) : ∀ᵐ w ∂P, Continuous (fun t => K k t w) :=
    ((hFc k).and (polarPathNoise_continuous fam l k j)).mono fun _ hw => hw.1.mul hw.2
  let c : Fin 2 → ℝ := fun _ => 1
  have hEq : MatrixBougerol.FiniteLinearItoAssembly.finiteLinearProcess c K = (liftedData fam l i).noise j := by
    funext t w
    simp only [MatrixBougerol.FiniteLinearItoAssembly.finiteLinearProcess, c, one_mul, K, F, polarPathNoise,
      liftedData, liftedPath]
    exact polar_ito_noise _ i j
  have hI := continuousLocalIto_finite_linear (b j) ℱ (ba j) (hind j) c K hKa hKc
  have he := continuousLocalIto_eq_of_integrand_eq (b j) ℱ (ba j) (hind j) _ _
    (finiteLinearProcess_adapted ℱ c K hKa) ((liftedData fam l i).noise_adapted j)
    (finiteLinearProcess_continuous c K hKc) ((liftedData fam l i).noise_continuous j) hEq
  filter_upwards [hI] with w hw T
  have h := (congrFun (congrFun he T) w).symm.trans (hw T)
  simp only [c, one_mul] at h
  exact h.symm


set_option maxHeartbeats 1500000 in
/-- On the original Brownian space, the lifted vector solves the actual
linear Itô equations, with the exact source trigonometric coefficients
accounted for by the polar map. -/
theorem liftedData_equation (i : Fin 2) :
    ScalarData.SatisfiesEquation continuousDrivers b ba hind (liftedData fam l i) := by
  let X := logPolarPath fam l
  let D := polarPathDrift fam l
  let K := polarPathNoise fam l
  let Y := liftedData fam l i
  let f := fun z => polar z i
  have hD (k : Fin 2) : ∀ᵐ w ∂P, ∀ s t,
      IntervalIntegrable (fun r : ℝ => D r.toNNReal w k) volume s t := by
    filter_upwards [polarPathDrift_continuous fam l k] with w hw s t
    exact (hw.comp continuous_real_toNNReal).intervalIntegrable s t
  have hX (k : Fin 2) (T : ℝ≥0) := (logPolarPath_equation fam l k).mono fun _ hw => hw T
  have hIto (T : ℝ≥0) := continuous_vector_ito_C2_fixedTime continuousDrivers b ℱ ba hind
    (drivers_cross_increment_indep hBC)
    (drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC)
    X D K (logPolarPath_adapted fam l) (logPolarPath_continuous fam l) hD
    (polarPathNoise_adapted fam l) (polarPathNoise_continuous fam l) hX f (polar_contDiff i) T
  have hEq (T : ℝ≥0) : Y.residual T =ᵐ[P] (fun w => ∑ j, Y.ito continuousDrivers b ba hind j T w) := by
    filter_upwards [hIto T, logPolarPath_continuous fam l, ae_all_iff.mpr (polarPathDrift_continuous fam l),
      ae_all_iff.mpr (liftedData_ito_eq fam l i)] with w hw hXc hDc hI
    let L (k : Fin 2) (r : ℝ) := vectorPartial f k (X r.toNNReal w) * D r.toNNReal w k
    let V (k j : Fin 2) (r : ℝ) := vectorSecondPartial f k j (X r.toNNReal w) *
      ∑ m, K k m r.toNNReal w * K j m r.toNNReal w
    have hDint (k : Fin 2) : IntegrableOn (L k) (Ioc (0 : ℝ) (T : ℝ)) :=
      (((vectorPartial_continuous f (polar_contDiff i) k).comp (hXc.comp continuous_real_toNNReal)).mul
        ((hDc k).comp continuous_real_toNNReal)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hKc (k j : Fin 2) : Continuous (fun r : ℝ => K k j r.toNNReal w) :=
      (logNoise_continuous k j).comp (hXc.comp continuous_real_toNNReal)
    have hVint (k j : Fin 2) : IntegrableOn (V k j) (Ioc (0 : ℝ) (T : ℝ)) :=
      (((vectorSecondPartial_continuous f (polar_contDiff i) k j).comp (hXc.comp continuous_real_toNNReal)).mul
        (continuous_finsetSum _ (fun m _ => (hKc k m).mul (hKc j m)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have heD : (∑ k, ∫ r in Ioc (0 : ℝ) (T : ℝ), L k r) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), Y.drift r.toNNReal w := by
      rw [← integral_finsetSum _ (fun k _ => hDint k)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      exact polar_ito_drift a l _ _ i
    have heV : (∑ k, ∑ j, ∫ r in Ioc (0 : ℝ) (T : ℝ), V k j r) = 0 := by
      simp_rw [← integral_finsetSum Finset.univ (fun j _ => hVint _ j)]
      rw [← integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun j _ => hVint k j))]
      have hz : (fun r : ℝ => ∑ k, ∑ j, V k j r) = 0 := by
        funext r
        exact polar_ito_hessian_zero _ i
      rw [hz]
      exact integral_zero _ _
    change Y.state T w - Y.state 0 w =
      (∑ k, ∑ j, partialIto (b j) ℱ (ba j) (hind j) X (logPolarPath_adapted fam l)
        (logPolarPath_continuous fam l) (K k j) (polarPathNoise_adapted fam l k j)
        (polarPathNoise_continuous fam l k j) f (polar_contDiff i) k T w) +
      (∑ k, ∫ r in Ioc (0 : ℝ) (T : ℝ), L k r) +
      (1/2 : ℝ) * ∑ k, ∑ j, ∫ r in Ioc (0 : ℝ) (T : ℝ), V k j r at hw
    rw [heD, heV, mul_zero, add_zero, Finset.sum_comm] at hw
    have hIeq : (∑ j, ∑ k, partialIto (b j) ℱ (ba j) (hind j) X (logPolarPath_adapted fam l)
        (logPolarPath_continuous fam l) (K k j) (polarPathNoise_adapted fam l k j)
        (polarPathNoise_continuous fam l k j) f (polar_contDiff i) k T w) =
        ∑ j, Y.ito continuousDrivers b ba hind j T w :=
      Finset.sum_congr rfl fun j _ => hI j T
    rw [hIeq] at hw
    change Y.state T w - Y.state 0 w - (∫ r in Ioc (0 : ℝ) (T : ℝ), Y.drift r.toNNReal w) =
      ∑ j, Y.ito continuousDrivers b ba hind j T w
    linarith only [hw]
  have hYc := Y.state_continuous
  have hIc (j : Fin 2) := (continuousLocalIto_spec (b j) ℱ (ba j) (hind j) _
    (Y.noise_adapted j) (Y.noise_continuous j)).2.1
  have hR : ∀ᵐ w ∂P, Continuous (fun t => Y.residual t w) := by
    filter_upwards [hYc, Y.drift_continuous] with w hw hd
    unfold ScalarData.residual
    have hi : Continuous (fun t : ℝ => ∫ r in (0 : ℝ)..t, Y.drift r.toNNReal w) :=
      intervalIntegral.continuous_primitive (fun s t =>
        (hd.comp continuous_real_toNNReal).intervalIntegrable s t) 0
    have ht : Continuous (fun t : ℝ≥0 => ∫ r in Ioc (0 : ℝ) (t : ℝ), Y.drift r.toNNReal w) := by
      convert hi.comp NNReal.continuous_coe using 1
      funext t
      exact (intervalIntegral.integral_of_le t.property).symm
    exact (hw.sub continuous_const).sub ht
  exact continuous_process_indistinguishable _ _ hR
    ((ae_all_iff.mpr hIc).mono fun _ hw => continuous_finsetSum _ fun j _ => hw j) hEq

end SineBetaBKT.PhaseProjective
