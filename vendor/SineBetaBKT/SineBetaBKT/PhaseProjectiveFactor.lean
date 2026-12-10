module

public import SineBetaBKT.PhaseProjectiveLift
public import SineBetaBKT.PhaseProjectiveNoise

/-! The triangular Brownian factor removes the linear stochastic terms,
leaving an affine-in-tilt random ordinary differential equation. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.CappedBrownianShift
open SineBetaBKT.ItoParameterDifferentiation
open MatrixBougerol.ContinuousLocalItoLocality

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
local notation "bcross" => drivers_cross_increment_indep hBC
local notation "bjoint" => drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC
local notation "A" => liftedData fam l 0
local notation "B" => liftedData fam l 1
local notation "X" => triangularX hB hC hBC
local notation "Y" => triangularY hB hC hBC
local notation "D" => triangularD hB hC hBC

/-- The transformed second coordinate is D times the lifted second
coordinate, where D is the inverse diagonal Brownian factor. -/
def secondTransformed : ScalarData P ℱ := (D).product B

theorem secondTransformed_drift (t : ℝ≥0) (w : ContinuousPairPath) :
    (secondTransformed fam l).drift t w = (D).state t w * (B).drift t w := by
  change (D).state t w * (B).drift t w + (B).state t w * (D).drift t w +
      ∑ j, (D).noise j t w * (B).noise j t w = _
  simp [triangularD_drift, triangularD_noise, liftedData, linearNoise]
  ring

theorem secondTransformed_noise (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) :
    (secondTransformed fam l).noise j t w = 0 := by
  change (D).state t w * (B).noise j t w + (B).state t w * (D).noise j t w = _
  fin_cases j <;> simp [triangularD_noise, liftedData, linearNoise, mul_comm]

theorem secondTransformed_equation :
    ScalarData.SatisfiesEquation continuousDrivers b ba hind (secondTransformed fam l) :=
  ScalarData.product_equation continuousDrivers b ba hind bcross bjoint D B
    (geometricData_equation hB hC hBC 1 Real.pi) (liftedData_equation fam l 1)

theorem secondTransformed_integral : ∀ᵐ w ∂P, ∀ t,
    (secondTransformed fam l).state t w = (secondTransformed fam l).state 0 w +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), (D).state r.toNNReal w * (B).drift r.toNNReal w := by
  let S := secondTransformed fam l
  have hI (j : Fin 2) : ∀ᵐ w ∂P, ∀ t, S.ito continuousDrivers b ba hind j t w = 0 :=
    continuousLocalIto_eq_zero (b j) ℱ (ba j) (hind j) _ (S.noise_adapted j) (S.noise_continuous j)
      (secondTransformed_noise fam l j)
  filter_upwards [secondTransformed_equation fam l, ae_all_iff.mpr hI] with w hw hi t
  have h := hw t
  change S.state t w - S.state 0 w - (∫ r in Ioc (0 : ℝ) (t : ℝ), S.drift r.toNNReal w) =
    ∑ j, S.ito continuousDrivers b ba hind j t w at h
  simp only [hi, Finset.sum_const_zero] at h
  rw [sub_sub, sub_eq_zero] at h
  exact h.trans (by simp only [S, secondTransformed_drift])

/-- The correction to the first coordinate is X times the transformed
second coordinate, with X the upper off-diagonal Brownian factor. -/
def upperCorrection : ScalarData P ℱ := (X).product (secondTransformed fam l)

theorem upperCorrection_drift (t : ℝ≥0) (w : ContinuousPairPath) :
    (upperCorrection fam l).drift t w = (X).state t w * ((D).state t w * (B).drift t w) := by
  let S := secondTransformed fam l
  change (X).state t w * S.drift t w + S.state t w * (X).drift t w +
    ∑ j, (X).noise j t w * S.noise j t w = _
  simp only [S, secondTransformed_drift, secondTransformed_noise, triangularX, mul_zero,
    Finset.sum_const_zero, add_zero]

theorem upperCorrection_noise_eq (j : Fin 2) :
    ∀ᵐ w ∂P, ∀ t, (upperCorrection fam l).noise j t w = (A).noise j t w := by
  filter_upwards [triangular_inverse hB hC hBC] with w hw t
  let S := secondTransformed fam l
  change (X).state t w * S.noise j t w + S.state t w * (X).noise j t w = _
  have hS : S.state t w = (D).state t w * (B).state t w := rfl
  simp only [S, secondTransformed_noise, mul_zero, zero_add, hS, triangularX, triangularXNoise]
  by_cases hj : j = 0
  · rw [ite_eq_left hj]
    have hh := hw t
    change ((D).state t w * (B).state t w) * (Y).state t w = _
    rw [show ((D).state t w * (B).state t w) * (Y).state t w = ((D).state t w * (Y).state t w) * (B).state t w by ring,
      hh, one_mul]
    simp [liftedData, linearNoise, hj]
  · simp [hj, liftedData, linearNoise, Ne.symm hj]

theorem upperCorrection_equation :
    ScalarData.SatisfiesEquation continuousDrivers b ba hind (upperCorrection fam l) :=
  ScalarData.product_equation continuousDrivers b ba hind bcross bjoint
    X (secondTransformed fam l) (triangularX_equation hB hC hBC) (secondTransformed_equation fam l)


theorem firstTransformed_integral : ∀ᵐ w ∂P, ∀ t,
    (A).state t w - (upperCorrection fam l).state t w =
      (A).state 0 w - (upperCorrection fam l).state 0 w +
      ∫ r in Ioc (0 : ℝ) (t : ℝ), (A).drift r.toNNReal w -
        (X).state r.toNNReal w * ((D).state r.toNNReal w * (B).drift r.toNNReal w) := by
  let C := upperCorrection fam l
  have hI j : ∀ᵐ w ∂P, ∀ t, C.ito continuousDrivers b ba hind j t w =
      (A).ito continuousDrivers b ba hind j t w :=
    continuousLocalIto_indistinguishable (b j) ℱ (ba j) (hind j) _ _
      (C.noise_adapted j) ((A).noise_adapted j) (C.noise_continuous j) ((A).noise_continuous j)
      (upperCorrection_noise_eq fam l j)
  filter_upwards [liftedData_equation fam l 0, upperCorrection_equation fam l,
    ae_all_iff.mpr hI, (A).drift_continuous, C.drift_continuous] with w ha hc hi hd he t
  have hz := ha t
  have hw := hc t
  change (A).state t w - (A).state 0 w - (∫ r in Ioc (0 : ℝ) (t : ℝ), (A).drift r.toNNReal w) =
    ∑ j, (A).ito continuousDrivers b ba hind j t w at hz
  change C.state t w - C.state 0 w - (∫ r in Ioc (0 : ℝ) (t : ℝ), C.drift r.toNNReal w) =
    ∑ j, C.ito continuousDrivers b ba hind j t w at hw
  simp only [hi] at hw
  have hDi : IntegrableOn (fun r : ℝ => (A).drift r.toNNReal w) (Ioc 0 (t : ℝ)) :=
    (hd.comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hCi : IntegrableOn (fun r : ℝ => C.drift r.toNNReal w) (Ioc 0 (t : ℝ)) :=
    (he.comp continuous_real_toNNReal).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hDrift (r : ℝ) : (X).state r.toNNReal w * ((D).state r.toNNReal w * (B).drift r.toNNReal w) =
      C.drift r.toNNReal w := (upperCorrection_drift fam l _ _).symm
  simp only [hDrift, integral_sub hDi hCi]
  linarith only [hz, hw]

/-- Multiplication by the triangular stochastic matrix and its inverse. -/
def pushVector (xx yy : ℝ) (v : Plane) : Plane := ![v 0 + xx*v 1, yy*v 1]

def pullVector (xx dd : ℝ) (v : Plane) : Plane := ![v 0 - xx*(dd*v 1), dd*v 1]

theorem push_pullVector (xx yy dd : ℝ) (h : dd * yy = 1) (v : Plane) :
    pushVector xx yy (pullVector xx dd v) = v := by
  funext i
  fin_cases i
  · change v 0 - xx*(dd*v 1) + xx*(dd*v 1) = v 0
    ring
  · change yy*(dd*v 1) = v 1
    rw [show yy*(dd*v 1) = (dd*yy)*v 1 by ring, h, one_mul]

def transformedPath (t : ℝ≥0) (w : ContinuousPairPath) : Plane :=
  pullVector ((X).state t w) ((D).state t w) (liftedPath fam l t w)

theorem transformedPath_continuous :
    ∀ᵐ w ∂P, Continuous (fun t => transformedPath fam l t w) := by
  filter_upwards [(X).state_continuous, (D).state_continuous, (A).state_continuous, (B).state_continuous] with w hx hd ha hb
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun t => (A).state t w - (X).state t w * ((D).state t w * (B).state t w))
    exact ha.fun_sub (hx.fun_mul (hd.fun_mul hb))
  · change Continuous (fun t => (D).state t w * (B).state t w)
    exact hd.fun_mul hb

theorem transformedPath_ae_initial : ∀ᵐ w ∂P,
    transformedPath fam l 0 w = ![Real.cos (θ/2), Real.sin (θ/2)] := by
  filter_upwards [triangularX_initial hB hC hBC, geometricData_initial hB hC hBC 1 Real.pi,
    liftedPath_initial fam l] with w hx hd hL
  have hd₀ : (D).state 0 w = 1 := hd
  rw [transformedPath, hx, hd₀, hL]
  funext i
  fin_cases i <;> simp [pullVector]

theorem liftedPath_ae_push : ∀ᵐ w ∂P, ∀ t,
    liftedPath fam l t w = pushVector ((X).state t w) ((Y).state t w) (transformedPath fam l t w) :=
  (triangular_inverse hB hC hBC).mono fun _ hw t => (push_pullVector _ _ _ (hw t) _).symm

theorem transformedPath_integral : ∀ᵐ w ∂P, ∀ (t : ℝ≥0) (i : Fin 2),
    transformedPath fam l t w i = (![Real.cos (θ/2), Real.sin (θ/2)] : Plane) i +
      ∫ r in Ioc (0 : ℝ) (t : ℝ),
        pullVector ((X).state r.toNNReal w) ((D).state r.toNNReal w)
          (linearDrift a l (forcing a x (r.toNNReal : ℝ))
            (pushVector ((X).state r.toNNReal w) ((Y).state r.toNNReal w)
              (transformedPath fam l r.toNNReal w))) i := by
  filter_upwards [firstTransformed_integral fam l, secondTransformed_integral fam l,
    transformedPath_ae_initial fam l, liftedPath_ae_push fam l] with w hA hB h0 hY t i
  have hE s : pushVector ((X).state s w) ((Y).state s w) (transformedPath fam l s w) = liftedPath fam l s w :=
    (hY s).symm
  simp_rw [hE, ← h0]
  fin_cases i
  · exact hA t
  · exact hB t

end SineBetaBKT.PhaseProjective
