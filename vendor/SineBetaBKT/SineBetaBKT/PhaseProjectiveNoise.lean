module

public import SineBetaBKT.CanonicalScalarProduct
public import SineBetaBKT.CanonicalPhaseFamily
public import SineBetaBKT.PhaseJacobianEquation

/-! The common triangular stochastic fundamental matrix for the projective
phase. Its diagonal entry is geometric Brownian motion. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology
open LaguerreGeneral.Internal SineBetaPhaseFinite
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.CappedBrownianShift
open SineBetaBKT.ItoParameterDifferentiation SineBetaBKT.PhaseJacobian
open MatrixBougerol.ContinuousMatrixItoProduct

namespace SineBetaBKT.PhaseProjective

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable (hB : IsBrownianReal continuousFirstDriver P)
variable (hC : IsBrownianReal continuousSecondDriver P)
variable (hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P)

local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC
local notation "bcross" => drivers_cross_increment_indep hBC
local notation "bjoint" => drivers_joint_increment_indep hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC
local notation "φ" => fun (v : ℝ) (_ : ℝ≥0) (_ : ContinuousPairPath) => v
local notation "φa" => fun (v : ℝ) => stronglyAdapted_const ℱ v
local notation "φc" => fun (v : ℝ) => (Eventually.of_forall (f := ae P) fun _ => (continuous_const :
  Continuous (fun _ : ℝ≥0 => v)))

/-- Specialize the already proved exponential variational SDE to a constant
angle. The drift and noise are constant multiples of the exponential. -/
def geometricData (a v : ℝ) : ScalarData P ℱ where
  state t w := candidate continuousDrivers b ℱ ba bind (φ v) (φa v) (φc v) a 0 (t : ℝ) w
  drift t w := (-a * Real.cos v) *
    candidate continuousDrivers b ℱ ba bind (φ v) (φa v) (φc v) a 0 (t : ℝ) w
  noise j := candidateDiffusion continuousDrivers b ℱ ba bind (φ v) (φa v) (φc v) a 0 j
  state_adapted := candidate_stronglyAdapted continuousDrivers b ℱ ba bind (φ v) (φa v) (φc v) a 0
  drift_adapted t := (candidate_stronglyAdapted continuousDrivers b ℱ ba bind
    (φ v) (φa v) (φc v) a 0 t).const_mul _
  noise_adapted := candidateDiffusion_adapted continuousDrivers b ℱ ba bind (φ v) (φa v) (φc v) a 0
  state_continuous := (candidate_continuous continuousDrivers b ℱ ba bind
    (φ v) (φa v) (φc v) a 0).mono fun _ h => h.comp NNReal.continuous_coe
  drift_continuous := (candidate_continuous continuousDrivers b ℱ ba bind
    (φ v) (φa v) (φc v) a 0).mono fun _ h => (h.comp NNReal.continuous_coe).const_mul _
  noise_continuous := candidateDiffusion_continuous continuousDrivers b ℱ ba bind (φ v) (φa v) (φc v) a 0

theorem geometricData_initial (a v : ℝ) : ∀ᵐ w ∂P, (geometricData hB hC hBC a v).state 0 w = 1 := by
  have h := candidate_initial_one continuousDrivers b ℱ ba bind (φ v) (φa v) (φc v) a 0
  filter_upwards [h] with w hw
  exact hw

theorem geometricData_equation (a v : ℝ) :
    ScalarData.SatisfiesEquation continuousDrivers b ba bind (geometricData hB hC hBC a v) := by
  let Y := geometricData hB hC hBC a v
  filter_upwards [candidate_variational_equation_all_times continuousDrivers b ℱ ba bind
    (φ v) (φa v) (φc v) a 0 bcross bjoint, geometricData_initial hB hC hBC a v] with w he h0 t
  change Y.state t w - Y.state 0 w - (∫ r in Ioc (0 : ℝ) (t : ℝ), Y.drift r.toNNReal w) =
    ∑ j, Y.ito continuousDrivers b ba bind j t w
  rw [h0]
  have hh := he t
  have hD : (∫ r in Ioc (0 : ℝ) (t : ℝ), Y.drift r.toNNReal w) =
      ∫ r in Ioc (0 : ℝ) (t : ℝ), (-a * Real.cos v - 0 * Real.sin v) *
        candidate continuousDrivers b ℱ ba bind (φ v) (φa v) (φc v) a 0 r w := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    simp only [Y, geometricData, zero_mul, sub_zero, Real.coe_toNNReal r hr.1.le]
  rw [hD]
  exact hh

/-- Geometric diagonal entry and its inverse candidate. -/
def triangularY : ScalarData P ℱ := geometricData hB hC hBC 0 0

def triangularD : ScalarData P ℱ := geometricData hB hC hBC 1 Real.pi

theorem triangularY_drift (t : ℝ≥0) (w : ContinuousPairPath) :
    (triangularY hB hC hBC).drift t w = 0 := by
  simp [triangularY, geometricData]

theorem triangularD_drift (t : ℝ≥0) (w : ContinuousPairPath) :
    (triangularD hB hC hBC).drift t w = (triangularD hB hC hBC).state t w := by
  simp [triangularD, geometricData]

theorem triangularY_noise (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) :
    (triangularY hB hC hBC).noise j t w =
      if j = 0 then 0 else (triangularY hB hC hBC).state t w := by
  by_cases hj : j = 0 <;> simp [triangularY, geometricData, candidateDiffusion, noise, hj]

theorem triangularD_noise (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) :
    (triangularD hB hC hBC).noise j t w =
      if j = 0 then 0 else -(triangularD hB hC hBC).state t w := by
  by_cases hj : j = 0 <;> simp [triangularD, geometricData, candidateDiffusion, noise, hj]


theorem triangularY_pos (t : ℝ≥0) (w : ContinuousPairPath) :
    0 < (triangularY hB hC hBC).state t w :=
  candidate_pos continuousDrivers b ℱ ba bind (φ 0) (φa 0) (φc 0) 0 0 (t : ℝ) w

/-- The inverse and diagonal processes multiply to one on one event,
by the product formula with both drift and diffusion canceled. -/
theorem triangular_inverse : ∀ᵐ w ∂P, ∀ t,
    (triangularD hB hC hBC).state t w * (triangularY hB hC hBC).state t w = 1 := by
  let D := triangularD hB hC hBC
  let Y := triangularY hB hC hBC
  have hD := geometricData_equation hB hC hBC 1 Real.pi
  have hY := geometricData_equation hB hC hBC 0 0
  have hP := ScalarData.product_equation continuousDrivers b ba bind bcross bjoint D Y hD hY
  have hd (t : ℝ≥0) (w : ContinuousPairPath) : (D.product Y).drift t w = 0 := by
    change D.state t w * Y.drift t w + Y.state t w * D.drift t w +
      ∑ j, D.noise j t w * Y.noise j t w = 0
    simp [D, Y, triangularD_drift, triangularY_drift, triangularD_noise, triangularY_noise, Fin.sum_univ_two]
    ring
  have hn (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) : (D.product Y).noise j t w = 0 := by
    change D.state t w * Y.noise j t w + Y.state t w * D.noise j t w = 0
    by_cases hj : j = 0 <;> simp [D, Y, triangularD_noise, triangularY_noise, hj, mul_comm]
  have hi (j : Fin 2) := continuousLocalIto_eq_zero (b j) ℱ (ba j) (bind j)
    ((D.product Y).noise j) ((D.product Y).noise_adapted j) ((D.product Y).noise_continuous j) (hn j)
  filter_upwards [hP, ae_all_iff.mpr hi, geometricData_initial hB hC hBC 1 Real.pi,
    geometricData_initial hB hC hBC 0 0] with w hw hj hD₀ hY₀ t
  have he := hw t
  change D.state t w * Y.state t w - D.state 0 w * Y.state 0 w -
    (∫ r in Ioc (0 : ℝ) (t : ℝ), (D.product Y).drift r.toNNReal w) =
    ∑ j, (D.product Y).ito continuousDrivers b ba bind j t w at he
  have hd₀ : D.state 0 w = 1 := hD₀
  have hy₀ : Y.state 0 w = 1 := hY₀
  have hInt : (∫ r in Ioc (0 : ℝ) (t : ℝ), (D.product Y).drift r.toNNReal w) = 0 := by
    simp only [hd, integral_zero]
  have hIto : (∑ j, (D.product Y).ito continuousDrivers b ba bind j t w) = 0 := by
    change ∑ j, continuousLocalIto (b j) ℱ (ba j) (bind j) ((D.product Y).noise j)
      ((D.product Y).noise_adapted j) ((D.product Y).noise_continuous j) t w = 0
    simp only [hj, Finset.sum_const_zero]
  rw [hd₀, hy₀, one_mul, hInt, sub_zero, hIto] at he
  exact sub_eq_zero.mp he

/-- Upper off-diagonal noise coefficient of the triangular fundamental matrix. -/
def triangularXNoise (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  if j = 0 then (triangularY hB hC hBC).state t w else 0

theorem triangularXNoise_adapted (j : Fin 2) : StronglyAdapted ℱ (triangularXNoise hB hC hBC j) := by
  by_cases hj : j = 0
  · have he : triangularXNoise hB hC hBC j = (triangularY hB hC hBC).state := by
      funext t w
      simp [triangularXNoise, hj]
    rw [he]
    exact (triangularY hB hC hBC).state_adapted
  · have he : triangularXNoise hB hC hBC j = fun _ _ => 0 := by
      funext t w
      simp [triangularXNoise, hj]
    rw [he]
    exact stronglyAdapted_const ℱ (0 : ℝ)

theorem triangularXNoise_continuous (j : Fin 2) :
    ∀ᵐ w ∂P, Continuous (fun t => triangularXNoise hB hC hBC j t w) := by
  by_cases hj : j = 0
  · simpa only [triangularXNoise, hj, ↓reduceIte] using (triangularY hB hC hBC).state_continuous
  · exact Eventually.of_forall fun _ => by
      simp only [triangularXNoise, hj, ↓reduceIte]
      exact continuous_const

def triangularXIntegral : ℝ≥0 → ContinuousPairPath → ℝ :=
  continuousLocalIto (b 0) ℱ (ba 0) (bind 0) (triangularXNoise hB hC hBC 0)
    (triangularXNoise_adapted hB hC hBC 0) (triangularXNoise_continuous hB hC hBC 0)

def triangularX : ScalarData P ℱ where
  state := triangularXIntegral hB hC hBC
  drift _ _ := 0
  noise := triangularXNoise hB hC hBC
  state_adapted := (continuousLocalIto_spec (b 0) ℱ (ba 0) (bind 0) _
    (triangularXNoise_adapted hB hC hBC 0) (triangularXNoise_continuous hB hC hBC 0)).1
  state_continuous := (continuousLocalIto_spec (b 0) ℱ (ba 0) (bind 0) _
    (triangularXNoise_adapted hB hC hBC 0) (triangularXNoise_continuous hB hC hBC 0)).2.1
  drift_adapted := stronglyAdapted_const ℱ 0
  drift_continuous := Eventually.of_forall fun _ => continuous_const
  noise_adapted := triangularXNoise_adapted hB hC hBC
  noise_continuous := triangularXNoise_continuous hB hC hBC

theorem triangularX_initial : ∀ᵐ w ∂P, (triangularX hB hC hBC).state 0 w = 0 := by
  have h := continuousLocalIto_zero_time (b 0) ℱ (ba 0) (bind 0) _
    (triangularXNoise_adapted hB hC hBC 0) (triangularXNoise_continuous hB hC hBC 0)
  exact h

theorem triangularX_equation : ScalarData.SatisfiesEquation continuousDrivers b ba bind
    (triangularX hB hC hBC) := by
  let X := triangularX hB hC hBC
  have hI : ∀ᵐ w ∂P, ∀ t, X.ito continuousDrivers b ba bind 1 t w = 0 :=
    continuousLocalIto_eq_zero (b 1) ℱ (ba 1) (bind 1) _ (X.noise_adapted 1) (X.noise_continuous 1)
      (fun t w => by simp [X, triangularX, triangularXNoise])
  filter_upwards [triangularX_initial hB hC hBC, hI] with w hw hi t
  have he : X.ito continuousDrivers b ba bind 0 t w = X.state t w := rfl
  change X.state t w - X.state 0 w - (∫ r in Ioc (0 : ℝ) (t : ℝ), (0 : ℝ)) =
    ∑ j, X.ito continuousDrivers b ba bind j t w
  have h0 : X.state 0 w = 0 := hw
  simp [Fin.sum_univ_two, h0, hi, he]

end SineBetaBKT.PhaseProjective
