module

public import SineBetaBKT.PhaseProjectiveFactor
public import SineBetaBKT.SmoothLinearVolterra

/-! Smooth dependence of the finite triangularly transformed phase on the
constant drift tilt, and identification with the same fixed-tilt samples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators ContDiff
open LaguerreGeneral.Internal SineBetaPhaseFinite
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.CappedBrownianShift
open SineBetaBKT.ItoParameterDifferentiation SineBetaBKT.SmoothLinearVolterra

namespace SineBetaBKT.PhaseProjective

def planeEntry (i j : Fin 2) : Plane →L[ℝ] Plane :=
  (ContinuousLinearMap.proj j).smulRight (Pi.single i (1 : ℝ))

def planeMap (r s t u : ℝ) : Plane →L[ℝ] Plane :=
  r • planeEntry 0 0 + s • planeEntry 0 1 + t • planeEntry 1 0 + u • planeEntry 1 1

theorem planeMap_apply (r s t u : ℝ) (v : Plane) :
    planeMap r s t u v = ![r*v 0+s*v 1, t*v 0+u*v 1] := by
  funext i
  fin_cases i <;> simp [planeMap, planeEntry, mul_comm]

theorem continuous_planeMap {E : Type*} [TopologicalSpace E] {r s t u : E → ℝ}
    (hr : Continuous r) (hs : Continuous s) (ht : Continuous t) (hu : Continuous u) :
    Continuous (fun p => planeMap (r p) (s p) (t p) (u p)) := by
  unfold planeMap
  fun_prop

def pushMap (xx yy : ℝ) : Plane →L[ℝ] Plane := planeMap 1 xx 0 yy

def pullMap (xx dd : ℝ) : Plane →L[ℝ] Plane := planeMap 1 (-(xx*dd)) 0 dd

def driftMap (a l force : ℝ) : Plane →L[ℝ] Plane := planeMap 0 (l-force/2) (force/2) (-a)

def tiltMap : Plane →L[ℝ] Plane := planeEntry 0 1

theorem pushMap_apply (xx yy : ℝ) (v : Plane) : pushMap xx yy v = pushVector xx yy v := by
  rw [pushMap, planeMap_apply]
  simp [pushVector]

theorem pullMap_apply (xx dd : ℝ) (v : Plane) : pullMap xx dd v = pullVector xx dd v := by
  rw [pullMap, planeMap_apply]
  funext i
  fin_cases i
  · simp [pullVector]
    ring
  · simp [pullVector]

theorem driftMap_apply (a l force : ℝ) (v : Plane) : driftMap a l force v = linearDrift a l force v := by
  rw [driftMap, planeMap_apply]
  funext i
  fin_cases i
  · simp [linearDrift]
  · simp [linearDrift]
    ring

theorem driftMap_affine (a l force : ℝ) : driftMap a l force = driftMap a 0 force + l • tiltMap := by
  ext v i
  simp only [driftMap_apply, add_apply, smul_apply,
    linearDrift, tiltMap, planeEntry, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · simp
    ring
  · simp

/-- The real-linear map combining the two linear coordinates into one complex value. -/
def asComplex : Plane →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp
    ((ContinuousLinearMap.proj 0 : Plane →L[ℝ] ℝ).prod (ContinuousLinearMap.proj 1))

theorem asComplex_re (v : Plane) : (asComplex v).re = v 0 := rfl

theorem asComplex_im (v : Plane) : (asComplex v).im = v 1 := rfl

theorem asComplex_ne_zero {v : Plane} (hv : v ≠ 0) : asComplex v ≠ 0 := by
  intro h
  apply hv
  funext j
  fin_cases j
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h

theorem asComplex_polar (z : Plane) : asComplex (polar z) = Complex.exp (asComplex z) := by
  apply Complex.ext
  · simp [asComplex_re, asComplex_im, polar, Complex.exp_re]
  · simp [asComplex_im, asComplex_re, polar, Complex.exp_im]

/-- Applying a continuous coefficient at each time is bounded on the
continuous-path sup norm. -/
def applyOnPaths {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : ℝ≥0) (A : C(Time T, E →L[ℝ] G)) :
    Path T E →L[ℝ] Path T G := by
  let L : Path T E →ₗ[ℝ] Path T G :=
    { toFun := fun f => ⟨fun t => A t (f t), A.continuous.clm_apply f.continuous⟩
      map_add' := by intro f g; ext t; exact (A t).map_add (f t) (g t)
      map_smul' := by intro c f; ext t; exact (A t).map_smul c (f t) }
  refine L.mkContinuous ‖A‖ fun f => ?_
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg f))).2
  intro t
  change ‖A t (f t)‖ ≤ ‖A‖ * ‖f‖
  exact ((A t).le_opNorm (f t)).trans (mul_le_mul (A.norm_coe_le_norm t) (f.norm_coe_le_norm t)
    (norm_nonneg (f t)) (norm_nonneg A))

theorem applyOnPaths_apply {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : ℝ≥0) (A : C(Time T, E →L[ℝ] G))
    (f : Path T E) (t : Time T) : applyOnPaths T A f t = A t (f t) := rfl


variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable (hB : IsBrownianReal continuousFirstDriver P)
variable (hC : IsBrownianReal continuousSecondDriver P)
variable (hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P)

local notation "X" => triangularX hB hC hBC
local notation "Y" => triangularY hB hC hBC
local notation "D" => triangularD hB hC hBC

/-- The common stochastic coefficients used in the deterministic Volterra
problem. This event can be chosen before fixing any tilt. -/
structure HasContinuousTriangularNoise (w : ContinuousPairPath) : Prop where
  contX : Continuous (fun t => (X).state t w)
  contY : Continuous (fun t => (Y).state t w)
  contD : Continuous (fun t => (D).state t w)
  initX : (X).state 0 w = 0
  initY : (Y).state 0 w = 1

theorem ae_hasContinuousTriangularNoise :
    ∀ᵐ w ∂P, HasContinuousTriangularNoise hB hC hBC w := by
  filter_upwards [(X).state_continuous, (Y).state_continuous, (D).state_continuous,
    triangularX_initial hB hC hBC, geometricData_initial hB hC hBC 0 0] with w hx hy hd h₀ h₁
  exact ⟨hx, hy, hd, h₀, h₁⟩

def triangularPushCurve (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) : Coefficient T Plane where
  toFun t := pushMap ((X).state t.val.toNNReal w) ((Y).state t.val.toNNReal w)
  continuous_toFun := continuous_planeMap continuous_const
    (h.contX.comp (continuous_real_toNNReal.comp continuous_subtype_val)) continuous_const
    (h.contY.comp (continuous_real_toNNReal.comp continuous_subtype_val))

def triangularPullCurve (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) : Coefficient T Plane where
  toFun t := pullMap ((X).state t.val.toNNReal w) ((D).state t.val.toNNReal w)
  continuous_toFun := by
    have hx := h.contX.comp (continuous_real_toNNReal.comp (continuous_subtype_val (p := fun t : ℝ => t ∈ Icc 0 (T : ℝ))))
    have hd := h.contD.comp (continuous_real_toNNReal.comp (continuous_subtype_val (p := fun t : ℝ => t ∈ Icc 0 (T : ℝ))))
    exact continuous_planeMap continuous_const (hx.mul hd).neg continuous_const hd

def phaseForceCurve (a x : ℝ) (T : ℝ≥0) : Coefficient T Plane where
  toFun t := driftMap a 0 (forcing a x t.val)
  continuous_toFun := by
    have h := (lipschitz_forcing a x).continuous.comp (continuous_subtype_val (p := fun t : ℝ => t ∈ Icc 0 (T : ℝ)))
    exact continuous_planeMap continuous_const (continuous_const.fun_sub (h.div_const 2))
      (h.div_const 2) continuous_const

def phaseVolterraBase (a x : ℝ) (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) : Coefficient T Plane where
  toFun t := (triangularPullCurve hB hC hBC T w h t).comp
    ((phaseForceCurve a x T t).comp (triangularPushCurve hB hC hBC T w h t))
  continuous_toFun := (triangularPullCurve hB hC hBC T w h).continuous.clm_comp
    ((phaseForceCurve a x T).continuous.clm_comp (triangularPushCurve hB hC hBC T w h).continuous)

def phaseVolterraTilt (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) : Coefficient T Plane where
  toFun t := (triangularPullCurve hB hC hBC T w h t).comp
    (tiltMap.comp (triangularPushCurve hB hC hBC T w h t))
  continuous_toFun := (triangularPullCurve hB hC hBC T w h).continuous.clm_comp
    (continuous_const.clm_comp (triangularPushCurve hB hC hBC T w h).continuous)

def initialLiftVector (θ : ℝ) : Plane := ![Real.cos (θ/2), Real.sin (θ/2)]

theorem initialLiftVector_ne_zero (θ : ℝ) : initialLiftVector θ ≠ 0 := by
  intro h
  have h0 : Real.cos (θ/2) = 0 := congrFun h 0
  have h1 : Real.sin (θ/2) = 0 := congrFun h 1
  simpa [h0, h1] using Real.sin_sq_add_cos_sq (θ/2)

def complexPushCurve (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) : C(Time T, Plane →L[ℝ] ℂ) where
  toFun t := asComplex.comp (triangularPushCurve hB hC hBC T w h t)
  continuous_toFun := continuous_const.clm_comp (triangularPushCurve hB hC hBC T w h).continuous

/-- Smooth path-valued vector, obtained by Volterra solution and multiplication
by the same triangular Brownian path at every tilt. -/
def phaseComplexCurve (a x θ : ℝ) (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) (l : ℝ) : Path T ℂ :=
  applyOnPaths T (complexPushCurve hB hC hBC T w h)
    (solution T (phaseVolterraBase hB hC hBC a x T w h) (phaseVolterraTilt hB hC hBC T w h) (initialLiftVector θ) l)

theorem phaseComplexCurve_contDiff (a x θ : ℝ) (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (phaseComplexCurve hB hC hBC a x θ T w h) :=
  (applyOnPaths T (complexPushCurve hB hC hBC T w h)).contDiff.comp
    ((solution_contDiff T (phaseVolterraBase hB hC hBC a x T w h)
      (phaseVolterraTilt hB hC hBC T w h) (initialLiftVector θ)).of_le le_top)


theorem phaseComplexCurve_ne_zero (a x θ : ℝ) (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) (l : ℝ) (t : Time T) :
    phaseComplexCurve hB hC hBC a x θ T w h l t ≠ 0 := by
  unfold phaseComplexCurve
  rw [applyOnPaths_apply]
  apply asComplex_ne_zero
  change pushMap _ _ (solution T _ _ (initialLiftVector θ) l t) ≠ 0
  rw [pushMap_apply]
  let v := solution T (phaseVolterraBase hB hC hBC a x T w h)
    (phaseVolterraTilt hB hC hBC T w h) (initialLiftVector θ) l t
  have hnonzero : v ≠ 0 := solution_ne_zero T _ _ _ (initialLiftVector_ne_zero θ) l t
  intro he
  apply hnonzero
  have hpos := triangularY_pos hB hC hBC t.val.toNNReal w
  have h₁ : (Y).state t.val.toNNReal w * v 1 = 0 := congrFun he 1
  have h1 := (mul_eq_zero.mp h₁).resolve_left (ne_of_gt hpos)
  have h₀ : v 0 + (X).state t.val.toNNReal w * v 1 = 0 := congrFun he 0
  have h0 : v 0 = 0 := by simpa [h1] using h₀
  funext j
  fin_cases j
  · exact h0
  · exact h1

theorem phaseComplexCurve_initial (a x θ : ℝ) (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) (l : ℝ) :
    phaseComplexCurve hB hC hBC a x θ T w h l ⟨0, le_rfl, T.property⟩ =
      Complex.exp (asComplex (![0, θ/2] : Plane)) := by
  unfold phaseComplexCurve
  rw [applyOnPaths_apply, solution_zero, ← asComplex_polar]
  change asComplex (pushMap ((X).state (0 : ℝ).toNNReal w) ((Y).state (0 : ℝ).toNNReal w) (initialLiftVector θ)) =
    asComplex (polar ![0, θ/2])
  rw [Real.toNNReal_zero, h.initX, h.initY, pushMap_apply]
  congr 1
  funext j
  fin_cases j <;> simp [polar, initialLiftVector, pushVector]

theorem phaseVolterra_apply (a x l : ℝ) (T : ℝ≥0) (w : ContinuousPairPath)
    (h : HasContinuousTriangularNoise hB hC hBC w) (t : Time T) (v : Plane) :
    (phaseVolterraBase hB hC hBC a x T w h + l • phaseVolterraTilt hB hC hBC T w h) t v =
      pullVector ((X).state t.val.toNNReal w) ((D).state t.val.toNNReal w)
        (linearDrift a l (forcing a x t.val)
          (pushVector ((X).state t.val.toNNReal w) ((Y).state t.val.toNNReal w) v)) := by
  let xp := (X).state t.val.toNNReal w
  let yp := (Y).state t.val.toNNReal w
  let dp := (D).state t.val.toNNReal w
  have he (m : ℝ) : driftMap a m (forcing a x t.val) (pushMap xp yp v) =
    linearDrift a m (forcing a x t.val) (pushVector xp yp v) := by rw [pushMap_apply, driftMap_apply]
  rw [← he, ← pullMap_apply]
  change pullMap xp dp (driftMap a 0 (forcing a x t.val) (pushMap xp yp v)) +
      l • pullMap xp dp (tiltMap (pushMap xp yp v)) =
        pullMap xp dp (driftMap a l (forcing a x t.val) (pushMap xp yp v))
  rw [driftMap_affine a l (forcing a x t.val)]
  simp only [add_apply, smul_apply, map_add, map_smul]

variable {a x θ : ℝ} (fam : Family P hB hC hBC a x θ)

set_option maxHeartbeats 1800000 in
/-- Each fixed-tilt solution from the deterministic family is the actual
lift of the corresponding canonical phase, simultaneously over the time
prefix. The good Brownian factor event was chosen independently of tilt. -/
theorem phaseComplexCurve_ae_eq (T : ℝ≥0) (l : ℝ) :
    ∀ᵐ w ∂P, ∀ h : HasContinuousTriangularNoise hB hC hBC w, ∀ t : Time T,
      phaseComplexCurve hB hC hBC a x θ T w h l t =
        asComplex (liftedPath fam l t.val.toNNReal w) := by
  filter_upwards [transformedPath_continuous fam l, transformedPath_integral fam l,
    liftedPath_ae_push fam l] with w hc he hp h
  let A₀ := phaseVolterraBase hB hC hBC a x T w h
  let A₁ := phaseVolterraTilt hB hC hBC T w h
  let g : Path T Plane := ⟨fun t => transformedPath fam l t.val.toNNReal w,
    hc.comp (continuous_real_toNNReal.comp continuous_subtype_val)⟩
  have hg : g = solution T A₀ A₁ (initialLiftVector θ) l := by
    apply solution_unique
    intro t
    rw [intervalIntegral.integral_of_le t.property.1]
    let F (r : ℝ) : Plane := (SmoothLinearVolterra.extend T (A₀ + l • A₁) r) (SmoothLinearVolterra.extend T g r)
    have hI : IntegrableOn F (Ioc 0 t.val) :=
      (integrable_integrand T (A₀+l • A₁) g 0 t.val).1
    funext i
    have hcomp : (∫ r in Ioc (0 : ℝ) t.val, F r) i =
        ∫ r in Ioc (0 : ℝ) t.val, F r i :=
      ((ContinuousLinearMap.proj i : Plane →L[ℝ] ℝ).integral_comp_comm hI).symm
    change transformedPath fam l t.val.toNNReal w i = initialLiftVector θ i +
      (∫ r in Ioc (0 : ℝ) t.val, F r) i
    rw [hcomp]
    have hw := he t.val.toNNReal i
    rw [Real.coe_toNNReal t.val t.property.1] at hw
    rw [hw]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    let tr : Time T := ⟨r, hr.1.le, hr.2.trans t.property.2⟩
    have htr : r ∈ Icc (0 : ℝ) (T : ℝ) := tr.property
    have hf : F r = (A₀ + l • A₁) tr (g tr) := by
      have htProj : projIcc 0 (T : ℝ) T.coe_nonneg r = tr := projIcc_of_mem _ htr
      change (A₀ + l • A₁) (projIcc 0 (T : ℝ) T.coe_nonneg r)
        (g (projIcc 0 (T : ℝ) T.coe_nonneg r)) = _
      rw [htProj]
    change _ = F r i
    rw [hf]
    simpa only [tr, A₀, A₁, g, ContinuousMap.coe_mk, Real.coe_toNNReal r hr.1.le] using
      congrFun (phaseVolterra_apply hB hC hBC a x l T w h tr (g tr)).symm i
  intro t
  unfold phaseComplexCurve
  rw [applyOnPaths_apply]
  change asComplex (pushMap _ _ (solution T A₀ A₁ (initialLiftVector θ) l t)) = _
  rw [← hg, pushMap_apply]
  exact congrArg (fun v : Plane => asComplex v) (hp t.val.toNNReal).symm

end SineBetaBKT.PhaseProjective
