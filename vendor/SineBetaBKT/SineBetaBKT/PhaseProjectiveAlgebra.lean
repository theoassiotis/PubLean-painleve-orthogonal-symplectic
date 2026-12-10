module

public import SineBetaBKT.PhaseFinite
public import LaguerreEvolution.Internal.PolynomialFrechetCalculus

/-! Finite projective linearization of the phase. The two stochastic
coefficients give isotropic covariance in log-polar coordinates. The
exponential-polar map therefore has zero Itô correction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open LaguerreGeneral.Internal
open scoped BigOperators

namespace SineBetaBKT.PhaseProjective

abbrev Plane := Fin 2 → ℝ

/-- Exponential-polar map on log radius and half angle. -/
def polar (z : Plane) (i : Fin 2) : ℝ :=
  Real.exp (z 0) * (if i = 0 then Real.cos (z 1) else Real.sin (z 1))

private lemma vectorPartial_mul_comp_coordinates
    (f g df dg : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (df x) x)
    (hg : ∀ x, HasDerivAt g (dg x) x) (j : Fin 2) (z : Plane) :
    vectorPartial (fun z : Plane => f (z 0) * g (z 1)) j z =
      (if j = 0 then df (z 0) * g (z 1) else f (z 0) * dg (z 1)) := by
  let p : Fin 2 → Plane →L[ℝ] ℝ := fun k => ContinuousLinearMap.proj k
  have hd := (((hf (z 0)).comp_hasFDerivAt z (p 0).hasFDerivAt).mul
    ((hg (z 1)).comp_hasFDerivAt z (p 1).hasFDerivAt)).fderiv
  unfold vectorPartial
  change fderiv ℝ (f ∘ p 0 * g ∘ p 1) z (Pi.single j 1) = _
  rw [hd]
  fin_cases j <;> simp [p, mul_comm]

theorem polar_contDiff (i : Fin 2) : ContDiff ℝ 2 (fun z => polar z i) := by
  fin_cases i
  · change ContDiff ℝ 2 (fun z : Plane => Real.exp (z 0) * Real.cos (z 1))
    fun_prop
  · change ContDiff ℝ 2 (fun z : Plane => Real.exp (z 0) * Real.sin (z 1))
    fun_prop

theorem vectorPartial_polar_zero (i : Fin 2) (z : Plane) :
    vectorPartial (fun z => polar z i) 0 z = polar z i := by
  fin_cases i
  · exact vectorPartial_mul_comp_coordinates Real.exp Real.cos Real.exp (fun q => -Real.sin q)
      Real.hasDerivAt_exp Real.hasDerivAt_cos 0 z
  · exact vectorPartial_mul_comp_coordinates Real.exp Real.sin Real.exp Real.cos
      Real.hasDerivAt_exp Real.hasDerivAt_sin 0 z

theorem vectorPartial_polar_one (i : Fin 2) (z : Plane) :
    vectorPartial (fun z => polar z i) 1 z = if i = 0 then -polar z 1 else polar z 0 := by
  fin_cases i
  · change vectorPartial (fun z => Real.exp (z 0) * Real.cos (z 1)) 1 z =
      -(Real.exp (z 0) * Real.sin (z 1))
    rw [vectorPartial_mul_comp_coordinates Real.exp Real.cos Real.exp (fun q => -Real.sin q)
      Real.hasDerivAt_exp Real.hasDerivAt_cos]
    simp
  · exact vectorPartial_mul_comp_coordinates Real.exp Real.sin Real.exp Real.cos
      Real.hasDerivAt_exp Real.hasDerivAt_sin 1 z

theorem vectorSecondPartial_polar_trace (i : Fin 2) (z : Plane) :
    vectorSecondPartial (fun z => polar z i) 0 0 z +
      vectorSecondPartial (fun z => polar z i) 1 1 z = 0 := by
  rw [vectorSecondPartial_eq_iterated 2 _ (polar_contDiff i),
    vectorSecondPartial_eq_iterated 2 _ (polar_contDiff i)]
  simp only [show vectorPartial (fun z => polar z i) 0 = fun z => polar z i from
    funext (vectorPartial_polar_zero i), vectorPartial_polar_zero]
  by_cases hi : i = 0
  · subst i
    rw [show vectorPartial (fun z => polar z 0) 1 = fun z => -polar z 1 from
      funext fun z => by simp [vectorPartial_polar_one]]
    have h : vectorPartial (fun z => -polar z 1) 1 z = -vectorPartial (fun z => polar z 1) 1 z := by
      unfold vectorPartial
      change (fderiv ℝ (-(fun z => polar z 1)) z) (Pi.single 1 1) = _
      rw [fderiv_neg]
      rfl
    rw [h, vectorPartial_polar_one]
    simp
  · rw [show vectorPartial (fun z => polar z i) 1 = fun z => polar z 0 from
      funext fun z => by simp [vectorPartial_polar_one, hi], vectorPartial_polar_one]
    have hi' : i = 1 := Fin.eq_one_of_ne_zero i hi
    simp [hi']

/-- Drift of the log-radius and half-angle process. -/
def logDrift (a ell force : ℝ) (z : Plane) : Plane :=
  ![ell * (Real.sin (z 1) * Real.cos (z 1)) - a * Real.sin (z 1)^2,
    force / 2 - a * (Real.sin (z 1) * Real.cos (z 1)) - ell * Real.sin (z 1)^2]

/-- The log-radius and half-angle noise coefficients. -/
def logNoise (z : Plane) (i j : Fin 2) : ℝ :=
  if i = j then Real.sin (z 1) * Real.cos (z 1)
  else if i = 0 then Real.sin (z 1)^2 else -(Real.sin (z 1)^2)

theorem logDrift_continuous (a ell : ℝ) (i : Fin 2) :
    Continuous (fun p : ℝ × Plane => logDrift a ell p.1 p.2 i) := by
  fin_cases i <;> simp [logDrift] <;> fun_prop

theorem logNoise_continuous (i j : Fin 2) :
    Continuous (fun z => logNoise z i j) := by
  fin_cases i <;> fin_cases j <;> simp [logNoise] <;> fun_prop

/-- Exact linear drift in the projective two-vector. -/
def linearDrift (a ell force : ℝ) (v : Plane) : Plane :=
  ![(ell - force/2) * v 1, force/2 * v 0 - a * v 1]

/-- The driver j multiplies the second coordinate in row j only. -/
def linearNoise (v : Plane) (i j : Fin 2) : ℝ :=
  if i = j then v 1 else 0

theorem logNoise_covariance (z : Plane) (i j : Fin 2) :
    (∑ k, logNoise z i k * logNoise z j k) =
      if i = j then Real.sin (z 1)^2 else 0 := by
  have h := Real.sin_sq_add_cos_sq (z 1)
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, logNoise] <;>
    first | (ring; done) | linear_combination (Real.sin (z 1))^2 * h

theorem polar_ito_hessian_zero (z : Plane) (i : Fin 2) :
    (∑ j, ∑ k, vectorSecondPartial (fun v => polar v i) j k z *
      ∑ l, logNoise z j l * logNoise z k l) = 0 := by
  simp_rw [logNoise_covariance]
  simp [Fin.sum_univ_two]
  rw [← add_mul, vectorSecondPartial_polar_trace, zero_mul]

theorem polar_ito_drift (a ell force : ℝ) (z : Plane) (i : Fin 2) :
    (∑ j, vectorPartial (fun v => polar v i) j z * logDrift a ell force z j) =
      linearDrift a ell force (polar z) i := by
  have h := Real.sin_sq_add_cos_sq (z 1)
  simp only [Fin.sum_univ_two, vectorPartial_polar_zero, vectorPartial_polar_one]
  fin_cases i <;> simp [logDrift, linearDrift, polar]
  · linear_combination ell * Real.exp (z 0) * Real.sin (z 1) * h
  · linear_combination -a * Real.exp (z 0) * Real.sin (z 1) * h

theorem polar_ito_noise (z : Plane) (i j : Fin 2) :
    (∑ k, vectorPartial (fun v => polar v i) k z * logNoise z k j) =
      linearNoise (polar z) i j := by
  have h := Real.sin_sq_add_cos_sq (z 1)
  simp only [Fin.sum_univ_two, vectorPartial_polar_zero, vectorPartial_polar_one]
  fin_cases i <;> fin_cases j <;> simp [logNoise, linearNoise, polar] <;>
    first | (ring; done) | linear_combination Real.exp (z 0) * Real.sin (z 1) * h

/-- The half-angle drift is exactly half the original canonical drift. -/
theorem logDrift_angle (a ell force u α : ℝ) :
    logDrift a ell force (![u, α/2] : Plane) 1 =
      (force - a * Real.sin α + ell * (Real.cos α - 1)) / 2 := by
  have hα : α = 2 * (α/2) := by ring
  change force / 2 - a * (Real.sin (α/2) * Real.cos (α/2)) - ell * Real.sin (α/2)^2 = _
  have hsin : Real.sin α = 2 * Real.sin (α/2) * Real.cos (α/2) := by
    conv_lhs => rw [hα, Real.sin_two_mul]
  have hcos : Real.cos α = Real.cos (α/2)^2 - Real.sin (α/2)^2 := by
    conv_lhs => rw [hα, Real.cos_two_mul']
  rw [hsin, hcos]
  linear_combination -(ell / 2) * (Real.sin_sq_add_cos_sq (α/2))

/-- The two half-angle noises are half the actual phase noises. -/
theorem logNoise_angle (u α : ℝ) (j : Fin 2) :
    logNoise (![u, α/2] : Plane) 1 j =
      (if j = 0 then Real.cos α - 1 else Real.sin α) / 2 := by
  have hα : α = 2 * (α / 2) := by ring
  fin_cases j
  · change -(Real.sin (α/2)^2) = (Real.cos α - 1) / 2
    have hcos : Real.cos α = Real.cos (α/2)^2 - Real.sin (α/2)^2 := by
      conv_lhs => rw [hα, Real.cos_two_mul']
    rw [hcos]
    linear_combination -(1/2 : ℝ) * Real.sin_sq_add_cos_sq (α/2)
  · change Real.sin (α/2) * Real.cos (α/2) = Real.sin α / 2
    have hsin : Real.sin α = 2 * Real.sin (α/2) * Real.cos (α/2) := by
      conv_lhs => rw [hα, Real.sin_two_mul]
    rw [hsin]
    ring

end SineBetaBKT.PhaseProjective
