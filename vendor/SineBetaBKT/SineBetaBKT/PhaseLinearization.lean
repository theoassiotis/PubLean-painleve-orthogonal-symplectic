module

public import SineBetaBKT.PhaseCovariance
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Quadratic remainders for the state linearization of the finite phase.
The time-dependent forcing cancels at a common clock. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaPhaseFinite

open Set
open scoped NNReal

set_option backward.isDefEq.respectTransparency false in
private theorem norm_linearization_le {f f' : ℝ → ℝ} {C : ℝ≥0}
    (hd : ∀ z, HasDerivAt f (f' z) z) (hLip : LipschitzWith C f') (x y : ℝ) :
    ‖f y - f x - f' x * (y - x)‖ ≤ (C : ℝ) * ‖y - x‖ ^ 2 := by
  let G : ℝ → ℝ := fun z => f z - f' x * z
  let R := ‖y - x‖
  let S := Metric.closedBall x R
  have hxd : x ∈ S := Metric.mem_closedBall_self (norm_nonneg _)
  have hyd : y ∈ S := Metric.mem_closedBall.mpr (by rw [dist_eq_norm])
  have hGD z (hz : z ∈ S) : HasDerivWithinAt G (f' z - f' x) S z := by
    have h := (hd z).fun_sub ((hasDerivAt_id z).const_mul (f' x))
    simpa only [G, id_eq, mul_one] using h.hasDerivWithinAt
  have hGb z (hz : z ∈ S) : ‖f' z - f' x‖ ≤ (C : ℝ) * R := by
    have h := (hLip.dist_le_mul z x).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) C.coe_nonneg)
    simpa only [dist_eq_norm] using h
  have h := (convex_closedBall x R).norm_image_sub_le_of_norm_hasDerivWithin_le
    hGD hGb hxd hyd
  have heq : G y - G x = f y - f x - f' x * (y - x) := by dsimp [G]; ring
  rw [heq] at h
  simpa only [R, pow_two, mul_assoc] using h

private theorem sin_linearization (x y : ℝ) :
    ‖Real.sin y - Real.sin x - Real.cos x * (y - x)‖ ≤ ‖y - x‖ ^ 2 := by
  simpa only [NNReal.coe_one, one_mul] using
    norm_linearization_le Real.hasDerivAt_sin Real.lipschitzWith_cos x y

private theorem cos_linearization (x y : ℝ) :
    ‖Real.cos y - Real.cos x - (-Real.sin x) * (y - x)‖ ≤ ‖y - x‖ ^ 2 := by
  have hLip : LipschitzWith 1 (fun z : ℝ => -Real.sin z) := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    simpa only [dist_neg_neg] using Real.lipschitzWith_sin.dist_le_mul z w
  simpa only [NNReal.coe_one, one_mul] using
    norm_linearization_le Real.hasDerivAt_cos hLip x y

/-- State drift linearization. Its error bound depends on a and the tilt
but is uniform in the forcing parameter x and the common clock. -/
theorem phase_drift_linearization (a x ell clock u v : ℝ) :
    ‖drift a x ell ![v, clock] 0 - drift a x ell ![u, clock] 0 -
      (-a * Real.cos u - ell * Real.sin u) * (v - u)‖ ≤
      (|a| + |ell|) * ‖v - u‖ ^ 2 := by
  have heq : drift a x ell ![v, clock] 0 - drift a x ell ![u, clock] 0 -
      (-a * Real.cos u - ell * Real.sin u) * (v - u) =
      -a * (Real.sin v - Real.sin u - Real.cos u * (v - u)) +
      ell * (Real.cos v - Real.cos u - (-Real.sin u) * (v - u)) := by
    simp [drift]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Real.norm_eq_abs a, Real.norm_eq_abs ell, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (sin_linearization u v) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (cos_linearization u v) (abs_nonneg _))

/-- The corresponding uniform bound for either phase diffusion coefficient. -/
theorem phase_diffusion_linearization (clock u v : ℝ) (j : Fin 2) :
    ‖diffusion ![v, clock] 0 j - diffusion ![u, clock] 0 j -
      (if j = 0 then -Real.sin u else Real.cos u) * (v - u)‖ ≤ ‖v - u‖ ^ 2 := by
  fin_cases j
  · simpa [diffusion, sub_sub_sub_cancel_right] using cos_linearization u v
  · simpa [diffusion] using sin_linearization u v

/-- Joint state and tilt linearization. The mixed term is controlled by the
Lipschitz bound of the cosine, and forcing still cancels at the common clock. -/
theorem phase_tilt_drift_linearization (a x ell δ clock u v : ℝ) :
    ‖drift a x (ell + δ) ![v, clock] 0 - drift a x ell ![u, clock] 0 -
      (-a * Real.cos u - ell * Real.sin u) * (v - u) -
      δ * (Real.cos u - 1)‖ ≤
      (|a| + |ell|) * ‖v - u‖ ^ 2 + |δ| * ‖v - u‖ := by
  have heq : drift a x (ell + δ) ![v, clock] 0 - drift a x ell ![u, clock] 0 -
      (-a * Real.cos u - ell * Real.sin u) * (v - u) - δ * (Real.cos u - 1) =
      (drift a x ell ![v, clock] 0 - drift a x ell ![u, clock] 0 -
        (-a * Real.cos u - ell * Real.sin u) * (v - u)) +
      δ * (Real.cos v - Real.cos u) := by
    rw [drift_add_direction]
    simp only [diffusion, ↓reduceIte, Matrix.cons_val_zero]
    ring
  rw [heq]
  refine (norm_add_le _ _).trans (add_le_add (phase_drift_linearization a x ell clock u v) ?_)
  rw [norm_mul, Real.norm_eq_abs δ]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using Real.lipschitzWith_cos.dist_le_mul v u

/-- The mixed bound in difference-quotient form. For an L² convergence
argument, the quadratic term is controlled by fourth moments of the state
difference quotient. Both errors are multiplied by the tilt step size. -/
theorem phase_tilt_drift_difference_quotient (a x ell δ clock u v : ℝ) (hδ : δ ≠ 0) :
    ‖(drift a x (ell + δ) ![v, clock] 0 - drift a x ell ![u, clock] 0) / δ -
      (-a * Real.cos u - ell * Real.sin u) * ((v - u) / δ) -
      (Real.cos u - 1)‖ ≤
      (|a| + |ell|) * |δ| * ‖(v - u) / δ‖ ^ 2 + |δ| * ‖(v - u) / δ‖ := by
  have heq :
      (drift a x (ell + δ) ![v, clock] 0 - drift a x ell ![u, clock] 0) / δ -
        (-a * Real.cos u - ell * Real.sin u) * ((v - u) / δ) - (Real.cos u - 1) =
      (drift a x (ell + δ) ![v, clock] 0 - drift a x ell ![u, clock] 0 -
        (-a * Real.cos u - ell * Real.sin u) * (v - u) - δ * (Real.cos u - 1)) / δ := by
    field_simp [hδ]
  rw [heq, norm_div, Real.norm_eq_abs δ]
  apply (div_le_iff₀ (abs_pos.mpr hδ)).mpr
  have hn : ‖v - u‖ = |δ| * ‖(v - u) / δ‖ := by
    rw [norm_div, Real.norm_eq_abs δ, mul_comm |δ|,
      div_mul_cancel₀ _ (abs_ne_zero.mpr hδ)]
  refine (phase_tilt_drift_linearization a x ell δ clock u v).trans_eq ?_
  rw [hn]
  ring

end SineBetaPhaseFinite
