module

public import JointMoments.Limit

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The product of the one-point Barnes factor and the normalized trace
moment in equation (14) of arXiv:2005.13961v2. -/

open Filter MeasureTheory
open scoped Topology

namespace JointMoments

@[expose] public noncomputable section

theorem integral_normalizedTrace_absRpow {N : ℕ} (hN : 0 < N) (s h : ℝ) :
    (∫ x : Row N, |normalizedTrace x| ^ (2 * h) ∂huaPickrell N s) =
      traceRpowMoment N s h / (N : ℝ) ^ (2 * h) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have he (x : Row N) :
      |normalizedTrace x| ^ (2 * h) = |traceSum x| ^ (2 * h) / (N : ℝ) ^ (2 * h) := by
    unfold normalizedTrace
    rw [abs_div, abs_of_pos hN', Real.div_rpow (abs_nonneg _) hN'.le]
  simp_rw [he, integral_div, traceRpowMoment]

/-- The exact powers in equation (14) before passing to the limit. -/
theorem normalizedJointMoment_eq_product (hfinite : Proposition2_7) {N : ℕ} (hN : 0 < N)
    (s h : ℝ) (hs : -(1 / 2 : ℝ) < s) (hh : -(1 / 2 : ℝ) < h) (hhs : h < s + 1 / 2) :
    jointMoment N s h / (N : ℝ) ^ (s ^ 2 + 2 * h) =
      (jointMoment N s 0 / (N : ℝ) ^ (s ^ 2)) * (2 : ℝ) ^ (-2 * h) *
        (∫ x : Row N, |normalizedTrace x| ^ (2 * h) ∂huaPickrell N s) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [(hfinite N s h hN hs hh hhs).2.2,
    integral_normalizedTrace_absRpow hN s h, Real.rpow_add hN']
  ring

/-- Convergence of the two factors in (14) implies convergence of the
joint moment at the source powers and constants. -/
theorem tendsto_jointMoment_of_trace_limit (hfinite : Proposition2_7)
    (hBarnes : BarnesNormalization) (s h : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (hh : 0 ≤ h) (hhs : h < s + 1 / 2)
    (μ : ProbabilityMeasure Configuration)
    (htrace : Tendsto (fun n : ℕ =>
      ∫ x : Row (n + 1), |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s)
      atTop (𝓝 (principalRpowMoment μ h))) :
    Tendsto (fun n : ℕ => jointMoment (n + 1) s h /
      ((n : ℝ) + 1) ^ (s ^ 2 + 2 * h)) atTop (𝓝 (limitingMoment μ s h)) := by
  have ht := (((hBarnes s hs).2).mul_const ((2 : ℝ) ^ (-2 * h))).mul htrace
  refine ht.congr fun n => ?_
  rw [← Nat.cast_succ]
  exact (normalizedJointMoment_eq_product hfinite (Nat.succ_pos n) s h hs (by linarith) hhs).symm

end

end JointMoments
