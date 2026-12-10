module

public import JointMoments.Limit

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The algebraic passage from (28) to the limiting sigma equation in
Proposition 1.6 of arXiv:2005.13961v2, pp. 26–27. The finite equation and the
derivative convergence are explicit inputs to this passage. -/

open Filter
open scoped Topology

namespace JointMoments

@[expose] public noncomputable section


 
def scaledSigmaPainleveV (s r : ℝ) (g : ℝ → ℝ) (t : ℝ) : Prop :=
  (t * deriv (deriv g) t) ^ 2 =
    -4 * t * (deriv g t) ^ 3 + (4 * s ^ 2 + 4 * g t + r ^ 2 * t ^ 2) * (deriv g t) ^ 2 +
      t * (1 + 2 * r * s - 2 * r ^ 2 * g t) * deriv g t - (1 + 2 * r * s - r ^ 2 * g t) * g t

/-- The convergence in (27) passes every term of (28) to Painlevé III
at a fixed point of the common interval. -/
theorem sigmaPainleveIII_of_scaled_limit (s t : ℝ) (g : ℕ → ℝ → ℝ) (G : ℝ → ℝ)
    (hV : ∀ᶠ n : ℕ in atTop, scaledSigmaPainleveV s (((n : ℝ) + 1)⁻¹) (g n) t)
    (h0 : Tendsto (fun n => g n t) atTop (𝓝 (G t)))
    (h1 : Tendsto (fun n => deriv (g n) t) atTop (𝓝 (deriv G t)))
    (h2 : Tendsto (fun n => deriv (deriv (g n)) t) atTop (𝓝 (deriv (deriv G) t))) :
    SigmaPainleveIII s G t := by
  let r := fun n : ℕ => ((n : ℝ) + 1)⁻¹
  have hRecip : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hRecipSq : Tendsto (fun n => r n ^ 2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hRecip.pow 2
  have hC₁ : Tendsto (fun n => 4 * s ^ 2 + 4 * g n t + r n ^ 2 * t ^ 2)
      atTop (𝓝 (4 * s ^ 2 + 4 * G t)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds.add (h0.const_mul 4)).add (hRecipSq.mul_const (t ^ 2))
  have hC₂ (c : ℝ) : Tendsto (fun n => 1 + 2 * r n * s - c * r n ^ 2 * g n t) atTop (𝓝 1) := by
    simpa only [mul_zero, zero_mul, add_zero, sub_zero] using
      (tendsto_const_nhds.add ((hRecip.const_mul 2).mul_const s)).sub ((hRecipSq.const_mul c).mul h0)
  have hLeft := (h2.const_mul t).pow 2
  have hCubic := (h1.pow 3).const_mul (-4 * t)
  have hQuadratic := hC₁.mul (h1.pow 2)
  have hLinear := ((hC₂ 2).const_mul t).mul h1
  have hConstant := (hC₂ 1).mul h0
  have hRight : Tendsto (fun n =>
        -4 * t * (deriv (g n) t) ^ 3 + (4 * s ^ 2 + 4 * g n t + r n ^ 2 * t ^ 2) * (deriv (g n) t) ^ 2 +
          t * (1 + 2 * r n * s - 2 * r n ^ 2 * g n t) * deriv (g n) t -
          (1 + 2 * r n * s - r n ^ 2 * g n t) * g n t) atTop
      (𝓝 (-4 * t * (deriv G t) ^ 3 + (4 * s ^ 2 + 4 * G t) * (deriv G t) ^ 2 +
        t * deriv G t - G t)) := by
    simpa only [one_mul, mul_one] using ((hCubic.add hQuadratic).add hLinear).sub hConstant
  have hRight' := hRight.congr' (hV.mono fun n hn => (show _ = _ from hn).symm)
  exact tendsto_nhds_unique hLeft hRight'

end
end JointMoments
