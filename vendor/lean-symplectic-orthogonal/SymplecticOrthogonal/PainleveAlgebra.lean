module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Rescaling the polynomial right-hand side in equation (8). -/

@[expose] public section

namespace SymplecticOrthogonal

def jacobiSigmaRhs (N a b t σ p : ℝ) : ℝ :=
  let C := N * (a + b + N)
  (-4 : ℝ) * p ^ 3 * t + (a ^ 2 + 2 * a * t + 4 * b * t + t ^ 2 + 4 * σ) * p ^ 2 +
    (-2 * (a + 2 * b + t) * σ + 2 * (a + t) * C) * p + (σ - C) ^ 2

/-- The right-hand side after scaling time by `1/N²`, with `u = 1/N`. -/
def scaledJacobiSigmaRhs (u a b t σ p : ℝ) : ℝ :=
  let v := t * u ^ 2
  let C := 1 + (a + b) * u
  (-4 : ℝ) * p ^ 3 * t + (a ^ 2 + 2 * a * v + 4 * b * v + v ^ 2 + 4 * σ) * p ^ 2 +
    (-2 * (a + 2 * b + v) * σ * u ^ 2 + 2 * (a + v) * C) * p +
    (σ * u ^ 2 - C) ^ 2

theorem jacobiSigmaRhs_rescale (N a b t σ p : ℝ) (hN : N ≠ 0) :
    jacobiSigmaRhs N a b (t / N ^ 2) σ (N ^ 2 * p) =
      N ^ 4 * scaledJacobiSigmaRhs (1 / N) a b t σ p := by
  unfold jacobiSigmaRhs scaledJacobiSigmaRhs
  dsimp only
  field_simp [hN]
  ring

/-- At `u = 0`, the residual is the polynomial in (5). -/
theorem scaledJacobiSigma_residual_zero (a t σ p q : ℝ) :
    (t * q) ^ 2 - scaledJacobiSigmaRhs 0 a 0 t σ p =
      (t * q) ^ 2 + 4 * p ^ 2 * (t * p - σ) - (a * p + 1) ^ 2 := by
  unfold scaledJacobiSigmaRhs
  ring

end SymplecticOrthogonal
