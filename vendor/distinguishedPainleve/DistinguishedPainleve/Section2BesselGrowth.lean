import DistinguishedPainleve.Moments
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Bounds

/-! The scalar modified Bessel bound in equation (63) of arXiv:2009.04760v3. -/

open scoped BigOperators

namespace DistinguishedPainleve

noncomputable section

private theorem factorial_two_mul_le (k : ℕ) :
    (2 * k).factorial ≤ 4 ^ k * k.factorial * k.factorial := by
  rw [Nat.two_mul, ← Nat.add_choose_mul_factorial_mul_factorial]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  calc
    (k + k).choose k ≤ 2 ^ (k + k) := Nat.choose_le_two_pow _ _
    _ = 4 ^ k := by rw [← Nat.two_mul, pow_mul]; rfl

private theorem factorial_bessel_comparison (m k : ℕ) :
    ((2 * k).factorial : ℝ) * (m.factorial : ℝ) ≤
      (4 : ℝ) ^ k * ((k.factorial : ℝ) * ((k + m).factorial : ℝ)) := by
  have h₁ : ((2 * k).factorial : ℝ) ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast factorial_two_mul_le k
  have h₂ : (k.factorial : ℝ) * (m.factorial : ℝ) ≤ ((k + m).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (k + m))
      (Nat.factorial_mul_factorial_dvd_factorial_add k m)
  calc
    _ ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) * (k.factorial : ℝ) * (m.factorial : ℝ) :=
      mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = (4 : ℝ) ^ k * (k.factorial : ℝ) * ((k.factorial : ℝ) * (m.factorial : ℝ)) := by ring
    _ ≤ (4 : ℝ) ^ k * (k.factorial : ℝ) * ((k + m).factorial : ℝ) :=
      mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ = _ := mul_assoc _ _ _

private theorem modifiedBesselSeries_square_argument_le (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    modifiedBesselSeries m (t ^ 2 / 4) ≤ Real.exp t / (m.factorial : ℝ) := by
  let f : ℕ → ℝ := fun k => (t ^ 2 / 4) ^ k /
    ((k.factorial : ℝ) * ((k + m).factorial : ℝ))
  let g : ℕ → ℝ := fun n => (m.factorial : ℝ)⁻¹ * (t ^ n / (n.factorial : ℝ))
  let e : ℕ → ℕ := fun k => 2 * k
  have he : Function.Injective e := fun i j h => by dsimp [e] at h; omega
  have hf₀ (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hg₀ (n : ℕ) : 0 ≤ g n := by dsimp [g]; positivity
  have hg : Summable g := (Real.summable_pow_div_factorial t).mul_left _
  have hfg (k : ℕ) : f k ≤ g (e k) := by
    unfold f g e
    rw [div_pow, ← pow_mul, div_div]
    calc
      _ ≤ t ^ (2 * k) / (((2 * k).factorial : ℝ) * (m.factorial : ℝ)) := by
        exact div_le_div_of_nonneg_left (pow_nonneg ht _) (by positivity)
          (factorial_bessel_comparison m k)
      _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv (_ / _), mul_comm]
  have hf : Summable f := Summable.of_nonneg_of_le hf₀ hfg (hg.comp_injective he)
  change (∑' k, f k) ≤ _
  calc
    _ ≤ ∑' n, g n := Summable.tsum_le_tsum_of_inj e he (fun n _ => hg₀ n) hfg hf hg
    _ = _ := by
      simp only [g, tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      rw [div_eq_mul_inv, mul_comm]

/-- Equation (63) in the regularization used for the determinant (60). -/
theorem modifiedBesselSeries_le_exp_sqrt (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    modifiedBesselSeries m u ≤ Real.exp (2 * Real.sqrt u) / (m.factorial : ℝ) := by
  have h := modifiedBesselSeries_square_argument_le m (t := 2 * Real.sqrt u) (by positivity)
  rw [show (2 * Real.sqrt u) ^ 2 / 4 = u by
    rw [mul_pow, Real.sq_sqrt hu]
    ring] at h
  exact h

/-- Equation (63) with the original Bessel power restored. The product on the
left is (I_m(t)) from the series (65) for nonnegative (t). -/
theorem scaled_modifiedBesselSeries_le_exp (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (t / 2) ^ m * modifiedBesselSeries m (t ^ 2 / 4) ≤
      (t ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ))) * Real.exp t := by
  calc
    _ ≤ (t / 2) ^ m * (Real.exp t / (m.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left (modifiedBesselSeries_square_argument_le m ht) (by positivity)
    _ = _ := by
      rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring

end

end DistinguishedPainleve
