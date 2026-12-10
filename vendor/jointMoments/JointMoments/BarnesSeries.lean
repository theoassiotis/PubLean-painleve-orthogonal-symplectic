import JointMoments.Limit
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring









 

open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace JointMoments

theorem abs_log_one_add_remainder_le {x : ℝ} (hx : |x| ≤ 1/2) :
    |Real.log (1+x) - x + x^2/2| ≤ 2*|x|^3 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 2
  norm_num [Finset.sum_range_succ, abs_neg] at h
  have harg : -x + x^2/2 + Real.log (1+x) = Real.log (1+x)-x+x^2/2 := by ring
  rw [harg] at h
  refine h.trans ?_
  have hp : 0 < 1 - |x| := by linarith
  apply (div_le_iff₀ hp).mpr
  nlinarith only [mul_nonneg (show 0 ≤ 1 - 2*|x| by linarith) (pow_nonneg (abs_nonneg x) 3)]

/-- The real Weierstrass series used to define the log Barnes G factor
converges absolutely. Its tail is bounded by a constant times (n+1)⁻². -/
theorem summable_logBarnesGOneAdd_terms (u : ℝ) :
    Summable (fun n : ℕ => ((n : ℝ)+1)*Real.log (1+u/((n : ℝ)+1)) - u +
      u^2/(2*((n : ℝ)+1))) := by
  let f (n : ℕ) := ((n : ℝ)+1)*Real.log (1+u/((n : ℝ)+1)) - u + u^2/(2*((n : ℝ)+1))
  have hS : Summable (fun n : ℕ => 1 / (((n : ℝ)+1)^2)) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  refine Summable.of_norm_bounded_eventually_nat (g := fun n => (2*|u|^3)*(1/((n : ℝ)+1)^2))
    (hS.mul_left _) ?_
  let M := ⌈2*|u|⌉₊
  filter_upwards [eventually_ge_atTop M] with n hn
  let a := (n : ℝ)+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 2*|u| ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  have hh : |u/a| ≤ 1/2 := by
    rw [abs_div, abs_of_pos ha, div_le_iff₀ ha]
    dsimp [a]
    linarith
  change ‖f n‖ ≤ _
  have he : f n = a*(Real.log (1+u/a) - u/a + (u/a)^2/2) := by
    change a*Real.log (1+u/a) - u + u^2/(2*a) = _
    field_simp [ha.ne']
  rw [Real.norm_eq_abs, he, abs_mul, abs_of_pos ha]
  calc
    _ ≤ a*(2*|u/a|^3) := mul_le_mul_of_nonneg_left (abs_log_one_add_remainder_le hh) ha.le
    _ = _ := by
      rw [abs_div, abs_of_pos ha]
      change a*(2*(|u|/a)^3) = (2*|u|^3)*(1/a^2)
      field_simp [ha.ne']

end JointMoments
