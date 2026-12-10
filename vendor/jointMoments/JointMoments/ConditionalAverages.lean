module

public import JointMoments.Finite
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The centered conditional Jensen estimate in Lemma 2.12 of
arXiv:2005.13961v2, evaluated in one conditional product law. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace JointMoments

@[expose] public noncomputable section

/-- The variance of an average in a repeated product law is the scalar
variance divided by the sample size. -/
theorem variance_normalizedTrace_pi {N : ℕ} (hN : 0 < N)
    (ν : ProbabilityMeasure ℝ) (h₂ : MemLp (id : ℝ → ℝ) 2 (ν : Measure ℝ)) :
    Var[normalizedTrace (N := N); Measure.pi (fun _ : Fin N => ν.toMeasure)] =
      Var[(id : ℝ → ℝ); ν.toMeasure] / (N : ℝ) := by
  let X : Fin N → Row N → ℝ := fun i x => x i
  have hvar := variance_sum_pi (X := fun _ : Fin N => (id : ℝ → ℝ)) (fun _ => h₂)
  change Var[(∑ i : Fin N, X i); Measure.pi (fun _ : Fin N => ν.toMeasure)] =
    ∑ _ : Fin N, Var[(id : ℝ → ℝ); ν.toMeasure] at hvar
  have hmean : normalizedTrace (N := N) = fun x =>
      (N : ℝ)⁻¹ * ((∑ i : Fin N, X i) x) := by
    funext x
    simp only [normalizedTrace, traceSum, Finset.sum_apply, X, div_eq_inv_mul]
  rw [hmean, variance_const_mul, hvar]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- The conditional estimate of Lemma 2.12. Given a fixed conditional law
`ν`, center the diagonal average by its conditional mean, apply Jensen to
its square, and use the variance of the independent sum. -/
theorem centeredAverage_rpow_le {N : ℕ} (hN : 0 < N) (p : ℝ) (hp : 0 ≤ p) (hp₂ : p ≤ 2)
    (ν : ProbabilityMeasure ℝ) (h₂ : MemLp (id : ℝ → ℝ) 2 (ν : Measure ℝ)) :
    let μ := Measure.pi (fun _ : Fin N => ν.toMeasure)
    let m := ∫ x : ℝ, x ∂ν.toMeasure
    Integrable (fun x : Row N => |normalizedTrace x - m| ^ p) μ ∧
      (∫ x : Row N, |normalizedTrace x - m| ^ p ∂μ) ≤
        (Var[(id : ℝ → ℝ); ν.toMeasure] / (N : ℝ)) ^ (p / 2) := by
  dsimp only
  let μ := Measure.pi (fun _ : Fin N => ν.toMeasure)
  let m := ∫ x : ℝ, x ∂ν.toMeasure
  let C := fun x : Row N => normalizedTrace x - m
  have hφ : Continuous (normalizedTrace (N := N)) := by
    unfold normalizedTrace traceSum
    fun_prop
  have hcoord (i : Fin N) : MemLp (fun x : Row N => x i) 2 μ :=
    h₂.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => ν.toMeasure) i)
  have hcoordInt (i : Fin N) : (∫ x : Row N, x i ∂μ) = m := by
    exact integral_eval
  have hm : (∫ x : Row N, normalizedTrace x ∂μ) = m := by
    unfold normalizedTrace traceSum
    rw [integral_div, integral_finsetSum _ (fun i _ => (hcoord i).integrable (by norm_num))]
    simp only [hcoordInt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ m (by exact_mod_cast hN.ne')
  have hA : MemLp (normalizedTrace (N := N)) 2 μ := by
    unfold normalizedTrace traceSum
    simpa only [div_eq_mul_inv] using
      (memLp_finsetSum Finset.univ (fun i _ => hcoord i)).mul_const ((N : ℝ)⁻¹)
  have hC : Continuous C := hφ.sub continuous_const
  have hC₂ : MemLp C 2 μ := hA.sub (memLp_const _)
  have hsquare : Integrable (fun x : Row N => C x ^ 2) μ :=
    (memLp_two_iff_integrable_sq hC.measurable.aestronglyMeasurable).mp hC₂
  have hsquareInt : (∫ x : Row N, C x ^ 2 ∂μ) =
      Var[(id : ℝ → ℝ); ν.toMeasure] / (N : ℝ) := by
    rw [← variance_normalizedTrace_pi hN ν h₂, variance_eq_integral hφ.measurable.aemeasurable, hm]
  have hpow (x : Row N) : |C x| ^ p = (C x ^ (2 : ℕ)) ^ (p / 2) := by
    rw [← sq_abs (C x), ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
    rw [show (2 : ℝ) * (p / 2) = p by ring]
  have hq : 0 ≤ p / 2 := by positivity
  have hi : Integrable (fun x : Row N => (C x ^ (2 : ℕ)) ^ (p / 2)) μ := by
    refine ((integrable_const (1 : ℝ)).add hsquare).mono' (by fun_prop) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (by positivity)]
    change (C x ^ (2 : ℕ)) ^ (p / 2) ≤ 1 + C x ^ 2
    by_cases hx : C x ^ (2 : ℕ) ≤ 1
    · have he := Real.rpow_le_rpow (sq_nonneg (C x)) hx hq
      rw [Real.one_rpow] at he
      linarith [sq_nonneg (C x)]
    · have he := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) (show p / 2 ≤ 1 by linarith)
      rw [Real.rpow_one] at he
      linarith
  have he := (Real.concaveOn_rpow hq (show p / 2 ≤ 1 by linarith)).le_map_integral
    (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (Eventually.of_forall fun x => show 0 ≤ C x ^ (2 : ℕ) by positivity) hsquare hi
  rw [hsquareInt] at he
  change Integrable (fun x : Row N => |C x| ^ p) μ ∧
    (∫ x : Row N, |C x| ^ p ∂μ) ≤ _
  simpa only [hpow] using And.intro hi he

end

end JointMoments
