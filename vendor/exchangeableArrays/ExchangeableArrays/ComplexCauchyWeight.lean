module

public import ExchangeableArrays.CauchyMomentBounds
public import ExchangeableArrays.LaplaceParameter
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Ring

/-! The complex Cauchy weight and the strict half-plane of its weighted integrals. -/

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace ExchangeableArrays

/-- The logarithm of the product of the positive one-coordinate bases. -/
def cauchyLogSum {N : ℕ} (x : Fin N → ℝ) : ℝ := ∑ i, Real.log (1 + x i ^ 2)

theorem cauchyLogSum_nonneg {N : ℕ} (x : Fin N → ℝ) : 0 ≤ cauchyLogSum x :=
  Finset.sum_nonneg fun i _ => Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg (x i)))

/-- The unnormalised numerator of (9), for complex `s`. -/
def complexCauchyDensityWeight (N : ℕ) (s : ℂ) (x : Fin N → ℝ) : ℂ :=
  (squaredVandermonde x : ℂ) * ∏ i, ((1 + x i ^ 2 : ℝ) : ℂ) ^ (-(N : ℂ) - s)

theorem complexCauchyDensityWeight_eq_exp (N : ℕ) (s : ℂ) (x : Fin N → ℝ) :
    complexCauchyDensityWeight N s x =
      (squaredVandermonde x : ℂ) * Complex.exp (-((N : ℂ) + s) * (cauchyLogSum x : ℂ)) := by
  unfold complexCauchyDensityWeight cauchyLogSum
  rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hp : 0 < 1 + x i ^ 2 := by positivity
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'),
    ← Complex.ofReal_log hp.le]
  congr 1
  ring

theorem norm_complexCauchyDensityWeight (N : ℕ) (s : ℂ) (x : Fin N → ℝ) :
    ‖complexCauchyDensityWeight N s x‖ = cauchyDensityWeight N s.re x := by
  rw [complexCauchyDensityWeight_eq_exp, cauchyDensityWeight, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Complex.norm_exp, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re,
    Complex.add_re, Complex.natCast_re]
  congr 1
  rw [cauchyLogSum, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (by positivity : 0 < 1 + x i ^ 2), mul_comm]

theorem complexCauchyDensityWeight_ofReal (N : ℕ) (s : ℝ) (x : Fin N → ℝ) :
    complexCauchyDensityWeight N (s : ℂ) x = (cauchyDensityWeight N s x : ℂ) := by
  unfold complexCauchyDensityWeight cauchyDensityWeight
  rw [Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Complex.ofReal_cpow (by positivity : 0 ≤ 1 + x i ^ 2)]
  congr 1
  push_cast
  ring

/-- Weighted Cauchy expectations are holomorphic throughout the strict
per-coordinate moment domain. This is the integral step in Lemma 4.1. -/
theorem differentiableOn_integral_complexCauchyDensityWeight (N : ℕ) (p : ℝ)
    (f : (Fin N → ℝ) → ℂ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ C * ∏ i, (1 + x i ^ 2) ^ (p / 2)) :
    DifferentiableOn ℂ (fun s => ∫ x, f x * complexCauchyDensityWeight N s x)
      {s | (p - 1) / 2 < s.re} := by
  let g : (Fin N → ℝ) → ℂ := fun x => (squaredVandermonde x : ℂ) * f x
  have hV : Continuous (squaredVandermonde (N := N)) := by
    unfold squaredVandermonde
    simp_rw [Matrix.det_vandermonde]
    fun_prop
  have hg : Measurable g := (Complex.continuous_ofReal.measurable.comp hV.measurable).mul hf
  have hlog : Measurable (cauchyLogSum (N := N)) := by unfold cauchyLogSum; fun_prop
  have hInt (b : ℝ) (hb : (N : ℝ) + (p - 1) / 2 < b) :
      Integrable (fun x => Real.exp (-b * cauchyLogSum x) * ‖g x‖) := by
    have hp : p < 2 * (b - (N : ℝ)) + 1 := by linarith
    have h := (integrable_smul_cauchyDensityWeight_of_bound N hp f hf.aestronglyMeasurable C hbound).norm
    apply h.congr (ae_of_all _ fun x => ?_)
    dsimp only [g]
    have hNorm := norm_complexCauchyDensityWeight N ((b - (N : ℝ) : ℝ) : ℂ) x
    rw [Complex.ofReal_re] at hNorm
    rw [norm_smul, Real.norm_eq_abs, ← hNorm,
      abs_of_nonneg (norm_nonneg _), complexCauchyDensityWeight_eq_exp, norm_mul, norm_mul,
      Complex.norm_exp, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.add_re,
      Complex.neg_re, add_sub_cancel, mul_zero, sub_zero]
    ac_rfl
  have hDiff := differentiableOn_laplaceWeightedIntegral volume hlog cauchyLogSum_nonneg hg hInt
  have hMap : MapsTo (fun s : ℂ => (N : ℂ) + s) {s | (p - 1) / 2 < s.re}
      {s | (N : ℝ) + (p - 1) / 2 < s.re} := by
    intro s hs
    change (N : ℝ) + (p - 1) / 2 < ((N : ℂ) + s).re
    change (p - 1) / 2 < s.re at hs
    rw [Complex.add_re, Complex.natCast_re]
    linarith
  have h := hDiff.comp (differentiable_id.const_add _).differentiableOn hMap
  convert h using 1
  funext s
  apply integral_congr_ae
  apply ae_of_all
  intro x
  change f x * complexCauchyDensityWeight N s x =
    Complex.exp (-((N : ℂ) + s) * (cauchyLogSum x : ℂ)) * g x
  rw [complexCauchyDensityWeight_eq_exp]
  dsimp only [g]
  ac_rfl

end ExchangeableArrays
