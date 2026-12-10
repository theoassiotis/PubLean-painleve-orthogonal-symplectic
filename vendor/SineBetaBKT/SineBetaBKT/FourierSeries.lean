module

public import SineBetaBKT.FourierModes
public import SineBetaBKT.FourierWeights
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Absolute summation and the deterministic coefficient calculation in
Proposition 3.3 of arXiv:2610.13484v1. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT.Fourier

open scoped BigOperators Topology Asymptotics
open Filter

noncomputable def fourierSeries (a : ℝ) (u : Modes) : ℝ :=
  2 * ∑' n : ℕ, fourierWeight a (n + 1) * (u (↑(n + 1) : ℤ)).re

noncomputable def absoluteWeightSum (a : ℝ) : ℝ :=
  ∑' n : ℕ, |fourierWeight a (n + 1)|

/-- Uniformly bounded positive modes can be summed absolutely. -/
theorem summable_fourierSeries_terms {a C : ℝ} (ha : 0 < a) {u : Modes}
    (hu : ∀ n : ℕ, ‖u (↑(n + 1) : ℤ)‖ ≤ C) :
    Summable (fun n : ℕ => fourierWeight a (n + 1) * (u (↑(n + 1) : ℤ)).re) := by
  apply ((summable_abs_fourierWeight_succ ha).mul_right C).of_norm_bounded
  intro n
  simpa only [Real.norm_eq_abs, abs_mul] using
    mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hu n)) (abs_nonneg _)

/-- The summation operator has norm at most twice the absolute weight sum. -/
theorem abs_fourierSeries_le {a C : ℝ} (ha : 0 < a) {u : Modes}
    (hu : ∀ n : ℕ, ‖u (↑(n + 1) : ℤ)‖ ≤ C) :
    |fourierSeries a u| ≤ 2 * absoluteWeightSum a * C := by
  have hs := summable_fourierSeries_terms ha hu
  have hb : ∀ n : ℕ,
      ‖fourierWeight a (n + 1) * (u (↑(n + 1) : ℤ)).re‖ ≤
        |fourierWeight a (n + 1)| * C := by
    intro n
    simpa only [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (hu n)) (abs_nonneg _)
  have hsn := (((summable_abs_fourierWeight_succ ha).mul_right C).of_nonneg_of_le
    (fun n => norm_nonneg _) hb)
  have h := hsn.tsum_le_tsum hb ((summable_abs_fourierWeight_succ ha).mul_right C)
  rw [tsum_mul_right] at h
  have hh := (norm_tsum_le_tsum_norm hsn).trans h
  simpa [fourierSeries, absoluteWeightSum, abs_mul, mul_assoc] using
    mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)

/-- Additivity under the exact convergence hypotheses. -/
theorem fourierSeries_add_of_summable (a : ℝ) {u v : Modes}
    (hu : Summable (fun n : ℕ => fourierWeight a (n + 1) * (u ↑(n + 1)).re))
    (hv : Summable (fun n : ℕ => fourierWeight a (n + 1) * (v ↑(n + 1)).re)) :
    fourierSeries a (u + v) = fourierSeries a u + fourierSeries a v := by
  simp only [fourierSeries, Pi.add_apply, Complex.add_re, mul_add]
  rw [hu.tsum_add hv]
  ring

/-- Subtraction under the exact convergence hypotheses. -/
theorem fourierSeries_sub_of_summable (a : ℝ) {u v : Modes}
    (hu : Summable (fun n : ℕ => fourierWeight a (n + 1) * (u ↑(n + 1)).re))
    (hv : Summable (fun n : ℕ => fourierWeight a (n + 1) * (v ↑(n + 1)).re)) :
    fourierSeries a (u - v) = fourierSeries a u - fourierSeries a v := by
  simp only [fourierSeries, Pi.sub_apply, Complex.sub_re, mul_sub]
  rw [hu.tsum_sub hv]
  ring

/-- Real scalar multiplication commutes with Fourier summation. -/
theorem fourierSeries_real_smul (a c : ℝ) (u : Modes) :
    fourierSeries a ((c : ℂ) • u) = c * fourierSeries a u := by
  simp only [fourierSeries, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  simp_rw [show ∀ n : ℕ, fourierWeight a (n + 1) * (c * (u ↑(n + 1)).re) =
      c * (fourierWeight a (n + 1) * (u ↑(n + 1)).re) by intros; ring]
  rw [tsum_mul_left]
  ring

@[simp] theorem coefficient_one_at_one (a : ℝ) :
    coefficient a 1 1 = Complex.I * ((a + 1) / a : ℝ) := by
  simp [coefficient, B, diagonal, lower, upper, e0]
  ring

/-- Every positive first-order coefficient has zero real part. -/
theorem coefficient_one_re (a : ℝ) (n : ℕ) :
    (coefficient a 1 (↑(n + 1) : ℤ)).re = 0 := by
  by_cases hn : n = 0
  · subst n
    simp
  · rw [coefficient_support a 1 _ (Or.inr (by omega))]
    rfl

@[simp] theorem coefficient_two_at_one {a : ℝ} (ha : a ≠ 0) :
    coefficient a 2 1 = (((decay a - 1) * (a + 1) / a : ℝ) : ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp [coefficient, B, diagonal, lower, upper, e0, decay]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

@[simp] theorem coefficient_two_at_two {a : ℝ} (ha : a ≠ 0) :
    coefficient a 2 2 = ((-((a + 1) * (a + 2) / a ^ 2) : ℝ) : ℂ) := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  simp [coefficient, B, diagonal, lower, upper, e0]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Positive coefficients retain the finite support of their recurrence. -/
theorem summable_coefficient_terms (a : ℝ) (j : ℕ) :
    Summable (fun n : ℕ => fourierWeight a (n + 1) *
      (coefficient a j (↑(n + 1) : ℤ)).re) := by
  apply summable_of_ne_finset_zero (s := Finset.range j)
  intro n hn
  have hz := coefficient_support a j (↑(n + 1) : ℤ) (Or.inr (by
    simp only [Finset.mem_range, not_lt] at hn
    omega))
  rw [hz]
  simp

/-- The second-order coefficients give exactly the universal coefficient -p. -/
theorem fourierSeries_coefficient_two {a : ℝ} (ha : 0 < a) :
    fourierSeries a (coefficient a 2) = -decay a := by
  have hsum : (∑' n : ℕ, fourierWeight a (n + 1) *
      (coefficient a 2 (↑(n + 1) : ℤ)).re) =
      ∑ n ∈ Finset.range 2, fourierWeight a (n + 1) *
        (coefficient a 2 (↑(n + 1) : ℤ)).re := by
    apply tsum_eq_sum
    intro n hn
    rw [coefficient_support a 2 _ (Or.inr (by
      simp only [Finset.mem_range, not_lt] at hn
      omega))]
    simp
  unfold fourierSeries
  rw [hsum]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceAdd, Nat.cast_ofNat, zero_add]
  rw [coefficient_two_at_one ha.ne', coefficient_two_at_two ha.ne']
  simp only [Complex.ofReal_re, fourierWeight_one, fourierWeight_two, decay]
  field_simp
  ring

private theorem approximation_re (a x : ℝ) (n : ℕ) :
    (approximation a x (↑(n + 1) : ℤ)).re =
      (x⁻¹) ^ 2 * (coefficient a 2 (↑(n + 1) : ℤ)).re +
      (x⁻¹) ^ 3 * (coefficient a 3 (↑(n + 1) : ℤ)).re := by
  simp only [approximation, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.add_re, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, coefficient_one_re, mul_zero, e0]
  rw [ite_eq_right (by omega)]
  simp

/-- The finite approximation is summable without any boundedness assumption. -/
theorem summable_approximation_terms (a x : ℝ) :
    Summable (fun n : ℕ => fourierWeight a (n + 1) *
      (approximation a x (↑(n + 1) : ℤ)).re) := by
  have h2 := (summable_coefficient_terms a 2).mul_left ((x⁻¹) ^ 2)
  have h3 := (summable_coefficient_terms a 3).mul_left ((x⁻¹) ^ 3)
  convert h2.add h3 using 1
  ext n
  rw [approximation_re]
  ring

/-- Exact evaluation of the inverse-power approximation after Fourier summation. -/
theorem fourierSeries_approximation {a : ℝ} (ha : 0 < a) (x : ℝ) :
    fourierSeries a (approximation a x) =
      -decay a * (x⁻¹) ^ 2 + fourierSeries a (coefficient a 3) * (x⁻¹) ^ 3 := by
  simp only [fourierSeries, approximation_re]
  simp_rw [mul_add,
    show ∀ n : ℕ, fourierWeight a (n + 1) *
      ((x⁻¹) ^ 2 * (coefficient a 2 ↑(n + 1)).re) =
      (fourierWeight a (n + 1) * (coefficient a 2 ↑(n + 1)).re) * (x⁻¹) ^ 2 by
      intros; ring,
    show ∀ n : ℕ, fourierWeight a (n + 1) *
      ((x⁻¹) ^ 3 * (coefficient a 3 ↑(n + 1)).re) =
      (fourierWeight a (n + 1) * (coefficient a 3 ↑(n + 1)).re) * (x⁻¹) ^ 3 by
      intros; ring]
  rw [Summable.tsum_add ((summable_coefficient_terms a 2).mul_right _)
    ((summable_coefficient_terms a 3).mul_right _), tsum_mul_right, tsum_mul_right]
  have hc := fourierSeries_coefficient_two ha
  dsimp [fourierSeries] at hc
  simp only [Nat.cast_add, Nat.cast_one] at hc ⊢
  linear_combination (x⁻¹) ^ 2 * hc

/-- A strict gap between power exponents gives the nonoscillating little-o envelope. -/
theorem rpow_neg_isLittleO_rpow_neg {γ η : ℝ} (hγη : η < γ) :
    (fun x : ℝ => x ^ (-γ)) =o[atTop] (fun x : ℝ => x ^ (-η)) := by
  apply (Asymptotics.isLittleO_iff_tendsto' ?_).mpr
  · have ht := tendsto_rpow_neg_atTop (sub_pos.mpr hγη)
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [← Real.rpow_sub hx]
    congr 1
    ring
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    intro hz
    exact False.elim ((ne_of_gt (Real.rpow_pos_of_pos hx (-η))) hz)

/-- Uniform power bounds on mode errors pass through the absolutely summable weights. -/
theorem fourierSeries_isBigO_of_uniform_rpow
    {a C γ : ℝ} (ha : 0 < a) {error : ℝ → Modes}
    (he : ∀ x : ℝ, 1 ≤ x → ∀ n : ℕ,
      ‖error x (↑(n + 1) : ℤ)‖ ≤ C * x ^ (-γ)) :
    (fun x : ℝ => fourierSeries a (error x)) =O[atTop]
      (fun x : ℝ => x ^ (-γ)) := by
  apply Asymptotics.IsBigO.of_bound (2 * absoluteWeightSum a * C)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have h := abs_fourierSeries_le ha (he x hx)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hx) (-γ)),
    mul_assoc] using h

/-- Summed mode errors with exponent γ > η are little-o of x^(-η). -/
theorem fourierSeries_isLittleO_of_uniform_rpow
    {a C γ η : ℝ} (ha : 0 < a) (hγη : η < γ) {error : ℝ → Modes}
    (he : ∀ x : ℝ, 1 ≤ x → ∀ n : ℕ,
      ‖error x (↑(n + 1) : ℤ)‖ ≤ C * x ^ (-γ)) :
    (fun x : ℝ => fourierSeries a (error x)) =o[atTop]
      (fun x : ℝ => x ^ (-η)) :=
  (fourierSeries_isBigO_of_uniform_rpow ha he).trans_isLittleO
    (rpow_neg_isLittleO_rpow_neg hγη)

/-- The approximation already has the required subcritical nonoscillating asymptotic. -/
theorem fourierSeries_approximation_isLittleO {a : ℝ} (ha : 0 < a) :
    (fun x : ℝ => fourierSeries a (approximation a x) -
      (-decay a * (x⁻¹) ^ 2)) =o[atTop] (fun x : ℝ => x ^ (-2 : ℝ)) := by
  have h := (rpow_neg_isLittleO_rpow_neg (γ := 3) (η := 2) (by norm_num)).const_mul_left
    (fourierSeries a (coefficient a 3))
  simp only [fourierSeries_approximation ha, add_sub_cancel_left]
  convert h using 1
  funext x
  simp [inv_pow]

/-- Summation step of Proposition 3.3: a uniform residual gain beyond x⁻²
identifies the universal leading term of the correlation series. -/
theorem fourierSeries_subcritical_of_uniform_residual
    {a C γ : ℝ} (ha : 0 < a) (hγ : 2 < γ) {q : ℝ → Modes}
    (hr : ∀ x : ℝ, 1 ≤ x → ∀ n : ℕ,
      ‖residual a q x (↑(n + 1) : ℤ)‖ ≤ C * x ^ (-γ)) :
    (fun x : ℝ => fourierSeries a (q x) -
      (-decay a * (x⁻¹) ^ 2)) =o[atTop] (fun x : ℝ => x ^ (-2 : ℝ)) := by
  have h1 := fourierSeries_isLittleO_of_uniform_rpow ha hγ hr
  have h2 := fourierSeries_approximation_isLittleO ha
  apply (h1.add h2).congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hs := fourierSeries_add_of_summable a
    (summable_fourierSeries_terms ha (hr x hx)) (summable_approximation_terms a x)
  have heq : residual a q x + approximation a x = q x := by
    simp [residual]
  rw [heq] at hs
  linarith

end SineBetaBKT.Fourier
