module

public import PainleveOrthogonalSymplectic.ModifiedBessel
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic

/-! Uniform estimates for the gamma-weighted Laplace integral underlying
DLMF 10.32.8 and the K expansion 10.40.2. Equality with the series-defined
Bessel K function is a separate connection problem. -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The closed sector of opening 4π/3, expressed without an argument convention. -/
def kExpansionSector (z : ℂ) : Prop := -‖z‖ / 2 ≤ z.re

/-- Separation from the negative-axis branch cut along the entire Laplace ray. -/
theorem norm_one_add_lower_on_kSector {w : ℂ} (hw : kExpansionSector w) :
    (1 + ‖w‖) / 2 ≤ ‖1 + w‖ := by
  have hsq : ‖1 + w‖ ^ 2 = 1 + 2 * w.re + ‖w‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
      Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    ring
  have hq := norm_nonneg w
  have hb := norm_nonneg (1 + w)
  have hs := sq_nonneg (‖w‖ - 1)
  dsimp [kExpansionSector] at hw
  nlinarith

/-- A real power on the closed sector grows at most polynomially. -/
theorem exists_cpow_polynomial_bound_on_kSector (b : ℝ) :
    ∃ (m : ℕ) (B : ℝ), 0 < B ∧ ∀ w : ℂ, kExpansionSector w →
      ‖(1 + w) ^ (b : ℂ)‖ ≤ B * (1 + ‖w‖) ^ m := by
  let m : ℕ := ⌈max b 0⌉₊
  let B : ℝ := 1 + (1 / 2 : ℝ) ^ b
  have hB : 0 < B := by dsimp [B]; positivity
  have hm : b ≤ (m : ℝ) := (le_max_left b 0).trans (Nat.le_ceil _)
  refine ⟨m, B, hB, fun w hw => ?_⟩
  rw [Complex.norm_cpow_real]
  have hBase : 0 < ‖1 + w‖ := (by positivity : (0 : ℝ) < (1 + ‖w‖) / 2).trans_le
    (norm_one_add_lower_on_kSector hw)
  have hUpper : ‖1 + w‖ ≤ 1 + ‖w‖ := by simpa only [norm_one] using norm_add_le (1 : ℂ) w
  have hOne : 1 ≤ (1 + ‖w‖) ^ m := one_le_pow₀ (by linarith [norm_nonneg w])
  by_cases hb : 0 ≤ b
  · calc
      _ ≤ (1 + ‖w‖) ^ b := Real.rpow_le_rpow hBase.le hUpper hb
      _ ≤ (1 + ‖w‖) ^ (m : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w]) hm
      _ = (1 + ‖w‖) ^ m := Real.rpow_natCast _ _
      _ ≤ B * (1 + ‖w‖) ^ m := le_mul_of_one_le_left (by positivity) (by dsimp [B]; linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) b])
  · have hLower : (1 / 2 : ℝ) ≤ ‖1 + w‖ :=
      (by linarith [norm_nonneg w] : (1 / 2 : ℝ) ≤ (1 + ‖w‖) / 2).trans
        (norm_one_add_lower_on_kSector hw)
    calc
      _ ≤ (1 / 2 : ℝ) ^ b := Real.rpow_le_rpow_of_nonpos (by norm_num) hLower (not_le.mp hb).le
      _ ≤ B := by dsimp [B]; linarith
      _ ≤ B * (1 + ‖w‖) ^ m := le_mul_of_one_le_right hB.le hOne

/-- The proposed normalized K Laplace integral, after extracting
`exp(-z) * sqrt(pi/(2z))`. Its integral exponent is `b = ν - 1/2`. -/
def kLaplaceIntegral (b : ℝ) (z : ℂ) : ℂ :=
  (Real.Gamma (b + 1) : ℂ)⁻¹ * ∫ t : ℝ in Ioi 0,
    ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * (1 + (t : ℂ) / (2 * z)) ^ (b : ℂ)

/-- Finite binomial polynomial in its principal-branch normalization. -/
def kBinomialPartial (b : ℝ) (N : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, Ring.choose (b : ℂ) n * w ^ n

private theorem norm_kBinomialPartial_le (b : ℝ) (N : ℕ) (w : ℂ) :
    ‖kBinomialPartial b N w‖ ≤
      (∑ n ∈ Finset.range N, ‖Ring.choose (b : ℂ) n‖) * (1 + ‖w‖) ^ N := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ Finset.range N, ‖Ring.choose (b : ℂ) n‖ * (1 + ‖w‖) ^ N := by
      apply Finset.sum_le_sum
      intro n hn
      rw [norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg w) (by linarith) n).trans
        (pow_le_pow_right₀ (by linarith [norm_nonneg w]) (Finset.mem_range.mp hn).le)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Uniform Taylor remainder for the principal binomial power on the
whole closed sector. The polynomial weight is integrable against every
admissible gamma density. -/
theorem exists_kBinomial_remainder_bound (b : ℝ) (N : ℕ) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ w : ℂ, kExpansionSector w →
      ‖(1 + w) ^ (b : ℂ) - kBinomialPartial b N w‖ ≤
        C * ‖w‖ ^ N * (1 + ‖w‖) ^ m := by
  have hLocal := (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := (b : ℂ))).isBigO_sub_partialSum_pow N
  obtain ⟨C₀, hC₀⟩ := hLocal.bound
  have hNear : ∀ᶠ w : ℂ in 𝓝 0,
      ‖(1 + w) ^ (b : ℂ) - kBinomialPartial b N w‖ ≤ max C₀ 1 * ‖w‖ ^ N := by
    filter_upwards [hC₀] with w hw
    have hp : (binomialSeries ℂ (b : ℂ)).partialSum N w = kBinomialPartial b N w := by
      simp [FormalMultilinearSeries.partialSum, binomialSeries, kBinomialPartial,
        mul_comm]
    simp only [zero_add, hp, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖w‖ ^ N)] at hw
    exact hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨δ, hδ, hδBound⟩ := Metric.mem_nhds_iff.mp hNear
  obtain ⟨m, B, hB, hPower⟩ := exists_cpow_polynomial_bound_on_kSector b
  let S : ℝ := ∑ n ∈ Finset.range N, ‖Ring.choose (b : ℂ) n‖
  let D : ℝ := max (max C₀ 1) ((B + S) / δ ^ N) + 1
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hD : 0 < D := by dsimp [D]; linarith [le_max_left (max C₀ 1) ((B + S) / δ ^ N), le_max_right C₀ 1]
  have hDC : max C₀ 1 ≤ D := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hDB : (B + S) / δ ^ N ≤ D := (le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨m + N, D, hD, fun w hw => ?_⟩
  have hOne : 1 ≤ (1 + ‖w‖) ^ (m + N) := one_le_pow₀ (by linarith [norm_nonneg w])
  by_cases hSmall : ‖w‖ < δ
  · have h := hδBound (show w ∈ Metric.ball (0 : ℂ) δ by simpa using hSmall)
    exact (h.trans (mul_le_mul_of_nonneg_right hDC (by positivity))).trans
      (le_mul_of_one_le_right (by positivity) hOne)
  · have hCrude : ‖(1 + w) ^ (b : ℂ) - kBinomialPartial b N w‖ ≤
        (B + S) * (1 + ‖w‖) ^ (m + N) := by
      apply (norm_sub_le _ _).trans
      apply (add_le_add (hPower w hw) (norm_kBinomialPartial_le b N w)).trans
      rw [add_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [norm_nonneg w]) (Nat.le_add_right m N)) hB.le
      · exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith [norm_nonneg w]) (Nat.le_add_left N m)) hS
    have hCoeff : B + S ≤ D * ‖w‖ ^ N := by
      have h := (div_le_iff₀ (pow_pos hδ N)).mp hDB
      exact h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hδ.le (not_lt.mp hSmall) N) hD.le)
    exact hCrude.trans (mul_le_mul_of_nonneg_right hCoeff (by positivity))

/-- Gamma moments of the nonnegative polynomial majorant, with no
unnamed integrability assumption. -/
theorem integrable_gamma_polynomial {b : ℝ} (hb : -1 < b) (m : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ b * (1 + t) ^ m) (Ioi 0) := by
  have hTerms (n : ℕ) : IntegrableOn (fun t : ℝ =>
      (m.choose n : ℝ) * (Real.exp (-t) * t ^ (b + n))) (Ioi 0) := by
    have h := Real.GammaIntegral_convergent (s := b + n + 1) (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    have hi : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (b + n)) (Ioi 0) := by
      simpa only [add_sub_cancel_right] using h
    exact hi.const_mul _
  have hSum : IntegrableOn (fun t : ℝ => ∑ n ∈ Finset.range (m + 1),
      (m.choose n : ℝ) * (Real.exp (-t) * t ^ (b + n))) (Ioi 0) :=
    integrable_finsetSum (Finset.range (m + 1)) (fun n _ => hTerms n)
  apply hSum.congr_fun ?_ measurableSet_Ioi
  intro t ht
  change (∑ n ∈ Finset.range (m + 1), (m.choose n : ℝ) *
    (Real.exp (-t) * t ^ (b + n))) = Real.exp (-t) * t ^ b * (1 + t) ^ m
  symm
  rw [add_comm 1 t, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [one_pow, mul_one, Real.rpow_add ht, Real.rpow_natCast]
  ring

private theorem kExpansionSector_mul_nonneg {z : ℂ} {c : ℝ}
    (hz : kExpansionSector z) (hc : 0 ≤ c) : kExpansionSector ((c : ℂ) * z) := by
  have h := mul_le_mul_of_nonneg_left hz hc
  dsimp only [kExpansionSector]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  nlinarith

private theorem kExpansionSector_inv {z : ℂ} (hz : kExpansionSector z) (hz₀ : z ≠ 0) :
    kExpansionSector z⁻¹ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz₀
  dsimp only [kExpansionSector] at hz ⊢
  rw [norm_inv, Complex.inv_re, Complex.normSq_eq_norm_sq]
  apply (le_div_iff₀ (sq_pos_of_pos hn)).mpr
  have he : (-‖z‖⁻¹ / 2) * ‖z‖ ^ 2 = -‖z‖ / 2 := by field_simp
  rw [he]
  exact hz

private theorem scaled_laplace_ray_sector {z : ℂ} (hz : kExpansionSector z) (hz₀ : z ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) : kExpansionSector ((t : ℂ) / (2 * z)) := by
  have h := kExpansionSector_mul_nonneg (kExpansionSector_inv hz hz₀) (show 0 ≤ t / 2 by positivity)
  have he : (t : ℂ) / (2 * z) = ((t / 2 : ℝ) : ℂ) * z⁻¹ := by
    push_cast
    field_simp
  rwa [← he] at h

private theorem norm_scaled_laplace_ray {z : ℂ} {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) / (2 * z)‖ = t / (2 * ‖z‖) := by
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  norm_num

private theorem one_add_mem_slit_of_kSector {w : ℂ} (hw : kExpansionSector w) :
    1 + w ∈ Complex.slitPlane := by
  by_cases hi : w.im = 0
  · left
    have hEq : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hi]
    have hn : ‖w‖ = |w.re| := by nth_rw 1 [hEq]; simp
    have hr : 0 ≤ w.re := by
      by_contra! h
      dsimp [kExpansionSector] at hw
      rw [hn, abs_of_neg h] at hw
      linarith
    simp only [Complex.add_re, Complex.one_re]
    linarith
  · right
    simpa using hi

private theorem gamma_shift_integrable {b : ℝ} (hb : -1 < b) (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (b + n)) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := b + n + 1)
    (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  simpa only [add_sub_cancel_right] using h

/-- The proposed normalized integral is genuinely integrable throughout
the closed sector; totalization of a divergent integral is not used. -/
theorem integrable_kLaplace_kernel {b : ℝ} (hb : -1 < b) {z : ℂ}
    (hz : kExpansionSector z) (hn : 1 ≤ ‖z‖) :
    IntegrableOn (fun t : ℝ => ((Real.exp (-t) * t ^ b : ℝ) : ℂ) *
      (1 + (t : ℂ) / (2 * z)) ^ (b : ℂ)) (Ioi 0) := by
  have hz₀ : z ≠ 0 := by intro he; norm_num [he] at hn
  obtain ⟨m, B, hB, hPower⟩ := exists_cpow_polynomial_bound_on_kSector b
  have hCont : ContinuousOn (fun t : ℝ => ((Real.exp (-t) * t ^ b : ℝ) : ℂ) *
      (1 + (t : ℂ) / (2 * z)) ^ (b : ℂ)) (Ioi 0) := by
    intro t ht
    change 0 < t at ht
    have hWeight : ContinuousAt (fun t : ℝ => ((Real.exp (-t) * t ^ b : ℝ) : ℂ)) t :=
      Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_id.neg.rexp.mul (Real.continuousAt_rpow_const t b (Or.inl ht.ne')))
    have hSlit := one_add_mem_slit_of_kSector (scaled_laplace_ray_sector hz hz₀ ht.le)
    have hArg : ContinuousAt (fun u : ℝ => 1 + (u : ℂ) / (2 * z)) t := by fun_prop
    have hPow := (continuousAt_cpow_const (b := (b : ℂ)) hSlit).comp
      (f := fun u : ℝ => 1 + (u : ℂ) / (2 * z)) hArg
    exact (hWeight.mul hPow).continuousWithinAt
  apply ((integrable_gamma_polynomial hb m).const_mul B).mono'
    (hCont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  have hWeight : 0 ≤ Real.exp (-t) * t ^ b := by positivity
  have hNorm : ‖(t : ℂ) / (2 * z)‖ ≤ t := by
    rw [norm_scaled_laplace_ray ht.le]
    exact (div_le_iff₀ (by positivity : 0 < 2 * ‖z‖)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hn ht.le])
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hWeight]
  calc
    _ ≤ (Real.exp (-t) * t ^ b) * (B * (1 + ‖(t : ℂ) / (2 * z)‖) ^ m) :=
      mul_le_mul_of_nonneg_left (hPower _ (scaled_laplace_ray_sector hz hz₀ ht.le)) hWeight
    _ ≤ B * ((Real.exp (-t) * t ^ b) * (1 + t) ^ m) := by
      nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖(t : ℂ) / (2 * z)‖)
          (by linarith : 1 + ‖(t : ℂ) / (2 * z)‖ ≤ 1 + t) m) (mul_nonneg hWeight hB.le)]

private theorem gamma_monomial_eq {b : ℝ} {n : ℕ} {t : ℝ} (ht : 0 < t) :
    ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * (t : ℂ) ^ n =
      ((Real.exp (-t) * t ^ (b + n) : ℝ) : ℂ) := by
  rw [Real.rpow_add ht, Real.rpow_natCast]
  push_cast
  ring

private theorem integrable_gamma_monomial {b : ℝ} (hb : -1 < b) (n : ℕ) :
    IntegrableOn (fun t : ℝ => ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * (t : ℂ) ^ n) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => ((Real.exp (-t) * t ^ (b + n) : ℝ) : ℂ)) (Ioi 0) :=
    (gamma_shift_integrable hb n).ofReal
  exact h.congr_fun (fun t ht => (gamma_monomial_eq ht).symm) measurableSet_Ioi

/-- Exact gamma evaluation of every monomial in the finite expansion. -/
theorem integral_gamma_monomial {b : ℝ} (hb : -1 < b) (n : ℕ) :
    (∫ t : ℝ in Ioi 0, ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * (t : ℂ) ^ n) =
      (Real.Gamma (b + n + 1) : ℂ) := by
  calc
    _ = ∫ t : ℝ in Ioi 0, ((Real.exp (-t) * t ^ (b + n) : ℝ) : ℂ) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => gamma_monomial_eq ht)
    _ = ((∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ (b + n)) : ℝ) := integral_complex_ofReal
    _ = _ := by
      congr 1
      rw [Real.Gamma_eq_integral (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith : 0 < b + n + 1)]
      simp only [add_sub_cancel_right]

/-- The explicit finite gamma expansion of the normalized integral. -/
def kLaplacePartial (b : ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  (Real.Gamma (b + 1) : ℂ)⁻¹ * ∑ n ∈ Finset.range N,
    (Ring.choose (b : ℂ) n / (2 * z) ^ n) * (Real.Gamma (b + n + 1) : ℂ)

private theorem laplace_polynomial_eq (b : ℝ) (N : ℕ) (z : ℂ) (t : ℝ) :
    ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * kBinomialPartial b N ((t : ℂ) / (2 * z)) =
      ∑ n ∈ Finset.range N, (Ring.choose (b : ℂ) n / (2 * z) ^ n) *
        (((Real.exp (-t) * t ^ b : ℝ) : ℂ) * (t : ℂ) ^ n) := by
  rw [kBinomialPartial, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [div_pow]
  ring

private theorem integrable_laplace_polynomial {b : ℝ} (hb : -1 < b) (N : ℕ) (z : ℂ) :
    IntegrableOn (fun t : ℝ => ((Real.exp (-t) * t ^ b : ℝ) : ℂ) *
      kBinomialPartial b N ((t : ℂ) / (2 * z))) (Ioi 0) := by
  have hi : IntegrableOn (fun t : ℝ => ∑ n ∈ Finset.range N,
      (Ring.choose (b : ℂ) n / (2 * z) ^ n) *
        (((Real.exp (-t) * t ^ b : ℝ) : ℂ) * (t : ℂ) ^ n)) (Ioi 0) :=
    integrable_finsetSum _ (fun n _ => (integrable_gamma_monomial hb n).const_mul _)
  exact hi.congr_fun (fun t _ => (laplace_polynomial_eq b N z t).symm) measurableSet_Ioi

private theorem integral_laplace_polynomial {b : ℝ} (hb : -1 < b) (N : ℕ) (z : ℂ) :
    (Real.Gamma (b + 1) : ℂ)⁻¹ * (∫ t : ℝ in Ioi 0,
      ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * kBinomialPartial b N ((t : ℂ) / (2 * z))) =
      kLaplacePartial b N z := by
  unfold kLaplacePartial
  congr 1
  simp_rw [laplace_polynomial_eq]
  rw [integral_finsetSum _ (fun n _ => (integrable_gamma_monomial hb n).const_mul _)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_const_mul, integral_gamma_monomial hb n]

private theorem kLaplace_remainder_pointwise {b C : ℝ} {N m : ℕ}
    (hC : 0 ≤ C)
    (hR : ∀ w : ℂ, kExpansionSector w →
      ‖(1 + w) ^ (b : ℂ) - kBinomialPartial b N w‖ ≤ C * ‖w‖ ^ N * (1 + ‖w‖) ^ m)
    {z : ℂ} (hz : kExpansionSector z) (hn : 1 ≤ ‖z‖) {t : ℝ} (ht : 0 < t) :
    ‖((Real.exp (-t) * t ^ b : ℝ) : ℂ) *
      ((1 + (t : ℂ) / (2 * z)) ^ (b : ℂ) - kBinomialPartial b N ((t : ℂ) / (2 * z)))‖ ≤
      (C / ‖z‖ ^ N) * (Real.exp (-t) * t ^ (b + N) * (1 + t) ^ m) := by
  have hz₀ : z ≠ 0 := by intro he; norm_num [he] at hn
  have hzPos : 0 < ‖z‖ := by linarith
  have hWeight : 0 ≤ Real.exp (-t) * t ^ b := by positivity
  have hq : ‖(t : ℂ) / (2 * z)‖ ≤ t / ‖z‖ := by
    rw [norm_scaled_laplace_ray ht.le, show t / (2 * ‖z‖) = (t / ‖z‖) / 2 by ring]
    linarith [div_nonneg ht.le hzPos.le]
  have hqt : ‖(t : ℂ) / (2 * z)‖ ≤ t :=
    hq.trans ((div_le_iff₀ hzPos).mpr (by nlinarith [mul_le_mul_of_nonneg_left hn ht.le]))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hWeight]
  calc
    _ ≤ (Real.exp (-t) * t ^ b) * (C * ‖(t : ℂ) / (2 * z)‖ ^ N *
        (1 + ‖(t : ℂ) / (2 * z)‖) ^ m) :=
      mul_le_mul_of_nonneg_left (hR _ (scaled_laplace_ray_sector hz hz₀ ht.le)) hWeight
    _ ≤ (Real.exp (-t) * t ^ b) * (C * (t / ‖z‖) ^ N * (1 + t) ^ m) := by
      apply mul_le_mul_of_nonneg_left _ hWeight
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hq N) hC)
        (pow_le_pow_left₀ (by positivity) (by linarith) m) (by positivity) (by positivity)
    _ = _ := by
      rw [div_pow, Real.rpow_add ht, Real.rpow_natCast]
      ring

/-- Uniform finite expansion of the proposed K integral on the closed
sector `|arg z| ≤ 2π/3`. The coefficients are exact gamma moments, and the
bound holds at arbitrary truncation order. This theorem does not identify
the proposed integral with the series-defined Bessel K function. -/
theorem kLaplaceIntegral_uniform_remainder {b : ℝ} (hb : -1 < b) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, kExpansionSector z → 1 ≤ ‖z‖ →
      ‖kLaplaceIntegral b z - kLaplacePartial b N z‖ ≤ C / ‖z‖ ^ N := by
  obtain ⟨m, C, hC, hR⟩ := exists_kBinomial_remainder_bound b N
  let J : ℝ := ∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ (b + N) * (1 + t) ^ m
  have hJ : 0 ≤ J := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    positivity
  have hG : 0 < Real.Gamma (b + 1) := Real.Gamma_pos_of_pos (by linarith)
  let B : ℝ := 1 + C * J / Real.Gamma (b + 1)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun z hz hn => ?_⟩
  have hzPos : 0 < ‖z‖ := by linarith
  have hF := integrable_kLaplace_kernel hb hz hn
  have hP := integrable_laplace_polynomial hb N z
  have hDiff : kLaplaceIntegral b z - kLaplacePartial b N z =
      (Real.Gamma (b + 1) : ℂ)⁻¹ * ∫ t : ℝ in Ioi 0,
        (((Real.exp (-t) * t ^ b : ℝ) : ℂ) * (1 + (t : ℂ) / (2 * z)) ^ (b : ℂ) -
          ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * kBinomialPartial b N ((t : ℂ) / (2 * z))) := by
    rw [integral_sub hF hP, mul_sub, integral_laplace_polynomial hb N z]
    rfl
  have hbN : -1 < b + (N : ℝ) := by have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hMajor := (integrable_gamma_polynomial hbN m).const_mul (C / ‖z‖ ^ N)
  have hIntegral := norm_integral_le_of_norm_le
    (f := fun t : ℝ => ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * (1 + (t : ℂ) / (2 * z)) ^ (b : ℂ) -
      ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * kBinomialPartial b N ((t : ℂ) / (2 * z))) hMajor (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← mul_sub]
    exact kLaplace_remainder_pointwise hC.le hR hz hn ht)
  rw [integral_const_mul] at hIntegral
  rw [hDiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hG]
  calc
    _ ≤ (Real.Gamma (b + 1))⁻¹ * ((C / ‖z‖ ^ N) * J) :=
      mul_le_mul_of_nonneg_left hIntegral (inv_nonneg.mpr hG.le)
    _ = (C * J / Real.Gamma (b + 1)) / ‖z‖ ^ N := by ring
    _ ≤ B / ‖z‖ ^ N := div_le_div_of_nonneg_right (by dsimp [B]; linarith) (by positivity)

/-- Coefficients in powers of `z⁻¹`, with the factor `2⁻ⁿ` included. -/
def kLaplaceCoefficient (b : ℝ) (n : ℕ) : ℂ :=
  Ring.choose (b : ℂ) n * (Real.Gamma (b + n + 1) : ℂ) /
    (Real.Gamma (b + 1) : ℂ) / (2 : ℂ) ^ n

private theorem choose_mul_succ (c : ℂ) (n : ℕ) :
    ((n : ℂ) + 1) * Ring.choose c (n + 1) = (c - n) * Ring.choose c n := by
  simp only [Ring.choose_eq_smul, smul_eq_mul, descPochhammer_succ_right,
    Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn₁ : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

@[simp] theorem kLaplaceCoefficient_zero {b : ℝ} (hb : -1 < b) :
    kLaplaceCoefficient b 0 = 1 := by
  have hΓ : (Real.Gamma (b + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp [kLaplaceCoefficient, hΓ]

/-- The gamma-moment coefficients have the exact classical K recurrence. -/
theorem kLaplaceCoefficient_succ {b : ℝ} (hb : -1 < b) (n : ℕ) :
    kLaplaceCoefficient b (n + 1) =
      (((b : ℂ) - n) * ((b : ℂ) + n + 1) / (2 * ((n : ℂ) + 1))) * kLaplaceCoefficient b n := by
  have hn₁ : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hChoose : Ring.choose (b : ℂ) (n + 1) =
      (((b : ℂ) - n) * Ring.choose (b : ℂ) n) / ((n : ℂ) + 1) := by
    apply (eq_div_iff hn₁).mpr
    simpa only [mul_comm] using choose_mul_succ (b : ℂ) n
  have hΓ : (Real.Gamma (b + (n + 1 : ℕ) + 1) : ℂ) =
      ((b : ℂ) + n + 1) * (Real.Gamma (b + n + 1) : ℂ) := by
    have h := Real.Gamma_add_one (s := b + n + 1)
      (by have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith : b + n + 1 ≠ 0)
    have he : b + (n + 1 : ℕ) + 1 = (b + n + 1) + 1 := by push_cast; ring
    rw [he, h, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one]
  unfold kLaplaceCoefficient
  rw [hChoose, hΓ, pow_succ]
  field_simp

/-- DLMF 10.40.2 coefficient recurrence in the Bessel order `ν`. -/
theorem kLaplaceCoefficient_order_succ {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (n : ℕ) :
    kLaplaceCoefficient (ν - 1 / 2) (n + 1) =
      (((4 : ℂ) * (ν : ℂ) ^ 2 - (2 * (n : ℂ) + 1) ^ 2) /
        (8 * ((n : ℂ) + 1))) * kLaplaceCoefficient (ν - 1 / 2) n := by
  rw [kLaplaceCoefficient_succ (by linarith)]
  congr 1
  push_cast
  field_simp
  ring

/-- The first three corrections in the classical K expansion. -/
theorem kLaplaceCoefficient_first_three {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) :
    kLaplaceCoefficient (ν - 1 / 2) 1 = (4 * (ν : ℂ) ^ 2 - 1) / 8 ∧
    kLaplaceCoefficient (ν - 1 / 2) 2 =
      (4 * (ν : ℂ) ^ 2 - 1) * (4 * (ν : ℂ) ^ 2 - 9) / 128 ∧
    kLaplaceCoefficient (ν - 1 / 2) 3 =
      (4 * (ν : ℂ) ^ 2 - 1) * (4 * (ν : ℂ) ^ 2 - 9) * (4 * (ν : ℂ) ^ 2 - 25) / 3072 := by
  have h₁ := kLaplaceCoefficient_order_succ hν 0
  have h₂ := kLaplaceCoefficient_order_succ hν 1
  have h₃ := kLaplaceCoefficient_order_succ hν 2
  rw [kLaplaceCoefficient_zero (by linarith)] at h₁
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, one_pow,
    one_mul, mul_one, add_zero] at h₁ h₂ h₃
  refine ⟨h₁, ?_, ?_⟩
  · rw [h₂, h₁]
    ring
  · rw [h₃, h₂, h₁]
    ring

/-- Exact raw-product form used by the Bessel matrix assembly. -/
theorem kLaplaceCoefficient_order_eq_prod {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (n : ℕ) :
    kLaplaceCoefficient (ν - 1 / 2) n =
      ∏ j ∈ Finset.range n, (((4 : ℂ) * (ν : ℂ) ^ 2 - (2 * (j : ℂ) + 1) ^ 2) /
        (8 * ((j : ℂ) + 1))) := by
  induction n with
  | zero =>
    rw [Finset.prod_range_zero]
    exact kLaplaceCoefficient_zero (by linarith)
  | succ n ih =>
    rw [kLaplaceCoefficient_order_succ hν n, ih, Finset.prod_range_succ]
    ring

/-- The finite gamma expansion is exactly the coefficient polynomial in `z⁻¹`. -/
theorem kLaplacePartial_eq_sum_coefficients (b : ℝ) (N : ℕ) (z : ℂ) :
    kLaplacePartial b N z = ∑ n ∈ Finset.range N, kLaplaceCoefficient b n / z ^ n := by
  unfold kLaplacePartial kLaplaceCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  simp only [mul_pow, div_eq_mul_inv, mul_inv]
  ring

/-- Uniform expansion in exactly the raw product coefficients used for
DLMF 10.40.2 and the model matrix's coefficient extraction. -/
theorem kLaplaceIntegral_order_uniform_remainder {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, kExpansionSector z → 1 ≤ ‖z‖ →
      ‖kLaplaceIntegral (ν - 1 / 2) z -
        ∑ n ∈ Finset.range N, (∏ j ∈ Finset.range n,
          (((4 : ℂ) * (ν : ℂ) ^ 2 - (2 * (j : ℂ) + 1) ^ 2) / (8 * ((j : ℂ) + 1)))) / z ^ n‖ ≤
        C / ‖z‖ ^ N := by
  obtain ⟨C, hC, hb⟩ := kLaplaceIntegral_uniform_remainder (by linarith : -1 < ν - 1 / 2) N
  refine ⟨C, hC, fun z hz hn => ?_⟩
  simpa only [kLaplacePartial_eq_sum_coefficients, kLaplaceCoefficient_order_eq_prod hν] using hb z hz hn

/-- Actual complex derivative of the gamma-weighted kernel. -/
def kLaplaceKernelDerivative (b : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  ((Real.exp (-t) * t ^ b : ℝ) : ℂ) * (b : ℂ) *
    (1 + (t : ℂ) / (2 * z)) ^ ((b : ℂ) - 1) * (-(t : ℂ) / (2 * z ^ 2))

private theorem hasDerivAt_kLaplace_kernel (b : ℝ) {z : ℂ}
    (hz : kExpansionSector z) (hz₀ : z ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun ζ : ℂ => ((Real.exp (-t) * t ^ b : ℝ) : ℂ) *
      (1 + (t : ℂ) / (2 * ζ)) ^ (b : ℂ)) (kLaplaceKernelDerivative b z t) z := by
  have hInner : HasDerivAt (fun ζ : ℂ => 1 + (t : ℂ) / (2 * ζ))
      (-(t : ℂ) / (2 * z ^ 2)) z := by
    convert ((hasDerivAt_const z (t : ℂ)).fun_div ((hasDerivAt_id z).const_mul 2)
      (mul_ne_zero (by norm_num) hz₀)).const_add 1 using 1 <;> simp only [id_eq]
    all_goals field_simp [hz₀]
    all_goals ring
  have hSlit := one_add_mem_slit_of_kSector (scaled_laplace_ray_sector hz hz₀ ht.le)
  convert (hInner.cpow_const (c := (b : ℂ)) hSlit).const_mul
    (((Real.exp (-t) * t ^ b : ℝ) : ℂ)) using 1
  simp only [kLaplaceKernelDerivative]
  ring

private theorem continuousOn_kLaplace_kernelDerivative (b : ℝ) {z : ℂ}
    (hz : kExpansionSector z) (hz₀ : z ≠ 0) :
    ContinuousOn (kLaplaceKernelDerivative b z) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hWeight : ContinuousAt (fun t : ℝ => ((Real.exp (-t) * t ^ b : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_id.neg.rexp.mul (Real.continuousAt_rpow_const t b (Or.inl ht.ne')))
  have hSlit := one_add_mem_slit_of_kSector (scaled_laplace_ray_sector hz hz₀ ht.le)
  have hArg : ContinuousAt (fun u : ℝ => 1 + (u : ℂ) / (2 * z)) t := by fun_prop
  have hPow := (continuousAt_cpow_const (b := (b : ℂ) - 1) hSlit).comp
    (f := fun u : ℝ => 1 + (u : ℂ) / (2 * z)) hArg
  exact ((((hWeight.mul continuousAt_const).mul hPow).mul (by fun_prop))).continuousWithinAt

private theorem kLaplace_kernelDerivative_bound {b B : ℝ} {m : ℕ} (hB : 0 ≤ B)
    (hPower : ∀ w : ℂ, kExpansionSector w →
      ‖(1 + w) ^ ((b - 1 : ℝ) : ℂ)‖ ≤ B * (1 + ‖w‖) ^ m)
    {z : ℂ} (hz : kExpansionSector z) (hn : 1 ≤ ‖z‖) {t : ℝ} (ht : 0 < t) :
    ‖kLaplaceKernelDerivative b z t‖ ≤
      (|b| * B) * (Real.exp (-t) * t ^ (b + 1) * (1 + t) ^ m) := by
  have hz₀ : z ≠ 0 := by intro he; norm_num [he] at hn
  have hWeight : 0 ≤ Real.exp (-t) * t ^ b := by positivity
  have hNorm : ‖(t : ℂ) / (2 * z)‖ ≤ t := by
    rw [norm_scaled_laplace_ray ht.le]
    exact (div_le_iff₀ (by positivity : 0 < 2 * ‖z‖)).mpr
      (by nlinarith [mul_le_mul_of_nonneg_left hn ht.le])
  have hFactor : ‖-(t : ℂ) / (2 * z ^ 2)‖ ≤ t := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_mul, norm_pow]
    norm_num only [Complex.norm_ofNat]
    have hq : 0 < 2 * ‖z‖ ^ 2 := by positivity
    apply (div_le_iff₀ hq).mpr
    nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ ‖z‖ ^ 2 by nlinarith) ht.le]
  have hPow : ‖(1 + (t : ℂ) / (2 * z)) ^ ((b : ℂ) - 1)‖ ≤ B * (1 + t) ^ m := by
    rw [show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact (hPower _ (scaled_laplace_ray_sector hz hz₀ ht.le)).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) m) hB)
  rw [kLaplaceKernelDerivative, norm_mul, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hWeight, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (Real.exp (-t) * t ^ b) * |b| * (B * (1 + t) ^ m) * t :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPow (by positivity)) hFactor (norm_nonneg _) (by positivity)
    _ = _ := by rw [Real.rpow_add_one ht.ne']; ring

/-- Differentiation under the actual proposed integral. The domain is the
open sector and `‖z‖>1`, so the integrable derivative majorant is uniform
on an honest complex neighborhood. -/
theorem integrable_and_hasDerivAt_kLaplaceIntegral {b : ℝ} (hb : -1 < b) {z : ℂ}
    (hz : -‖z‖ / 2 < z.re) (hn : 1 < ‖z‖) :
    IntegrableOn (kLaplaceKernelDerivative b z) (Ioi 0) ∧
    HasDerivAt (kLaplaceIntegral b)
      ((Real.Gamma (b + 1) : ℂ)⁻¹ * ∫ t : ℝ in Ioi 0, kLaplaceKernelDerivative b z t) z := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let S : Set ℂ := {ζ | 1 < ‖ζ‖ ∧ -‖ζ‖ / 2 < ζ.re}
  let F (ζ : ℂ) (t : ℝ) := ((Real.exp (-t) * t ^ b : ℝ) : ℂ) *
    (1 + (t : ℂ) / (2 * ζ)) ^ (b : ℂ)
  let F' (ζ : ℂ) (t : ℝ) := kLaplaceKernelDerivative b ζ t
  have hOpen : IsOpen S := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt (by fun_prop) Complex.continuous_re)
  have hS : S ∈ 𝓝 z := hOpen.mem_nhds ⟨hn, hz⟩
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hn)
  obtain ⟨m, B, hB, hPower⟩ := exists_cpow_polynomial_bound_on_kSector (b - 1)
  let bound (t : ℝ) := (|b| * B) * (Real.exp (-t) * t ^ (b + 1) * (1 + t) ^ m)
  have hBoundInt : Integrable bound μ :=
    (integrable_gamma_polynomial (b := b + 1) (by linarith) m).const_mul (|b| * B)
  have hMeas : ∀ᶠ ζ in 𝓝 z, AEStronglyMeasurable (F ζ) μ := by
    filter_upwards [hS] with ζ hζ
    exact (integrable_kLaplace_kernel hb hζ.2.le hζ.1.le).aestronglyMeasurable
  have hF' : AEStronglyMeasurable (F' z) μ :=
    (continuousOn_kLaplace_kernelDerivative b hz.le hz₀).aestronglyMeasurable measurableSet_Ioi
  have hBound : ∀ᵐ t ∂μ, ∀ ζ ∈ S, ‖F' ζ t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht ζ hζ
    exact kLaplace_kernelDerivative_bound hB.le hPower hζ.2.le hζ.1.le ht
  have hDiff : ∀ᵐ t ∂μ, ∀ ζ ∈ S, HasDerivAt (F · t) (F' ζ t) ζ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht ζ hζ
    have hζ₀ : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ.1)
    exact hasDerivAt_kLaplace_kernel b hζ.2.le hζ₀ ht
  have hCore := hasDerivAt_integral_of_dominated_loc_of_deriv_le hS hMeas
    (integrable_kLaplace_kernel hb hz.le hn.le) hF' hBound hBoundInt hDiff
  refine ⟨hCore.1, ?_⟩
  exact hCore.2.const_mul ((Real.Gamma (b + 1) : ℂ)⁻¹)

/-- Holomorphy of the normalized gamma-Laplace model in the open sector
where the uniform majorant was established. -/
theorem analyticOnNhd_kLaplaceIntegral {b : ℝ} (hb : -1 < b) :
    AnalyticOnNhd ℂ (kLaplaceIntegral b) {z : ℂ | 1 < ‖z‖ ∧ -‖z‖ / 2 < z.re} := by
  have hOpen : IsOpen {z : ℂ | 1 < ‖z‖ ∧ -‖z‖ / 2 < z.re} :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt (by fun_prop) Complex.continuous_re)
  apply DifferentiableOn.analyticOnNhd _ hOpen
  intro z hz
  exact (integrable_and_hasDerivAt_kLaplaceIntegral hb hz.2 hz.1).2.differentiableAt.differentiableWithinAt

/-- A gamma density times any fixed polynomial vanishes at infinity. -/
theorem tendsto_gamma_polynomial_atTop (b : ℝ) (m : ℕ) :
    Tendsto (fun t : ℝ => Real.exp (-t) * t ^ b * (1 + t) ^ m) atTop (𝓝 0) := by
  have hTerm (n : ℕ) : Tendsto (fun t : ℝ =>
      (m.choose n : ℝ) * (Real.exp (-t) * t ^ (b + n))) atTop (𝓝 0) := by
    simpa only [mul_zero, one_mul, mul_neg_one, neg_mul, mul_comm] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b + n) 1 zero_lt_one).const_mul
        (m.choose n : ℝ)
  have hSum := tendsto_finsetSum (Finset.range (m + 1)) (fun n _ => hTerm n)
  simp only [Finset.sum_const_zero] at hSum
  apply hSum.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [add_comm 1 t, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [one_pow, mul_one, Real.rpow_add ht, Real.rpow_natCast]
  ring

private theorem real_scaled_power_bound (c : ℝ) :
    ∃ m : ℕ, ∀ (x t : ℝ), 1 ≤ x → 0 ≤ t →
      (1 + t / (2 * x)) ^ c ≤ (1 + t) ^ m := by
  refine ⟨⌈max c 0⌉₊, fun x t hx ht => ?_⟩
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hq : 1 ≤ 1 + t / (2 * x) := by linarith [div_nonneg ht (by positivity : 0 ≤ 2 * x)]
  have hc : c ≤ (⌈max c 0⌉₊ : ℝ) := (le_max_left c 0).trans (Nat.le_ceil _)
  have hUpper : 1 + t / (2 * x) ≤ 1 + t := by
    apply add_le_add_right
    apply (div_le_iff₀ (by positivity : 0 < 2 * x)).mpr
    nlinarith
  calc
    _ ≤ (1 + t / (2 * x)) ^ (⌈max c 0⌉₊ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq hc
    _ = (1 + t / (2 * x)) ^ ⌈max c 0⌉₊ := Real.rpow_natCast _ _
    _ ≤ (1 + t) ^ ⌈max c 0⌉₊ := pow_le_pow_left₀ (by positivity) hUpper _

/-- Independent powers in the gamma weight and the positive shifted base
are integrable, uniformly dominated by a gamma polynomial for `x≥1`. -/
theorem integrable_gamma_scaled_power {b : ℝ} (hb : -1 < b) (c : ℝ)
    {x : ℝ} (hx : 1 ≤ x) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ b * (1 + t / (2 * x)) ^ c) (Ioi 0) := by
  obtain ⟨m, hm⟩ := real_scaled_power_bound c
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hCont : ContinuousOn (fun t : ℝ => Real.exp (-t) * t ^ b *
      (1 + t / (2 * x)) ^ c) (Ioi 0) := by
    intro t ht
    change 0 < t at ht
    have hq : 0 < 1 + t / (2 * x) := by positivity
    exact ((continuousAt_id.neg.rexp.mul (Real.continuousAt_rpow_const t b (.inl ht.ne'))).mul
      ((Real.continuousAt_rpow_const _ c (.inl hq.ne')).comp (f := fun t : ℝ => 1 + t / (2 * x)) (by fun_prop))).continuousWithinAt
  apply (integrable_gamma_polynomial hb m).mono'
    (hCont.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hm x t hx ht.le) (by positivity)

/-- The boundary flux for the positive-real modified Bessel equation. -/
def kLaplaceFlux (b x t : ℝ) : ℝ :=
  Real.exp (-t) * t ^ (b + 1) * (1 + t / (2 * x)) ^ (b - 1)

/-- The exact derivative of the flux; its integral vanishes below. -/
def kLaplaceFluxDerivative (b x t : ℝ) : ℝ :=
  Real.exp (-t) * t ^ b *
    (((b + 1) - t) * (1 + t / (2 * x)) ^ (b - 1) +
      (b - 1) * t / (2 * x) * (1 + t / (2 * x)) ^ (b - 2))

theorem hasDerivAt_kLaplaceFlux (b : ℝ) {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (kLaplaceFlux b x) (kLaplaceFluxDerivative b x t) t := by
  have hq : 0 < 1 + t / (2 * x) := by positivity
  have hPow := Real.hasDerivAt_rpow_const (p := b + 1) (Or.inl ht.ne')
  have hBase : HasDerivAt (fun s : ℝ => 1 + s / (2 * x)) (1 / (2 * x)) t := by
    simpa using ((hasDerivAt_id t).div_const (2 * x)).const_add 1
  have hD := (((hasDerivAt_id t).neg.exp).mul hPow).mul
    (hBase.rpow_const (p := b - 1) (.inl hq.ne'))
  convert hD using 1
  · rfl
  · dsimp [kLaplaceFluxDerivative]
    rw [show b + 1 - 1 = b by ring, show b - 1 - 1 = b - 2 by ring,
      Real.rpow_add_one ht.ne']
    ring

/-- Endpoint control at zero uses exactly the admissibility `b>-1`. -/
theorem continuousAt_kLaplaceFlux_zero {b : ℝ} (hb : -1 < b) {x : ℝ} (_hx : 0 < x) :
    ContinuousAt (kLaplaceFlux b x) 0 := by
  have hq : (1 + (0 : ℝ) / (2 * x)) ≠ 0 := by simp
  exact (continuousAt_id.neg.rexp.mul
    (Real.continuousAt_rpow_const 0 (b + 1) (.inr (by linarith)))).mul
    ((Real.continuousAt_rpow_const _ (b - 1) (.inl hq)).comp (f := fun t : ℝ => 1 + t / (2 * x)) (by fun_prop))

/-- The boundary flux vanishes at positive infinity with no extra
asymptotic assumption. -/
theorem tendsto_kLaplaceFlux_atTop (b : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Tendsto (kLaplaceFlux b x) atTop (𝓝 0) := by
  obtain ⟨m, hm⟩ := real_scaled_power_bound (b - 1)
  apply squeeze_zero' ?_ ?_ (tendsto_gamma_polynomial_atTop (b + 1) m)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp [kLaplaceFlux]; positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_le_mul_of_nonneg_left (hm x t hx ht) (by positivity)

/-- Integrability of the actual flux derivative, derived from gamma
moments rather than assumed as a boundary regularity condition. -/
theorem integrable_kLaplaceFluxDerivative {b : ℝ} (hb : -1 < b) {x : ℝ} (hx : 1 ≤ x) :
    IntegrableOn (kLaplaceFluxDerivative b x) (Ioi 0) := by
  have h₀ := integrable_gamma_scaled_power hb (b - 1) hx
  have h₁ := integrable_gamma_scaled_power (b := b + 1) (by linarith) (b - 1) hx
  have h₂ := integrable_gamma_scaled_power (b := b + 1) (by linarith) (b - 2) hx
  have h : IntegrableOn (fun t : ℝ =>
      (b + 1) * (Real.exp (-t) * t ^ b * (1 + t / (2 * x)) ^ (b - 1)) -
      Real.exp (-t) * t ^ (b + 1) * (1 + t / (2 * x)) ^ (b - 1) +
      ((b - 1) / (2 * x)) * (Real.exp (-t) * t ^ (b + 1) *
        (1 + t / (2 * x)) ^ (b - 2))) (Ioi 0) :=
    ((h₀.const_mul (b + 1)).sub h₁).add (h₂.const_mul _)
  apply h.congr_fun ?_ measurableSet_Ioi
  intro t ht
  dsimp [kLaplaceFluxDerivative]
  rw [Real.rpow_add_one ht.ne']
  ring

/-- The checked integration-by-parts identity underlying the normalized
modified Bessel ODE on the positive real axis. -/
theorem integral_kLaplaceFluxDerivative {b : ℝ} (hb : -1 < b) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t : ℝ in Ioi 0, kLaplaceFluxDerivative b x t = 0 := by
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    (continuousAt_kLaplaceFlux_zero hb hx₀).continuousWithinAt
    (fun t ht => hasDerivAt_kLaplaceFlux b hx₀ ht)
    (integrable_kLaplaceFluxDerivative hb hx) (tendsto_kLaplaceFlux_atTop b hx)
  simpa only [kLaplaceFlux, neg_zero, Real.exp_zero, zero_div, add_zero,
    Real.zero_rpow (by linarith : b + 1 ≠ 0), mul_zero, zero_mul, sub_zero] using h

/-- The real gamma-Laplace integral with independent weight and base exponents. -/
def kRealGammaIntegral (b c x : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ b * (1 + t / (2 * x)) ^ c

/-- Actual differentiation under the real gamma integral, with all
integrability and domination obligations discharged. -/
theorem hasDerivAt_kRealGammaIntegral {b : ℝ} (hb : -1 < b) (c : ℝ)
    {x : ℝ} (hx : 1 < x) :
    HasDerivAt (kRealGammaIntegral b c)
      (-(c / (2 * x ^ 2)) * kRealGammaIntegral (b + 1) (c - 1) x) x := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (y t : ℝ) := Real.exp (-t) * t ^ b * (1 + t / (2 * y)) ^ c
  let F' (y t : ℝ) := Real.exp (-t) * t ^ b *
    (-(t / (2 * y ^ 2)) * c * (1 + t / (2 * y)) ^ (c - 1))
  have hDiff (y t : ℝ) (hy : 1 < y) (ht : 0 < t) :
      HasDerivAt (F · t) (F' y t) y := by
    have hy₀ : y ≠ 0 := (zero_lt_one.trans hy).ne'
    have hBase : HasDerivAt (fun u : ℝ => 1 + t / (2 * u))
        (-(t / (2 * y ^ 2))) y := by
      convert ((hasDerivAt_const y t).fun_div ((hasDerivAt_id y).const_mul 2)
        (mul_ne_zero (by norm_num) hy₀)).const_add 1 using 1 <;> simp only [id_eq]
      all_goals field_simp [hy₀]
      all_goals ring
    have hq : 0 < 1 + t / (2 * y) := by positivity
    exact (hBase.rpow_const (.inl hq.ne')).const_mul (Real.exp (-t) * t ^ b)
  obtain ⟨m, hm⟩ := real_scaled_power_bound (c - 1)
  let bound (t : ℝ) := |c| * (Real.exp (-t) * t ^ (b + 1) * (1 + t) ^ m)
  have hBoundInt : Integrable bound μ :=
    (integrable_gamma_polynomial (b := b + 1) (by linarith) m).const_mul |c|
  have hBound : ∀ᵐ t ∂μ, ∀ y ∈ Ioi (1 : ℝ), ‖F' y t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    change 0 < t at ht
    change 1 < y at hy
    have hy₀ : 0 < y := zero_lt_one.trans hy
    have hq : 0 ≤ 1 + t / (2 * y) := by positivity
    have hFactor : t / (2 * y ^ 2) ≤ t := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * y ^ 2)).mpr
      nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ y ^ 2 by nlinarith) ht.le]
    dsimp [F', bound]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.exp (-t) * t ^ b)]
    simp only [abs_mul, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ t / (2 * y ^ 2)),
      abs_of_nonneg (Real.rpow_nonneg hq _)]
    calc
      _ ≤ (Real.exp (-t) * t ^ b) * (t * |c| * (1 + t) ^ m) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_right hFactor (abs_nonneg c))
          (hm y t hy.le ht.le) (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add_one ht.ne']; ring
  have hMeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (integrable_gamma_scaled_power hb c hy.le).aestronglyMeasurable
  have hMeas' : AEStronglyMeasurable (F' x) μ := by
    have hCont : ContinuousOn (F' x) (Ioi 0) := by
      intro t ht
      change 0 < t at ht
      have hq : 0 < 1 + t / (2 * x) := by positivity
      have hPower : ContinuousAt (fun t : ℝ => (1 + t / (2 * x)) ^ (c - 1)) t :=
        (Real.continuousAt_rpow_const _ _ (.inl hq.ne')).comp
          (f := fun t : ℝ => 1 + t / (2 * x)) (by fun_prop)
      exact ((continuousAt_id.neg.rexp.mul (Real.continuousAt_rpow_const _ _ (.inl ht.ne'))).mul
        (((by fun_prop : ContinuousAt (fun t : ℝ => -(t / (2 * x ^ 2))) t).mul
          continuousAt_const).mul hPower)).continuousWithinAt
    exact hCont.aestronglyMeasurable measurableSet_Ioi
  have hCore := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioi_mem_nhds hx) hMeas (integrable_gamma_scaled_power hb c hx.le) hMeas' hBound hBoundInt
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
        exact hDiff y t hy ht)
  have hEq : (∫ t, F' x t ∂μ) =
      -(c / (2 * x ^ 2)) * kRealGammaIntegral (b + 1) (c - 1) x := by
    rw [kRealGammaIntegral, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change 0 < t at ht
    dsimp [F']
    rw [Real.rpow_add_one ht.ne']
    ring
  exact hCore.2.congr_deriv hEq

/-- A second differentiation of the actual real integral. -/
theorem hasDerivAt_deriv_kRealGammaIntegral {b : ℝ} (hb : -1 < b) (c : ℝ)
    {x : ℝ} (hx : 1 < x) :
    HasDerivAt (deriv (kRealGammaIntegral b c))
      (c / x ^ 3 * kRealGammaIntegral (b + 1) (c - 1) x +
        c * (c - 1) / (4 * x ^ 4) * kRealGammaIntegral (b + 2) (c - 2) x) x := by
  have hx₀ : x ≠ 0 := (zero_lt_one.trans hx).ne'
  have hSq : HasDerivAt (fun y : ℝ => 2 * y ^ 2) (4 * x) x := by
    convert ((hasDerivAt_id x).pow 2).const_mul 2 using 1 <;> simp
    ring
  have hCoef : HasDerivAt (fun y : ℝ => -(c / (2 * y ^ 2))) (c / x ^ 3) x := by
    convert ((hasDerivAt_const x c).fun_div hSq
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₀))).neg using 1
    field_simp [hx₀]
    ring
  have hShift := hasDerivAt_kRealGammaIntegral (b := b + 1) (by linarith) (c - 1) hx
  have hD := hCoef.mul hShift
  have hSecond : HasDerivAt (fun y : ℝ => -(c / (2 * y ^ 2)) *
      kRealGammaIntegral (b + 1) (c - 1) y)
      (c / x ^ 3 * kRealGammaIntegral (b + 1) (c - 1) x +
        c * (c - 1) / (4 * x ^ 4) * kRealGammaIntegral (b + 2) (c - 2) x) x := by
    convert hD using 1
    rw [show b + 1 + 1 = b + 2 by ring, show c - 1 - 1 = c - 2 by ring]
    ring
  apply hSecond.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (hasDerivAt_kRealGammaIntegral hb c hy).deriv

/-- The flux identity expressed in the three gamma integrals that occur
in the actual second-order equation. -/
theorem kRealGammaIntegral_flux_relation {b : ℝ} (hb : -1 < b) {x : ℝ} (hx : 1 ≤ x) :
    (b + 1) * kRealGammaIntegral b b x -
      (1 + 1 / x) * kRealGammaIntegral (b + 1) (b - 1) x -
      (b - 1) / (4 * x ^ 2) * kRealGammaIntegral (b + 2) (b - 2) x = 0 := by
  have hx₀ : x ≠ 0 := (zero_lt_one.trans_le hx).ne'
  let f (s c t : ℝ) := Real.exp (-t) * t ^ s * (1 + t / (2 * x)) ^ c
  have h₀ : IntegrableOn (f b b) (Ioi 0) := integrable_gamma_scaled_power hb b hx
  have h₁ : IntegrableOn (f (b + 1) (b - 1)) (Ioi 0) :=
    integrable_gamma_scaled_power (by linarith) (b - 1) hx
  have h₂ : IntegrableOn (f (b + 2) (b - 2)) (Ioi 0) :=
    integrable_gamma_scaled_power (by linarith) (b - 2) hx
  have hPoint : ∀ t ∈ Ioi (0 : ℝ), kLaplaceFluxDerivative b x t =
      (b + 1) * f b b t - (1 + 1 / x) * f (b + 1) (b - 1) t -
        (b - 1) / (4 * x ^ 2) * f (b + 2) (b - 2) t := by
    intro t ht
    change 0 < t at ht
    have hq : 0 < 1 + t / (2 * x) := by
      have hxP := zero_lt_one.trans_le hx
      positivity
    have hq₁ : (1 + t / (2 * x)) ^ (b - 1) =
        (1 + t / (2 * x)) ^ (b - 2) * (1 + t / (2 * x)) := by
      rw [← Real.rpow_add_one hq.ne']; congr 1; ring
    have hq₂ : (1 + t / (2 * x)) ^ b =
        (1 + t / (2 * x)) ^ (b - 2) * (1 + t / (2 * x)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hq]; congr 1; ring
    have ht₂ : t ^ (b + 2) = t ^ b * t ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht]
      norm_num
    dsimp [kLaplaceFluxDerivative, f]
    rw [hq₁, hq₂, Real.rpow_add_one ht.ne', ht₂]
    field_simp [hx₀]
    ring
  calc
    _ = ∫ t : ℝ in Ioi 0, ((b + 1) * f b b t -
        (1 + 1 / x) * f (b + 1) (b - 1) t -
        (b - 1) / (4 * x ^ 2) * f (b + 2) (b - 2) t) := by
      have hLin := integral_sub ((h₀.const_mul (b + 1)).sub
        (h₁.const_mul (1 + 1 / x))) (h₂.const_mul ((b - 1) / (4 * x ^ 2)))
      have hLin₁ := integral_sub (h₀.const_mul (b + 1)) (h₁.const_mul (1 + 1 / x))
      dsimp only [Pi.sub_apply] at hLin hLin₁
      rw [hLin₁, integral_const_mul, integral_const_mul, integral_const_mul] at hLin
      exact hLin.symm
    _ = ∫ t : ℝ in Ioi 0, kLaplaceFluxDerivative b x t :=
      (setIntegral_congr_fun measurableSet_Ioi hPoint).symm
    _ = 0 := integral_kLaplaceFluxDerivative hb hx

/-- The actual normalized Laplace integral solves its modified Bessel
normalization equation on the positive real axis. -/
theorem kRealGammaIntegral_ode {b : ℝ} (hb : -1 < b) {x : ℝ} (hx : 1 < x) :
    x ^ 2 * deriv (deriv (kRealGammaIntegral b b)) x -
      2 * x ^ 2 * deriv (kRealGammaIntegral b b) x -
      b * (b + 1) * kRealGammaIntegral b b x = 0 := by
  rw [(hasDerivAt_kRealGammaIntegral hb b hx).deriv,
    (hasDerivAt_deriv_kRealGammaIntegral hb b hx).deriv]
  have h := kRealGammaIntegral_flux_relation hb hx.le
  have hx₀ : x ≠ 0 := (zero_lt_one.trans hx).ne'
  field_simp [hx₀] at h ⊢
  nlinarith [h]

/-- On the positive real axis the complex proposed model is exactly the
normalized real gamma integral used in the ODE calculation. -/
theorem kLaplaceIntegral_ofReal {b x : ℝ} (hx : 0 < x) :
    kLaplaceIntegral b (x : ℂ) =
      (((Real.Gamma (b + 1))⁻¹ * kRealGammaIntegral b b x : ℝ) : ℂ) := by
  unfold kLaplaceIntegral kRealGammaIntegral
  rw [Complex.ofReal_mul, Complex.ofReal_inv, ← integral_complex_ofReal]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change 0 < t at ht
  have hq : 0 ≤ 1 + t / (2 * x) := by positivity
  dsimp only
  have hCast : ((1 + t / (2 * x) : ℝ) : ℂ) = 1 + (t : ℂ) / (2 * (x : ℂ)) := by
    push_cast
    rfl
  simp only [Complex.ofReal_mul]
  rw [← hCast, ← Complex.ofReal_cpow hq]

/-- The usual closed argument sector is contained in the algebraic
sector used in the uniform majorants, including its boundary rays. -/
theorem kExpansionSector_of_abs_arg_le {z : ℂ} (hz : |z.arg| ≤ 2 * Real.pi / 3) :
    kExpansionSector z := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg)
    (by linarith : 2 * Real.pi / 3 ≤ Real.pi) hz
  have hVal : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
  rw [hVal, Real.cos_abs] at hc
  have h := mul_le_mul_of_nonneg_left hc (norm_nonneg z)
  rw [Complex.norm_mul_cos_arg] at h
  dsimp [kExpansionSector]
  linarith

/-- Elementary scalar prefactor in the K Hankel normalization. -/
def kRealPrefactor (x : ℝ) : ℝ := Real.exp (-x) * x ^ (-(1 / 2 : ℝ))

theorem hasDerivAt_kRealPrefactor {x : ℝ} (hx : 0 < x) :
    HasDerivAt kRealPrefactor
      (kRealPrefactor x * (-1 - 1 / (2 * x))) x := by
  have h := ((hasDerivAt_id x).neg.exp).mul
    (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (.inl hx.ne'))
  change HasDerivAt kRealPrefactor _ x at h
  apply h.congr_deriv
  dsimp [kRealPrefactor]
  rw [show -(1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) + (-1 : ℝ) by ring,
    Real.rpow_add hx, Real.rpow_neg_one]
  field_simp
  ring

theorem hasDerivAt_deriv_kRealPrefactor {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv kRealPrefactor)
      (kRealPrefactor x * (1 + 1 / x + 3 / (4 * x ^ 2))) x := by
  have hR : HasDerivAt (fun y : ℝ => -1 - 1 / (2 * y)) (1 / (2 * x ^ 2)) x := by
    have h := ((hasDerivAt_const x 1).fun_div ((hasDerivAt_id x).const_mul 2)
      (mul_ne_zero (by norm_num) hx.ne')).const_sub (-1)
    change HasDerivAt (fun y : ℝ => -1 - 1 / (2 * y)) _ x at h
    apply h.congr_deriv
    simp only [id_eq]
    field_simp [hx.ne']
    ring
  have h := (hasDerivAt_kRealPrefactor hx).mul hR
  have hD : HasDerivAt (fun y : ℝ => kRealPrefactor y * (-1 - 1 / (2 * y)))
      (kRealPrefactor x * (1 + 1 / x + 3 / (4 * x ^ 2))) x := by
    convert h using 1
    field_simp [hx.ne']
    ring
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact (hasDerivAt_kRealPrefactor hy).deriv

/-- The exact change of dependent variable from the normalized gamma
Laplace equation to the standard modified Bessel equation. -/
theorem modifiedBessel_ode_of_kNormalization (H : ℝ → ℝ) (b : ℝ)
    (hH : DifferentiableOn ℝ H (Ioi 1))
    (hH' : DifferentiableOn ℝ (deriv H) (Ioi 1)) {x : ℝ} (hx : 1 < x)
    (hODE : x ^ 2 * deriv (deriv H) x - 2 * x ^ 2 * deriv H x - b * (b + 1) * H x = 0) :
    x ^ 2 * deriv (deriv (fun y => kRealPrefactor y * H y)) x +
      x * deriv (fun y => kRealPrefactor y * H y) x -
      (x ^ 2 + (b + 1 / 2) ^ 2) * (kRealPrefactor x * H x) = 0 := by
  have hxP : 0 < x := zero_lt_one.trans hx
  have hD : deriv (fun y => kRealPrefactor y * H y) =ᶠ[𝓝 x]
      fun y => deriv kRealPrefactor y * H y + kRealPrefactor y * deriv H y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact deriv_fun_mul (hasDerivAt_kRealPrefactor (zero_lt_one.trans hy)).differentiableAt
      ((hH y hy).differentiableAt (Ioi_mem_nhds hy))
  have hP := hasDerivAt_kRealPrefactor hxP
  have hP' := hasDerivAt_deriv_kRealPrefactor hxP
  have hF := (hH x hx).differentiableAt (Ioi_mem_nhds hx)
  have hF' := (hH' x hx).differentiableAt (Ioi_mem_nhds hx)
  have hSecond := (hP'.mul hF.hasDerivAt).add (hP.mul hF'.hasDerivAt)
  change HasDerivAt (fun y => deriv kRealPrefactor y * H y + kRealPrefactor y * deriv H y) _ x
    at hSecond
  have hYSecond := hSecond.congr_of_eventuallyEq hD
  rw [hYSecond.deriv, hD.eq_of_nhds, hP.deriv]
  have hx₀ : x ≠ 0 := hxP.ne'
  field_simp [hx₀]
  linear_combination (16 * kRealPrefactor x) * hODE

/-- The proposed integral, after the elementary K prefactor, actually
solves the standard modified Bessel equation for order `b+1/2`. -/
theorem kRealGammaIntegral_modifiedBessel_ode {b : ℝ} (hb : -1 < b) {x : ℝ} (hx : 1 < x) :
    x ^ 2 * deriv (deriv (fun y => kRealPrefactor y * kRealGammaIntegral b b y)) x +
      x * deriv (fun y => kRealPrefactor y * kRealGammaIntegral b b y) x -
      (x ^ 2 + (b + 1 / 2) ^ 2) * (kRealPrefactor x * kRealGammaIntegral b b x) = 0 := by
  apply modifiedBessel_ode_of_kNormalization _ b ?_ ?_ hx (kRealGammaIntegral_ode hb hx)
  · intro y hy
    exact (hasDerivAt_kRealGammaIntegral hb b hy).differentiableAt.differentiableWithinAt
  · intro y hy
    exact (hasDerivAt_deriv_kRealGammaIntegral hb b hy).differentiableAt.differentiableWithinAt

/-- Absolute order supplies an admissible gamma integral for every real
Bessel order, with the same even Hankel coefficients. This asserts an
expansion of the proposed integral, not its still-separate K identification. -/
theorem kLaplaceIntegral_abs_order_uniform_remainder (a : ℝ) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ z : ℂ, |z.arg| ≤ 2 * Real.pi / 3 → 1 ≤ ‖z‖ →
      ‖kLaplaceIntegral (|a| - 1 / 2) z -
        ∑ n ∈ Finset.range N, (∏ j ∈ Finset.range n,
          (((4 : ℂ) * (a : ℂ) ^ 2 - (2 * (j : ℂ) + 1) ^ 2) / (8 * ((j : ℂ) + 1)))) / z ^ n‖ ≤
        C / ‖z‖ ^ N := by
  have ha : -(1 / 2 : ℝ) < |a| := by linarith [abs_nonneg a]
  have hsq : ((|a| : ℝ) : ℂ) ^ 2 = (a : ℂ) ^ 2 := by exact_mod_cast sq_abs a
  obtain ⟨C, hC, hBound⟩ := kLaplaceIntegral_order_uniform_remainder ha N
  refine ⟨C, hC, fun z hz hn => ?_⟩
  simpa only [hsq] using hBound z (kExpansionSector_of_abs_arg_le hz) hn

/-- The normalization at positive infinity is an actual consequence of
the uniform expansion. -/
theorem tendsto_kLaplaceIntegral_ofReal_atTop {b : ℝ} (hb : -1 < b) :
    Tendsto (fun x : ℝ => kLaplaceIntegral b (x : ℂ)) atTop (𝓝 1) := by
  obtain ⟨C, hC, hBound⟩ := kLaplaceIntegral_uniform_remainder hb 1
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_
    (tendsto_id.const_div_atTop C)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hNorm : ‖(x : ℂ)‖ = x := by simp [abs_of_nonneg hx₀]
  have hSector : kExpansionSector (x : ℂ) := by
    dsimp [kExpansionSector]
    rw [hNorm]
    linarith
  have h := hBound (x : ℂ) hSector (by simpa only [hNorm] using hx)
  simpa only [kLaplacePartial_eq_sum_coefficients, Finset.sum_range_one,
    kLaplaceCoefficient_zero hb, pow_zero, div_one, hNorm, pow_one, id_eq] using h

/-- Independent base powers have the same gamma limit. This also controls
all shifted integrals occurring in the exact derivative formulas. -/
theorem tendsto_kRealGammaIntegral_atTop {b : ℝ} (hb : -1 < b) (c : ℝ) :
    Tendsto (kRealGammaIntegral b c) atTop (𝓝 (Real.Gamma (b + 1))) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let F (x t : ℝ) := Real.exp (-t) * t ^ b * (1 + t / (2 * x)) ^ c
  obtain ⟨m, hm⟩ := real_scaled_power_bound c
  have hMeas : ∀ᶠ x in atTop, AEStronglyMeasurable (F x) μ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact (integrable_gamma_scaled_power hb c hx).aestronglyMeasurable
  have hBound : ∀ᶠ x in atTop, ∀ᵐ t ∂μ,
      ‖F x t‖ ≤ Real.exp (-t) * t ^ b * (1 + t) ^ m := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have hxP : 0 < x := zero_lt_one.trans_le hx
    dsimp [F]
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hm x t hx ht.le) (by positivity)
  have hLim : ∀ᵐ t ∂μ, Tendsto (fun x : ℝ => F x t) atTop
      (𝓝 (Real.exp (-t) * t ^ b)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hBase : Tendsto (fun x : ℝ => 1 + t / (2 * x)) atTop (𝓝 1) := by
      have hDiv : Tendsto (fun x : ℝ => (t / 2) / x) atTop (𝓝 0) :=
        tendsto_id.const_div_atTop (t / 2)
      have hEq : (fun x : ℝ => 1 + t / (2 * x)) =
          (fun x : ℝ => 1 + (t / 2) / x) := by funext x; ring
      rw [hEq]
      simpa only [add_zero] using tendsto_const_nhds.add hDiv
    have hPow := (Real.continuousAt_rpow_const 1 c (.inl one_ne_zero)).tendsto.comp hBase
    simpa only [Real.one_rpow, mul_one, Function.comp_def, F] using hPow.const_mul (Real.exp (-t) * t ^ b)
  have hCore := tendsto_integral_filter_of_dominated_convergence
    (fun t => Real.exp (-t) * t ^ b * (1 + t) ^ m) hMeas hBound
    (integrable_gamma_polynomial hb m) hLim
  have hGamma : (∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ b) = Real.Gamma (b + 1) := by
    rw [Real.Gamma_eq_integral (by linarith : 0 < b + 1)]
    simp only [add_sub_cancel_right]
  change Tendsto (kRealGammaIntegral b c) atTop
    (𝓝 (∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ b)) at hCore
  rw [hGamma] at hCore
  exact hCore

/-- The actual derivative of each gamma integral vanishes at infinity. -/
theorem tendsto_deriv_kRealGammaIntegral_atTop {b : ℝ} (hb : -1 < b) (c : ℝ) :
    Tendsto (deriv (kRealGammaIntegral b c)) atTop (𝓝 0) := by
  have hCoef : Tendsto (fun x : ℝ => -(c / (2 * x ^ 2))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).const_div_atTop (c / 2)).neg
    simpa only [neg_zero, div_mul_eq_div_div, id_eq] using h
  have h := hCoef.mul (tendsto_kRealGammaIntegral_atTop (b := b + 1) (by linarith) (c - 1))
  simp only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact (hasDerivAt_kRealGammaIntegral hb c hx).deriv.symm

/-- The normalized positive-real K integral candidate of order `ν`.
Identification with `besselModelK` is kept separate from this definition. -/
def kRealBesselKIntegral (ν x : ℝ) : ℝ :=
  (Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2)) *
    (kRealPrefactor x * kRealGammaIntegral (ν - 1 / 2) (ν - 1 / 2) x)

/-- Its actual first argument derivative, in a form adapted to the
normalized limits at infinity. -/
theorem hasDerivAt_kRealBesselKIntegral {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν)
    {x : ℝ} (hx : 1 < x) :
    HasDerivAt (kRealBesselKIntegral ν)
      ((Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2)) * kRealPrefactor x *
        ((-1 - 1 / (2 * x)) * kRealGammaIntegral (ν - 1 / 2) (ν - 1 / 2) x +
          deriv (kRealGammaIntegral (ν - 1 / 2) (ν - 1 / 2)) x)) x := by
  have h := ((hasDerivAt_kRealPrefactor (zero_lt_one.trans hx)).mul
    (hasDerivAt_kRealGammaIntegral (b := ν - 1 / 2) (by linarith) (ν - 1 / 2) hx)).const_mul
      (Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2))
  change HasDerivAt (kRealBesselKIntegral ν) _ x at h
  apply h.congr_deriv
  rw [← (hasDerivAt_kRealGammaIntegral (b := ν - 1 / 2) (by linarith) (ν - 1 / 2) hx).deriv]
  ring

/-- The first two jets are genuine derivatives on the full positive tail. -/
theorem kRealBesselKIntegral_argumentJets {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν)
    {x : ℝ} (hx : 1 < x) :
    HasDerivAt (kRealBesselKIntegral ν) (deriv (kRealBesselKIntegral ν) x) x ∧
      HasDerivAt (deriv (kRealBesselKIntegral ν)) (deriv (deriv (kRealBesselKIntegral ν)) x) x := by
  have hF := hasDerivAt_kRealGammaIntegral (b := ν - 1 / 2) (by linarith) (ν - 1 / 2) hx
  have hF' := hasDerivAt_deriv_kRealGammaIntegral (b := ν - 1 / 2) (by linarith) (ν - 1 / 2) hx
  have hP := hasDerivAt_kRealPrefactor (zero_lt_one.trans hx)
  have hP' := hasDerivAt_deriv_kRealPrefactor (zero_lt_one.trans hx)
  have hSecond := (((hP'.mul hF).add (hP.mul hF')).const_mul
    (Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2)))
  have hEq : deriv (kRealBesselKIntegral ν) =ᶠ[𝓝 x] fun y =>
      (Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2)) *
        (deriv kRealPrefactor y * kRealGammaIntegral (ν - 1 / 2) (ν - 1 / 2) y +
          kRealPrefactor y * deriv (kRealGammaIntegral (ν - 1 / 2) (ν - 1 / 2)) y) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [(hasDerivAt_kRealPrefactor (zero_lt_one.trans hy)).deriv,
      (hasDerivAt_kRealGammaIntegral (b := ν - 1 / 2) (by linarith) (ν - 1 / 2) hy).deriv]
    exact (((hasDerivAt_kRealPrefactor (zero_lt_one.trans hy)).mul
      (hasDerivAt_kRealGammaIntegral (b := ν - 1 / 2) (by linarith) (ν - 1 / 2) hy)).const_mul
      (Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2))).deriv
  exact ⟨(hasDerivAt_kRealBesselKIntegral hν hx).differentiableAt.hasDerivAt,
    (hSecond.congr_of_eventuallyEq hEq).differentiableAt.hasDerivAt⟩

/-- The normalized candidate satisfies the standard order-ν equation. -/
theorem kRealBesselKIntegral_ode {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) {x : ℝ} (hx : 1 < x) :
    x ^ 2 * deriv (deriv (kRealBesselKIntegral ν)) x + x * deriv (kRealBesselKIntegral ν) x -
      (x ^ 2 + ν ^ 2) * kRealBesselKIntegral ν x = 0 := by
  have h := kRealGammaIntegral_modifiedBessel_ode (b := ν - 1 / 2) (by linarith) hx
  rw [show ν - 1 / 2 + 1 / 2 = ν by ring] at h
  unfold kRealBesselKIntegral
  rw [deriv_const_mul_field', deriv_const_mul_field]
  linear_combination (Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2)) * h

private theorem kRealPrefactor_ne_zero {x : ℝ} (hx : 0 < x) : kRealPrefactor x ≠ 0 :=
  mul_ne_zero (Real.exp_ne_zero _) (Real.rpow_pos_of_pos hx _).ne'

/-- The normalized value has exactly the K leading constant. -/
theorem tendsto_kRealBesselKIntegral_div_prefactor {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) :
    Tendsto (fun x => kRealBesselKIntegral ν x / kRealPrefactor x) atTop
      (𝓝 (Real.sqrt (Real.pi / 2))) := by
  have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h := (tendsto_kRealGammaIntegral_atTop (b := ν - 1 / 2) (by linarith) (ν - 1 / 2)).const_mul
    (Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2))
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring, div_mul_cancel₀ _ hG] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  dsimp [kRealBesselKIntegral]
  field_simp [kRealPrefactor_ne_zero hx]

/-- The normalized derivative has the opposite K leading constant. -/
theorem tendsto_deriv_kRealBesselKIntegral_div_prefactor {ν : ℝ} (hν : -(1 / 2 : ℝ) < ν) :
    Tendsto (fun x => deriv (kRealBesselKIntegral ν) x / kRealPrefactor x) atTop
      (𝓝 (-Real.sqrt (Real.pi / 2))) := by
  have hG : Real.Gamma (ν + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hQ : Tendsto (fun x : ℝ => -1 - 1 / (2 * x)) atTop (𝓝 (-1)) := by
    have h := (tendsto_const_nhds (x := (-1 : ℝ))).sub (tendsto_id.const_div_atTop (1 / 2 : ℝ))
    simpa only [sub_zero, div_mul_eq_div_div, id_eq] using h
  have h := (((hQ.mul (tendsto_kRealGammaIntegral_atTop (b := ν - 1 / 2) (by linarith) (ν - 1 / 2))).add
    (tendsto_deriv_kRealGammaIntegral_atTop (b := ν - 1 / 2) (by linarith) (ν - 1 / 2))).const_mul
      (Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2)))
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring] at h
  have hConst : Real.sqrt (Real.pi / 2) / Real.Gamma (ν + 1 / 2) *
      (-1 * Real.Gamma (ν + 1 / 2) + 0) = -Real.sqrt (Real.pi / 2) := by
    simp only [neg_one_mul, add_zero, mul_neg, div_mul_cancel₀ _ hG]
  rw [hConst] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  rw [(hasDerivAt_kRealBesselKIntegral hν hx).deriv]
  field_simp [kRealPrefactor_ne_zero (zero_lt_one.trans hx)]

/-- The real candidate is exactly the usual complex scalar K prefactor
times the proposed normalized integral, on the positive real axis. -/
theorem kRealBesselKIntegral_ofReal (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    (kRealBesselKIntegral ν x : ℂ) = (Real.sqrt (Real.pi / 2) : ℂ) *
      Complex.exp (-(x : ℂ)) * (x : ℂ) ^ (-(1 / 2 : ℂ)) *
        kLaplaceIntegral (ν - 1 / 2) (x : ℂ) := by
  have hPow : (x : ℂ) ^ (-(1 / 2 : ℂ)) = ((x ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] using (Complex.ofReal_cpow hx.le (-(1 / 2 : ℝ))).symm
  rw [kLaplaceIntegral_ofReal hx, hPow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  unfold kRealBesselKIntegral kRealPrefactor
  rw [show ν - 1 / 2 + 1 = ν + 1 / 2 by ring]
  push_cast
  ring

end PainleveOrthogonalSymplectic
