module

public import SineBetaBKT.PhysicalComparison
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Elementary decay of the rank-boundary forcing in §4, equation (41).
Only the actual entrance Fourier recurrence is used, including at integer a. -/

@[expose] public section
set_option autoImplicit false

namespace SineBetaBKT.Fourier

open Complex FiniteEnergy Filter
open scoped Topology BigOperators

/-- The real positive-tail form of the source Fourier recurrence. -/
theorem norm_entranceFourierWeight_succ {a : ℝ} (ha : 1 < a)
    {n : ℕ} (hn : a ≤ (n : ℝ)) :
    ((n : ℝ) + a + 1) * ‖entranceFourierWeight a ((n + 1 : ℕ) : ℤ)‖ =
      ((n : ℝ) - a) * ‖entranceFourierWeight a (n : ℤ)‖ := by
  have hca : 1 < (a : ℂ).re := by simpa using ha
  have h := congrArg norm (entranceFourierWeight_recurrence hca (n : ℤ))
  have h1 : ((n : ℤ) : ℂ) + (a : ℂ) + 1 = (((n : ℝ) + a + 1 : ℝ) : ℂ) := by simp
  have h2 : ((n : ℤ) : ℂ) - (a : ℂ) = (((n : ℝ) - a : ℝ) : ℂ) := by simp
  rw [h1, h2] at h
  have hden : 0 < (n : ℝ) + a + 1 := by positivity
  have hnum : 0 ≤ (n : ℝ) - a := sub_nonneg.mpr hn
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hden,
    abs_of_nonneg hnum, Nat.cast_add, Nat.cast_one] using h

/-- Cubic weighting is eventually nonincreasing when a > 1. -/
theorem cubic_entranceFourierWeight_succ_le {a : ℝ} (ha : 1 < a)
    {n : ℕ} (hn : a ≤ (n : ℝ)) :
    ((n : ℝ) + 1) ^ 3 * ‖entranceFourierWeight a ((n + 1 : ℕ) : ℤ)‖ ≤
      (n : ℝ) ^ 3 * ‖entranceFourierWeight a (n : ℤ)‖ := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hpoly : ((n : ℝ) - a) * ((n : ℝ) + 1) ^ 3 ≤
      ((n : ℝ) + a + 1) * (n : ℝ) ^ 3 := by
    have h1 := mul_nonneg (show 0 ≤ a - 1 by linarith) (pow_nonneg hn0 3)
    have h2 := mul_nonneg (show 0 ≤ a - 1 by linarith) (sq_nonneg (n : ℝ))
    have h3 := mul_nonneg (show 0 ≤ 3 * a - 1 by linarith) hn0
    nlinarith
  have hrec := norm_entranceFourierWeight_succ ha hn
  have hden : 0 < (n : ℝ) + a + 1 := by positivity
  apply (mul_le_mul_iff_right₀ hden).mp
  calc
    ((n : ℝ) + a + 1) * (((n : ℝ) + 1) ^ 3 * ‖entranceFourierWeight a ((n + 1 : ℕ) : ℤ)‖) =
        ((n : ℝ) + 1) ^ 3 * (((n : ℝ) + a + 1) * ‖entranceFourierWeight a ((n + 1 : ℕ) : ℤ)‖) := by ring
    _ = (((n : ℝ) - a) * ((n : ℝ) + 1) ^ 3) * ‖entranceFourierWeight a (n : ℤ)‖ := by rw [hrec]; ring
    _ ≤ (((n : ℝ) + a + 1) * (n : ℝ) ^ 3) * ‖entranceFourierWeight a (n : ℤ)‖ :=
      mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
    _ = _ := by ring

/-- A cubic tail bound for the actual entrance Fourier coefficients. -/
theorem exists_cubic_entranceFourierWeight_bound {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, a ≤ (K : ℝ) ∧
      ∀ n : ℕ, K ≤ n → (n : ℝ) ^ 3 * ‖entranceFourierWeight a (n : ℤ)‖ ≤ C := by
  obtain ⟨K, hK⟩ := exists_nat_ge a
  let C : ℝ := (K : ℝ) ^ 3 * ‖entranceFourierWeight a (K : ℤ)‖
  refine ⟨C, mul_nonneg (pow_nonneg (Nat.cast_nonneg K) 3) (norm_nonneg _), K, hK, ?_⟩
  have hm := antitoneOn_nat_Ici_of_succ_le
    (f := fun n : ℕ => (n : ℝ) ^ 3 * ‖entranceFourierWeight a (n : ℤ)‖)
    (k := K) (fun n hn => by
      have hna : a ≤ (n : ℝ) := hK.trans (by exact_mod_cast hn)
      simpa only [Nat.cast_add, Nat.cast_one] using cubic_entranceFourierWeight_succ_le ha hna)
  intro n hn
  exact hm (by simp) (by simpa using hn) hn

noncomputable def boundaryFactor (a : ℝ) (N : ℕ) : ℝ :=
  ‖weightedUpper a ((N : ℤ) + 1)‖ *
    ‖entranceFourierWeight a ((N : ℤ) + 1 + 1)‖

private theorem weightedUpper_entrance_le_of_cubic {a C : ℝ} (ha : 1 < a)
    {n : ℕ} (hn : a ≤ (n : ℝ))
    (hbound : (n : ℝ) ^ 3 * ‖entranceFourierWeight a (n : ℤ)‖ ≤ C) :
    ‖weightedUpper a (n : ℤ)‖ * ‖entranceFourierWeight a ((n : ℤ) + 1)‖ ≤ C / (a * n) := by
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hn0 : 0 < (n : ℝ) := ha0.trans_le hn
  have hca : 1 < (a : ℂ).re := by simpa using ha
  have heq : ‖weightedUpper a (n : ℤ)‖ * ‖entranceFourierWeight a ((n : ℤ) + 1)‖ =
      ((n : ℝ) * ((n : ℝ) - a) / a) * ‖entranceFourierWeight a (n : ℤ)‖ := by
    rw [← norm_mul, weightedUpper_entrance hca, norm_mul]
    have hcoef : ((n : ℤ) : ℂ) * (((n : ℤ) : ℂ) - (a : ℂ)) / (a : ℂ) =
        (((n : ℝ) * ((n : ℝ) - a) / a : ℝ) : ℂ) := by simp
    rw [hcoef, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (mul_nonneg hn0.le (sub_nonneg.mpr hn)) ha0.le)]
  rw [heq]
  apply (le_div_iff₀ (mul_pos ha0 hn0)).mpr
  have hprod : (((n : ℝ) * ((n : ℝ) - a) / a) * ‖entranceFourierWeight a (n : ℤ)‖) *
      (a * n) = ((n : ℝ) ^ 2 * ((n : ℝ) - a)) * ‖entranceFourierWeight a (n : ℤ)‖ := by
    field_simp
  rw [hprod]
  have hpoly : (n : ℝ) ^ 2 * ((n : ℝ) - a) ≤ (n : ℝ) ^ 3 := by
    nlinarith [mul_nonneg ha0.le (sq_nonneg (n : ℝ))]
  exact (mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)).trans hbound

/-- The scalar rank-boundary factor tends to zero independently of time. -/
theorem tendsto_boundaryFactor_zero {a : ℝ} (ha : 1 < a) :
    Tendsto (boundaryFactor a) atTop (nhds 0) := by
  obtain ⟨C, hC, K, hK, hbound⟩ := exists_cubic_entranceFourierWeight_bound ha
  have ha0 : 0 < a := zero_lt_one.trans ha
  have ht : Tendsto (fun N : ℕ => (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun N => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => C / (a * ((N : ℝ) + 1))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (ht.const_mul_atTop ha0)
  apply squeeze_zero' (Filter.Eventually.of_forall (fun N =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _))) ?_ hlim
  filter_upwards [eventually_ge_atTop K] with N hN
  have hKn : K ≤ N + 1 := by omega
  have hn : a ≤ ((N + 1 : ℕ) : ℝ) := hK.trans (by exact_mod_cast hKn)
  have h := weightedUpper_entrance_le_of_cubic ha hn (hbound (N + 1) hKn)
  simpa only [boundaryFactor, Nat.cast_add, Nat.cast_one] using h

/-- The last-row forcing has exactly one nonzero coordinate. -/
theorem finiteNorm_boundaryError_eq (a : ℝ) (N : ℕ) (q : ℝ → Modes) (x : ℝ) :
    finiteNorm N (finiteBoundaryError a N q x) =
      ‖(x : ℂ)⁻¹ * weightedUpper a ((N : ℤ) + 1) *
        entranceFourierWeight a ((N : ℤ) + 1 + 1) *
          (q x ((N : ℤ) + 1) - q x ((N : ℤ) + 1 + 1))‖ := by
  unfold finiteNorm FiniteEnergy.normSq
  simp only [finiteBoundaryError, apply_ite Complex.normSq, Complex.normSq_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ite_true]
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- Adjacent-mode control cancels the singular x⁻¹ in the boundary source. -/
theorem finiteNorm_boundaryError_le_of_adjacent_bound
    {a : ℝ} {N : ℕ} {q : ℝ → Modes} {x : ℝ} (hx : 0 < x)
    (hdiff : ‖q x ((N : ℤ) + 1) - q x ((N : ℤ) + 1 + 1)‖ ≤ x) :
    finiteNorm N (finiteBoundaryError a N q x) ≤ boundaryFactor a N := by
  rw [finiteNorm_boundaryError_eq]
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have hm := mul_le_mul_of_nonneg_left hdiff
    (mul_nonneg (mul_nonneg (inv_nonneg.mpr hx.le)
      (norm_nonneg (weightedUpper a ((N : ℤ) + 1))))
      (norm_nonneg (entranceFourierWeight a ((N : ℤ) + 1 + 1))))
  have heq : (x⁻¹ * ‖weightedUpper a ((N : ℤ) + 1)‖ *
      ‖entranceFourierWeight a ((N : ℤ) + 1 + 1)‖) * x = boundaryFactor a N := by
    unfold boundaryFactor
    field_simp
  exact hm.trans_eq heq

/-- The phase marginal entrance estimate supplies a uniform-in-time boundary bound. -/
theorem finiteNorm_boundaryError_le
    {a : ℝ} {N : ℕ} {q : ℝ → Modes} (hm : HasPhaseMarginals q)
    {x : ℝ} (hx : 0 < x) (hh : firstDeficit q x ≤ x ^ 2 / 2) :
    finiteNorm N (finiteBoundaryError a N q x) ≤ boundaryFactor a N := by
  apply finiteNorm_boundaryError_le_of_adjacent_bound hx
  rw [norm_sub_rev]
  simpa only [Nat.cast_add, Nat.cast_one] using norm_adjacent_moment_sub_le hm hx hh (N + 1)

end SineBetaBKT.Fourier
