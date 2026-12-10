module

public import PainleveOrthogonalSymplectic.BesselJBounds
public import PainleveOrthogonalSymplectic.Statements
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-! The diagonal bounds for the standard Bessel kernel in Lemma 5.1. -/

open MeasureTheory Set InverseWishart

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem continuousOn_besselJ (a : ℝ) : ContinuousOn (besselJ a) (Ioi 0) := by
  intro x hx
  have h := (Complex.analyticAt_besselJ (a : ℂ) (Complex.ofReal_mem_slitPlane.mpr hx)).continuousAt
  unfold besselJ
  exact (Complex.continuous_re.continuousAt.comp
    (h.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt

private theorem exists_besselJ_sq_bound_above_one (a : ℝ) (ha : -1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ 1, x * (besselJ a x) ^ 2 ≤ C := by
  obtain ⟨R, C, hR, hC, hlarge⟩ := exists_besselJ_sq_bound_infty a ha
  have hpos : Icc (1 : ℝ) R ⊆ Ioi 0 := fun _ hx => zero_lt_one.trans_le hx.1
  have hcont : ContinuousOn (fun x : ℝ => x * (besselJ a x) ^ 2) (Icc 1 R) :=
    continuousOn_id.mul (((continuousOn_besselJ a).mono hpos).pow 2)
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.exists_norm_le
  refine ⟨max C B, hC.trans (le_max_left _ _), fun x hx => ?_⟩
  by_cases hxR : R ≤ x
  · exact (hlarge x hxR).trans (le_max_left _ _)
  · exact (le_abs_self _).trans ((hB _ ⟨x, ⟨hx, le_of_not_ge hxR⟩, rfl⟩).trans
      (le_max_right _ _))

private def besselSquareAtSqrt (a v : ℝ) : ℝ := (besselJ a (Real.sqrt v)) ^ 2

private theorem continuousOn_besselSquareAtSqrt (a : ℝ) :
    ContinuousOn (besselSquareAtSqrt a) (Ioi 0) :=
  ((continuousOn_besselJ a).comp Real.continuous_sqrt.continuousOn
    (fun _ hv => Real.sqrt_pos.2 hv)).pow 2

private theorem besselSquareAtSqrt_small (a C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 0 < x → x ≤ 1 → |besselJ a x| ≤ C * x ^ a)
    {v : ℝ} (hv : 0 < v) (hv₁ : v ≤ 1) : besselSquareAtSqrt a v ≤ C ^ 2 * v ^ a := by
  have hs := hbound (Real.sqrt v) (Real.sqrt_pos.2 hv)
    (by simpa using Real.sqrt_le_sqrt hv₁)
  have hright : 0 ≤ C * (Real.sqrt v) ^ a :=
    mul_nonneg hC (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  calc
    besselSquareAtSqrt a v = |besselJ a (Real.sqrt v)| ^ 2 := (sq_abs _).symm
    _ ≤ (C * (Real.sqrt v) ^ a) ^ 2 := by gcongr
    _ = C ^ 2 * v ^ a := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le, ← Real.rpow_mul_natCast hv.le]
      push_cast
      ring_nf

private theorem besselSquareAtSqrt_large (a C : ℝ)
    (hbound : ∀ x ≥ 1, x * (besselJ a x) ^ 2 ≤ C) {v : ℝ} (hv : 1 ≤ v) :
    besselSquareAtSqrt a v ≤ C * v ^ (-1 / 2 : ℝ) := by
  have hvpos := zero_lt_one.trans_le hv
  have h := hbound (Real.sqrt v) (by simpa using Real.sqrt_le_sqrt hv)
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hvpos.le, ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.2 hvpos), mul_comm]
  exact h

private theorem besselKernel_diag_eq_integral (a : ℝ) (u : Positive) :
    besselKernel a u u = (∫ v in (0 : ℝ)..(u : ℝ), besselSquareAtSqrt a v) / (4 * (u : ℝ)) := by
  rw [besselKernel, ite_eq_left (rfl : u = u)]
  have h := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
    (f := besselSquareAtSqrt a) (u : ℝ)
  rw [zero_mul, one_mul] at h
  rw [← h]
  change (1 / 4 : ℝ) * (∫ t in (0 : ℝ)..1, besselSquareAtSqrt a (t * (u : ℝ))) = _
  field_simp [u.property.ne']
  apply intervalIntegral.integral_congr
  intro t _
  exact congrArg (besselSquareAtSqrt a) (mul_comm t (u : ℝ))

private theorem besselSquareAtSqrt_integral_small (a C : ℝ) (ha : -1 < a) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 0 < x → x ≤ 1 → |besselJ a x| ≤ C * x ^ a)
    {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) :
    IntervalIntegrable (besselSquareAtSqrt a) volume 0 u ∧
      (∫ v in (0 : ℝ)..u, besselSquareAtSqrt a v) ≤ (C ^ 2 / (a + 1)) * u ^ (a + 1) := by
  have hI : IntervalIntegrable (fun v : ℝ => C ^ 2 * v ^ a) volume 0 u :=
    (intervalIntegral.intervalIntegrable_rpow' ha).const_mul _
  have hle {v : ℝ} (hv : v ∈ Ioc (0 : ℝ) u) :=
    besselSquareAtSqrt_small a C hC hbound hv.1 (hv.2.trans hu₁)
  have hsmall : IntervalIntegrable (besselSquareAtSqrt a) volume 0 u := by
    refine hI.mono_fun' ?_ ?_
    · rw [uIoc_of_le hu.le]
      exact ((continuousOn_besselSquareAtSqrt a).mono (fun _ hv => hv.1)).aestronglyMeasurable
        measurableSet_Ioc
    · rw [uIoc_of_le hu.le]
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
      rw [Real.norm_of_nonneg (show 0 ≤ besselSquareAtSqrt a v from sq_nonneg _)]
      exact hle hv
  refine ⟨hsmall, ?_⟩
  calc
    _ ≤ ∫ v in (0 : ℝ)..u, C ^ 2 * v ^ a :=
      intervalIntegral.integral_mono_on_of_le_Ioo hu.le hsmall hI fun _ hv => hle ⟨hv.1, hv.2.le⟩
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl ha),
        Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]
      ring

private theorem besselSquareAtSqrt_integral_large (a C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ≥ 1, x * (besselJ a x) ^ 2 ≤ C) {u : ℝ} (hu : 1 ≤ u) :
    IntervalIntegrable (besselSquareAtSqrt a) volume 1 u ∧
      (∫ v in (1 : ℝ)..u, besselSquareAtSqrt a v) ≤ 2 * C * Real.sqrt u := by
  have hI : IntervalIntegrable (fun v : ℝ => C * v ^ (-1 / 2 : ℝ)) volume 1 u :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul _
  have hc : ContinuousOn (besselSquareAtSqrt a) (Icc 1 u) :=
    (continuousOn_besselSquareAtSqrt a).mono (fun _ hv => zero_lt_one.trans_le hv.1)
  have hlarge : IntervalIntegrable (besselSquareAtSqrt a) volume 1 u :=
    hc.intervalIntegrable_of_Icc hu
  refine ⟨hlarge, ?_⟩
  calc
    _ ≤ ∫ v in (1 : ℝ)..u, C * v ^ (-1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on hu hlarge hI fun _ hv =>
        besselSquareAtSqrt_large a C hbound hv.1
    _ = 2 * C * (Real.sqrt u - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2)),
        Real.sqrt_eq_rpow]
      norm_num
      ring
    _ ≤ _ := by nlinarith

/-- Both bounds in (143), with the standard Bessel kernel and every order `a > -1`. -/
theorem besselDiagonalBounds : BesselDiagonalBounds := by
  intro a ha
  obtain ⟨C₀, hC₀, hsmall⟩ := exists_besselJ_bound_zero a
  obtain ⟨C₁, hC₁, hlarge⟩ := exists_besselJ_sq_bound_above_one a ha
  let D := C₀ ^ 2 / (a + 1)
  have hD : 0 ≤ D := div_nonneg (sq_nonneg _) (by linarith)
  refine ⟨D / 4 + C₁ / 2 + 1, by linarith, fun u => ?_⟩
  have hu : 0 < (u : ℝ) := u.property
  rw [besselKernel_diag_eq_integral]
  split_ifs with hu₁
  · calc
      _ ≤ (D * (u : ℝ) ^ (a + 1)) / (4 * (u : ℝ)) :=
        div_le_div_of_nonneg_right (besselSquareAtSqrt_integral_small a C₀ ha hC₀.le hsmall hu hu₁).2
          (by positivity)
      _ = D / 4 * (u : ℝ) ^ a := by
        rw [Real.rpow_add_one hu.ne']
        field_simp [hu.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu.le _)
  · have hu₁' : 1 ≤ (u : ℝ) := le_of_not_ge hu₁
    have hsqrt : 1 ≤ Real.sqrt (u : ℝ) := by simpa using Real.sqrt_le_sqrt hu₁'
    obtain ⟨hI₀, hB₀⟩ := besselSquareAtSqrt_integral_small a C₀ ha hC₀.le hsmall zero_lt_one le_rfl
    obtain ⟨hI₁, hB₁⟩ := besselSquareAtSqrt_integral_large a C₁ hC₁ hlarge hu₁'
    rw [← intervalIntegral.integral_add_adjacent_intervals hI₀ hI₁]
    simp only [Real.one_rpow, mul_one] at hB₀
    have hDsq : D ≤ D * Real.sqrt (u : ℝ) := le_mul_of_one_le_right hD hsqrt
    calc
      _ ≤ ((D + 2 * C₁) * Real.sqrt (u : ℝ)) / (4 * (u : ℝ)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        dsimp only [D] at hDsq ⊢
        linarith only [hB₀, hB₁, hDsq]
      _ = (D / 4 + C₁ / 2) * (u : ℝ) ^ (-1 / 2 : ℝ) := by
        rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hu.le, ← Real.sqrt_eq_rpow]
        field_simp [hu.ne', (Real.sqrt_pos.2 hu).ne']
        rw [Real.sq_sqrt hu.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hu.le _)

end

end PainleveOrthogonalSymplectic
