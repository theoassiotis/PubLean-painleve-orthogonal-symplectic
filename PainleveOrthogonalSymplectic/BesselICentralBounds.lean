module

public import PainleveOrthogonalSymplectic.BesselINormalizedExpansion
import Mathlib.Tactic

/-! The central-sector remainder after dividing the normalized Poisson estimate. -/

open Filter Set
open scoped BigOperators Topology Interval

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The central-sector growing-column value has a uniform order-five remainder. -/
theorem exists_besselNormalizedIArgument_central_bound {a : ℝ} (ha : -(1 / 2 : ℝ) < a) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z : ℂ, ‖z‖ / 2 ≤ z.re → R ≤ ‖z‖ →
      ‖besselNormalizedIArgument a z - besselHankelPolynomial a (-z⁻¹)‖ ≤ C * ‖z⁻¹‖ ^ 5 := by
  let p := a + 1 / 2
  have hp : 0 < p := by dsimp [p]; linarith
  obtain ⟨C, hC, hCbd⟩ := exists_besselNormalizedIArgument_weighted_bound ha
  let M := |∫ t in (1 : ℝ)..2, t ^ (a - 1 / 2) * besselIEndpointKernel a t|
  let B := |∑ k ∈ Finset.range 5, |besselIEndpointCoefficient a k| *
    (2 : ℝ) ^ (a + 1 / 2 + (k : ℝ)) * Real.Gamma (a + 1 / 2 + (k : ℝ))|
  let D := C * (2 : ℝ) ^ (p + 5) * Real.Gamma (p + 5)
  have hΓ : 0 < Real.Gamma p := Real.Gamma_pos_of_pos hp
  have hΓ₅ : 0 < Real.Gamma (p + 5) := Real.Gamma_pos_of_pos (by positivity)
  have hD : 0 < D := by unfold D; positivity
  have hMB : 0 ≤ M := abs_nonneg _
  have hBB : 0 ≤ B := abs_nonneg _
  have hExp := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p + 5) (1 / 4)
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨R, hR⟩ := (hExp.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists_forall_of_atTop
  let K := (D + M + B) / Real.Gamma p
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max 2 R, K, lt_of_lt_of_le (by norm_num) (le_max_left _ _), hK, ?_⟩
  intro z hz hsize
  let u : ℝ := ‖z‖
  have hu₂ : 2 ≤ u := (le_max_left _ _).trans hsize
  have hu : 0 < u := by linarith
  have hr : 1 ≤ z.re := by dsimp [u] at hu₂; linarith
  have hr₀ : 0 < z.re := zero_lt_one.trans_le hr
  have hv₀ : 0 < u⁻¹ := inv_pos.mpr hu
  have hp5 : 0 ≤ p + 5 := by positivity
  have hPow : (1 / z.re) ^ (p + 5) ≤ (2 : ℝ) ^ (p + 5) * u⁻¹ ^ (p + 5) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hv₀.le]
    apply Real.rpow_le_rpow (by positivity) ?_ hp5
    have hfrac : (1 : ℝ) / z.re ≤ 2 / u := (div_le_div_iff₀ hr₀ hu).mpr (by dsimp [u]; linarith)
    simpa only [div_eq_mul_inv] using hfrac
  have hTail : Real.exp (-u / 4) ≤ u⁻¹ ^ (p + 5) := by
    have h := hR u ((le_max_right _ _).trans hsize)
    change u ^ (p + 5) * Real.exp (-(1 / 4) * u) < 1 at h
    have heq : -(1 / 4 : ℝ) * u = -u / 4 := by ring
    rw [heq] at h
    rw [Real.inv_rpow hu.le, ← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hu _)).mpr (by simpa only [mul_comm] using h.le)
  have hTail₁ : Real.exp (-z.re) ≤ u⁻¹ ^ (p + 5) :=
    (Real.exp_le_exp.mpr (by dsimp [u]; linarith)).trans hTail
  have hTail₂ : Real.exp (-(z.re / 2)) ≤ u⁻¹ ^ (p + 5) :=
    (Real.exp_le_exp.mpr (by dsimp [u]; linarith)).trans hTail
  have h := hCbd z hr
  rw [show a + 4 + 3 / 2 = p + 5 by dsimp [p]; ring, norm_inv] at h
  have hTotal : ‖besselNormalizedIArgument a z - besselHankelPolynomial a (-z⁻¹)‖ *
      (Real.Gamma p * u⁻¹ ^ p) ≤ (D + M + B) * u⁻¹ ^ (p + 5) := by
    refine h.trans ?_
    calc
      _ ≤ (C * ((2 : ℝ) ^ (p + 5) * u⁻¹ ^ (p + 5)) * Real.Gamma (p + 5)) +
          u⁻¹ ^ (p + 5) * M + u⁻¹ ^ (p + 5) * B := by
        apply add_le_add (add_le_add ?_ ?_) ?_
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hC.le) hΓ₅.le
        · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right hTail₁ hMB)
        · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.exp_pos _).le).trans
            (mul_le_mul_of_nonneg_right hTail₂ hBB)
      _ = _ := by unfold D; ring
  rw [norm_inv]
  change _ ≤ K * u⁻¹ ^ 5
  apply (le_div_iff₀ (mul_pos hΓ (Real.rpow_pos_of_pos hv₀ _))).mpr at hTotal
  refine hTotal.trans_eq ?_
  have hpow : u⁻¹ ^ (p + 5) = u⁻¹ ^ p * u⁻¹ ^ (5 : ℕ) := by
    calc
      _ = u⁻¹ ^ p * u⁻¹ ^ (5 : ℝ) := Real.rpow_add hv₀ p 5
      _ = _ := by congr 1; exact_mod_cast Real.rpow_natCast u⁻¹ 5
  rw [hpow]
  unfold K
  field_simp [(Real.rpow_pos_of_pos hv₀ p).ne']

/-- The sector estimate implies the leading positive-real normalization. -/
theorem tendsto_besselNormalizedIArgument_positive {a : ℝ} (ha : -(1 / 2 : ℝ) < a) :
    Tendsto (fun z : ℝ => besselNormalizedIArgument a (z : ℂ)) atTop (𝓝 1) := by
  obtain ⟨R, C, hR, hC, hbd⟩ := exists_besselNormalizedIArgument_central_bound ha
  have hi : Tendsto (fun z : ℝ => (z : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hPoly : Continuous (besselHankelPolynomial a) := by
    unfold besselHankelPolynomial
    exact continuous_finsetSum _ (fun k _ => continuous_const.mul (continuous_id.pow k))
  have hPoly₀ : besselHankelPolynomial a 0 = 1 := by
    norm_num [besselHankelPolynomial, Finset.sum_range_succ, besselHankelCoefficient]
  have hin := hi.neg
  rw [neg_zero] at hin
  have hPolyLim := (hPoly.tendsto 0).comp hin
  rw [hPoly₀] at hPolyLim
  have hErrNorm : Tendsto (fun z : ℝ => ‖besselNormalizedIArgument a (z : ℂ) -
      besselHankelPolynomial a (-(z : ℂ)⁻¹)‖) atTop (𝓝 0) := by
    have hb := (hi.norm.pow 5).const_mul C
    simp only [norm_zero, zero_pow (by decide : (5 : ℕ) ≠ 0), mul_zero] at hb
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop R] with z hz
    have hz₀ : 0 ≤ z := hR.le.trans hz
    apply hbd (z : ℂ)
    · simpa only [Complex.norm_real, Real.norm_of_nonneg hz₀, Complex.ofReal_re] using
        (show z / 2 ≤ z by linarith)
    · simpa only [Complex.norm_real, Real.norm_of_nonneg hz₀] using hz
  have hErr := tendsto_zero_iff_norm_tendsto_zero.mpr hErrNorm
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using hErr.add hPolyLim

private theorem norm_inv_le_one_of_one_le {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖z⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ hz

/-- The central sector estimate extends to the entire paper range `a > -1`. -/
theorem exists_besselNormalizedIArgument_central_bound_all {a : ℝ} (ha : -1 < a) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z : ℂ, ‖z‖ / 2 ≤ z.re → R ≤ ‖z‖ →
      ‖besselNormalizedIArgument a z - besselHankelPolynomial a (-z⁻¹)‖ ≤ C * ‖z⁻¹‖ ^ 5 := by
  by_cases h : -(1 / 2 : ℝ) < a
  · exact exists_besselNormalizedIArgument_central_bound h
  obtain ⟨R₁, C₁, _, hC₁, h₁⟩ := exists_besselNormalizedIArgument_central_bound
    (a := a + 1) (by linarith)
  obtain ⟨R₂, C₂, _, hC₂, h₂⟩ := exists_besselNormalizedIArgument_central_bound
    (a := a + 2) (by linarith)
  let C := C₂ + ‖2 * ((a : ℂ) + 1)‖ * C₁ + ‖2 * ((a : ℂ) + 1) * besselHankelCoefficient (a + 1) 4‖
  refine ⟨max 1 (max R₁ R₂), C, zero_lt_one.trans_le (le_max_left _ _), by dsimp [C]; positivity, ?_⟩
  intro z hc hz
  have hz₁ := (le_max_left (1 : ℝ) (max R₁ R₂)).trans hz
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le hz₁)
  have hR := (le_max_right (1 : ℝ) (max R₁ R₂)).trans hz
  exact besselNormalizedIArgument_remainder_of_adjacent a hn (norm_inv_le_one_of_one_le hz₁)
    hC₁.le (h₂ z hc ((le_max_right _ _).trans hR)) (h₁ z hc ((le_max_left _ _).trans hR))

/-- The argument derivative is controlled by the two adjacent value estimates. -/
theorem exists_besselNormalizedIDerivArgument_central_bound {a : ℝ} (ha : -1 < a) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ z : ℂ, ‖z‖ / 2 ≤ z.re → R ≤ ‖z‖ →
      ‖besselNormalizedIDerivArgument a z - besselHankelDerivativePolynomial a (-z⁻¹)‖ ≤ C * ‖z⁻¹‖ ^ 5 := by
  obtain ⟨R₀, C₀, _, hC₀, h₀⟩ := exists_besselNormalizedIArgument_central_bound_all ha
  obtain ⟨R₁, C₁, _, hC₁, h₁⟩ := exists_besselNormalizedIArgument_central_bound_all
    (a := a + 1) (by linarith)
  let C := C₁ + ‖(a : ℂ)‖ * C₀ + ‖(a : ℂ) * besselHankelCoefficient a 4‖
  refine ⟨max 1 (max R₀ R₁), C, zero_lt_one.trans_le (le_max_left _ _), by dsimp [C]; positivity, ?_⟩
  intro z hc hz
  have hz₁ := (le_max_left (1 : ℝ) (max R₀ R₁)).trans hz
  have hR := (le_max_right (1 : ℝ) (max R₀ R₁)).trans hz
  have hzSlit : z ∈ Complex.slitPlane := Or.inl (by linarith)
  exact besselNormalizedIDerivArgument_remainder a hzSlit (norm_inv_le_one_of_one_le hz₁)
    hC₀.le (h₁ z hc ((le_max_right _ _).trans hR)) (h₀ z hc ((le_max_left _ _).trans hR))

end PainleveOrthogonalSymplectic
