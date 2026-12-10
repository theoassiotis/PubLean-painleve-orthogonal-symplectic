module

public import PainleveOrthogonalSymplectic.BesselInfinityNormalization
import Mathlib.Tactic

/-! Adjacent-order identities for the normalized modified Bessel expansions. -/

open Filter
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The normalized growing modified Bessel function in the scalar argument `w`. -/
def besselNormalizedIArgument (a : ℝ) (w : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) * w ^ (1 / 2 : ℂ) * Complex.exp (-w) / besselInverseSqrtTwo *
    besselI (a : ℂ) w

/-- The same normalization applied to the argument derivative. -/
def besselNormalizedIDerivArgument (a : ℝ) (w : ℂ) : ℂ :=
  (Real.sqrt Real.pi : ℂ) * w ^ (1 / 2 : ℂ) * Complex.exp (-w) / besselInverseSqrtTwo *
    deriv (besselI (a : ℂ)) w

theorem besselNormalizedIArgument_contiguous (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    besselNormalizedIArgument a w =
      (2 * ((a : ℂ) + 1) * w⁻¹) * besselNormalizedIArgument (a + 1) w +
      besselNormalizedIArgument (a + 2) w := by
  unfold besselNormalizedIArgument
  rw [besselI_contiguous (a : ℂ) hw]
  push_cast
  ring

theorem besselNormalizedIDerivArgument_eq (a : ℝ) {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    besselNormalizedIDerivArgument a w =
      besselNormalizedIArgument (a + 1) w + (a : ℂ) * w⁻¹ * besselNormalizedIArgument a w := by
  unfold besselNormalizedIDerivArgument besselNormalizedIArgument
  rw [(hasDerivAt_besselI (a : ℂ) hw).deriv]
  push_cast
  ring

/-- The adjacent-order relation for the central growing expansion, through degree four. -/
theorem besselHankelPolynomial_contiguous (a : ℝ) (v : ℂ) :
    besselHankelPolynomial (a + 2) (-v) +
      (2 * ((a : ℂ) + 1) * v) * besselHankelPolynomial (a + 1) (-v) =
    besselHankelPolynomial a (-v) +
      (2 * ((a : ℂ) + 1) * besselHankelCoefficient (a + 1) 4) * v ^ 5 := by
  norm_num [besselHankelPolynomial, Finset.sum_range_succ, besselHankelCoefficient,
    Finset.prod_range_succ]
  ring

/-- The adjacent-order formula for `I'` yields the classical derivative coefficients. -/
theorem besselHankelPolynomial_growing_derivative (a : ℝ) (v : ℂ) :
    besselHankelPolynomial (a + 1) (-v) + (a : ℂ) * v * besselHankelPolynomial a (-v) =
    besselHankelDerivativePolynomial a (-v) + (a : ℂ) * besselHankelCoefficient a 4 * v ^ 5 := by
  norm_num [besselHankelPolynomial, besselHankelDerivativePolynomial, Finset.sum_range_succ,
    besselHankelDerivativeCoefficient, besselHankelCoefficient, Finset.prod_range_succ]
  ring

/-- The same relation with the decaying signs and the negative argument derivative. -/
theorem besselHankelPolynomial_decaying_derivative (a : ℝ) (v : ℂ) :
    besselHankelPolynomial (a + 1) v - (a : ℂ) * v * besselHankelPolynomial a v =
    besselHankelDerivativePolynomial a v - (a : ℂ) * besselHankelCoefficient a 4 * v ^ 5 := by
  have hp : (-v) ^ 5 = -(v ^ 5) := by ring
  simpa only [neg_neg, mul_neg, neg_mul, ← sub_eq_add_neg, hp] using
    besselHankelPolynomial_growing_derivative a (-v)

theorem norm_besselScalarAdjacent_error_le {v c f g f₀ g₀ : ℂ} {A B : ℝ}
    (hv : ‖v‖ ≤ 1) (hB : 0 ≤ B)
    (hf : ‖f - f₀‖ ≤ A * ‖v‖ ^ 5) (hg : ‖g - g₀‖ ≤ B * ‖v‖ ^ 5) :
    ‖(f + c * v * g) - (f₀ + c * v * g₀)‖ ≤ (A + ‖c‖ * B) * ‖v‖ ^ 5 := by
  rw [show (f + c * v * g) - (f₀ + c * v * g₀) = (f - f₀) + c * v * (g - g₀) by ring]
  calc
    _ ≤ ‖f - f₀‖ + ‖c * v * (g - g₀)‖ := norm_add_le _ _
    _ ≤ A * ‖v‖ ^ 5 + ‖c‖ * B * ‖v‖ ^ 5 := by
      rw [norm_mul, norm_mul]
      apply add_le_add hf
      calc
        _ ≤ (‖c‖ * ‖v‖) * (B * ‖v‖ ^ 5) := by gcongr
        _ ≤ ‖c‖ * (B * ‖v‖ ^ 5) := by
          have hm := mul_le_mul_of_nonneg_left hv (norm_nonneg c)
          simpa only [mul_one] using mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ B * ‖v‖ ^ 5)
        _ = _ := by ring
    _ = _ := by ring

/-- Two adjacent central value bounds give the central bound for one lower order.
This applies in particular to the shapes in `(-1,-1/2]`. -/
theorem besselNormalizedIArgument_remainder_of_adjacent (a : ℝ) {w : ℂ} {A B : ℝ}
    (hw : w ≠ 0) (hv : ‖w⁻¹‖ ≤ 1) (hB : 0 ≤ B)
    (h₂ : ‖besselNormalizedIArgument (a + 2) w - besselHankelPolynomial (a + 2) (-w⁻¹)‖ ≤
      A * ‖w⁻¹‖ ^ 5)
    (h₁ : ‖besselNormalizedIArgument (a + 1) w - besselHankelPolynomial (a + 1) (-w⁻¹)‖ ≤
      B * ‖w⁻¹‖ ^ 5) :
    ‖besselNormalizedIArgument a w - besselHankelPolynomial a (-w⁻¹)‖ ≤
      (A + ‖2 * ((a : ℂ) + 1)‖ * B +
        ‖2 * ((a : ℂ) + 1) * besselHankelCoefficient (a + 1) 4‖) * ‖w⁻¹‖ ^ 5 := by
  have h := norm_besselScalarAdjacent_error_le (c := 2 * ((a : ℂ) + 1)) hv hB h₂ h₁
  rw [add_comm (besselNormalizedIArgument (a + 2) w), ← besselNormalizedIArgument_contiguous a hw,
    besselHankelPolynomial_contiguous] at h
  let E := (2 * ((a : ℂ) + 1) * besselHankelCoefficient (a + 1) 4) * (w⁻¹) ^ 5
  calc
    _ ≤ ‖besselNormalizedIArgument a w - (besselHankelPolynomial a (-w⁻¹) + E)‖ + ‖E‖ := by
      simpa [sub_add_eq_sub_sub, sub_add_cancel] using
        norm_add_le (besselNormalizedIArgument a w - (besselHankelPolynomial a (-w⁻¹) + E)) E
    _ ≤ _ := by
      unfold E
      rw [norm_mul, norm_pow, add_mul]
      exact add_le_add h le_rfl

/-- Two adjacent central value bounds give the argument-derivative bound. -/
theorem besselNormalizedIDerivArgument_remainder (a : ℝ) {w : ℂ} {A B : ℝ}
    (hw : w ∈ Complex.slitPlane) (hv : ‖w⁻¹‖ ≤ 1) (hB : 0 ≤ B)
    (h₁ : ‖besselNormalizedIArgument (a + 1) w - besselHankelPolynomial (a + 1) (-w⁻¹)‖ ≤
      A * ‖w⁻¹‖ ^ 5)
    (h₀ : ‖besselNormalizedIArgument a w - besselHankelPolynomial a (-w⁻¹)‖ ≤ B * ‖w⁻¹‖ ^ 5) :
    ‖besselNormalizedIDerivArgument a w - besselHankelDerivativePolynomial a (-w⁻¹)‖ ≤
      (A + ‖(a : ℂ)‖ * B + ‖(a : ℂ) * besselHankelCoefficient a 4‖) * ‖w⁻¹‖ ^ 5 := by
  have h := norm_besselScalarAdjacent_error_le (c := (a : ℂ)) hv hB h₁ h₀
  rw [← besselNormalizedIDerivArgument_eq a hw, besselHankelPolynomial_growing_derivative] at h
  let E := (a : ℂ) * besselHankelCoefficient a 4 * (w⁻¹) ^ 5
  calc
    _ ≤ ‖besselNormalizedIDerivArgument a w - (besselHankelDerivativePolynomial a (-w⁻¹) + E)‖ + ‖E‖ := by
      simpa [sub_add_eq_sub_sub, sub_add_cancel] using
        norm_add_le (besselNormalizedIDerivArgument a w - (besselHankelDerivativePolynomial a (-w⁻¹) + E)) E
    _ ≤ _ := by
      unfold E
      rw [norm_mul, norm_pow, add_mul]
      exact add_le_add h le_rfl

private theorem tendsto_complex_inv_ofReal_atTop :
    Tendsto (fun w : ℝ => (w : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero (𝕜 := ℝ))

/-- Positive-real leading estimates for `I` at orders greater than `-1/2`
extend to every real order by the checked contiguous relation. -/
theorem tendsto_besselNormalizedIArgument_of_halfLine
    (h : ∀ a > -(1 / 2 : ℝ), Tendsto (fun w : ℝ => besselNormalizedIArgument a w) atTop (𝓝 1))
    (a : ℝ) : Tendsto (fun w : ℝ => besselNormalizedIArgument a w) atTop (𝓝 1) := by
  have hstep (a : ℝ)
      (h₁ : Tendsto (fun w : ℝ => besselNormalizedIArgument (a + 1) w) atTop (𝓝 1))
      (h₂ : Tendsto (fun w : ℝ => besselNormalizedIArgument (a + 2) w) atTop (𝓝 1)) :
      Tendsto (fun w : ℝ => besselNormalizedIArgument a w) atTop (𝓝 1) := by
    have h3 := ((tendsto_complex_inv_ofReal_atTop.const_mul (2 * ((a : ℂ) + 1))).mul h₁).add h₂
    simp only [mul_zero, zero_mul, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    exact (besselNormalizedIArgument_contiguous a (Complex.ofReal_ne_zero.mpr hw.ne')).symm
  have hAll : ∀ n : ℕ, ∀ a : ℝ, -(1 / 2 : ℝ) < a + n →
      Tendsto (fun w : ℝ => besselNormalizedIArgument a w) atTop (𝓝 1) := by
    intro n
    induction n with
    | zero => simpa only [Nat.cast_zero, add_zero] using h
    | succ n ih =>
      intro a ha
      push_cast [Nat.succ_eq_add_one] at ha
      exact hstep a (ih (a + 1) (by linarith)) (ih (a + 2) (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (-(1 / 2 : ℝ) - a)
  exact hAll n a (by linarith)

/-- The same positive-real input gives the normalized first derivative for
every real order, including both orders in the Wronskian comparison. -/
theorem tendsto_besselNormalizedIDerivArgument_of_halfLine
    (h : ∀ a > -(1 / 2 : ℝ), Tendsto (fun w : ℝ => besselNormalizedIArgument a w) atTop (𝓝 1))
    (a : ℝ) : Tendsto (fun w : ℝ => besselNormalizedIDerivArgument a w) atTop (𝓝 1) := by
  have h₀ := tendsto_besselNormalizedIArgument_of_halfLine h a
  have h₁ := tendsto_besselNormalizedIArgument_of_halfLine h (a + 1)
  have h2 := h₁.add ((tendsto_complex_inv_ofReal_atTop.const_mul (a : ℂ)).mul h₀)
  simp only [mul_zero, zero_mul, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
  exact (besselNormalizedIDerivArgument_eq a (Or.inl (by simpa using hw))).symm

end PainleveOrthogonalSymplectic
