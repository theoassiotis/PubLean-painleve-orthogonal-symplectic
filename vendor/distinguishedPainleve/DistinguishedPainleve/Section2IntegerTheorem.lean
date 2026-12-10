import DistinguishedPainleve.Section2IntegerCharacteristic
import DistinguishedPainleve.Section2ComplexMoments
import DistinguishedPainleve.Section2IntegerDensity
import DistinguishedPainleve.Section2IntegerMellin
import DistinguishedPainleve.Section2IntegerSpecializations
import DistinguishedPainleve.Section2MomentNumerator

/-! Fourier inversion for Theorem 1.5, with the square substitution in (64)
written in terms of the regularized Bessel determinant. -/

open MeasureTheory Set

namespace DistinguishedPainleve

noncomputable section

/-- Equation (64), with its corrected Bessel argument and the row and
column powers already canceled. -/
theorem integral_integer_phi_halfLine_eq_square (s : ℕ) (hs : 0 < s) (x : ℝ) :
    (∫ t : ℝ in Ioi (0 : ℝ), Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
        phi (s : ℝ) (naturalParameter_admissible s) (2 * t)) =
      (((-1 : ℝ) ^ (s * (s - 1) / 2) / JointMoments.barnesConstant (s : ℝ) : ℝ) : ℂ) *
        ∫ u : ℝ in Ioi (0 : ℝ), (2 * u) •
          (Complex.exp ((Complex.I * (x : ℂ) - 1) * (u : ℂ) ^ 2) *
            ((Matrix.of (fun i j : Fin s =>
              modifiedBesselSeries (i.val + j.val + 1) (2 * u ^ 2))).det : ℝ)) := by
  let g (t : ℝ) := Complex.exp (Complex.I * (x : ℂ) * (t : ℂ)) *
      phi (s : ℝ) (naturalParameter_admissible s) (2 * t)
  change (∫ t in Ioi (0 : ℝ), g t) = _
  rw [← integral_comp_rpow_Ioi_of_pos (g := g) (p := (2 : ℝ)) (by norm_num), ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hnonneg : 0 ≤ 2 * u ^ 2 := by positivity
  simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, g]
  rw [proposition2_6 s hs, abs_of_nonneg hnonneg, show -(2 * u ^ 2) / 2 = -u ^ 2 by ring]
  push_cast
  simp only [Complex.real_smul]
  rw [show (Complex.I * (x : ℂ) - 1) * (u : ℂ) ^ 2 =
      Complex.I * (x : ℂ) * (u : ℂ) ^ 2 + (-(u : ℂ) ^ 2) by ring, Complex.exp_add]
  ring

/-- The general density formula (25)–(26) of Theorem 1.5. -/
theorem integer_density {s : ℕ} (hs : 0 < s) :
    HasDensity (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure (densitySeries s) :=
  integer_density_of_proposition2_6 proposition2_6 hs

/-- The general joint moment in (25)–(26), including the removable values. -/
theorem integer_complexMomentFormula {s : ℕ} (hs : 0 < s) :
    ComplexMomentFormula s (momentNumerator s) := by
  obtain ⟨C, hC⟩ := densitySeries_uniform_bound hs
  exact complexMomentFormula_of_bounded_density s (integer_density hs)
    (fun x => (le_abs_self _).trans (hC x))
    (analyticOnNhd_momentNumerator_strip hs)
    (momentCosine_mul_complexJointMoment_of_proposition2_6 proposition2_6 hs)

/-- The general positive-integer conclusions of Theorem 1.5. -/
theorem integer_density_and_complexMomentFormula (s : ℕ) (hs : 0 < s) :
    (∀ x : ℝ, Summable (densitySeriesTerm s x)) ∧
      HasDensity (xLaw (s : ℝ) (naturalParameter_admissible s)).toMeasure (densitySeries s) ∧
      (∀ h ∈ momentStrip (s : ℝ), Summable (momentSeriesTerm s h)) ∧
      ComplexMomentFormula s (momentNumerator s) :=
  ⟨fun x => (summable_norm_densitySeriesTerm hs x).of_norm,
    integer_density hs, fun h _ => summable_momentSeriesTerm hs h, integer_complexMomentFormula hs⟩

/-- Theorem 1.5, including both elementary or hypergeometric
specializations and the removable values on the complex strip. -/
theorem theorem1_5 : Theorem1_5 := by
  refine ⟨?_, ?_, ?_, ?_, integer_density_and_complexMomentFormula⟩
  · rw [← densitySeries_one]
    exact integer_density (s := 1) (by decide)
  · rw [← momentNumerator_one]
    exact integer_complexMomentFormula (s := 1) (by decide)
  · rw [← densitySeries_two]
    exact integer_density (s := 2) (by decide)
  · rw [← momentNumerator_two]
    exact integer_complexMomentFormula (s := 2) (by decide)

end

end DistinguishedPainleve
