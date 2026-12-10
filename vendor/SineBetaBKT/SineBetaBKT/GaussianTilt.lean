module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-dimensional Gaussian translation in (12), on the independent
bridge and terminal-coordinate product. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Density of a shifted standard Gaussian relative to the standard Gaussian. -/
noncomputable def gaussianTilt (η z : ℝ) : ℝ := Real.exp (η * z - η ^ 2 / 2)

theorem measurable_gaussianTilt (η : ℝ) : Measurable (gaussianTilt η) := by
  unfold gaussianTilt
  fun_prop

theorem gaussianPDFReal_shift_eq_tilt (η z : ℝ) :
    gaussianPDFReal η 1 z = gaussianPDFReal 0 1 z * gaussianTilt η z := by
  have h : -(z - η) ^ 2 / (2 : ℝ) = -z ^ 2 / 2 + (η * z - η ^ 2 / 2) := by ring
  simp [gaussianPDFReal_def, gaussianTilt, h, Real.exp_add, mul_assoc]

theorem gaussianReal_map_add_eq_tilt (η : ℝ) :
    (gaussianReal 0 1).map (fun z => z + η) =
      (gaussianReal 0 1).withDensity (fun z => ENNReal.ofReal (gaussianTilt η z)) := by
  rw [gaussianReal_map_add_const, zero_add,
    gaussianReal_of_var_ne_zero η one_ne_zero,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF 0 1) ((measurable_gaussianTilt η).ennreal_ofReal)]
  congr 1
  funext z
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, gaussianPDFReal_shift_eq_tilt,
    ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

/-- On an independent product, the shift acts on the terminal coordinate alone. -/
theorem gaussianProduct_map_add_eq_tilt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (η : ℝ) :
    (μ.prod (gaussianReal 0 1)).map (fun w : Ω × ℝ => (w.1, w.2 + η)) =
      (μ.prod (gaussianReal 0 1)).withDensity
        (fun w => ENNReal.ofReal (gaussianTilt η w.2)) := by
  change Measure.map (Prod.map id (fun z : ℝ => z + η)) (μ.prod (gaussianReal 0 1)) = _
  rw [← Measure.map_prod_map μ (gaussianReal 0 1) measurable_id (by fun_prop),
    Measure.map_id, gaussianReal_map_add_eq_tilt]
  exact prod_withDensity_right ((measurable_gaussianTilt η).ennreal_ofReal)

/-- A density pulled back through a measurable map pushes forward to the same density. -/
theorem map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    ← lintegral_indicator (hf hs), ← lintegral_indicator hs]
  rw [lintegral_map (hg.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s <;> simp [hx, Function.comp_apply]

/-- Integral version of the required Cameron–Martin shift on the product coordinates. -/
theorem integral_gaussianProduct_shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (η : ℝ) (G : Ω × ℝ → ℂ) :
    (∫ w, G (w.1, w.2 + η) ∂μ.prod (gaussianReal 0 1)) =
      ∫ w, (gaussianTilt η w.2 : ℂ) * G w ∂μ.prod (gaussianReal 0 1) := by
  let e : Ω × ℝ ≃ᵐ Ω × ℝ := (MeasurableEquiv.refl Ω).prodCongr
    (Homeomorph.addRight η).toMeasurableEquiv
  have h : ∫ w, G (w.1, w.2 + η) ∂μ.prod (gaussianReal 0 1) =
      ∫ w, G w ∂(μ.prod (gaussianReal 0 1)).map (fun w : Ω × ℝ => (w.1, w.2 + η)) :=
    (integral_map_equiv e G).symm
  rw [h, gaussianProduct_map_add_eq_tilt]
  have hm : Measurable (fun w : Ω × ℝ => ENNReal.ofReal (gaussianTilt η w.2)) :=
    ((measurable_gaussianTilt η).comp measurable_snd).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul
    hm
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) G]
  simp only [gaussianTilt, Real.exp_nonneg, ENNReal.toReal_ofReal, Complex.real_smul]

private theorem gaussian_exponential_envelope_square {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ) :
    Integrable (fun w => ((|Z w| + 1) * Real.exp |Z w|) ^ 2) μ := by
  have h₁ : Integrable (fun w => Real.exp (4 * Z w)) μ :=
    hZ.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 4)
  have h₂ : Integrable (fun w => Real.exp (-4 * Z w)) μ :=
    hZ.integrable_comp (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-4))
  have hZa : AEMeasurable (fun w => |Z w|) μ :=
    (show Measurable (fun x : ℝ => |x|) by fun_prop).comp_aemeasurable hZ.aemeasurable
  apply (h₁.add h₂).mono'
  · exact (((hZa.add_const 1).mul
      (Real.continuous_exp.measurable.comp_aemeasurable hZa)).pow_const 2).aestronglyMeasurable
  · filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hw : |Z w| + 1 ≤ Real.exp |Z w| := by
      simpa [add_comm] using Real.add_one_le_exp |Z w|
    have h0 : 0 ≤ (|Z w| + 1) * Real.exp |Z w| := by positivity
    calc
      _ ≤ (Real.exp |Z w| * Real.exp |Z w|) ^ 2 :=
        pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right hw (Real.exp_nonneg _)) 2
      _ = Real.exp (4 * |Z w|) := by
        rw [← Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ ≤ Real.exp (4 * Z w) + Real.exp (-4 * Z w) := by
        by_cases hsign : 0 ≤ Z w
        · rw [abs_of_nonneg hsign]
          exact le_add_of_nonneg_right (Real.exp_nonneg _)
        · rw [abs_of_neg (lt_of_not_ge hsign), mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_nonneg _)

/-- Gaussian exponential moments and an L² bound on G justify domination of the
derivative of the weight in (13). -/
theorem integrable_gaussianTilt_derivative_envelope {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) μ)
    {G : Ω → ℂ} (hG : AEStronglyMeasurable G μ)
    (hG₂ : Integrable (fun w => ‖G w‖ ^ 2) μ) :
    Integrable (fun w => ‖G w‖ * (|Z w| + 1) * Real.exp |Z w|) μ := by
  have hw := gaussian_exponential_envelope_square hZ
  have hZa : AEMeasurable (fun w => |Z w|) μ :=
    (show Measurable (fun x : ℝ => |x|) by fun_prop).comp_aemeasurable hZ.aemeasurable
  apply ((hG₂.add hw).const_mul (1 / 2 : ℝ)).mono'
  · exact (hG.norm.mul (hZa.add_const 1).aestronglyMeasurable).mul
      (Real.continuous_exp.measurable.comp_aemeasurable hZa).aestronglyMeasurable
  · filter_upwards with w
    have hpos : 0 ≤ ‖G w‖ * (|Z w| + 1) * Real.exp |Z w| := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    change _ ≤ (1 / 2 : ℝ) * (‖G w‖ ^ 2 + ((|Z w| + 1) * Real.exp |Z w|) ^ 2)
    nlinarith [sq_nonneg (‖G w‖ - (|Z w| + 1) * Real.exp |Z w|)]

end SineBetaBKT
