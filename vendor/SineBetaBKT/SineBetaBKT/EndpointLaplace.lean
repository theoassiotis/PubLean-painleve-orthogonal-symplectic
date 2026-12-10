module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import SineBetaBKT.SelbergCornerCoefficients

/-! After endpoint contour rotation and rescaling, the exponential weight
has finite first moment. This bounds the error from the smooth local
amplitude and the truncated tail at order inverse distance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

namespace SineBetaBKT.EndpointLaplace

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The rescaled endpoint integral with radius growing linearly in x. -/
def scaledIntegral (V : Ω → E) (W : Ω → ℂ) (g : E → ℂ) (R x : ℝ) : ℂ :=
  ∫ w, {w | ‖V w‖ ≤ R*x}.indicator (fun w => g (x⁻¹ • V w) * W w) w ∂μ

omit [MeasurableSpace E] [BorelSpace E] in
private theorem pointwise_error (V : E) (W : ℂ) (g : E → ℂ) (R K x : ℝ)
    (hR : 0 < R) (hK : 0 ≤ K) (hx : 0 < x)
    (hL : ∀ v, ‖v‖ ≤ R → ‖g v-g 0‖ ≤ K*‖v‖) :
    ‖(if ‖V‖ ≤ R*x then g (x⁻¹ • V)*W else 0) - g 0*W‖ ≤
      ((K+‖g 0‖/R)/x) * (‖V‖*‖W‖) := by
  have hV : ‖x⁻¹ • V‖ = x⁻¹ * ‖V‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
  by_cases hh : ‖V‖ ≤ R*x
  · rw [ite_eq_left hh, ← sub_mul, norm_mul]
    have hlocal : ‖x⁻¹ • V‖ ≤ R := by
      rw [hV, ← div_eq_inv_mul]
      exact (div_le_iff₀ hx).mpr hh
    calc
      _ ≤ (K * ‖x⁻¹ • V‖) * ‖W‖ := mul_le_mul_of_nonneg_right (hL _ hlocal) (norm_nonneg _)
      _ = (K/x) * (‖V‖*‖W‖) := by rw [hV]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · rw [ite_eq_right hh, zero_sub, norm_neg, norm_mul]
    have htail : 1 ≤ ‖V‖ / (R*x) := (le_div_iff₀ (mul_pos hR hx)).mpr (by
      simpa only [one_mul] using (not_le.mp hh).le)
    calc
      _ ≤ (‖V‖ / (R*x)) * (‖g 0‖ * ‖W‖) := le_mul_of_one_le_left (by positivity) htail
      _ = ((‖g 0‖/R)/x) * (‖V‖*‖W‖) := by ring
      _ ≤ _ := by gcongr; linarith

/-- A local Lipschitz bound and a first moment give an explicit inverse-x
error. No oscillatory estimate is inserted as a premise. -/
theorem scaledIntegral_error_le
    (V : Ω → E) (W : Ω → ℂ) (g : E → ℂ) (R K x : ℝ)
    (hV : Measurable V) (hW : Integrable W μ) (hg : Measurable g)
    (hMom : Integrable (fun w => ‖V w‖*‖W w‖) μ)
    (hR : 0 < R) (hK : 0 ≤ K) (hx : 0 < x)
    (hL : ∀ v, ‖v‖ ≤ R → ‖g v-g 0‖ ≤ K*‖v‖) :
    ‖scaledIntegral (μ := μ) V W g R x - g 0 * (∫ w, W w ∂μ)‖ ≤
      ((K+‖g 0‖/R)/x) * ∫ w, ‖V w‖*‖W w‖ ∂μ := by
  let s : Set Ω := {w | ‖V w‖ ≤ R*x}
  let F := s.indicator (fun w => g (x⁻¹ • V w)*W w)
  let D := fun w => F w - g 0*W w
  let A := (K+‖g 0‖/R)/x
  have hs : MeasurableSet s := measurableSet_le hV.norm measurable_const
  have hF : AEStronglyMeasurable F μ :=
    ((hg.comp ((continuous_const_smul x⁻¹).measurable.comp hV)).aestronglyMeasurable.mul
      hW.aestronglyMeasurable).indicator hs
  have hC : Integrable (fun w => g 0*W w) μ := hW.const_mul _
  have hDb (w : Ω) : ‖D w‖ ≤ A*(‖V w‖*‖W w‖) := by
    classical
    simpa only [D, F, indicator, s, mem_ofPred_eq] using pointwise_error (V w) (W w) g R K x hR hK hx hL
  have hDi : Integrable D μ :=
    (hMom.const_mul A).mono' (hF.sub hC.aestronglyMeasurable) (Eventually.of_forall hDb)
  have hFi : Integrable F μ := by
    have he : (D + fun w => g 0*W w) = F := by
      funext w
      simp [Pi.add_apply, D]
    simpa only [he] using hDi.add hC
  have he : scaledIntegral (μ := μ) V W g R x - g 0 * (∫ w, W w ∂μ) = ∫ w, D w ∂μ := by
    rw [← integral_const_mul]
    exact (integral_sub hFi hC).symm
  rw [he]
  exact (norm_integral_le_integral_norm D).trans
    ((integral_mono hDi.norm (hMom.const_mul A) hDb).trans_eq (integral_const_mul A _))

/-- The local endpoint suppression is stronger than the envelope retained in
the even-coupling leading term whenever the envelope exponent is below one. -/
theorem scaledIntegral_error_isLittleO
    (V : Ω → E) (W : Ω → ℂ) (g : E → ℂ) (R K p : ℝ)
    (hV : Measurable V) (hW : Integrable W μ) (hg : Measurable g)
    (hMom : Integrable (fun w => ‖V w‖*‖W w‖) μ)
    (hR : 0 < R) (hK : 0 ≤ K) (hp : p < 1)
    (hL : ∀ v, ‖v‖ ≤ R → ‖g v-g 0‖ ≤ K*‖v‖) :
    (fun x => scaledIntegral (μ := μ) V W g R x - g 0 * (∫ w, W w ∂μ))
      =o[atTop] (fun x : ℝ => x ^ (-p)) := by
  have hb : (fun x => scaledIntegral (μ := μ) V W g R x - g 0 * (∫ w, W w ∂μ))
      =O[atTop] (fun x : ℝ => x ^ (-(1 : ℝ))) := by
    apply IsBigO.of_bound ((K+‖g 0‖/R) * ∫ w, ‖V w‖*‖W w‖ ∂μ)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have h := scaledIntegral_error_le V W g R K x hV hW hg hMom hR hK hx hL
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (inv_nonneg.mpr hx.le)]
    convert h using 1
    ring
  exact hb.trans_isLittleO (Selberg.Corners.negative_rpow_isLittleO hp)

end SineBetaBKT.EndpointLaplace
