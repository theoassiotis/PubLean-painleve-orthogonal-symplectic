module

public import PainleveOrthogonalSymplectic.CircleCauchy
import Mathlib.Tactic

/-!
The complex Cauchy transform on the clockwise matching circle of Section 3 of
arXiv:2610.29947v1. The transform is analytic off the circle and has an exact
first coefficient at infinity with a uniform quadratic remainder. Mathlib
integrates counterclockwise, so the paper's `−1/(2πi)` oriented contour integral
for the first coefficient extracted from (43) is `+1/(2πi)` times the Mathlib integral here.
-/

public section

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology ENNReal

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- Normalized clockwise Cauchy transform in physical complex coordinates. -/
@[expose] def clockwiseCircleTransform (R : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), g w / (w - z))

/-- The coefficient of `1/z` for the normalized clockwise Cauchy transform. -/
def clockwiseCircleCoefficient (R : ℝ) (g : ℂ → ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), g w)

/-- The `L¹` size of a complex contour density with respect to normalized arclength. -/
def circleDensityL1 (R : ℝ) (g : ℂ → ℂ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, ‖g (circleMap 0 R θ)‖

theorem hasDerivAt_clockwiseCircleTransform {R : ℝ} {g : ℂ → ℂ}
    (hg : CircleIntegrable g 0 R) {z : ℂ} (hz : z ∉ sphere 0 |R|) :
    HasDerivAt (clockwiseCircleTransform R g)
      (-(2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), (w - z) ^ (-2 : ℤ) * g w)) z := by
  change HasDerivAt (fun y => -(2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), g w / (w - y))) _ z
  simpa only [div_eq_inv_mul, smul_eq_mul] using
    (Complex.hasDerivAt_circleIntegral_sub_inv_smul hg hz).const_mul (-(2 * π * I : ℂ)⁻¹)

theorem analyticOnNhd_clockwiseCircleTransform {R : ℝ} {g : ℂ → ℂ}
    (hg : CircleIntegrable g 0 R) :
    AnalyticOnNhd ℂ (clockwiseCircleTransform R g) (sphere 0 |R|)ᶜ := by
  apply DifferentiableOn.analyticOnNhd _ isClosed_sphere.isOpen_compl
  intro z hz
  exact (hasDerivAt_clockwiseCircleTransform hg hz).differentiableAt.differentiableWithinAt

private theorem circleIntegrable_clockwiseCircleKernel {R : ℝ} {g : ℂ → ℂ}
    (hg : CircleIntegrable g 0 R) {z : ℂ} (hz : z ∉ sphere 0 |R|) :
    CircleIntegrable (fun w => g w / (w - z)) 0 R := by
  simpa only [div_eq_inv_mul, zpow_neg_one, smul_eq_mul] using hg.sub_zpow_smul (-1) hz

private theorem circleTransform_remainderKernel_eq {R : ℝ} (g : ℂ → ℂ)
    {z : ℂ} (hz₀ : z ≠ 0) (hz : z ∉ sphere 0 |R|) :
    EqOn (fun w => -(g w / (w - z)) - z⁻¹ * g w)
      (fun w => g w * (w / (z * (z - w)))) (sphere 0 |R|) := by
  intro w hw
  have hwz : w ≠ z := ne_of_mem_of_not_mem hw hz
  change -(g w / (w - z)) - z⁻¹ * g w = g w * (w / (z * (z - w)))
  field_simp [sub_ne_zero.mpr hwz, sub_ne_zero.mpr hwz.symm]
  ring

/-- The exact first-order geometric expansion of the physical contour kernel. -/
theorem clockwiseCircleTransform_remainder_eq {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : CircleIntegrable g 0 R) {z : ℂ} (hz₀ : z ≠ 0) (hz : z ∉ sphere 0 R) :
    clockwiseCircleTransform R g z - z⁻¹ * clockwiseCircleCoefficient R g =
      (2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), g w * (w / (z * (z - w)))) := by
  have hz' : z ∉ sphere 0 |R| := by simpa only [abs_of_pos hR] using hz
  have heq := circleTransform_remainderKernel_eq g hz₀ hz'
  rw [abs_of_pos hR] at heq
  have hq := circleIntegrable_clockwiseCircleKernel hg hz'
  have hneg : CircleIntegrable (fun w => -(g w / (w - z))) 0 R := hq.neg
  have hscaled : CircleIntegrable (fun w => z⁻¹ * g w) 0 R := hg.const_smul
  rw [clockwiseCircleTransform, clockwiseCircleCoefficient]
  calc
    _ = (2 * π * I : ℂ)⁻¹ *
        (-(∮ w in C(0, R), g w / (w - z)) - z⁻¹ * (∮ w in C(0, R), g w)) := by ring
    _ = (2 * π * I : ℂ)⁻¹ *
        (∮ w in C(0, R), -(g w / (w - z)) - z⁻¹ * g w) := by
      rw [circleIntegral.integral_sub hneg hscaled, circleIntegral.integral_const_mul]
      simp only [circleIntegral, smul_neg, intervalIntegral.integral_neg]
    _ = _ := by rw [circleIntegral.integral_congr hR.le heq]

private theorem circleIntegrable_remainderKernel {R : ℝ} {g : ℂ → ℂ}
    (hg : CircleIntegrable g 0 R) {z : ℂ} (hz₀ : z ≠ 0) (hz : z ∉ sphere 0 |R|) :
    CircleIntegrable (fun w => g w * (w / (z * (z - w)))) 0 R := by
  have hq := circleIntegrable_clockwiseCircleKernel hg hz
  have hScaled : CircleIntegrable (fun w => z⁻¹ * g w) 0 R := hg.const_smul
  exact (circleIntegrable_congr (circleTransform_remainderKernel_eq g hz₀ hz)).mp
    (hq.neg.sub hScaled)

private theorem norm_normalized_circleIntegral_le {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ) :
    ‖(2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), g w)‖ ≤ R * circleDensityL1 R g := by
  have htwo : 0 ≤ 2 * π := Real.two_pi_pos.le
  have hNorm : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by simp
  rw [norm_mul, hNorm, circleDensityL1, circleIntegral]
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr htwo)
  refine (intervalIntegral.norm_integral_le_integral_norm htwo).trans ?_
  simp_rw [deriv_circleMap, norm_smul, norm_mul, norm_circleMap_zero, abs_of_pos hR, norm_I,
    mul_one, intervalIntegral.integral_const_mul]
  exact le_rfl

/-- The first Cauchy coefficient is bounded by radius times normalized arclength
`L¹` size. -/
theorem norm_clockwiseCircleCoefficient_le {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ) :
    ‖clockwiseCircleCoefficient R g‖ ≤ R * circleDensityL1 R g :=
  norm_normalized_circleIntegral_le hR g

private theorem norm_circle_remainder_factor_le {R : ℝ} (hR : 0 < R) {z w : ℂ}
    (hz : 2 * R ≤ ‖z‖) (hw : ‖w‖ = R) :
    ‖w / (z * (z - w))‖ ≤ 2 * R / ‖z‖ ^ 2 := by
  have hpos : 0 < ‖z‖ := (by positivity : 0 < 2 * R).trans_le hz
  have hdist : ‖z‖ / 2 ≤ ‖z - w‖ := by
    have h := norm_sub_norm_le z w
    rw [hw] at h
    linarith
  rw [norm_div, norm_mul, hw]
  calc
    R / (‖z‖ * ‖z - w‖) ≤ R / (‖z‖ * (‖z‖ / 2)) :=
      div_le_div_of_nonneg_left hR.le (by positivity) (mul_le_mul_of_nonneg_left hdist hpos.le)
    _ = _ := by field_simp

/-- The uniform quadratic remainder in physical coordinates for `‖z‖ ≥ 2R`. -/
theorem norm_clockwiseCircleTransform_remainder_le {R : ℝ} (hR : 0 < R)
    {g : ℂ → ℂ} (hg : CircleIntegrable g 0 R) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    ‖clockwiseCircleTransform R g z - z⁻¹ * clockwiseCircleCoefficient R g‖ ≤
      (2 * R ^ 2 / ‖z‖ ^ 2) * circleDensityL1 R g := by
  have hzR : R < ‖z‖ := (by linarith : R < 2 * R).trans_le hz
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (hR.trans hzR)
  have hz' : z ∉ sphere 0 R := by simpa only [mem_sphere_zero_iff_norm] using hzR.ne'
  let K := fun w : ℂ => g w * (w / (z * (z - w)))
  have hK : CircleIntegrable K 0 R :=
    circleIntegrable_remainderKernel hg hz₀ (by simpa only [abs_of_pos hR] using hz')
  rw [clockwiseCircleTransform_remainder_eq hR hg hz₀ hz']
  refine (norm_normalized_circleIntegral_le hR K).trans ?_
  have hsize : circleDensityL1 R K ≤ (2 * R / ‖z‖ ^ 2) * circleDensityL1 R g := by
    rw [circleDensityL1, circleDensityL1, mul_left_comm, ← intervalIntegral.integral_const_mul
      (2 * R / ‖z‖ ^ 2) (fun θ => ‖g (circleMap 0 R θ)‖)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.two_pi_pos.le)
    apply intervalIntegral.integral_mono_on Real.two_pi_pos.le hK.norm (hg.norm.const_mul _)
    intro θ _
    change ‖g (circleMap 0 R θ) * (circleMap 0 R θ / (z * (z - circleMap 0 R θ)))‖ ≤ _
    rw [norm_mul, mul_comm ‖g (circleMap 0 R θ)‖]
    exact mul_le_mul_of_nonneg_right
      (norm_circle_remainder_factor_le hR hz (by rw [norm_circleMap_zero, abs_of_pos hR]))
      (norm_nonneg _)
  calc
    _ ≤ R * ((2 * R / ‖z‖ ^ 2) * circleDensityL1 R g) :=
      mul_le_mul_of_nonneg_left hsize hR.le
    _ = _ := by ring

private theorem tendsto_firstCoefficient_of_remainder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {R : ℝ} (hR : 0 < R) (C : ℂ → E) (C₁ : E) (M : ℝ)
    (h : ∀ z : ℂ, 2 * R ≤ ‖z‖ → ‖C z - z⁻¹ • C₁‖ ≤ M / ‖z‖ ^ 2) :
    Tendsto (fun z => z • C z) (Bornology.cobounded ℂ) (𝓝 C₁) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hzero : Tendsto (fun z : ℂ => M / ‖z‖) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_norm_cobounded_atTop (E := ℂ))).const_mul M
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hzero
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) (2 * R)] with z hz
  have hzpos : 0 < ‖z‖ := (by positivity : 0 < 2 * R).trans_le hz
  have hz₀ : z ≠ 0 := norm_pos_iff.mp hzpos
  have heq : z • C z - C₁ = z • (C z - z⁻¹ • C₁) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz₀, one_smul]
  rw [heq, norm_smul]
  calc
    _ ≤ ‖z‖ * (M / ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left (h z hz) hzpos.le
    _ = _ := by field_simp

private theorem tendsto_transform_zero_of_firstCoefficient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (C : ℂ → E) (C₁ : E)
    (h : Tendsto (fun z => z • C z) (Bornology.cobounded ℂ) (𝓝 C₁)) :
    Tendsto C (Bornology.cobounded ℂ) (𝓝 0) := by
  have hlim := (tendsto_inv₀_cobounded (α := ℂ)).smul h
  apply (by simpa only [zero_smul] using hlim :
    Tendsto (fun z : ℂ => z⁻¹ • (z • C z)) (Bornology.cobounded ℂ) (𝓝 0)).congr'
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1] with z hz
  have hz₀ : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
  rw [smul_smul, inv_mul_cancel₀ hz₀, one_smul]

/-- The exact first coefficient is the limit of the rescaled complex transform
as the evaluation point escapes every bounded set. -/
theorem tendsto_clockwiseCircleTransform_firstCoefficient {R : ℝ} (hR : 0 < R)
    {g : ℂ → ℂ} (hg : CircleIntegrable g 0 R) :
    Tendsto (fun z => z * clockwiseCircleTransform R g z) (Bornology.cobounded ℂ)
      (𝓝 (clockwiseCircleCoefficient R g)) := by
  apply tendsto_firstCoefficient_of_remainder hR _ _ (2 * R ^ 2 * circleDensityL1 R g)
  intro z hz
  simpa only [smul_eq_mul, div_mul_eq_mul_div] using
    norm_clockwiseCircleTransform_remainder_le hR hg hz

/-- The physical error transform vanishes at infinity. -/
theorem tendsto_clockwiseCircleTransform_zero {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : CircleIntegrable g 0 R) :
    Tendsto (clockwiseCircleTransform R g) (Bornology.cobounded ℂ) (𝓝 0) :=
  tendsto_transform_zero_of_firstCoefficient _ _ (tendsto_clockwiseCircleTransform_firstCoefficient hR hg)

section L2Density

variable {T : ℝ} [Fact (0 < T)]

local notation "μ" => (@AddCircle.haarAddCircle T _)

private theorem integrable_of_circleL2 (f : CircleL2 T) : Integrable f μ :=
  memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))

private theorem integral_norm_le_circleL2 (f : CircleL2 T) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ := by
  have hf := integrable_of_circleL2 f
  rw [← L1.norm_of_fun_eq_integral_norm hf, Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae hf.coeFn_toL1]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

/-- The angular `L²` representative gives an integrable density on the complex circle. -/
theorem circleIntegrable_of_circleL2_representative {R : ℝ} (hR : 0 < R)
    (f : CircleL2 T) (g : ℂ → ℂ)
    (hg : f =ᵐ[μ] fun x => g (circleRadialPoint R x)) :
    CircleIntegrable g 0 R := by
  have hKernel := circleIntegrable_circleCauchy_density hR
    (z := 0) (by simpa using hR.ne) f g hg
  have hWrapped := hKernel.fun_continuousOn_smul
    (continuousOn_id : ContinuousOn (fun w : ℂ => w) (sphere 0 |R|))
  apply (circleIntegrable_congr (R := R) ?_).mp hWrapped
  intro w hw
  have hNorm : ‖w‖ = R := by rw [mem_sphere_zero_iff_norm, abs_of_pos hR] at hw; exact hw
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (hNorm ▸ hR)
  change w * (g w / (w - 0)) = g w
  rw [sub_zero]
  field_simp

private theorem integral_circleRadialPoint_eq_theta {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R) (F : ℂ → E) :
    (∫ x : AddCircle T, F (circleRadialPoint R x) ∂μ) =
      (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, F (circleMap 0 R θ) := by
  rw [integral_normalizedArclength_circleRadialPoint hR F]
  simp_rw [deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_pos hR, norm_I, mul_one,
    intervalIntegral.integral_smul, smul_smul]
  congr 1
  field_simp [Real.pi_ne_zero, hR.ne']

theorem circleDensityL1_eq_integral_norm {R : ℝ} (hR : 0 < R)
    (f : CircleL2 T) (g : ℂ → ℂ)
    (hg : f =ᵐ[μ] fun x => g (circleRadialPoint R x)) :
    circleDensityL1 R g = ∫ x : AddCircle T, ‖f x‖ ∂μ := by
  calc
    _ = ∫ x : AddCircle T, ‖g (circleRadialPoint R x)‖ ∂μ := by
      rw [integral_circleRadialPoint_eq_theta hR (fun w : ℂ => ‖g w‖)]
      rfl
    _ = _ := integral_congr_ae (hg.symm.fun_comp norm)

theorem norm_clockwiseCircleTransform_remainder_le_L2 {R : ℝ} (hR : 0 < R)
    (f : CircleL2 T) (g : ℂ → ℂ)
    (hg : f =ᵐ[μ] fun x => g (circleRadialPoint R x)) {z : ℂ} (hz : 2 * R ≤ ‖z‖) :
    ‖clockwiseCircleTransform R g z - z⁻¹ * clockwiseCircleCoefficient R g‖ ≤
      (2 * R ^ 2 / ‖z‖ ^ 2) * ‖f‖ := by
  refine (norm_clockwiseCircleTransform_remainder_le hR
    (circleIntegrable_of_circleL2_representative hR f g hg) hz).trans ?_
  rw [circleDensityL1_eq_integral_norm hR f g hg]
  exact mul_le_mul_of_nonneg_left (integral_norm_le_circleL2 f) (by positivity)

private theorem integrable_circleCoefficient_integrand (R : ℝ) (f : CircleL2 T) :
    Integrable (fun x => f x * circleRadialPoint R x) μ := by
  have hcont : Continuous (circleRadialPoint (T := T) R) := continuous_circleRadialPoint R
  have hb := (integrable_of_circleL2 f).bdd_smul |R| hcont.aestronglyMeasurable
    (ae_of_all _ fun x => (norm_circleRadialPoint R x).le)
  apply hb.congr
  apply ae_of_all
  intro x
  change circleRadialPoint R x * f x = f x * circleRadialPoint R x
  exact mul_comm _ _

private def circleCoefficientLinear (R : ℝ) : CircleL2 T →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x * circleRadialPoint R x ∂μ
  map_add' f g := by
    change (∫ x, (f + g) x * circleRadialPoint R x ∂μ) =
      (∫ x, f x * circleRadialPoint R x ∂μ) + (∫ x, g x * circleRadialPoint R x ∂μ)
    rw [← integral_add (integrable_circleCoefficient_integrand R f)
      (integrable_circleCoefficient_integrand R g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with x hx
    rw [hx, Pi.add_apply, add_mul]
  map_smul' c f := by
    change (∫ x, (c • f) x * circleRadialPoint R x ∂μ) =
      c * (∫ x, f x * circleRadialPoint R x ∂μ)
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

private theorem norm_circleCoefficientLinear_le (R : ℝ) (f : CircleL2 T) :
    ‖circleCoefficientLinear R f‖ ≤ |R| * ‖f‖ := by
  change ‖∫ x, f x * circleRadialPoint R x ∂μ‖ ≤ _
  calc
    _ ≤ ∫ x, ‖f x * circleRadialPoint R x‖ ∂μ := norm_integral_le_integral_norm _
    _ = |R| * (∫ x, ‖f x‖ ∂μ) := by
      simp_rw [norm_mul, norm_circleRadialPoint, mul_comm _ |R|, integral_const_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_norm_le_circleL2 f) (abs_nonneg _)

/-- The first clockwise Cauchy coefficient is a bounded linear functional of
the angular `L²` density. -/
def circleCauchyCoefficientCLM (T : ℝ) [Fact (0 < T)] (R : ℝ) : CircleL2 T →L[ℂ] ℂ :=
  (circleCoefficientLinear R).mkContinuous |R| (norm_circleCoefficientLinear_le R)

theorem norm_circleCauchyCoefficientCLM_le (R : ℝ) :
    ‖circleCauchyCoefficientCLM T R‖ ≤ |R| :=
  LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _

theorem circleCauchyCoefficientCLM_apply (R : ℝ) (f : CircleL2 T) :
    circleCauchyCoefficientCLM T R f = ∫ x, f x * circleRadialPoint R x ∂μ := by
  rfl

/-- The bounded coefficient functional is the literal complex contour
coefficient, with the clockwise sign of the Cauchy formula (43). -/
theorem circleCauchyCoefficientCLM_eq_contour {R : ℝ} (hR : 0 < R)
    (f : CircleL2 T) (g : ℂ → ℂ)
    (hg : f =ᵐ[μ] fun x => g (circleRadialPoint R x)) :
    circleCauchyCoefficientCLM T R f = clockwiseCircleCoefficient R g := by
  rw [circleCauchyCoefficientCLM_apply, clockwiseCircleCoefficient]
  trans ∫ x : AddCircle T, g (circleRadialPoint R x) * circleRadialPoint R x ∂μ
  · apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]
  rw [integral_circleRadialPoint_eq_theta hR (fun w => g w * w), circleIntegral]
  simp_rw [deriv_circleMap, smul_eq_mul]
  rw [← intervalIntegral.integral_smul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  rw [real_smul, ofReal_inv]
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ, I_ne_zero]

/-- Every angular `L²` density has a physical Cauchy transform that is analytic
off the circle, represents the radial operator, and has the stated first coefficient. -/
theorem exists_circleCauchy_analyticInfinity {R : ℝ} (hR : 0 < R) (f : CircleL2 T) :
    ∃ g : ℂ → ℂ, (∀ x, g (circleRadialPoint R x) = f x) ∧
      CircleIntegrable g 0 R ∧
      AnalyticOnNhd ℂ (clockwiseCircleTransform R g) (sphere 0 R)ᶜ ∧
      (∀ r : ℝ, |r| ≠ R → circleCauchyAtRadius T R r f =ᵐ[μ] fun x =>
        clockwiseCircleTransform R g (circleRadialPoint r x)) ∧
      clockwiseCircleCoefficient R g = circleCauchyCoefficientCLM T R f ∧
      ∀ z : ℂ, 2 * R ≤ ‖z‖ →
        ‖clockwiseCircleTransform R g z - z⁻¹ * circleCauchyCoefficientCLM T R f‖ ≤
          (2 * R ^ 2 / ‖z‖ ^ 2) * ‖f‖ := by
  obtain ⟨g, hg, _, hRadial⟩ := exists_circleCauchy_contourDensity hR f
  have hRep : f =ᵐ[μ] fun x => g (circleRadialPoint R x) := ae_of_all _ (fun x => (hg x).symm)
  have hInt := circleIntegrable_of_circleL2_representative hR f g hRep
  have hCoeff := circleCauchyCoefficientCLM_eq_contour hR f g hRep
  refine ⟨g, hg, hInt, ?_, ?_, hCoeff.symm, fun z hz => ?_⟩
  · simpa only [abs_of_pos hR] using analyticOnNhd_clockwiseCircleTransform hInt
  · intro r hr
    simpa only [clockwiseCircleTransform] using hRadial r hr
  · rw [hCoeff]
    exact norm_clockwiseCircleTransform_remainder_le_L2 hR f g hRep hz

end L2Density

section MatrixInfinity

variable {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]

/-- Entrywise physical transform of a matrix contour density. -/
def matrixClockwiseCircleTransform (R : ℝ) (g : ι → ι → ℂ → ℂ) (z : ℂ) :
    ι → ι → ℂ :=
  fun i j => clockwiseCircleTransform R (g i j) z

/-- First coefficient as a bounded linear map on matrix circle `L²`. -/
def matrixCircleCauchyCoefficientCLM (ι : Type*) (T : ℝ) [Fact (0 < T)] (R : ℝ) :
    MatrixCircleL2 ι T →L[ℂ] (ι → ι → ℂ) :=
  ContinuousLinearMap.piMap fun _i => ContinuousLinearMap.piMap fun _j =>
    circleCauchyCoefficientCLM T R

omit [Fintype ι] in
theorem matrixCircleCauchyCoefficientCLM_apply (R : ℝ) (f : MatrixCircleL2 ι T)
    (i j : ι) :
    matrixCircleCauchyCoefficientCLM ι T R f i j = circleCauchyCoefficientCLM T R (f i j) := by
  rfl

theorem norm_matrixCircleCauchyCoefficientCLM_le (R : ℝ) :
    ‖matrixCircleCauchyCoefficientCLM ι T R‖ ≤ |R| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [matrixCircleCauchyCoefficientCLM_apply]
  have hNorm : ‖f i j‖ ≤ ‖f‖ := (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)
  calc
    _ ≤ ‖circleCauchyCoefficientCLM T R‖ * ‖f i j‖ :=
      (circleCauchyCoefficientCLM T R).le_opNorm _
    _ ≤ _ := mul_le_mul (norm_circleCauchyCoefficientCLM_le R) hNorm (norm_nonneg _) (abs_nonneg _)

/-- Physical matrix Cauchy transform for every matrix `L²` density. Its first
coefficient is the actual contour integral and the uniform remainder is measured
in the maximum-entry norm. -/
theorem exists_matrixCircleCauchy_analyticInfinity {R : ℝ} (hR : 0 < R)
    (f : MatrixCircleL2 ι T) :
    ∃ g : ι → ι → ℂ → ℂ,
      (∀ i j x, g i j (circleRadialPoint R x) = f i j x) ∧
      (∀ i j, CircleIntegrable (g i j) 0 R) ∧
      AnalyticOnNhd ℂ (matrixClockwiseCircleTransform R g) (sphere 0 R)ᶜ ∧
      (∀ r : ℝ, |r| ≠ R → ∀ i j,
        matrixCircleCauchyAtRadius ι T R r f i j =ᵐ[@AddCircle.haarAddCircle T _] fun x =>
          matrixClockwiseCircleTransform R g (circleRadialPoint r x) i j) ∧
      (∀ i j, clockwiseCircleCoefficient R (g i j) = matrixCircleCauchyCoefficientCLM ι T R f i j) ∧
      ∀ z : ℂ, 2 * R ≤ ‖z‖ →
        ‖matrixClockwiseCircleTransform R g z - z⁻¹ • matrixCircleCauchyCoefficientCLM ι T R f‖ ≤
          (2 * R ^ 2 / ‖z‖ ^ 2) * ‖f‖ := by
  choose g hRep hInt hAn hRadial hCoeff hRem using
    (fun i j => exists_circleCauchy_analyticInfinity hR (f i j))
  refine ⟨g, hRep, hInt, ?_, ?_, ?_, fun z hz => ?_⟩
  · apply analyticOnNhd_pi_iff.mpr
    intro i
    apply analyticOnNhd_pi_iff.mpr
    intro j
    exact hAn i j
  · intro r hr i j
    rw [matrixCircleCauchyAtRadius_apply]
    exact hRadial i j r hr
  · intro i j
    rw [matrixCircleCauchyCoefficientCLM_apply]
    exact hCoeff i j
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    change ‖clockwiseCircleTransform R (g i j) z -
      z⁻¹ * circleCauchyCoefficientCLM T R (f i j)‖ ≤ _
    have hEntry : ‖f i j‖ ≤ ‖f‖ := (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)
    exact (hRem i j z hz).trans (mul_le_mul_of_nonneg_left hEntry (by positivity))

/-- For the unique small-norm circle solution, the first coefficient of the error matrix is the
bounded first-coefficient functional applied to the physical density
`(I + u) Δ`. The contour formula and the quadratic remainder hold entrywise
and in the matrix norm respectively. -/
theorem exists_matrixCircleSmallNorm_firstCoefficient [DecidableEq ι] {R : ℝ} (hR : 0 < R)
    (Δ : MatrixCircleLInf ι T) (hΔ : (Fintype.card ι : ℝ) * ‖Δ‖ < 1) :
    ∃ u : MatrixCircleL2 ι T,
      u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)) ∧
      ∃ g : ι → ι → ℂ → ℂ,
        let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
        let C₁ := matrixCircleCauchyCoefficientCLM ι T R e
        (∀ i j x, g i j (circleRadialPoint R x) = e i j x) ∧
        (∀ i j, (fun x => g i j (circleRadialPoint R x)) =ᵐ[@AddCircle.haarAddCircle T _]
          fun x => ∑ k : ι, (matrixCircleIdentity ι T + u) i k x * Δ k j x) ∧
        (∀ i j, CircleIntegrable (g i j) 0 R) ∧
        AnalyticOnNhd ℂ (matrixClockwiseCircleTransform R g) (sphere 0 R)ᶜ ∧
        (∀ r : ℝ, |r| ≠ R → ∀ i j,
          matrixCircleCauchyAtRadius ι T R r e i j =ᵐ[@AddCircle.haarAddCircle T _] fun x =>
            matrixClockwiseCircleTransform R g (circleRadialPoint r x) i j) ∧
        (∀ i j, C₁ i j = (2 * π * I : ℂ)⁻¹ * (∮ w in C(0, R), g i j w)) ∧
        Tendsto (matrixClockwiseCircleTransform R g) (Bornology.cobounded ℂ) (𝓝 0) ∧
        Tendsto (fun z => z • matrixClockwiseCircleTransform R g z) (Bornology.cobounded ℂ) (𝓝 C₁) ∧
        ∀ z : ℂ, 2 * R ≤ ‖z‖ →
          ‖matrixClockwiseCircleTransform R g z - z⁻¹ • C₁‖ ≤
            (2 * R ^ 2 / ‖z‖ ^ 2) * ‖e‖ := by
  obtain ⟨u, hu, _⟩ := existsUnique_matrixCircleSmallNormSolution Δ hΔ
  let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
  obtain ⟨g, hg, hInt, hAn, hRadial, hCoeff, hRem⟩ := exists_matrixCircleCauchy_analyticInfinity hR e
  have hProduct (i j : ι) : (fun x => g i j (circleRadialPoint R x)) =ᵐ[@AddCircle.haarAddCircle T _]
      fun x => ∑ k : ι, (matrixCircleIdentity ι T + u) i k x * Δ k j x := by
    have hG : (fun x => g i j (circleRadialPoint R x)) =ᵐ[@AddCircle.haarAddCircle T _] e i j :=
      ae_of_all _ (hg i j)
    exact hG.trans (coeFn_matrixCircleRightJump Δ (matrixCircleIdentity ι T + u) i j)
  have hlim := tendsto_firstCoefficient_of_remainder hR (matrixClockwiseCircleTransform R g)
    (matrixCircleCauchyCoefficientCLM ι T R e) (2 * R ^ 2 * ‖e‖) (by
      intro z hz
      simpa only [div_mul_eq_mul_div] using hRem z hz)
  exact ⟨u, hu, g, hg, hProduct, hInt, hAn, hRadial, fun i j => (hCoeff i j).symm,
    tendsto_transform_zero_of_firstCoefficient _ _ hlim, hlim, hRem⟩

end MatrixInfinity

end

end PainleveOrthogonalSymplectic
