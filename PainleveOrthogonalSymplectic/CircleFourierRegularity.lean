module

public import PainleveOrthogonalSymplectic.CircleCauchyInfinity
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-!
Fourier regularity of the clockwise unit-circle Cauchy transform. One weighted
square-summable Fourier derivative gives absolutely summable coefficients and
continuous interior and exterior boundary extensions of the actual contour integral.
-/

open Complex Filter MeasureTheory Metric Set
open scoped Real Topology ENNReal

public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem summable_weight_inv_sq :
    Summable (fun n : ℤ => ((1 + (n.natAbs : ℝ))⁻¹) ^ 2) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
  have hshift := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) 1).mpr hbase
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [Nat.cast_add, add_comm, inv_pow] using hshift

/-- The weighted square-sum condition for one angular derivative implies
absolute summability of the Fourier coefficients. -/
theorem summable_norm_of_weighted_sq {a : ℤ → ℂ}
    (ha : Summable (fun n => ((1 + (n.natAbs : ℝ)) * ‖a n‖) ^ 2)) :
    Summable (fun n => ‖a n‖) := by
  have hMajorant := (ha.add summable_weight_inv_sq).mul_left (1 / 2 : ℝ)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hMajorant
  let w := 1 + (n.natAbs : ℝ)
  have hw : w ≠ 0 := by dsimp [w]; positivity
  have hprod : w * ‖a n‖ * w⁻¹ = ‖a n‖ := by field_simp
  change ‖a n‖ ≤ (1 / 2 : ℝ) * ((w * ‖a n‖) ^ 2 + (w⁻¹) ^ 2)
  nlinarith [sq_nonneg (w * ‖a n‖ - w⁻¹), hprod]

section Angular

variable {T : ℝ} [Fact (0 < T)]

omit [Fact (0 < T)] in
/-- Absolutely summable Fourier data give a continuous angular Fourier sum. -/
theorem continuous_angular_fourierSeries (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) :
    Continuous (fun x : AddCircle T => ∑' n, a n * fourier n x) := by
  refine continuous_tsum (fun n => continuous_const.mul (fourier n).continuous) ha ?_
  intro n x
  rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]

/-- The continuous Fourier sum represents the original angular `L²` density. -/
theorem ae_eq_angular_fourierSeries (f : CircleL2 T)
    (hf : Summable (fun n => ‖fourierCoeff f n‖)) :
    f =ᵐ[@AddCircle.haarAddCircle T _] fun x => ∑' n, fourierCoeff f n * fourier n x := by
  let F : ℤ → C(AddCircle T, ℂ) := fun n => fourierCoeff f n • fourier n
  have hF : Summable F := by
    apply Summable.of_norm
    simpa only [F, norm_smul, fourier_norm, mul_one] using hf
  let G := ∑' n, F n
  let Q : C(AddCircle T, ℂ) →L[ℂ] CircleL2 T :=
    ContinuousMap.toLp 2 (@AddCircle.haarAddCircle T _) ℂ
  have hQ : HasSum (fun n => fourierCoeff f n • fourierLp 2 n) (Q G) := by
    simpa only [Function.comp_def, F, map_smul, Q, G] using Q.hasSum hF.hasSum
  have hEq : Q G = f := hQ.unique (hasSum_fourier_series_L2 f)
  have hAE := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (@AddCircle.haarAddCircle T _) G
  have hRep : f =ᵐ[@AddCircle.haarAddCircle T _] G := by
    rw [← hEq]
    exact hAE
  filter_upwards [hRep] with x hx
  rw [hx]
  exact ((ContinuousMap.evalCLM ℂ x).hasSum hF.hasSum).tsum_eq.symm

end Angular

/-- The complex contour density corresponding to an absolutely summable Laurent series. -/
@[expose] def unitLaurentDensity (a : ℤ → ℂ) (w : ℂ) : ℂ := ∑' n, a n * w ^ n

/-- Interior (`−`) analytic continuation for a clockwise unit circle. -/
@[expose] def unitLaurentInterior (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, if 0 ≤ n then -a n * z ^ n else 0

/-- Exterior (`+`) analytic continuation for a clockwise unit circle. -/
@[expose] def unitLaurentExterior (a : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, if n < 0 then a n * z ^ n else 0

private theorem norm_unitLaurentTerm_eq (a : ℤ → ℂ) (n : ℤ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖a n * w ^ n‖ = ‖a n‖ := by
  rw [norm_mul, norm_zpow, hw, one_zpow, mul_one]

theorem continuousOn_unitLaurentDensity (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖)) :
    ContinuousOn (unitLaurentDensity a) (sphere (0 : ℂ) 1) := by
  refine continuousOn_tsum (fun n => continuousOn_const.mul (continuousOn_id.zpow₀ n ?_)) ha ?_
  · intro w hw
    have h : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    exact Or.inl (norm_pos_iff.mp (h ▸ zero_lt_one))
  · intro n w hw
    exact (norm_unitLaurentTerm_eq a n (mem_sphere_zero_iff_norm.mp hw)).le

theorem continuousOn_unitLaurentInterior (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖)) :
    ContinuousOn (unitLaurentInterior a) {z : ℂ | ‖z‖ ≤ 1} := by
  refine continuousOn_tsum (fun n => ?_) ha ?_
  · by_cases hn : 0 ≤ n
    · simp only [hn, ite_true]
      exact continuousOn_const.mul (continuousOn_id.zpow₀ n (fun _ _ => Or.inr hn))
    · simp only [hn, ite_false]
      exact continuousOn_const
  · intro n z hz
    by_cases hn : 0 ≤ n
    · simp only [hn, ite_true, norm_mul, norm_neg, norm_zpow]
      have hpow : ‖z‖ ^ n ≤ 1 := by
        lift n to ℕ using hn
        rw [zpow_natCast]
        exact pow_le_one₀ (norm_nonneg _) hz
      exact mul_le_of_le_one_right (norm_nonneg _) hpow
    · simp [hn]

theorem continuousOn_unitLaurentExterior (a : ℤ → ℂ) (ha : Summable (fun n => ‖a n‖)) :
    ContinuousOn (unitLaurentExterior a) {z : ℂ | 1 ≤ ‖z‖} := by
  refine continuousOn_tsum (fun n => ?_) ha ?_
  · by_cases hn : n < 0
    · simp only [hn, ite_true]
      exact continuousOn_const.mul (continuousOn_id.zpow₀ n
        (fun _ hz => Or.inl (norm_pos_iff.mp (zero_lt_one.trans_le hz))))
    · simp only [hn, ite_false]
      exact continuousOn_const
  · intro n z hz
    by_cases hn : n < 0
    · simp only [hn, ite_true, norm_mul, norm_zpow]
      exact mul_le_of_le_one_right (norm_nonneg _) (zpow_le_one_of_nonpos₀ hz hn.le)
    · simp [hn]

section PhysicalCircle

private theorem norm_unitCircleMap (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by
  rw [norm_circleMap_zero, abs_one]

private theorem circleIntegral_unit_tsum {f : ℤ → ℂ → ℂ} {u : ℤ → ℝ}
    (hf : ∀ n, ContinuousOn (f n) (sphere (0 : ℂ) 1))
    (hu : Summable u)
    (hbound : ∀ n w, w ∈ sphere (0 : ℂ) 1 → ‖f n w‖ ≤ u n) :
    (∮ w in C(0, 1), ∑' n, f n w) = ∑' n, (∮ w in C(0, 1), f n w) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  let F := fun n θ => deriv (circleMap 0 1) θ • f n (circleMap 0 1 θ)
  have hOn (θ : ℝ) : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (norm_unitCircleMap θ)
  have hCont (n : ℤ) : Continuous (F n) := by
    have hcomp : Continuous (fun θ => f n (circleMap 0 1 θ)) :=
      continuousOn_univ.mp ((hf n).comp (continuous_circleMap 0 1).continuousOn
        (fun θ _ => hOn θ))
    simp only [F, deriv_circleMap]
    exact ((continuous_circleMap (0 : ℂ) 1).mul continuous_const).smul hcomp
  have hNorm (n : ℤ) (θ : ℝ) : ‖F n θ‖ ≤ u n := by
    change ‖deriv (circleMap 0 1) θ • f n (circleMap 0 1 θ)‖ ≤ _
    rw [norm_smul, deriv_circleMap, norm_mul, norm_unitCircleMap, Complex.norm_I, one_mul, one_mul]
    exact hbound n _ (hOn θ)
  have hInt (n : ℤ) : Integrable (F n) μ :=
    (integrable_const (u n)).mono' (hCont n).aestronglyMeasurable (ae_of_all _ (hNorm n))
  have hInorm : Summable (fun n => ∫ θ, ‖F n θ‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _))
      (fun n => ?_) (hu.mul_left (μ.real univ))
    have h := integral_mono (hInt n).norm (integrable_const (u n)) (hNorm n)
    simpa only [integral_const, smul_eq_mul] using h
  simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  change (∫ θ, deriv (circleMap 0 1) θ • (∑' n, f n (circleMap 0 1 θ)) ∂μ) =
    ∑' n, (∫ θ, F n θ ∂μ)
  rw [integral_tsum_of_summable_integral_norm hInt hInorm]
  apply integral_congr_ae
  exact ae_of_all _ (fun θ => by simp only [F, smul_eq_mul, tsum_mul_left])

theorem clockwiseCircleTransform_unitLaurentDensity_eq_tsum (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    clockwiseCircleTransform 1 (unitLaurentDensity a) z =
      ∑' n, a n * clockwiseLaurentCauchy 1 n z := by
  let δ := |1 - ‖z‖|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hz.symm)
  have hSep (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : δ ≤ ‖w - z‖ := by
    simpa only [δ, mem_sphere_zero_iff_norm.mp hw] using abs_norm_sub_norm_le w z
  have hw0 (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) : w ≠ 0 :=
    norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hw]; norm_num)
  have hf (n : ℤ) : ContinuousOn (fun w : ℂ => a n * w ^ n / (w - z)) (sphere (0 : ℂ) 1) :=
    (continuousOn_const.mul (continuousOn_id.zpow₀ n (fun w hw => Or.inl (hw0 w hw)))).div
      (continuousOn_id.sub continuousOn_const)
      (fun w hw => norm_pos_iff.mp (hδ.trans_le (hSep w hw)))
  have hBound (n : ℤ) (w : ℂ) (hw : w ∈ sphere (0 : ℂ) 1) :
      ‖a n * w ^ n / (w - z)‖ ≤ δ⁻¹ * ‖a n‖ := by
    rw [norm_div, norm_unitLaurentTerm_eq a n (mem_sphere_zero_iff_norm.mp hw), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hSep w hw)
  have heq : (fun w : ℂ => unitLaurentDensity a w / (w - z)) =
      fun w => ∑' n, a n * w ^ n / (w - z) := by
    funext w
    simp only [unitLaurentDensity, div_eq_mul_inv, tsum_mul_right]
  rw [clockwiseCircleTransform, heq, circleIntegral_unit_tsum hf (ha.mul_left δ⁻¹) hBound,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  have he : (fun w : ℂ => a n * w ^ n / (w - z)) = fun w => a n * (w ^ n / (w - z)) := by
    funext w
    rw [mul_div_assoc]
  rw [he, circleIntegral.integral_const_mul, clockwiseLaurentCauchy]
  ring

/-- The interior extension is the actual normalized clockwise contour integral on
the open unit disk. -/
theorem clockwiseCircleTransform_unitLaurentDensity_inside (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) {z : ℂ} (hz : ‖z‖ < 1) :
    clockwiseCircleTransform 1 (unitLaurentDensity a) z = unitLaurentInterior a z := by
  rw [clockwiseCircleTransform_unitLaurentDensity_eq_tsum a ha hz.ne, unitLaurentInterior]
  apply tsum_congr
  intro n
  rw [clockwiseLaurentCauchy_inside hz]
  split_ifs <;> simp

/-- The exterior extension is the actual normalized clockwise contour integral
outside the closed unit disk. -/
theorem clockwiseCircleTransform_unitLaurentDensity_outside (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) {z : ℂ} (hz : 1 < ‖z‖) :
    clockwiseCircleTransform 1 (unitLaurentDensity a) z = unitLaurentExterior a z := by
  rw [clockwiseCircleTransform_unitLaurentDensity_eq_tsum a ha hz.ne', unitLaurentExterior]
  apply tsum_congr
  intro n
  rw [clockwiseLaurentCauchy_outside zero_lt_one hz]
  split_ifs <;> simp

/-- The Laurent interior extension is analytic on the open unit disk. -/
theorem analyticOnNhd_unitLaurentInterior (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) :
    AnalyticOnNhd ℂ (unitLaurentInterior a) {z : ℂ | ‖z‖ < 1} := by
  have hg := (continuousOn_unitLaurentDensity a ha).circleIntegrable zero_le_one
  intro z hz
  change ‖z‖ < 1 at hz
  have hSphere : z ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
    simpa only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one] using hz.ne
  apply (analyticOnNhd_clockwiseCircleTransform hg z hSphere).congr
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  exact clockwiseCircleTransform_unitLaurentDensity_inside a ha hw

/-- The Laurent exterior extension is analytic on the open exterior. -/
theorem analyticOnNhd_unitLaurentExterior (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) :
    AnalyticOnNhd ℂ (unitLaurentExterior a) {z : ℂ | 1 < ‖z‖} := by
  have hg := (continuousOn_unitLaurentDensity a ha).circleIntegrable zero_le_one
  intro z hz
  change 1 < ‖z‖ at hz
  have hSphere : z ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := by
    simpa only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one] using hz.ne'
  apply (analyticOnNhd_clockwiseCircleTransform hg z hSphere).congr
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
  exact clockwiseCircleTransform_unitLaurentDensity_outside a ha hw

/-- Full interior trace in physical coordinates, along the entire open unit disk. -/
theorem tendsto_clockwiseCircleTransform_unitLaurentDensity_inside (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (clockwiseCircleTransform 1 (unitLaurentDensity a)) (𝓝[{w : ℂ | ‖w‖ < 1}] z)
      (𝓝 (unitLaurentInterior a z)) := by
  have h := (continuousOn_unitLaurentInterior a ha z hz.le).tendsto.mono_left
    (nhdsWithin_mono z (fun _ hw => (show _ < (1 : ℝ) from hw).le))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := {w : ℂ | ‖w‖ < 1})] with w hw
  exact (clockwiseCircleTransform_unitLaurentDensity_inside a ha hw).symm

/-- Full exterior trace in physical coordinates, along the entire exterior. -/
theorem tendsto_clockwiseCircleTransform_unitLaurentDensity_outside (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (clockwiseCircleTransform 1 (unitLaurentDensity a)) (𝓝[{w : ℂ | 1 < ‖w‖}] z)
      (𝓝 (unitLaurentExterior a z)) := by
  have h := (continuousOn_unitLaurentExterior a ha z hz.ge).tendsto.mono_left
    (nhdsWithin_mono z (fun _ hw => (show (1 : ℝ) < _ from hw).le))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := {w : ℂ | 1 < ‖w‖})] with w hw
  exact (clockwiseCircleTransform_unitLaurentDensity_outside a ha hw).symm

/-- The Plemelj jump holds pointwise for the continuous physical traces. -/
theorem unitLaurentExterior_sub_unitLaurentInterior (a : ℤ → ℂ)
    (ha : Summable (fun n => ‖a n‖)) {z : ℂ} (hz : ‖z‖ = 1) :
    unitLaurentExterior a z - unitLaurentInterior a z = unitLaurentDensity a z := by
  have hExterior : Summable (fun n : ℤ => if n < 0 then a n * z ^ n else 0) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ha
    split_ifs
    · exact (norm_unitLaurentTerm_eq a n hz).le
    · simp
  have hInterior : Summable (fun n : ℤ => if 0 ≤ n then -a n * z ^ n else 0) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) ha
    split_ifs
    · rw [norm_mul, norm_neg, norm_zpow, hz, one_zpow, mul_one]
    · simp
  rw [unitLaurentExterior, unitLaurentInterior, unitLaurentDensity]
  rw [← hExterior.tsum_sub hInterior]
  apply tsum_congr
  intro n
  by_cases hn : n < 0
  · simp [hn, not_le.mpr hn]
  · simp [hn, le_of_not_gt hn]

end PhysicalCircle

section TraceRepresentatives

variable {T : ℝ} [Fact (0 < T)]

omit [Fact (0 < T)] in
private theorem unit_circleRadialPoint_zpow (n : ℤ) (x : AddCircle T) :
    circleRadialPoint 1 x ^ n = fourier n x := by
  rw [circleRadialPoint, Complex.ofReal_one, one_mul, fourier_one, fourier_apply,
    AddCircle.toCircle_zsmul, Circle.coe_zpow]

/-- The Laurent density on the complex circle represents the angular `L²` data. -/
theorem ae_eq_unitLaurentDensity (f : CircleL2 T)
    (hf : Summable (fun n => ‖fourierCoeff f n‖)) :
    f =ᵐ[@AddCircle.haarAddCircle T _]
      fun x => unitLaurentDensity (fourierCoeff f) (circleRadialPoint 1 x) := by
  simpa only [unitLaurentDensity, unit_circleRadialPoint_zpow] using ae_eq_angular_fourierSeries f hf

/-- The continuous Laurent interior trace represents the `C₋` boundary value. -/
theorem ae_circleCauchyMinus_eq_unitLaurentInterior (f : CircleL2 T)
    (hf : Summable (fun n => ‖fourierCoeff f n‖)) :
    circleCauchyMinus T f =ᵐ[@AddCircle.haarAddCircle T _]
      fun x => unitLaurentInterior (fourierCoeff f) (circleRadialPoint 1 x) := by
  have hMask : Summable (fun n => ‖fourierCoeff (circleCauchyMinus T f) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf
    rw [fourierCoeff_circleCauchyMinus]
    split_ifs <;> simp
  have h := ae_eq_angular_fourierSeries (circleCauchyMinus T f) hMask
  filter_upwards [h] with x hx
  rw [hx, unitLaurentInterior]
  apply tsum_congr
  intro n
  rw [fourierCoeff_circleCauchyMinus, unit_circleRadialPoint_zpow]
  split_ifs <;> simp

/-- The continuous Laurent exterior trace represents the `C₊` boundary value. -/
theorem ae_circleCauchyPlus_eq_unitLaurentExterior (f : CircleL2 T)
    (hf : Summable (fun n => ‖fourierCoeff f n‖)) :
    circleCauchyPlus T f =ᵐ[@AddCircle.haarAddCircle T _]
      fun x => unitLaurentExterior (fourierCoeff f) (circleRadialPoint 1 x) := by
  have hMask : Summable (fun n => ‖fourierCoeff (circleCauchyPlus T f) n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hf
    rw [fourierCoeff_circleCauchyPlus]
    split_ifs <;> simp
  have h := ae_eq_angular_fourierSeries (circleCauchyPlus T f) hMask
  filter_upwards [h] with x hx
  rw [hx, unitLaurentExterior]
  apply tsum_congr
  intro n
  rw [fourierCoeff_circleCauchyPlus, unit_circleRadialPoint_zpow]
  split_ifs <;> simp

/-- A square-summable weighted Fourier derivative and the `L²` Parseval bound
give the absolute Fourier summability used by the full-trace theorems. -/
theorem summable_norm_fourierCoeff_of_weighted_derivative (f : CircleL2 T)
    (hDeriv : Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff f n‖) ^ 2)) :
    Summable (fun n => ‖fourierCoeff f n‖) := by
  apply summable_norm_of_weighted_sq
  have hL2 := (hasSum_sq_fourierCoeff f).summable
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    ((hL2.add hDeriv).mul_left 2)
  have hsq := sq_nonneg (‖fourierCoeff f n‖ - (n.natAbs : ℝ) * ‖fourierCoeff f n‖)
  nlinarith

/-- Every unit-circle boundary point has both full side limits for an angular
`L²` density whose Fourier derivative is square summable. The physical density
is the continuous representative supplied by `ae_eq_unitLaurentDensity`. -/
theorem clockwiseUnitCircle_full_traces_of_weighted_derivative (f : CircleL2 T)
    (hDeriv : Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff f n‖) ^ 2))
    {z : ℂ} (hz : ‖z‖ = 1) :
    let a := fourierCoeff f
    Tendsto (clockwiseCircleTransform 1 (unitLaurentDensity a)) (𝓝[{w : ℂ | ‖w‖ < 1}] z)
      (𝓝 (unitLaurentInterior a z)) ∧
    Tendsto (clockwiseCircleTransform 1 (unitLaurentDensity a)) (𝓝[{w : ℂ | 1 < ‖w‖}] z)
      (𝓝 (unitLaurentExterior a z)) ∧
    unitLaurentExterior a z - unitLaurentInterior a z = unitLaurentDensity a z := by
  have hf := summable_norm_fourierCoeff_of_weighted_derivative f hDeriv
  exact ⟨tendsto_clockwiseCircleTransform_unitLaurentDensity_inside _ hf hz,
    tendsto_clockwiseCircleTransform_unitLaurentDensity_outside _ hf hz,
    unitLaurentExterior_sub_unitLaurentInterior _ hf hz⟩

/-- The literal Cauchy transform of the continuous Fourier representative is
analytic off the circle and has the physical first coefficient and a uniform
quadratic remainder at infinity. -/
theorem unitLaurent_analyticCoefficient_of_weighted_derivative (f : CircleL2 T)
    (hDeriv : Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff f n‖) ^ 2)) :
    let g := unitLaurentDensity (fourierCoeff f)
    CircleIntegrable g 0 1 ∧
    AnalyticOnNhd ℂ (clockwiseCircleTransform 1 g) (sphere 0 1)ᶜ ∧
    clockwiseCircleCoefficient 1 g = circleCauchyCoefficientCLM T 1 f ∧
    ∀ z : ℂ, 2 ≤ ‖z‖ →
      ‖clockwiseCircleTransform 1 g z - z⁻¹ * circleCauchyCoefficientCLM T 1 f‖ ≤
        (2 / ‖z‖ ^ 2) * ‖f‖ := by
  let g := unitLaurentDensity (fourierCoeff f)
  have hf := summable_norm_fourierCoeff_of_weighted_derivative f hDeriv
  have hRep := ae_eq_unitLaurentDensity f hf
  have hg : CircleIntegrable g 0 1 :=
    (continuousOn_unitLaurentDensity _ hf).circleIntegrable zero_le_one
  have hCoeff := circleCauchyCoefficientCLM_eq_contour zero_lt_one f g hRep
  refine ⟨hg, ?_, hCoeff.symm, fun z hz => ?_⟩
  · simpa only [abs_one] using analyticOnNhd_clockwiseCircleTransform hg
  · rw [hCoeff]
    have h := norm_clockwiseCircleTransform_remainder_le_L2 zero_lt_one f g hRep
      (z := z) (by simpa using hz)
    simpa using h

end TraceRepresentatives

section DifferenceQuotient

variable {T : ℝ} [Fact (0 < T)]

local notation "μ" => (@AddCircle.haarAddCircle T _)

/-- Angular translation on circle `L²`, as a linear isometry. -/
def circleL2Translation (T : ℝ) [Fact (0 < T)] (t : AddCircle T) :
    CircleL2 T →ₗᵢ[ℂ] CircleL2 T :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x => x + t)
    (measurePreserving_add_right (@AddCircle.haarAddCircle T _) t)

theorem coeFn_circleL2Translation (t : AddCircle T) (f : CircleL2 T) :
    circleL2Translation T t f =ᵐ[μ] fun x => f (x + t) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right μ t)

omit [Fact (0 < T)] in
private theorem fourier_add_arg (n : ℤ) (x y : AddCircle T) :
    fourier n (x + y) = fourier n x * fourier n y := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem fourierCoeff_circleL2Translation (t : AddCircle T) (f : CircleL2 T) (n : ℤ) :
    fourierCoeff (circleL2Translation T t f) n = fourier n t * fourierCoeff f n := by
  rw [congrFun (fourierCoeff_congr_ae (coeFn_circleL2Translation t f)) n, fourierCoeff, fourierCoeff]
  simp only [smul_eq_mul]
  let k : AddCircle T → ℂ := fun x => fourier (-n) x * f x
  calc
    _ = ∫ x, fourier n t * k (x + t) ∂μ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change fourier (-n) x * f (x + t) = fourier n t * (fourier (-n) (x + t) * f (x + t))
      have hOne : fourier n t * fourier (-n) t = 1 := by
        rw [← fourier_add, add_neg_cancel, fourier_zero]
      rw [fourier_add_arg]
      calc
        _ = _ * (fourier n t * fourier (-n) t) := by rw [hOne, mul_one]
        _ = _ := by ring
    _ = _ := by rw [integral_const_mul, integral_add_right_eq_self k t]

theorem circleL2Translation_comm_circleCauchyMinus (t : AddCircle T) (f : CircleL2 T) :
    circleL2Translation T t (circleCauchyMinus T f) =
      circleCauchyMinus T (circleL2Translation T t f) := by
  apply (fourierBasis (T := T)).repr.injective
  apply lp.ext
  funext n
  simp only [fourierBasis_repr, fourierCoeff_circleCauchyMinus, fourierCoeff_circleL2Translation]
  split_ifs <;> simp

/-- Translation by the physical angle `t` on the parameter circle of period `T`. -/
@[expose] def circleAngularShift (T t : ℝ) : AddCircle T :=
  ((T / (2 * π) * t : ℝ) : AddCircle T)

omit [Fact (0 < T)] in
private theorem fourier_circleAngularShift (hT : 0 < T) (n : ℤ) (t : ℝ) :
    fourier n (circleAngularShift T t) = Complex.exp (((n : ℂ) * I) * (t : ℂ)) := by
  rw [circleAngularShift, fourier_coe_apply]
  congr 1
  push_cast
  have hTc : (T : ℂ) ≠ 0 := ofReal_ne_zero.mpr hT.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hTc, hπ]

/-- Translating the angular parameter rotates the physical unit-circle point. -/
theorem unit_circleRadialPoint_add_angularShift (x : AddCircle T) (t : ℝ) :
    circleRadialPoint 1 (x + circleAngularShift T t) =
      circleRadialPoint 1 x * Complex.exp (I * (t : ℂ)) := by
  have hT : 0 < T := Fact.out
  simp only [circleRadialPoint, Complex.ofReal_one, one_mul, fourier_add_arg,
    fourier_circleAngularShift hT, Int.cast_one]

/-- The chord travelled by an angular translate is bounded by its angle. -/
theorem norm_unit_circleRadialPoint_sub_angularShift_le (x : AddCircle T) (t : ℝ) :
    ‖circleRadialPoint 1 (x + circleAngularShift T t) - circleRadialPoint 1 x‖ ≤ |t| := by
  rw [unit_circleRadialPoint_add_angularShift, ← mul_sub_one, norm_mul,
    norm_circleRadialPoint, abs_one, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := t)

/-- A Lipschitz estimate in physical circle coordinates supplies the angular
Lipschitz estimate used by the difference-quotient argument. -/
theorem norm_unitCircle_angular_image_sub_le_of_lipschitzOnWith {g : ℂ → ℂ}
    {L : NNReal} (hg : LipschitzOnWith L g (sphere (0 : ℂ) 1))
    (x : AddCircle T) {t : ℝ} (ht : 0 ≤ t) :
    ‖g (circleRadialPoint 1 (x + circleAngularShift T t)) - g (circleRadialPoint 1 x)‖ ≤
      (L : ℝ) * t := by
  have hMem (y : AddCircle T) : circleRadialPoint 1 y ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.mpr (by simpa only [abs_one] using norm_circleRadialPoint 1 y)
  have h := hg.dist_le_mul _ (hMem (x + circleAngularShift T t)) _ (hMem x)
  simp only [dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (by simpa only [abs_of_nonneg ht] using norm_unit_circleRadialPoint_sub_angularShift_le x t)
    L.2)

/-- The `L²` difference quotient for translation by a physical angle. -/
@[expose] def circleL2DifferenceQuotient (T : ℝ) [Fact (0 < T)] (t : ℝ) (f : CircleL2 T) :
    CircleL2 T :=
  ((t : ℂ)⁻¹) • (circleL2Translation T (circleAngularShift T t) f - f)

theorem fourierCoeff_circleL2DifferenceQuotient (t : ℝ) (f : CircleL2 T) (n : ℤ) :
    fourierCoeff (circleL2DifferenceQuotient T t f) n =
      (t : ℂ)⁻¹ * (Complex.exp (((n : ℂ) * I) * (t : ℂ)) - 1) * fourierCoeff f n := by
  have hT : 0 < T := Fact.out
  unfold circleL2DifferenceQuotient
  simp only [← fourierBasis_repr, map_smul, map_sub, lp.coeFn_smul, Pi.smul_apply,
    lp.coeFn_sub, Pi.sub_apply, smul_eq_mul]
  simp only [fourierBasis_repr, fourierCoeff_circleL2Translation, fourier_circleAngularShift hT]
  ring

private theorem tendsto_phase_diffQuotient (n : ℤ) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (Complex.exp (((n : ℂ) * I) * (t : ℂ)) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 ((n : ℂ) * I)) := by
  have hDeriv : HasDerivAt (fun t : ℝ => Complex.exp (((n : ℂ) * I) * (t : ℂ)))
      ((n : ℂ) * I) 0 := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, one_mul, mul_one] using
      ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul ((n : ℂ) * I)).cexp
  simpa only [zero_add, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.real_smul,
    Complex.ofReal_inv] using hDeriv.tendsto_slope_zero_right

private theorem hasSum_sq_fourierCoeff_norm (f : CircleL2 T) :
    HasSum (fun n => ‖fourierCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
  have h : HasSum (fun n => ‖(fourierBasis (T := T)).repr f n‖ ^ 2)
      (‖(fourierBasis (T := T)).repr f‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm (by norm_num) ((fourierBasis (T := T)).repr f)
  simpa only [fourierBasis_repr, LinearIsometryEquiv.norm_map] using h

/-- A uniform local `L²` angular difference-quotient bound supplies the
square-summable Fourier derivative. The conclusion uses a finite-set bound
before passing to the infinite series. -/
theorem summable_weighted_derivative_of_bounded_circleL2DifferenceQuotient (f : CircleL2 T)
    {D : ℝ} (hD : 0 ≤ D)
    (hBound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖circleL2DifferenceQuotient T t f‖ ≤ D) :
    Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff f n‖) ^ 2) := by
  apply summable_of_sum_le (c := D ^ 2) (fun n => sq_nonneg _)
  intro s
  have hLim : Tendsto
      (fun t => ∑ n ∈ s, ‖fourierCoeff (circleL2DifferenceQuotient T t f) n‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑ n ∈ s, ((n.natAbs : ℝ) * ‖fourierCoeff f n‖) ^ 2)) := by
    apply tendsto_finsetSum
    intro n hn
    simp_rw [fourierCoeff_circleL2DifferenceQuotient]
    have h := ((tendsto_phase_diffQuotient n).mul_const (fourierCoeff f n)).norm.pow 2
    simpa only [norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
      using h
  apply le_of_tendsto hLim
  filter_upwards [hBound] with t ht
  have hSum := hasSum_sq_fourierCoeff_norm (circleL2DifferenceQuotient T t f)
  calc
    _ ≤ ‖circleL2DifferenceQuotient T t f‖ ^ 2 := by
      rw [← hSum.tsum_eq]
      exact hSum.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
    _ ≤ D ^ 2 := by nlinarith [norm_nonneg (circleL2DifferenceQuotient T t f)]

end DifferenceQuotient

section MatrixDifference

variable {T : ℝ} [Fact (0 < T)] {ι : Type*} [Fintype ι]

local notation "μ" => (@AddCircle.haarAddCircle T _)

private def translateMatrixL2 (t : AddCircle T) (f : MatrixCircleL2 ι T) : MatrixCircleL2 ι T :=
  fun i j => circleL2Translation T t (f i j)

private def translateMatrixLInf (t : AddCircle T) (Δ : MatrixCircleLInf ι T) : MatrixCircleLInf ι T :=
  fun i j => Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right μ t) (Δ i j)

private theorem norm_translateMatrixL2_le (t : AddCircle T) (f : MatrixCircleL2 ι T) :
    ‖translateMatrixL2 t f‖ ≤ ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  change ‖circleL2Translation T t (f i j)‖ ≤ _
  rw [LinearIsometry.norm_map]
  exact (norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i)

omit [Fintype ι] in
private theorem translateMatrixL2_add (t : AddCircle T) (f g : MatrixCircleL2 ι T) :
    translateMatrixL2 t (f + g) = translateMatrixL2 t f + translateMatrixL2 t g := by
  funext i j
  exact map_add (circleL2Translation T t) (f i j) (g i j)

omit [Fintype ι] in
private theorem translateMatrixL2_identity [DecidableEq ι] (t : AddCircle T) :
    translateMatrixL2 t (matrixCircleIdentity ι T) = matrixCircleIdentity ι T := by
  funext i j
  apply Lp.ext
  have h := coeFn_matrixCircleIdentity (T := T) i j
  have hShift := (measurePreserving_add_right μ t).quasiMeasurePreserving.ae h
  filter_upwards [coeFn_circleL2Translation t (matrixCircleIdentity ι T i j), h, hShift]
    with x hx hx0 hx1
  exact hx.trans (hx1.trans hx0.symm)

private theorem translateMatrixL2_cauchyMinus (t : AddCircle T) (f : MatrixCircleL2 ι T) :
    translateMatrixL2 t (matrixCircleCauchyMinus ι T f) =
      matrixCircleCauchyMinus ι T (translateMatrixL2 t f) := by
  funext i j
  change circleL2Translation T t (matrixCircleCauchyMinus ι T f i j) =
    matrixCircleCauchyMinus ι T (translateMatrixL2 t f) i j
  rw [matrixCircleCauchyMinus_apply, matrixCircleCauchyMinus_apply]
  exact circleL2Translation_comm_circleCauchyMinus t (f i j)

private theorem translateMatrixL2_rightJump (t : AddCircle T) (Δ : MatrixCircleLInf ι T)
    (f : MatrixCircleL2 ι T) :
    translateMatrixL2 t (matrixCircleRightJump Δ f) =
      matrixCircleRightJump (translateMatrixLInf t Δ) (translateMatrixL2 t f) := by
  funext i j
  apply Lp.ext
  have hProdShift := (measurePreserving_add_right μ t).quasiMeasurePreserving.ae
    (coeFn_matrixCircleRightJump Δ f i j)
  have hF := ae_all_iff.mpr (fun k : ι => coeFn_circleL2Translation t (f i k))
  have hΔ := ae_all_iff.mpr (fun k : ι =>
    Lp.coeFn_compMeasurePreserving (Δ k j) (measurePreserving_add_right μ t))
  filter_upwards [coeFn_circleL2Translation t (matrixCircleRightJump Δ f i j), hProdShift, hF, hΔ,
    coeFn_matrixCircleRightJump (translateMatrixLInf t Δ) (translateMatrixL2 t f) i j]
    with x hx1 hx2 hx3 hx4 hx5
  change (circleL2Translation T t (matrixCircleRightJump Δ f i j)) x =
    matrixCircleRightJump (translateMatrixLInf t Δ) (translateMatrixL2 t f) i j x
  rw [hx1, hx2, hx5]
  apply Finset.sum_congr rfl
  intro k _
  change f i k (x + t) * Δ k j (x + t) =
    (circleL2Translation T t (f i k)) x *
      (Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right μ t) (Δ k j)) x
  rw [hx3 k, hx4 k]
  rfl

private theorem matrixCircleRightJump_add_jump (Δ Γ : MatrixCircleLInf ι T)
    (f : MatrixCircleL2 ι T) :
    matrixCircleRightJump (Δ + Γ) f = matrixCircleRightJump Δ f + matrixCircleRightJump Γ f := by
  funext i j
  apply Lp.ext
  have h := ae_all_iff.mpr (fun k : ι => Lp.coeFn_add (Δ k j) (Γ k j))
  filter_upwards [coeFn_matrixCircleRightJump (Δ + Γ) f i j,
    coeFn_matrixCircleRightJump Δ f i j, coeFn_matrixCircleRightJump Γ f i j, h,
    Lp.coeFn_add (matrixCircleRightJump Δ f i j) (matrixCircleRightJump Γ f i j)]
    with x hx1 hx2 hx3 hx4 hx5
  change matrixCircleRightJump (Δ + Γ) f i j x =
    ((matrixCircleRightJump Δ f i j) + (matrixCircleRightJump Γ f i j)) x
  rw [hx1, hx5, Pi.add_apply, hx2, hx3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change f i k x * (Δ k j + Γ k j) x =
    f i k x * Δ k j x + f i k x * Γ k j x
  rw [hx4 k, Pi.add_apply, mul_add]

private theorem norm_translateMatrixLInf_sub_le (t : AddCircle T) (Δ : MatrixCircleLInf ι T)
    {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ i j, ∀ᵐ x ∂μ, ‖Δ i j (x + t) - Δ i j x‖ ≤ M) :
    ‖translateMatrixLInf t Δ - Δ‖ ≤ M := by
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hM).mpr
  intro j
  have hBound : ∀ᵐ x ∂μ, ‖((translateMatrixLInf t Δ) i j - Δ i j) x‖ ≤ M := by
    filter_upwards [Lp.coeFn_sub (translateMatrixLInf t Δ i j) (Δ i j),
      Lp.coeFn_compMeasurePreserving (Δ i j) (measurePreserving_add_right μ t), hLip i j]
      with x hx hXt hNorm
    rw [hx, Pi.sub_apply]
    change ‖(Lp.compMeasurePreserving (fun x => x + t) (measurePreserving_add_right μ t)
      (Δ i j)) x - Δ i j x‖ ≤ M
    rw [hXt]
    exact hNorm
  change ‖translateMatrixLInf t Δ i j - Δ i j‖ ≤ M
  simpa using Lp.norm_le_of_ae_bound hM hBound

private theorem norm_translateMatrixError_sub_le [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)))
    (hΔ : (Fintype.card ι : ℝ) * ‖Δ‖ < 1) (t : AddCircle T)
    {M : ℝ} (hM : 0 ≤ M)
    (hLip : ∀ i j, ∀ᵐ x ∂μ, ‖Δ i j (x + t) - Δ i j x‖ ≤ M) :
    let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
    ‖translateMatrixL2 t e - e‖ ≤
      ((Fintype.card ι : ℝ) * M * (‖matrixCircleIdentity ι T‖ + ‖u‖)) /
        (1 - (Fintype.card ι : ℝ) * ‖Δ‖) := by
  let Id := matrixCircleIdentity ι T
  let e := matrixCircleRightJump Δ (Id + u)
  let du := translateMatrixL2 t u - u
  let de := translateMatrixL2 t e - e
  let dΔ := translateMatrixLInf t Δ - Δ
  let K := (Fintype.card ι : ℝ) * ‖Δ‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change u = matrixCircleCauchyMinus ι T e at hu
  have hDu : du = matrixCircleCauchyMinus ι T de := by
    change translateMatrixL2 t u - u = matrixCircleCauchyMinus ι T (translateMatrixL2 t e - e)
    rw [hu, translateMatrixL2_cauchyMinus, map_sub]
  have hDuNorm : ‖du‖ ≤ ‖de‖ := by
    rw [hDu]
    calc
      _ ≤ ‖matrixCircleCauchyMinus ι T‖ * ‖de‖ := (matrixCircleCauchyMinus ι T).le_opNorm _
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (norm_matrixCircleCauchyMinus_le (ι := ι) (T := T)) (norm_nonneg de)
  have hDe : de = matrixCircleRightJump Δ du +
      matrixCircleRightJump dΔ (Id + translateMatrixL2 t u) := by
    change translateMatrixL2 t (matrixCircleRightJump Δ (Id + u)) -
      matrixCircleRightJump Δ (Id + u) = _
    rw [translateMatrixL2_rightJump, translateMatrixL2_add]
    change matrixCircleRightJump (translateMatrixLInf t Δ)
        (translateMatrixL2 t (matrixCircleIdentity ι T) + translateMatrixL2 t u) - _ = _
    rw [translateMatrixL2_identity]
    have hSplit : translateMatrixLInf t Δ = Δ + dΔ := by dsimp [dΔ]; abel
    rw [hSplit, matrixCircleRightJump_add_jump, add_sub_right_comm, ← map_sub]
    congr 2
    dsimp [du]
    abel
  have hFirst : ‖matrixCircleRightJump Δ du‖ ≤ K * ‖de‖ := by
    calc
      _ ≤ ‖matrixCircleRightJump Δ‖ * ‖du‖ := (matrixCircleRightJump Δ).le_opNorm _
      _ ≤ _ := mul_le_mul (norm_matrixCircleRightJump_le Δ) hDuNorm (norm_nonneg _) hK
  have hSecond :
      ‖matrixCircleRightJump dΔ (Id + translateMatrixL2 t u)‖ ≤
        ((Fintype.card ι : ℝ) * M) * (‖Id‖ + ‖u‖) := by
    have hDN := norm_translateMatrixLInf_sub_le t Δ hM hLip
    have hId : ‖Id + translateMatrixL2 t u‖ ≤ ‖Id‖ + ‖u‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_translateMatrixL2_le t u))
    calc
      _ ≤ ‖matrixCircleRightJump dΔ‖ * ‖Id + translateMatrixL2 t u‖ :=
        (matrixCircleRightJump dΔ).le_opNorm _
      _ ≤ _ := mul_le_mul ((norm_matrixCircleRightJump_le dΔ).trans
        (mul_le_mul_of_nonneg_left hDN (by positivity))) hId (norm_nonneg _) (by positivity)
  have hTotal : ‖de‖ ≤ K * ‖de‖ + ((Fintype.card ι : ℝ) * M) * (‖Id‖ + ‖u‖) := by
    calc
      _ = ‖matrixCircleRightJump Δ du + matrixCircleRightJump dΔ (Id + translateMatrixL2 t u)‖ :=
        congrArg norm hDe
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hFirst hSecond)
  change ‖de‖ ≤ _ / (1 - K)
  apply (le_div_iff₀ (sub_pos.mpr hΔ)).mpr
  nlinarith

/-- The small-norm circle error density has a square-summable Fourier derivative
in every matrix entry when the actual jump has a uniform angular Lipschitz
bound on representatives. The statement uses only short positive shifts. -/
theorem summable_weighted_derivative_of_lipschitz_matrixCircleError [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)))
    (hΔ : (Fintype.card ι : ℝ) * ‖Δ‖ < 1) {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : ι, ∀ᵐ x ∂μ,
      ‖Δ i j (x + circleAngularShift T t) - Δ i j x‖ ≤ L * t)
    (i j : ι) :
    let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
    Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff (e i j) n‖) ^ 2) := by
  let Id := matrixCircleIdentity ι T
  let K := (Fintype.card ι : ℝ) * ‖Δ‖
  let e := matrixCircleRightJump Δ (Id + u)
  let D := ((Fintype.card ι : ℝ) * L * (‖Id‖ + ‖u‖)) / (1 - K)
  have hK : 0 < 1 - K := sub_pos.mpr hΔ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply summable_weighted_derivative_of_bounded_circleL2DifferenceQuotient _ hD
  filter_upwards [hLip, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht htPos
  change 0 < t at htPos
  have hDiff := norm_translateMatrixError_sub_le Δ u hu hΔ (circleAngularShift T t)
    (mul_nonneg hL htPos.le) ht
  have hEntry : ‖(translateMatrixL2 (circleAngularShift T t) e - e) i j‖ ≤
      ‖translateMatrixL2 (circleAngularShift T t) e - e‖ :=
    (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)
  rw [circleL2DifferenceQuotient, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos htPos]
  change t⁻¹ * ‖(translateMatrixL2 (circleAngularShift T t) e - e) i j‖ ≤ D
  calc
    _ ≤ t⁻¹ *
        (((Fintype.card ι : ℝ) * (L * t) * (‖Id‖ + ‖u‖)) / (1 - K)) :=
      mul_le_mul_of_nonneg_left (hEntry.trans hDiff) (inv_nonneg.mpr htPos.le)
    _ = D := by
      dsimp [D]
      field_simp [htPos.ne', hK.ne']

/-- An actual angular Lipschitz representative of the matrix jump verifies the
translated essential bound, hence the matrix error has a square-summable
Fourier derivative in every entry. -/
theorem summable_weighted_derivative_of_lipschitz_matrixJump_representative [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)))
    (hΔ : (Fintype.card ι : ℝ) * ‖Δ‖ < 1)
    (d : ι → ι → AddCircle T → ℂ) (hd : ∀ i j, Δ i j =ᵐ[μ] d i j)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : ι, ∀ x : AddCircle T,
      ‖d i j (x + circleAngularShift T t) - d i j x‖ ≤ L * t)
    (i j : ι) :
    let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
    Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff (e i j) n‖) ^ 2) := by
  refine summable_weighted_derivative_of_lipschitz_matrixCircleError Δ u hu hΔ hL ?_ i j
  filter_upwards [hLip] with t ht i j
  have hShift := (measurePreserving_add_right μ (circleAngularShift T t)).quasiMeasurePreserving.ae
    (hd i j)
  filter_upwards [hd i j, hShift] with x hx hx'
  rw [hx, hx']
  exact ht i j x

/-- For a small Lipschitz jump on the unit matching circle the actual
small-norm matrix solution has full side traces in every entry. The transform
is the literal clockwise contour integral of the continuous representative. -/
theorem exists_matrixUnitCircle_full_traces_of_lipschitz_jump [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (hΔ : (Fintype.card ι : ℝ) * ‖Δ‖ < 1)
    (d : ι → ι → AddCircle T → ℂ) (hd : ∀ i j, Δ i j =ᵐ[μ] d i j)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : ι, ∀ x : AddCircle T,
      ‖d i j (x + circleAngularShift T t) - d i j x‖ ≤ L * t) :
    ∃ u : MatrixCircleL2 ι T,
      u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)) ∧
      ∀ i j : ι,
        let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
        let a := fourierCoeff (e i j)
        (e i j =ᵐ[μ] fun x => unitLaurentDensity a (circleRadialPoint 1 x)) ∧
        ContinuousOn (unitLaurentInterior a) {z : ℂ | ‖z‖ ≤ 1} ∧
        ContinuousOn (unitLaurentExterior a) {z : ℂ | 1 ≤ ‖z‖} ∧
        ∀ z : ℂ, ‖z‖ = 1 →
          Tendsto (clockwiseCircleTransform 1 (unitLaurentDensity a)) (𝓝[{w : ℂ | ‖w‖ < 1}] z)
            (𝓝 (unitLaurentInterior a z)) ∧
          Tendsto (clockwiseCircleTransform 1 (unitLaurentDensity a)) (𝓝[{w : ℂ | 1 < ‖w‖}] z)
            (𝓝 (unitLaurentExterior a z)) ∧
          unitLaurentExterior a z - unitLaurentInterior a z = unitLaurentDensity a z := by
  obtain ⟨u, hu, _⟩ := existsUnique_matrixCircleSmallNormSolution Δ hΔ
  refine ⟨u, hu, fun i j => ?_⟩
  let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
  have hDeriv := summable_weighted_derivative_of_lipschitz_matrixJump_representative
    Δ u hu hΔ d hd hL hLip i j
  have hAbs := summable_norm_fourierCoeff_of_weighted_derivative (e i j) hDeriv
  exact ⟨ae_eq_unitLaurentDensity (e i j) hAbs,
    continuousOn_unitLaurentInterior _ hAbs, continuousOn_unitLaurentExterior _ hAbs,
    fun z hz => clockwiseUnitCircle_full_traces_of_weighted_derivative (e i j) hDeriv hz⟩

/-- Matrix form of the exact physical analytic transform and its coefficient
at infinity for the continuous Fourier density. -/
theorem matrixUnitLaurent_analyticCoefficient_of_weighted_derivative
    (f : MatrixCircleL2 ι T)
    (hDeriv : ∀ i j : ι, Summable (fun n => ((n.natAbs : ℝ) * ‖fourierCoeff (f i j) n‖) ^ 2)) :
    let g i j := unitLaurentDensity (fourierCoeff (f i j))
    (∀ i j, CircleIntegrable (g i j) 0 1) ∧
    AnalyticOnNhd ℂ (fun z i j => clockwiseCircleTransform 1 (g i j) z) (sphere 0 1)ᶜ ∧
    (∀ i j, clockwiseCircleCoefficient 1 (g i j) = matrixCircleCauchyCoefficientCLM ι T 1 f i j) ∧
    ∀ z : ℂ, 2 ≤ ‖z‖ →
      ‖(fun i j => clockwiseCircleTransform 1 (g i j) z) -
        z⁻¹ • matrixCircleCauchyCoefficientCLM ι T 1 f‖ ≤
        (2 / ‖z‖ ^ 2) * ‖f‖ := by
  let g i j := unitLaurentDensity (fourierCoeff (f i j))
  have hEntry (i j : ι) := unitLaurent_analyticCoefficient_of_weighted_derivative (f i j) (hDeriv i j)
  refine ⟨fun i j => (hEntry i j).1, ?_, ?_, fun z hz => ?_⟩
  · apply analyticOnNhd_pi_iff.mpr
    intro i
    apply analyticOnNhd_pi_iff.mpr
    intro j
    exact (hEntry i j).2.1
  · intro i j
    rw [matrixCircleCauchyCoefficientCLM_apply]
    exact (hEntry i j).2.2.1
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      matrixCircleCauchyCoefficientCLM_apply, smul_eq_mul]
    have hNorm : ‖f i j‖ ≤ ‖f‖ := (norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)
    exact ((hEntry i j).2.2.2 z hz).trans (mul_le_mul_of_nonneg_left hNorm (by positivity))

omit [Fact (0 < T)] in
private theorem continuous_comp_unitRadial {g : ℂ → ℂ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    Continuous (fun x : AddCircle T => g (circleRadialPoint 1 x)) := by
  apply continuousOn_univ.mp
  exact hg.comp (continuous_circleRadialPoint 1).continuousOn (fun x _ =>
    mem_sphere_zero_iff_norm.mpr (by simpa only [abs_one] using norm_circleRadialPoint 1 x))

private theorem exists_unit_circleRadialPoint {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ x : AddCircle T, circleRadialPoint 1 x = z := by
  have hT : 0 < T := Fact.out
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle hT.ne').surjective c
  have hTo : (AddCircle.toCircle x : ℂ) = z :=
    congrArg Subtype.val ((AddCircle.homeomorphCircle_apply hT.ne' x).symm.trans hx)
  exact ⟨x, by rw [circleRadialPoint, Complex.ofReal_one, one_mul, fourier_one, hTo]⟩

/-- The continuous Fourier representatives of a weighted `L²` solution obey
its physical jump at every unit-circle point. The constant term may be `1`
for the normalized problem or `0` for the homogeneous problem. -/
theorem matrixUnitCircle_pointwiseJump_of_weighted_fourier [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (c : ℂ)
    (hu : u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (c • matrixCircleIdentity ι T + u)))
    (hDeriv : ∀ i j, Summable (fun n : ℤ => ((n.natAbs : ℝ) *
      ‖fourierCoeff (matrixCircleRightJump Δ (c • matrixCircleIdentity ι T + u) i j) n‖) ^ 2))
    (J : ℂ → ι → ι → ℂ)
    (hJ : ∀ i j, ContinuousOn (fun z => J z i j) (sphere 0 1))
    (hRep : ∀ i j, Δ i j =ᵐ[μ] fun x => J (circleRadialPoint 1 x) i j)
    {z : ℂ} (hz : ‖z‖ = 1) (i j : ι) :
    let e := matrixCircleRightJump Δ (c • matrixCircleIdentity ι T + u)
    let a i j := fourierCoeff (e i j)
    unitLaurentExterior (a i j) z - unitLaurentInterior (a i j) z =
      ∑ k : ι, (c * (if i = k then 1 else 0) + unitLaurentInterior (a i k) z) * J z k j := by
  let Id := c • matrixCircleIdentity ι T
  let e := matrixCircleRightJump Δ (Id + u)
  let a i j := fourierCoeff (e i j)
  have hAbs (i j : ι) : Summable (fun n => ‖a i j n‖) :=
    summable_norm_fourierCoeff_of_weighted_derivative (e i j) (hDeriv i j)
  let d : AddCircle T → ℂ := fun x => unitLaurentDensity (a i j) (circleRadialPoint 1 x)
  let s : ι → AddCircle T → ℂ := fun k x =>
    c * (if i = k then 1 else 0) + unitLaurentInterior (a i k) (circleRadialPoint 1 x)
  let m : AddCircle T → ℂ := fun x => ∑ k : ι, s k x * J (circleRadialPoint 1 x) k j
  have hcD : Continuous d := continuous_comp_unitRadial (continuousOn_unitLaurentDensity _ (hAbs i j))
  have hcS (k : ι) : Continuous (s k) := by
    apply Continuous.add continuous_const
    refine continuous_comp_unitRadial ((continuousOn_unitLaurentInterior _ (hAbs i k)).mono ?_)
    exact fun _ hz => (mem_sphere_zero_iff_norm.mp hz).le
  have hcM : Continuous m := by
    exact continuous_finsetSum _ fun k _ =>
      (hcS k).mul (continuous_comp_unitRadial (hJ k j))
  have hMinus (k : ι) : u i k =ᵐ[μ] fun x =>
      unitLaurentInterior (a i k) (circleRadialPoint 1 x) := by
    have hEntry : u i k = circleCauchyMinus T (e i k) := by
      have h := congrFun (congrFun hu i) k
      rw [matrixCircleCauchyMinus_apply] at h
      exact h
    rw [hEntry]
    exact ae_circleCauchyMinus_eq_unitLaurentInterior (e i k) (hAbs i k)
  have hSum (k : ι) : (Id + u) i k =ᵐ[μ] s k := by
    change Id i k + u i k =ᵐ[μ] s k
    filter_upwards [Lp.coeFn_add (Id i k) (u i k),
      Lp.coeFn_smul c (matrixCircleIdentity ι T i k), coeFn_matrixCircleIdentity (T := T) i k,
      hMinus k] with x h0 hc h1 h2
    rw [h0, Pi.add_apply, show Id i k x = c * matrixCircleIdentity ι T i k x from hc, h1, h2]
  have he : e i j =ᵐ[μ] m := by
    have hSumAll := ae_all_iff.mpr hSum
    have hRepAll := ae_all_iff.mpr (fun k => hRep k j)
    filter_upwards [coeFn_matrixCircleRightJump Δ (Id + u) i j, hSumAll, hRepAll] with x h0 h1 h2
    change e i j x = ∑ k : ι, s k x * J (circleRadialPoint 1 x) k j
    rw [h0]
    apply Finset.sum_congr rfl
    intro k _
    rw [h1 k, h2 k]
  have hDae : e i j =ᵐ[μ] d := ae_eq_unitLaurentDensity (e i j) (hAbs i j)
  have hEq : d = m := (@AddCircle.haarAddCircle T _).eq_of_ae_eq (hDae.symm.trans he) hcD hcM
  obtain ⟨x, hx⟩ := exists_unit_circleRadialPoint (T := T) hz
  have hAt := congrFun hEq x
  change unitLaurentExterior (a i j) z - unitLaurentInterior (a i j) z = _
  rw [unitLaurentExterior_sub_unitLaurentInterior _ (hAbs i j) hz]
  simpa only [d, m, s, hx] using hAt

/-- Pointwise trace jump for the ordinary small-norm solution. -/
theorem matrixUnitCircle_pointwiseJump_of_lipschitz [DecidableEq ι]
    (Δ : MatrixCircleLInf ι T) (u : MatrixCircleL2 ι T)
    (hu : u = matrixCircleCauchyMinus ι T (matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)))
    (hΔ : (Fintype.card ι : ℝ) * ‖Δ‖ < 1)
    (J : ℂ → ι → ι → ℂ)
    (hJ : ∀ i j, ContinuousOn (fun z => J z i j) (sphere 0 1))
    (hRep : ∀ i j, Δ i j =ᵐ[μ] fun x => J (circleRadialPoint 1 x) i j)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : ι, ∀ x : AddCircle T,
      ‖J (circleRadialPoint 1 (x + circleAngularShift T t)) i j -
        J (circleRadialPoint 1 x) i j‖ ≤ L * t)
    {z : ℂ} (hz : ‖z‖ = 1) (i j : ι) :
    let e := matrixCircleRightJump Δ (matrixCircleIdentity ι T + u)
    let a i j := fourierCoeff (e i j)
    unitLaurentExterior (a i j) z - unitLaurentInterior (a i j) z =
      ∑ k : ι, ((if i = k then 1 else 0) + unitLaurentInterior (a i k) z) * J z k j := by
  have hDeriv := summable_weighted_derivative_of_lipschitz_matrixJump_representative
    Δ u hu hΔ (fun i j x => J (circleRadialPoint 1 x) i j) hRep hL hLip
  simpa only [one_smul, one_mul] using matrixUnitCircle_pointwiseJump_of_weighted_fourier
    Δ u 1 (by simpa only [one_smul] using hu) (by simpa only [one_smul] using hDeriv)
    J hJ hRep hz i j

end MatrixDifference

end

end PainleveOrthogonalSymplectic
