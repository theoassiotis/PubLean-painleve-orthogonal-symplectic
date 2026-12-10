module

public import PainleveOrthogonalSymplectic.RHUniqueness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Cross-ray estimates for the radial parametrization of the model Cauchy operator. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix NNReal Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem norm_radial_diff_sq {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (r s : ℝ) :
    ‖(r : ℂ) * p - (s : ℂ) * q‖ ^ 2 = (r - s) ^ 2 + r * s * ‖p - q‖ ^ 2 := by
  have hp₀ : p.re * p.re + p.im * p.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hp]
    norm_num
  have hq₀ : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq]
    norm_num
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq (p - q)]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ = r ^ 2 * (p.re * p.re + p.im * p.im) + s ^ 2 * (q.re * q.re + q.im * q.im) -
        2 * r * s * (p.re * q.re + p.im * q.im) := by ring
    _ = (r - s) ^ 2 + r * s * ((p.re * p.re + p.im * p.im) + (q.re * q.re + q.im * q.im) -
        2 * (p.re * q.re + p.im * q.im)) := by rw [hp₀, hq₀]; ring
    _ = _ := by ring

/-- A chord of the unit circle gives a separation bound for two radial points. -/
theorem radial_separation_of_norm_one {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (‖p - q‖ / 2) * (r + s) ≤ ‖(r : ℂ) * p - (s : ℂ) * q‖ := by
  have hc : ‖p - q‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [hp, hq]; norm_num)
  have hD : 0 ≤ 1 - ‖p - q‖ ^ 2 / 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ 2 + ‖p - q‖ by positivity)]
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [norm_radial_diff_sq hp hq]
  have he : (r - s) ^ 2 + r * s * ‖p - q‖ ^ 2 - ((‖p - q‖ / 2) * (r + s)) ^ 2 =
      (r - s) ^ 2 * (1 - ‖p - q‖ ^ 2 / 4) := by ring
  exact sub_nonneg.mp (he ▸ mul_nonneg (sq_nonneg _) hD)

/-- The cross-ray separation constant is half the chord between the two direction vectors. -/
def rhCrossRaySeparation (i j : Fin 3) : ℝ := ‖rhRayDir i - rhRayDir j‖ / 2

theorem rhCrossRaySeparation_pos {i j : Fin 3} (hij : i ≠ j) : 0 < rhCrossRaySeparation i j := by
  have h : rhRayDir i ≠ rhRayDir j := by
    intro he
    have hi : rhRayDir i ∈ rhRay i := ⟨1, zero_lt_one, by simp⟩
    have hj : rhRayDir i ∈ rhRay j := by rw [he]; exact ⟨1, zero_lt_one, by simp⟩
    exact Set.disjoint_left.mp (rhRay_disjoint hij) hi hj
  exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h))

/-- The three model rays have angular separations of at least π/3. -/
theorem one_half_le_rhCrossRaySeparation {i j : Fin 3} (hij : i ≠ j) :
    1 / 2 ≤ rhCrossRaySeparation i j := by
  suffices h : 1 ≤ ‖rhRayDir i - rhRayDir j‖ by
    exact div_le_div_of_nonneg_right h (by norm_num)
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  rw [← Complex.normSq_eq_norm_sq]
  have hangle : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [hangle, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [hangle, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hcos' : Real.cos (-(2 * Real.pi) / 3) = -(1 / 2) := by
    rw [neg_div, Real.cos_neg, hcos]
  have hsin' : Real.sin (-(2 * Real.pi) / 3) = -(Real.sqrt 3 / 2) := by
    rw [neg_div, Real.sin_neg, hsin]
  have hsqrt : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, rhRayDir,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    norm_num [rhRayAngle, Real.cos_pi, Real.sin_pi, hcos, hsin, hcos', hsin']
    try nlinarith

theorem rhCrossRaySeparation_le (i j : Fin 3) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    rhCrossRaySeparation i j * (r + s) ≤
      ‖(r : ℂ) * rhRayDir i - (s : ℂ) * rhRayDir j‖ :=
  radial_separation_of_norm_one (norm_rhRayDir i) (norm_rhRayDir j) hr hs

/-- The cross-ray kernel for the inward-oriented model contour. The first index is the
source ray, the second is the target ray, and the radial variables are target then source. -/
def rhCrossRayCauchyKernel (i j : Fin 3) (r s : ℝ) : ℂ :=
  -(rhRayDir i / (2 * (Real.pi : ℂ) * Complex.I)) /
    ((s : ℂ) * rhRayDir i - (r : ℂ) * rhRayDir j)

/-- The normalized kernel is majorized by a Hilbert kernel on the positive half-line. -/
theorem norm_rhCrossRayCauchyKernel_le {i j : Fin 3} (hij : i ≠ j) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ‖rhCrossRayCauchyKernel i j r s‖ ≤ (1 / (2 * Real.pi * rhCrossRaySeparation i j)) / (r + s) := by
  have hsep := rhCrossRaySeparation_le i j hs.le hr.le
  rw [add_comm s r] at hsep
  have hc := rhCrossRaySeparation_pos hij
  have hsum := add_pos hr hs
  rw [rhCrossRayCauchyKernel, norm_div, norm_neg, norm_div, norm_rhRayDir, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg]
  have hTwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hTwo]
  refine (div_le_div_of_nonneg_left (by positivity) (mul_pos hc hsum) hsep).trans_eq ?_
  field_simp

private def halfPowerWeight (v : ℝ) : ℝ := v ^ (-(1 / 2 : ℝ))

private theorem halfPowerWeight_pos {v : ℝ} (hv : 0 < v) : 0 < halfPowerWeight v :=
  Real.rpow_pos_of_pos hv _

private theorem measurable_halfPowerWeight : Measurable halfPowerWeight := measurable_id.pow_const _

private theorem halfPowerWeight_div_self {v : ℝ} (hv : 0 < v) :
    halfPowerWeight v / v = v ^ (-(3 / 2 : ℝ)) := by
  rw [halfPowerWeight, ← Real.rpow_sub_one hv.ne', show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num]

private theorem halfPowerWeight_hilbert_bound {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => halfPowerWeight s / (r + s)) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, halfPowerWeight s / (r + s)) ≤ 4 * halfPowerWeight r := by
  let W (s : ℝ) := halfPowerWeight s / (r + s)
  have hm : Measurable W := measurable_halfPowerWeight.div (measurable_const.add measurable_id)
  have hlo (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) r) : W s ≤ halfPowerWeight s / r :=
    div_le_div_of_nonneg_left (halfPowerWeight_pos hs.1).le hr (le_add_of_nonneg_right hs.1.le)
  have hhi (s : ℝ) (hs : s ∈ Ioi r) : W s ≤ s ^ (-(3 / 2 : ℝ)) := by
    have hs₀ : 0 < s := hr.trans hs
    rw [← halfPowerWeight_div_self hs₀]
    exact div_le_div_of_nonneg_left (halfPowerWeight_pos hs₀).le hs₀ (le_add_of_nonneg_left hr.le)
  have hI₀ : IntegrableOn (fun s : ℝ => halfPowerWeight s / r) (Ioc 0 r) := by
    have hd : IntegrableOn halfPowerWeight (Ioc 0 r) :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : -1 < -(1 / 2 : ℝ))).1
    exact hd.div_const r
  have hI₁ : IntegrableOn (fun s : ℝ => s ^ (-(3 / 2 : ℝ))) (Ioi r) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hr
  have hWL : IntegrableOn W (Ioc 0 r) := by
    refine hI₀.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    have hW : 0 ≤ W s := div_nonneg (halfPowerWeight_pos hs.1).le (by positivity [hs.1])
    rw [Real.norm_of_nonneg hW]
    exact hlo s hs
  have hWH : IntegrableOn W (Ioi r) := by
    refine hI₁.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    have hs₀ : 0 < s := hr.trans hs
    have hW : 0 ≤ W s := div_nonneg (halfPowerWeight_pos hs₀).le (by positivity)
    rw [Real.norm_of_nonneg hW]
    exact hhi s hs
  have hsplit : (∫ s in Ioi 0, W s) = (∫ s in Ioc 0 r, W s) + ∫ s in Ioi r, W s := by
    rw [← Ioc_union_Ioi_eq_Ioi hr.le]
    exact setIntegral_union (disjoint_left.mpr fun _ h₀ h₁ => (lt_irrefl r) (h₁.trans_le h₀.2))
      measurableSet_Ioi hWL hWH
  refine ⟨?_, ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hr.le]
    exact hWL.union hWH
  · change (∫ s in Ioi 0, W s) ≤ _
    rw [hsplit]
    have hE₀ : (∫ s : ℝ in Ioc 0 r, halfPowerWeight s / r) = 2 * halfPowerWeight r := by
      rw [integral_div, ← intervalIntegral.integral_of_le hr.le]
      unfold halfPowerWeight
      rw [integral_rpow (Or.inl (by norm_num)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
        Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, show -(1 / 2 : ℝ) = 1 / 2 - 1 by norm_num,
        Real.rpow_sub_one hr.ne']
      ring
    have hE₁ : (∫ s : ℝ in Ioi r, s ^ (-(3 / 2 : ℝ))) = 2 * halfPowerWeight r := by
      rw [integral_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hr,
        show -(3 / 2 : ℝ) + 1 = -(1 / 2) by norm_num, halfPowerWeight]
      ring
    calc
      _ ≤ (∫ s in Ioc 0 r, halfPowerWeight s / r) + ∫ s in Ioi r, s ^ (-(3 / 2 : ℝ)) :=
        add_le_add (setIntegral_mono_on hWL hI₀ measurableSet_Ioc hlo) (setIntegral_mono_on hWH hI₁ measurableSet_Ioi hhi)
      _ = _ := by
        rw [hE₀, hE₁]
        ring

/-- The positive half-line has Lebesgue measure in the radial parametrization. -/
def rhPositiveRayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private instance : SFinite rhPositiveRayMeasure := by
  unfold rhPositiveRayMeasure
  infer_instance

/-- Schur weight on the positive half-line, extended positively off its support. -/
def rhCrossRayWeight (r : ℝ) : ℝ := if 0 < r then r ^ (-(1 / 2 : ℝ)) else 1

theorem rhCrossRayWeight_pos (r : ℝ) : 0 < rhCrossRayWeight r := by
  unfold rhCrossRayWeight
  split_ifs with h
  · exact halfPowerWeight_pos h
  · exact zero_lt_one

theorem measurable_rhCrossRayWeight : Measurable rhCrossRayWeight :=
  Measurable.ite measurableSet_Ioi measurable_halfPowerWeight measurable_const

/-- Both weighted row and column sums are at most this constant times the weight. -/
def rhCrossRaySchurBound (i j : Fin 3) : ℝ :=
  (1 / (2 * Real.pi * rhCrossRaySeparation i j)) * 4

theorem rhCrossRaySchurBound_pos {i j : Fin 3} (hij : i ≠ j) : 0 < rhCrossRaySchurBound i j := by
  have hc := rhCrossRaySeparation_pos hij
  unfold rhCrossRaySchurBound
  positivity [Real.pi_pos]

theorem rhCrossRaySchurBound_le {i j : Fin 3} (hij : i ≠ j) :
    rhCrossRaySchurBound i j ≤ 4 / Real.pi := by
  have h : Real.pi ≤ 2 * Real.pi * rhCrossRaySeparation i j := by
    calc
      Real.pi = 2 * Real.pi * (1 / 2 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (one_half_le_rhCrossRaySeparation hij) (by positivity)
  unfold rhCrossRaySchurBound
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by norm_num) Real.pi_pos h

theorem measurable_rhCrossRayCauchyKernel (i j : Fin 3) :
    Measurable (Function.uncurry (rhCrossRayCauchyKernel i j)) := by
  exact measurable_const.div
    (((Complex.continuous_ofReal.measurable.comp measurable_snd).mul_const (rhRayDir i)).sub
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul_const (rhRayDir j)))

private theorem integrableOn_and_integral_weighted_le {g : ℝ → ℝ} (hg : Measurable g)
    {D r : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (hpos : ∀ s > 0, 0 ≤ g s)
    (hle : ∀ s > 0, g s ≤ D / (r + s)) :
    IntegrableOn (fun s => g s * rhCrossRayWeight s) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, g s * rhCrossRayWeight s) ≤ (D * 4) * rhCrossRayWeight r := by
  obtain ⟨hI, hbound⟩ := halfPowerWeight_hilbert_bound hr
  have hb : IntegrableOn (fun s => D * (halfPowerWeight s / (r + s))) (Ioi 0) := hI.const_mul D
  have hpoint (s : ℝ) (hs : 0 < s) :
      g s * rhCrossRayWeight s ≤ D * (halfPowerWeight s / (r + s)) := by
    have h := mul_le_mul_of_nonneg_right (hle s hs) (halfPowerWeight_pos hs).le
    rw [rhCrossRayWeight, ite_eq_left hs]
    exact h.trans_eq (by ring)
  have hi : IntegrableOn (fun s => g s * rhCrossRayWeight s) (Ioi 0) := by
    refine hb.mono' (hg.mul measurable_rhCrossRayWeight).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (hpos s hs) (rhCrossRayWeight_pos s).le)]
    exact hpoint s hs
  refine ⟨hi, (setIntegral_mono_on hi hb measurableSet_Ioi hpoint).trans ?_⟩
  rw [integral_const_mul]
  calc
    _ ≤ D * (4 * halfPowerWeight r) := mul_le_mul_of_nonneg_left hbound hD
    _ = _ := by rw [rhCrossRayWeight, ite_eq_left hr, halfPowerWeight, mul_assoc]

private theorem lintegral_weighted_norm_le {g : ℝ → ℂ} {r C : ℝ} (hC : 0 ≤ C)
    (hi : IntegrableOn (fun s => ‖g s‖ * rhCrossRayWeight s) (Ioi 0))
    (h : (∫ s : ℝ in Ioi 0, ‖g s‖ * rhCrossRayWeight s) ≤ C * rhCrossRayWeight r) :
    (∫⁻ s, ‖g s‖ₑ * ENNReal.ofReal (rhCrossRayWeight s) ∂rhPositiveRayMeasure) ≤
      ENNReal.ofReal C * ENNReal.ofReal (rhCrossRayWeight r) := by
  have hpos : 0 ≤ᵐ[rhPositiveRayMeasure] fun s => ‖g s‖ * rhCrossRayWeight s :=
    Eventually.of_forall fun s => mul_nonneg (norm_nonneg _) (rhCrossRayWeight_pos s).le
  have he : (∫⁻ s, ‖g s‖ₑ * ENNReal.ofReal (rhCrossRayWeight s) ∂rhPositiveRayMeasure) =
      ENNReal.ofReal (∫ s : ℝ in Ioi 0, ‖g s‖ * rhCrossRayWeight s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hpos]
    simp_rw [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  rw [he, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal h

theorem rhCrossRay_schur_row {i j : Fin 3} (hij : i ≠ j) {r : ℝ} (hr : 0 < r) :
    (∫⁻ s, ‖rhCrossRayCauchyKernel i j r s‖ₑ * ENNReal.ofReal (rhCrossRayWeight s) ∂rhPositiveRayMeasure) ≤
      ENNReal.ofReal (rhCrossRaySchurBound i j) * ENNReal.ofReal (rhCrossRayWeight r) := by
  have hm : Measurable fun s => rhCrossRayCauchyKernel i j r s :=
    (measurable_rhCrossRayCauchyKernel i j).comp (measurable_const.prodMk measurable_id)
  have hD : 0 ≤ 1 / (2 * Real.pi * rhCrossRaySeparation i j) := by
    have hc := rhCrossRaySeparation_pos hij
    positivity [Real.pi_pos]
  obtain ⟨hI, h⟩ := integrableOn_and_integral_weighted_le hm.norm hD hr
    (fun s _ => norm_nonneg _) (fun _ hs => norm_rhCrossRayCauchyKernel_le hij hr hs)
  exact lintegral_weighted_norm_le (rhCrossRaySchurBound_pos hij).le hI h

theorem rhCrossRay_schur_column {i j : Fin 3} (hij : i ≠ j) {s : ℝ} (hs : 0 < s) :
    (∫⁻ r, ‖rhCrossRayCauchyKernel i j r s‖ₑ * ENNReal.ofReal (rhCrossRayWeight r) ∂rhPositiveRayMeasure) ≤
      ENNReal.ofReal (rhCrossRaySchurBound i j) * ENNReal.ofReal (rhCrossRayWeight s) := by
  have hm : Measurable fun r => rhCrossRayCauchyKernel i j r s :=
    (measurable_rhCrossRayCauchyKernel i j).comp (measurable_id.prodMk measurable_const)
  have hD : 0 ≤ 1 / (2 * Real.pi * rhCrossRaySeparation i j) := by
    have hc := rhCrossRaySeparation_pos hij
    positivity [Real.pi_pos]
  obtain ⟨hI, h⟩ := integrableOn_and_integral_weighted_le hm.norm hD hs
    (fun r _ => norm_nonneg _) (fun r hr => by simpa only [add_comm r s] using norm_rhCrossRayCauchyKernel_le hij hr hs)
  exact lintegral_weighted_norm_le (rhCrossRaySchurBound_pos hij).le hI h

private theorem lintegral_sq_le_mass_mul {β : Type*} [MeasurableSpace β] (ν : Measure β)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, f b ∂ν) ^ 2 ≤ ν univ * ∫⁻ b, (f b) ^ 2 ∂ν := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf.aemeasurable
    (g := fun _ => 1) measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, lintegral_const, ENNReal.rpow_two, one_pow, one_mul] at h
  have h' : (∫⁻ b, f b ∂ν) ^ 2 ≤
      (((∫⁻ b, (f b) ^ 2 ∂ν) ^ (1 / (2 : ℝ))) * (ν univ) ^ (1 / (2 : ℝ))) ^ 2 :=
    pow_le_pow_left' h 2
  have hs (a : ℝ≥0∞) : (a ^ (1 / (2 : ℝ))) ^ 2 = a := by
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, hs, hs, mul_comm] at h'
  exact h'

private theorem ennreal_weight_mul_div_sq {w F : ℝ≥0∞} (hw : w ≠ 0) (hwt : w ≠ ⊤) :
    w * (F / w) ^ 2 = F ^ 2 / w := by
  simp only [ENNReal.div_eq_inv_mul, pow_two]
  calc
    _ = (w * w⁻¹) * (w⁻¹ * (F * F)) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel hw hwt, one_mul]

private theorem schur_row_sq_le {β : Type*} [MeasurableSpace β] (ν : Measure β)
    {K W F : β → ℝ≥0∞} (hK : Measurable K) (hW : Measurable W) (hF : Measurable F)
    (hw : ∀ b, W b ≠ 0) (hwt : ∀ b, W b ≠ ⊤) :
    (∫⁻ b, K b * F b ∂ν) ^ 2 ≤
      (∫⁻ b, K b * W b ∂ν) * ∫⁻ b, K b * ((F b) ^ 2 / W b) ∂ν := by
  let D := fun b => K b * W b
  let g := fun b => F b / W b
  have hD : Measurable D := hK.mul hW
  have hg : Measurable g := hF.div hW
  have h := lintegral_sq_le_mass_mul (ν.withDensity D) hg
  rw [lintegral_withDensity_eq_lintegral_mul ν hD hg, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_withDensity_eq_lintegral_mul ν hD (hg.pow_const 2)] at h
  have hG₁ : (D * g) = fun b => K b * F b := by
    funext b
    dsimp only [D, g, Pi.mul_apply]
    rw [mul_assoc, ENNReal.mul_div_cancel (hw b) (hwt b)]
  have hG₂ : (D * fun b => (g b) ^ 2) = fun b => K b * ((F b) ^ 2 / W b) := by
    funext b
    dsimp only [D, g, Pi.mul_apply]
    rw [mul_assoc, ennreal_weight_mul_div_sq (hw b) (hwt b)]
  simpa only [hG₁, hG₂, D] using h

/-- Schur's (L^2) inequality for a nonnegative measurable kernel, in squared integral form. -/
private theorem schur_lintegral_sq_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} {U : α → ℝ≥0∞} {W F : β → ℝ≥0∞} {C : ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hU : Measurable U) (hW : Measurable W) (hF : Measurable F)
    (hw : ∀ b, W b ≠ 0) (hwt : ∀ b, W b ≠ ⊤)
    (hrow : ∀ᵐ a ∂μ, (∫⁻ b, K a b * W b ∂ν) ≤ C * U a)
    (hcol : ∀ᵐ b ∂ν, (∫⁻ a, K a b * U a ∂μ) ≤ C * W b) :
    (∫⁻ a, (∫⁻ b, K a b * F b ∂ν) ^ 2 ∂μ) ≤ C ^ 2 * ∫⁻ b, (F b) ^ 2 ∂ν := by
  let G : β → ℝ≥0∞ := fun b => (F b) ^ 2 / W b
  have hG : Measurable G := (hF.pow_const 2).div hW
  have hKr (a : α) : Measurable (K a) :=
    hK.comp (measurable_const.prodMk measurable_id)
  have hKc (b : β) : Measurable (fun a => K a b) :=
    hK.comp (measurable_id.prodMk measurable_const)
  have hJ : Measurable (fun p : α × β => U p.1 * (K p.1 p.2 * G p.2)) :=
    (hU.comp measurable_fst).mul (hK.mul (hG.comp measurable_snd))
  have hI : Measurable (fun a => ∫⁻ b, U a * (K a b * G b) ∂ν) := hJ.lintegral_prod_right'
  calc
    _ ≤ ∫⁻ a, (C * U a) * (∫⁻ b, K a b * G b ∂ν) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hrow] with a ha
      exact (schur_row_sq_le ν (hKr a) hW hF hw hwt).trans (mul_le_mul' ha le_rfl)
    _ = C * ∫⁻ a, ∫⁻ b, U a * (K a b * G b) ∂ν ∂μ := by
      rw [← lintegral_const_mul _ hI]
      apply lintegral_congr
      intro a
      have hm : Measurable (fun b => K a b * G b) := (hKr a).mul hG
      rw [lintegral_const_mul _ hm, mul_assoc]
    _ = C * ∫⁻ b, ∫⁻ a, U a * (K a b * G b) ∂μ ∂ν := by
      rw [lintegral_lintegral_swap hJ.aemeasurable]
    _ = C * ∫⁻ b, (∫⁻ a, K a b * U a ∂μ) * G b ∂ν := by
      congr 1
      apply lintegral_congr
      intro b
      have hm : Measurable (fun a => K a b * U a) := (hKc b).mul hU
      rw [← lintegral_mul_const _ hm]
      apply lintegral_congr
      intro a
      ac_rfl
    _ ≤ C * ∫⁻ b, (C * W b) * G b ∂ν := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono_ae
      filter_upwards [hcol] with b hb
      exact mul_le_mul' hb le_rfl
    _ = _ := by
      rw [pow_two, mul_assoc, ← lintegral_const_mul _ (hF.pow_const 2)]
      congr 1
      apply lintegral_congr
      intro b
      rw [mul_assoc, show W b * G b = (F b) ^ 2 from ENNReal.mul_div_cancel (hw b) (hwt b)]

private theorem lintegral_rhCrossRay_normKernel_sq_le {i j : Fin 3} (hij : i ≠ j)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ r, (∫⁻ s, ‖rhCrossRayCauchyKernel i j r s‖ₑ * F s ∂rhPositiveRayMeasure) ^ 2 ∂rhPositiveRayMeasure) ≤
      (ENNReal.ofReal (rhCrossRaySchurBound i j)) ^ 2 *
        ∫⁻ s, (F s) ^ 2 ∂rhPositiveRayMeasure := by
  let W := fun r => ENNReal.ofReal (rhCrossRayWeight r)
  have hW : Measurable W := measurable_rhCrossRayWeight.ennreal_ofReal
  have hK : Measurable (Function.uncurry (fun r s => ‖rhCrossRayCauchyKernel i j r s‖ₑ)) :=
    (measurable_rhCrossRayCauchyKernel i j).enorm
  have hrow : ∀ᵐ r ∂rhPositiveRayMeasure,
      (∫⁻ s, ‖rhCrossRayCauchyKernel i j r s‖ₑ * W s ∂rhPositiveRayMeasure) ≤
        ENNReal.ofReal (rhCrossRaySchurBound i j) * W r := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
    exact rhCrossRay_schur_row hij hr
  have hcol : ∀ᵐ s ∂rhPositiveRayMeasure,
      (∫⁻ r, ‖rhCrossRayCauchyKernel i j r s‖ₑ * W r ∂rhPositiveRayMeasure) ≤
        ENNReal.ofReal (rhCrossRaySchurBound i j) * W s := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
    exact rhCrossRay_schur_column hij hs
  exact schur_lintegral_sq_le rhPositiveRayMeasure rhPositiveRayMeasure hK hW hW hF
    (fun r => (ENNReal.ofReal_pos.mpr (rhCrossRayWeight_pos r)).ne')
    (fun _ => ENNReal.ofReal_ne_top) hrow hcol

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]

/-- The Cauchy integral between distinct rays, represented on the positive radial half-line. -/
def rhCrossRayIntegral (i j : Fin 3) (f : ℝ → E) (r : ℝ) : E :=
  ∫ s, rhCrossRayCauchyKernel i j r s • f s ∂rhPositiveRayMeasure

omit [NormedSpace ℝ E] in
private theorem stronglyMeasurable_rhCrossRayIntegrand (i j : Fin 3) {f : ℝ → E}
    (hf : StronglyMeasurable f) :
    StronglyMeasurable (Function.uncurry (fun r s => rhCrossRayCauchyKernel i j r s • f s)) :=
  (measurable_rhCrossRayCauchyKernel i j).stronglyMeasurable.smul (hf.comp_measurable measurable_snd)

theorem stronglyMeasurable_rhCrossRayIntegral (i j : Fin 3) {f : ℝ → E}
    (hf : StronglyMeasurable f) : StronglyMeasurable (rhCrossRayIntegral i j f) :=
  (stronglyMeasurable_rhCrossRayIntegrand i j hf).integral_prod_right

omit [NormedSpace ℂ E] [NormedSpace ℝ E] in
private theorem measurable_enorm_of_stronglyMeasurable {f : ℝ → E} (hf : StronglyMeasurable f) :
    Measurable (fun s => ‖f s‖ₑ) := by
  simp_rw [← ofReal_norm]
  exact hf.norm.measurable.ennreal_ofReal

omit [NormedSpace ℂ E] [NormedSpace ℝ E] in
private theorem eLpNorm_two_eq_crossRay_lintegral {f : ℝ → E} (hf : StronglyMeasurable f) :
    eLpNorm f 2 rhPositiveRayMeasure =
      (∫⁻ s, ‖f s‖ₑ ^ 2 ∂rhPositiveRayMeasure) ^ (1 / (2 : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

/-- The cross-ray Cauchy integral has an explicit (L^2) operator bound. -/
theorem eLpNorm_rhCrossRayIntegral_le {i j : Fin 3} (hij : i ≠ j) {f : ℝ → E} (hf : StronglyMeasurable f) :
    eLpNorm (rhCrossRayIntegral i j f) 2 rhPositiveRayMeasure ≤
      ENNReal.ofReal (rhCrossRaySchurBound i j) * eLpNorm f 2 rhPositiveRayMeasure := by
  have h := lintegral_rhCrossRay_normKernel_sq_le hij (measurable_enorm_of_stronglyMeasurable hf)
  have he : (∫⁻ r, ‖rhCrossRayIntegral i j f r‖ₑ ^ 2 ∂rhPositiveRayMeasure) ≤
      (ENNReal.ofReal (rhCrossRaySchurBound i j)) ^ 2 *
        ∫⁻ s, ‖f s‖ₑ ^ 2 ∂rhPositiveRayMeasure := by
    refine le_trans (lintegral_mono fun r => pow_le_pow_left' ?_ 2) h
    simpa only [rhCrossRayIntegral, enorm_smul] using
      (enorm_integral_le_lintegral_enorm (μ := rhPositiveRayMeasure) fun s => rhCrossRayCauchyKernel i j r s • f s)
  have hq := ENNReal.rpow_le_rpow he (show 0 ≤ 1 / (2 : ℝ) by norm_num)
  rw [eLpNorm_two_eq_crossRay_lintegral hf,
    eLpNorm_two_eq_crossRay_lintegral (stronglyMeasurable_rhCrossRayIntegral i j hf)]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_two, ← ENNReal.rpow_mul] at hq
  simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] using hq

theorem memLp_rhCrossRayIntegral {i j : Fin 3} (hij : i ≠ j) {f : ℝ → E} (hf : StronglyMeasurable f)
    (hLp : MemLp f 2 rhPositiveRayMeasure) : MemLp (rhCrossRayIntegral i j f) 2 rhPositiveRayMeasure :=
  memLp_iff.mpr ((eLpNorm_rhCrossRayIntegral_le hij hf).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hLp.eLpNorm_lt_top))

/-- At each positive target radius, the source-variable kernel is square integrable. -/
theorem memLp_rhCrossRayCauchyKernel {i j : Fin 3} (hij : i ≠ j) {r : ℝ} (hr : 0 < r) :
    MemLp (rhCrossRayCauchyKernel i j r) 2 rhPositiveRayMeasure := by
  let D := 1 / (2 * Real.pi * rhCrossRaySeparation i j)
  have hm : Measurable (rhCrossRayCauchyKernel i j r) :=
    (measurable_rhCrossRayCauchyKernel i j).comp (measurable_const.prodMk measurable_id)
  have hpow : Integrable (fun s : ℝ => (s + r) ^ (-2 : ℝ)) rhPositiveRayMeasure :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by linarith)
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    ((hpow.const_mul (D ^ 2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable ?_)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.rpow_neg (add_pos hs hr).le, Real.rpow_two, ← div_eq_mul_inv,
    ← div_pow, add_comm s r]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_rhCrossRayCauchyKernel_le hij hr hs) 2

omit [NormedSpace ℝ E] in
/-- The Bochner integrand is absolutely integrable at every positive target radius. -/
theorem integrable_rhCrossRayIntegrand {i j : Fin 3} (hij : i ≠ j) {r : ℝ} (hr : 0 < r)
    {f : ℝ → E} (hLp : MemLp f 2 rhPositiveRayMeasure) :
    Integrable (fun s => rhCrossRayCauchyKernel i j r s • f s) rhPositiveRayMeasure := by
  let _ : ENNReal.HolderTriple 2 2 1 := by
    simpa using NNReal.HolderConjugate.two_two.coe_ennreal
  exact memLp_one_iff_integrable.mp ((memLp_rhCrossRayCauchyKernel hij hr).smul hLp)

omit [NormedSpace ℝ E] in
theorem ae_integrable_rhCrossRayIntegrand {i j : Fin 3} (hij : i ≠ j) {f : ℝ → E}
    (hLp : MemLp f 2 rhPositiveRayMeasure) :
    ∀ᵐ r ∂rhPositiveRayMeasure, Integrable (fun s => rhCrossRayCauchyKernel i j r s • f s) rhPositiveRayMeasure := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with r hr
  exact integrable_rhCrossRayIntegrand hij hr hLp

private theorem rhCrossRayIntegral_add {i j : Fin 3} (hij : i ≠ j)
    (f g : Lp E 2 rhPositiveRayMeasure) :
    rhCrossRayIntegral i j (⇑(f + g)) =ᵐ[rhPositiveRayMeasure]
      rhCrossRayIntegral i j f + rhCrossRayIntegral i j g := by
  filter_upwards [ae_integrable_rhCrossRayIntegrand hij (Lp.memLp f),
    ae_integrable_rhCrossRayIntegrand hij (Lp.memLp g)] with r hf hg
  simp only [rhCrossRayIntegral, Pi.add_apply]
  rw [← integral_add hf hg]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add f g] with s hs
  rw [hs, Pi.add_apply, smul_add]

private theorem rhCrossRayIntegral_smul [SMulCommClass ℝ ℂ E] (i j : Fin 3) (c : ℂ)
    (f : Lp E 2 rhPositiveRayMeasure) :
    rhCrossRayIntegral i j (⇑(c • f)) =ᵐ[rhPositiveRayMeasure] c • rhCrossRayIntegral i j f :=
  Filter.Eventually.of_forall fun r => by
    simp only [rhCrossRayIntegral, Pi.smul_apply, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c f] with s hs
    rw [hs, Pi.smul_apply, smul_comm]

private def rhCrossRayToLp {i j : Fin 3} (hij : i ≠ j) (f : Lp E 2 rhPositiveRayMeasure) :
    Lp E 2 rhPositiveRayMeasure :=
  (memLp_rhCrossRayIntegral hij (Lp.stronglyMeasurable f) (Lp.memLp f)).toLp _

private theorem coeFn_rhCrossRayToLp {i j : Fin 3} (hij : i ≠ j) (f : Lp E 2 rhPositiveRayMeasure) :
    rhCrossRayToLp hij f =ᵐ[rhPositiveRayMeasure] rhCrossRayIntegral i j f :=
  MemLp.coeFn_toLp _

private theorem norm_rhCrossRayToLp_le {i j : Fin 3} (hij : i ≠ j) (f : Lp E 2 rhPositiveRayMeasure) :
    ‖rhCrossRayToLp hij f‖ ≤ rhCrossRaySchurBound i j * ‖f‖ := by
  have hC := rhCrossRaySchurBound_pos hij
  rw [rhCrossRayToLp, Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_ofReal hC.le, ← ENNReal.toReal_mul]
  refine (ENNReal.toReal_le_toReal ?_ ?_).mpr (eLpNorm_rhCrossRayIntegral_le hij (Lp.stronglyMeasurable f))
  · exact (memLp_rhCrossRayIntegral hij (Lp.stronglyMeasurable f) (Lp.memLp f)).eLpNorm_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp f).eLpNorm_ne_top

variable [SMulCommClass ℝ ℂ E]

private def rhCrossRayLinearMap {i j : Fin 3} (hij : i ≠ j) :
    Lp E 2 rhPositiveRayMeasure →ₗ[ℂ] Lp E 2 rhPositiveRayMeasure where
  toFun := rhCrossRayToLp hij
  map_add' f g := by
    apply Lp.ext
    filter_upwards [coeFn_rhCrossRayToLp hij (f + g), coeFn_rhCrossRayToLp hij f,
      coeFn_rhCrossRayToLp hij g, Lp.coeFn_add (rhCrossRayToLp hij f) (rhCrossRayToLp hij g),
      rhCrossRayIntegral_add hij f g] with r hfg hf hg hAdd hInt
    rw [hfg, hAdd, hInt, Pi.add_apply, Pi.add_apply, hf, hg]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [coeFn_rhCrossRayToLp hij (c • f), coeFn_rhCrossRayToLp hij f,
      Lp.coeFn_smul c (rhCrossRayToLp hij f), rhCrossRayIntegral_smul i j c f] with r hcf hf hSmul hInt
    rw [RingHom.id_apply, hcf, hSmul, hInt, Pi.smul_apply, Pi.smul_apply, hf]

/-- The inward Cauchy integral from ray `i` to a distinct ray `j`, acting on radial (L^2).
Its domain and range use Lebesgue measure on the positive half-line. -/
@[no_expose] def rhCrossRayCauchyOperator {i j : Fin 3} (hij : i ≠ j) :
    Lp E 2 rhPositiveRayMeasure →L[ℂ] Lp E 2 rhPositiveRayMeasure :=
  (rhCrossRayLinearMap hij).mkContinuous (rhCrossRaySchurBound i j) (norm_rhCrossRayToLp_le hij)

theorem coeFn_rhCrossRayCauchyOperator {i j : Fin 3} (hij : i ≠ j) (f : Lp E 2 rhPositiveRayMeasure) :
    rhCrossRayCauchyOperator hij f =ᵐ[rhPositiveRayMeasure] rhCrossRayIntegral i j f :=
  coeFn_rhCrossRayToLp hij f

theorem norm_rhCrossRayCauchyOperator_le {i j : Fin 3} (hij : i ≠ j) :
    ‖rhCrossRayCauchyOperator (E := E) hij‖ ≤ rhCrossRaySchurBound i j := by
  refine ContinuousLinearMap.opNorm_le_bound _ (rhCrossRaySchurBound_pos hij).le fun f => ?_
  change ‖rhCrossRayToLp hij f‖ ≤ _
  exact norm_rhCrossRayToLp_le hij f

theorem norm_rhCrossRayCauchyOperator_le_four_div_pi {i j : Fin 3} (hij : i ≠ j) :
    ‖rhCrossRayCauchyOperator (E := E) hij‖ ≤ 4 / Real.pi :=
  (norm_rhCrossRayCauchyOperator_le hij).trans (rhCrossRaySchurBound_le hij)

/-- All off-diagonal contributions to the inward Cauchy integral on the model rays. The radial
spaces form a finite product with the supremum of the three component (L^2) norms. -/
def rhOffDiagonalCauchyOperator :
    (Fin 3 → Lp E 2 rhPositiveRayMeasure) →L[ℂ] (Fin 3 → Lp E 2 rhPositiveRayMeasure) :=
  ContinuousLinearMap.pi fun j =>
    ∑ i ∈ Finset.univ.erase j,
      if hij : i ≠ j then
        (rhCrossRayCauchyOperator hij).comp (ContinuousLinearMap.proj i)
      else 0

theorem rhOffDiagonalCauchyOperator_apply (f : Fin 3 → Lp E 2 rhPositiveRayMeasure) (j : Fin 3) :
    rhOffDiagonalCauchyOperator f j = ∑ i ∈ Finset.univ.erase j,
      if hij : i ≠ j then rhCrossRayCauchyOperator hij (f i) else 0 := by
  simp only [rhOffDiagonalCauchyOperator, ContinuousLinearMap.pi_apply, sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hij := Finset.ne_of_mem_erase hi
  simp [hij]

theorem norm_rhOffDiagonalCauchyOperator_le :
    ‖rhOffDiagonalCauchyOperator (E := E)‖ ≤ 8 / Real.pi := by
  have hpi₀ := Real.pi_pos
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  rw [rhOffDiagonalCauchyOperator_apply]
  let S : Finset (Fin 3) := Finset.univ.erase j
  let g (i : Fin 3) : Lp E 2 rhPositiveRayMeasure :=
    if hij : i ≠ j then rhCrossRayCauchyOperator hij (f i) else 0
  change ‖∑ i ∈ S, g i‖ ≤ (8 / Real.pi) * ‖f‖
  have hg : ∀ i ∈ S, ‖g i‖ ≤ (4 / Real.pi) * ‖f‖ := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    change ‖if h : i ≠ j then rhCrossRayCauchyOperator h (f i) else 0‖ ≤ _
    rw [dite_eq_left hij]
    have hop := (rhCrossRayCauchyOperator (E := E) hij).le_of_opNorm_le
      (norm_rhCrossRayCauchyOperator_le_four_div_pi (E := E) hij) (f i)
    exact hop.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm f i) (by positivity))
  calc
    _ ≤ ∑ _ ∈ S, ((4 / Real.pi) * ‖f‖) :=
      (norm_sum_le S g).trans (Finset.sum_le_sum hg)
    _ = _ := by
      have hcard : S.card = 2 := by simp [S, Finset.card_erase_of_mem]
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      norm_num
      ring

end Bochner

end

end PainleveOrthogonalSymplectic
